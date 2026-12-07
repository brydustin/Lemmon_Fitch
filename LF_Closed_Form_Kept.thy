theory LF_Closed_Form_Kept
  imports LF_Closed_Form_Steps
begin

declare mkCtx_sel(2-5) [simp del]

section \<open>Every source line is kept\<close>

text \<open>A Fitch line keeps a source line if it has the same formula and the same
  rule; only the lines the rule cites may differ.  An assumption may become a
  premise or the assumption of a subproof.\<close>

definition ruleKept :: "just \<Rightarrow> fitch_rule \<Rightarrow> bool" where
  "ruleKept j r \<longleftrightarrow>
     (if j = Assumption then r = FPremise \<or> r = FAssume else \<exists>rs. r = toFitchRule (reJ j rs))"

definition lineKept :: "fline \<Rightarrow> pline \<Rightarrow> bool" where
  "lineKept fl l \<longleftrightarrow> flFm fl = formula l \<and> ruleKept (justification l) (flRule fl)"

lemma numbered_mem:
  "numbered its a b \<Longrightarrow> fl \<in> set (flatAt its p) \<Longrightarrow> a \<le> flNum fl \<and> flNum fl < b"
proof -
  assume n: "numbered its a b" and fl: "fl \<in> set (flatAt its p)"
  from fl have "flNum fl \<in> set (map flNum (flatAt its p))" by simp
  with n show ?thesis by (simp add: numbered_def)
qed

lemma lineBody_fm:
  assumes "lineBody C bk \<tau> m pv cnt = (its, e, f, c)"
  shows "f = mapn (eigW C \<tau> (lineEigen (cfP C) (formula (srcLine C m)) (justification (srcLine C m))))
               (formula (srcLine C m))"
proof -
  let ?l = "srcLine C m"
  let ?j = "justification ?l"
  let ?\<tau> = "eigW C \<tau> (lineEigen (cfP C) (formula ?l) ?j)"
  obtain pits rs c1 where r: "parts C bk ?\<tau> (partsOf ?j) pv cnt = (pits, rs, c1)"
    by (metis prod_cases3)
  from assms r show ?thesis by (simp add: lineBody_def Let_def split: if_splits)
qed

lemma nest_rep:
  assumes "nest C bk \<tau> m as pv cnt = (its, e, f, c)"
      and "justification (srcLine C m) \<noteq> Assumption"
  shows "\<exists>fl \<in> set (flatAt its p).
           flFm fl = mapn (eigW C \<tau> (lineEigen (cfP C) (formula (srcLine C m)) (justification (srcLine C m))))
                          (formula (srcLine C m)) \<and>
           (\<exists>rs. flRule fl = toFitchRule (reJ (justification (srcLine C m)) rs))"
  using assms
proof (induction as arbitrary: p pv cnt its e f c)
  case Nil
  let ?l = "srcLine C m"
  let ?j = "justification ?l"
  let ?\<tau> = "eigW C \<tau> (lineEigen (cfP C) (formula ?l) ?j)"
  obtain pits rs c1 where r: "parts C bk ?\<tau> (partsOf ?j) pv cnt = (pits, rs, c1)"
    by (metis prod_cases3)
  from Nil.prems r have
    "its = pits @ [FLine c1 (mapn ?\<tau> (formula ?l)) (toFitchRule (reJ ?j rs))]"
    by (auto simp: lineBody_def Let_def)
  then show ?case by auto
next
  case (Cons a as)
  let ?hf = "mapn \<tau> (cfFm C a)"
  obtain inner e' f' c1
    where r: "nest C bk \<tau> m as ((a, cnt, ?hf) # pv) (Suc cnt) = (inner, e', f', c1)"
    by (metis prod_cases4)
  have "nest C bk \<tau> m (a # as) pv cnt =
          ([FSub (Subproof cnt ?hf inner), FLine c1 (Impl ?hf f') (FCP (cnt, e'))],
           c1, Impl ?hf f', Suc c1)"
    using r by (simp add: Let_def)
  with Cons.prems(1) have its: "its = [FSub (Subproof cnt ?hf inner), FLine c1 (Impl ?hf f') (FCP (cnt, e'))]"
    by simp
  have "flatAt its p = flatSub (Subproof cnt ?hf inner) p @ [FL c1 (Impl ?hf f') (FCP (cnt, e')) p]"
    by (simp add: its)
  then have "set (flatAt inner (p @ [cnt])) \<subseteq> set (flatAt its p)"
    by (simp only: flatSub_Subproof) auto
  with Cons.IH [OF r Cons.prems(2), of "p @ [cnt]"] show ?case by blast
qed

lemma cfDeps_asm:
  assumes cor: "lemmonCorrect P" and l: "l \<in> set P" and j: "justification l = Assumption"
  shows "cfDeps (mkCtx P) (lineNumber l) = [lineNumber l]"
proof -
  from src_refs [OF cor l] j have "references l = {lineNumber l}" by (simp add: depsOf_def)
  then show ?thesis by (simp add: cfDeps_def src_depsAt [OF cor l])
qed

lemma srcStep_rep:
  assumes run: "srcStep (mkCtx P) pv0 bk (lineNumber l) cnt = (s, c)"
      and cor: "lemmonCorrect P" and l: "l \<in> set P"
      and np: "lineNumber l \<notin> set (cfPrem (mkCtx P))"
  shows "\<exists>fl \<in> set (flatAt s []). lineKept fl l"
proof -
  let ?C = "mkCtx P"
  let ?m = "lineNumber l"
  let ?as = "filter (\<lambda>a. a \<notin> set (cfPrem ?C)) (cfDeps ?C ?m)"
  obtain s' e f c' where r: "nest ?C bk id ?m ?as pv0 cnt = (s', e, f, c')"
    by (metis prod_cases4)
  from run np r have ss: "s = s'" by (simp add: srcStep_def)
  have sl: "srcLine ?C ?m = l" by (rule src_srcLine [OF cor l])
  show ?thesis
  proof (cases "justification l = Assumption")
    case True
    from cfDeps_asm [OF cor l True] np have as: "?as = [?m]" by simp
    let ?hf = "cfFm ?C ?m"
    obtain inner e' f' c1 where r1: "nest ?C bk id ?m [] ((?m, cnt, ?hf) # pv0) (Suc cnt) = (inner, e', f', c1)"
      by (metis prod_cases4)
    have "nest ?C bk id ?m [?m] pv0 cnt =
            ([FSub (Subproof cnt ?hf inner), FLine c1 (Impl ?hf f') (FCP (cnt, e'))],
             c1, Impl ?hf f', Suc c1)"
      using r1 by (simp add: Let_def)
    with r as ss have "FL cnt ?hf FAssume [cnt] \<in> set (flatAt s [])" by simp
    moreover have "lineKept (FL cnt ?hf FAssume [cnt]) l"
      using True src_cfFm [OF cor l] by (simp add: lineKept_def ruleKept_def)
    ultimately show ?thesis by blast
  next
    case False
    with sl have "justification (srcLine ?C ?m) \<noteq> Assumption" by simp
    from nest_rep [OF r this, of "[]"] sl obtain fl where
      fl: "fl \<in> set (flatAt s' [])"
          "flFm fl = mapn (eigW ?C id (lineEigen P (formula l) (justification l))) (formula l)"
          "\<exists>rs. flRule fl = toFitchRule (reJ (justification l) rs)"
      by auto
    have "mapn (eigW ?C id (lineEigen P (formula l) (justification l))) (formula l) = formula l"
      using eigW_agrees [OF cor l, of "formula l" id] by simp
    with fl False ss show ?thesis by (auto simp: lineKept_def ruleKept_def)
  qed
qed

text \<open>The kept lines of the source blocks appear in source order.\<close>

lemma cfSteps_keep:
  assumes run: "cfSteps (mkCtx P) pv0 bk cnt ls = (its, c)"
      and cor: "lemmonCorrect P" and sub: "set ls \<subseteq> set P"
      and srt: "sorted_wrt (<) (map lineNumber ls)"
  shows "\<exists>\<rho>. (\<forall>l \<in> set ls. lineNumber l \<notin> set (cfPrem (mkCtx P)) \<longrightarrow>
                 \<rho> l \<in> set (flatAt its []) \<and> lineKept (\<rho> l) l) \<and>
             (\<forall>l \<in> set ls. \<forall>l' \<in> set ls.
                 lineNumber l \<notin> set (cfPrem (mkCtx P)) \<longrightarrow> lineNumber l' \<notin> set (cfPrem (mkCtx P)) \<longrightarrow>
                 lineNumber l < lineNumber l' \<longrightarrow> flNum (\<rho> l) < flNum (\<rho> l'))"
  using run sub srt
proof (induction ls arbitrary: bk cnt its c)
  case Nil then show ?case by simp
next
  case (Cons l ls)
  let ?C = "mkCtx P"
  let ?Pr = "set (cfPrem ?C)"
  obtain b bk1 c1 where r1: "bankStep ?C bk (lineNumber l) cnt = (b, bk1, c1)" by (metis prod_cases3)
  obtain s c2 where r2: "srcStep ?C pv0 bk1 (lineNumber l) c1 = (s, c2)"
    using surj_pair [of "srcStep ?C pv0 bk1 (lineNumber l) c1"] by blast
  obtain rest c3 where r3: "cfSteps ?C pv0 bk1 c2 ls = (rest, c3)"
    using surj_pair [of "cfSteps ?C pv0 bk1 c2 ls"] by blast
  from Cons.prems(1) r1 r2 r3 have its: "its = b @ s @ rest" by auto
  have lP: "l \<in> set P" and sub': "set ls \<subseteq> set P" using Cons.prems(2) by auto
  have lt: "\<forall>l' \<in> set ls. lineNumber l < lineNumber l'" and srt': "sorted_wrt (<) (map lineNumber ls)"
    using Cons.prems(3) by auto
  from Cons.IH [OF r3 sub' srt'] obtain \<rho> where
    k: "\<forall>l' \<in> set ls. lineNumber l' \<notin> ?Pr \<longrightarrow> \<rho> l' \<in> set (flatAt rest []) \<and> lineKept (\<rho> l') l'" and
    o: "\<forall>l1 \<in> set ls. \<forall>l2 \<in> set ls. lineNumber l1 \<notin> ?Pr \<longrightarrow> lineNumber l2 \<notin> ?Pr \<longrightarrow>
          lineNumber l1 < lineNumber l2 \<longrightarrow> flNum (\<rho> l1) < flNum (\<rho> l2)" by blast
  have nr: "numbered rest c2 c3" by (rule cfSteps_shape [OF r3])
  have ns: "numbered s c1 c2" by (rule srcStep_shape [OF r2])
  show ?case
  proof (cases "lineNumber l \<in> ?Pr")
    case True
    show ?thesis
    proof (intro exI conjI)
      show "\<forall>l' \<in> set (l # ls). lineNumber l' \<notin> ?Pr \<longrightarrow> \<rho> l' \<in> set (flatAt its []) \<and> lineKept (\<rho> l') l'"
        using k True its by auto
      show "\<forall>l1 \<in> set (l # ls). \<forall>l2 \<in> set (l # ls). lineNumber l1 \<notin> ?Pr \<longrightarrow> lineNumber l2 \<notin> ?Pr \<longrightarrow>
              lineNumber l1 < lineNumber l2 \<longrightarrow> flNum (\<rho> l1) < flNum (\<rho> l2)"
        using o True by auto
    qed
  next
    case False
    from srcStep_rep [OF r2 cor lP False] obtain fl0 where
      fl0: "fl0 \<in> set (flatAt s [])" "lineKept fl0 l" by blast
    have n0: "flNum fl0 < c2" using numbered_mem [OF ns fl0(1)] by simp
    have ne: "l' \<noteq> l" if "l' \<in> set ls" for l' using lt that by auto
    have big: "c2 \<le> flNum (\<rho> l')" if "l' \<in> set ls" "lineNumber l' \<notin> ?Pr" for l'
      using k that numbered_mem [OF nr] by blast
    show ?thesis
    proof (intro exI conjI)
      show "\<forall>l' \<in> set (l # ls). lineNumber l' \<notin> ?Pr \<longrightarrow>
              (\<rho>(l := fl0)) l' \<in> set (flatAt its []) \<and> lineKept ((\<rho>(l := fl0)) l') l'"
        using k fl0 its ne by auto
      show "\<forall>l1 \<in> set (l # ls). \<forall>l2 \<in> set (l # ls). lineNumber l1 \<notin> ?Pr \<longrightarrow> lineNumber l2 \<notin> ?Pr \<longrightarrow>
              lineNumber l1 < lineNumber l2 \<longrightarrow> flNum ((\<rho>(l := fl0)) l1) < flNum ((\<rho>(l := fl0)) l2)"
      proof (intro ballI impI)
        fix l1 l2 assume l1: "l1 \<in> set (l # ls)" and l2: "l2 \<in> set (l # ls)"
          and p1: "lineNumber l1 \<notin> ?Pr" and p2: "lineNumber l2 \<notin> ?Pr"
          and lt12: "lineNumber l1 < lineNumber l2"
        show "flNum ((\<rho>(l := fl0)) l1) < flNum ((\<rho>(l := fl0)) l2)"
        proof (cases "l1 = l")
          case True
          with lt12 l2 have "l2 \<in> set ls" "l2 \<noteq> l" by auto
          with True n0 big [OF _ p2] show ?thesis by fastforce
        next
          case False
          with l1 have l1s: "l1 \<in> set ls" by simp
          have "l2 \<noteq> l" using lt [rule_format, OF l1s] lt12 by auto
          with l2 have "l2 \<in> set ls" by simp
          with l1s False \<open>l2 \<noteq> l\<close> o p1 p2 lt12 show ?thesis by simp
        qed
      qed
    qed
  qed
qed

end
