theory LF_Closed_Form_Lines
  imports LF_Closed_Form_Builders
begin

section \<open>The rule line of a source line\<close>

lemma partsRel_PCites:
  "partsRel F p \<tau> C c (map PCite is) rs \<longleftrightarrow>
     list_all2 (\<lambda>e i. e < c \<and> avail F p e (mapn \<tau> (cfFm C i))) rs is"
  by (induction "is" arbitrary: rs) (auto simp: list_all2_Cons2)

lemma toLemmonRule_toFitchRule_reJ:
  "j \<noteq> Assumption \<Longrightarrow> toLemmonRule (toFitchRule (reJ j rs)) = reJ j rs"
  by (cases j) simp_all

lemma partsRel_rule:
  assumes j: "j \<noteq> Assumption" and d: "distinctNums F"
      and pr: "partsRel F p \<tau> C c (partsOf j) rs"
      and fm: "\<forall>i \<in> set (citedLines j). fmAt P i = Some (cfFm C i)"
  shows "list_all2 (\<lambda>r i. fmAt (\<delta> F) r = map_option (mapn \<tau>) (fmAt P i)) rs (citedLines j) \<and>
         (\<forall>k \<in> set (headPos j). isAssumptionLine (\<delta> F) (rs ! k)) \<and>
         (\<forall>m \<in> set (fCitedLines (toFitchRule (reJ j rs))). m < c \<and> (\<exists>g. avail F p m g)) \<and>
         (\<forall>(a, b) \<in> set (fCitedSubs (toFitchRule (reJ j rs))). b < c \<and> ((a, b), p) \<in> set (subrefs F))"
proof -
  note av = avail_fmAt [OF d]
  show ?thesis
  proof (cases j)
    case (CP a k) with pr fm show ?thesis by (auto simp: partsOf_def headPos_def)
  next
    case (RAA a k) with pr fm show ?thesis by (auto simp: partsOf_def headPos_def)
  next
    case (OrElim m a1 k1 a2 k2) with pr fm av show ?thesis by (auto simp: partsOf_def headPos_def)
  next
    case (ExistsElim m a k) with pr fm av show ?thesis by (auto simp: partsOf_def headPos_def)
  qed (use j pr fm av in \<open>auto simp: partsOf_def headPos_def partsRel_PCites list_all2_Cons2\<close>)
qed

text \<open>Source line \<open>l\<close>, renamed by \<open>\<tau>\<close>, at a level whose assumptions are renamed
  assumptions of \<open>l\<close>.\<close>

definition headsOK :: "fitch_proof \<Rightarrow> nat list \<Rightarrow> cf_ctx \<Rightarrow> (nm \<Rightarrow> nm) \<Rightarrow> nat set \<Rightarrow> bool" where
  "headsOK F p C \<tau> A \<longleftrightarrow>
     (\<forall>fl' \<in> set (flatten F). flNum fl' \<in> set p \<longrightarrow> (\<exists>a \<in> A. flFm fl' = mapn \<tau> (cfFm C a)))"

definition premsOK :: "fitch_proof \<Rightarrow> lemmon_proof \<Rightarrow> bool" where
  "premsOK F P \<longleftrightarrow>
     (\<forall>fl' \<in> set (flatten F). flRule fl' = FPremise \<longrightarrow> set (names (flFm fl')) \<subseteq> srcNames P)"

definition banked :: "fitch_proof \<Rightarrow> lemmon_proof \<Rightarrow> bank \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "banked F P bk cnt m \<longleftrightarrow>
     (\<forall>k. lookupLine P k \<noteq> None \<longrightarrow> k < m \<longrightarrow> \<not> isAsm (mkCtx P) k \<longrightarrow> bankOK F (mkCtx P) bk cnt k)"

lemma banked_mono: "banked F P bk cnt m \<Longrightarrow> cnt \<le> cnt' \<Longrightarrow> banked F P bk cnt' m"
  by (auto simp: banked_def intro: bankOK_mono)

lemma eigW_worldOK:
  assumes cor: "lemmonCorrect P" and l: "l \<in> set P" and wo: "worldOK (mkCtx P) \<tau>"
  shows "worldOK (mkCtx P) (eigW (mkCtx P) \<tau> (lineEigen P (formula l) (justification l)))"
  using wo src_eigen(1) [OF cor l] worldOK_upd
  by (cases "lineEigen P (formula l) (justification l)") (auto simp: eigW_def)

text \<open>The fresh copy of the eigenvariable changes nothing the line rests on, and
  nothing it asserts.\<close>

lemma eigW_agrees:
  assumes cor: "lemmonCorrect P" and l: "l \<in> set P"
      and f: "f = formula l \<or> (\<exists>a \<in> references l. f = cfFm (mkCtx P) a)"
  shows "mapn (eigW (mkCtx P) \<tau> (lineEigen P (formula l) (justification l))) f = mapn \<tau> f"
proof (cases "lineEigen P (formula l) (justification l)")
  case None then show ?thesis by (simp add: eigW_def)
next
  case (Some x)
  from src_eigen(2,3) [OF cor l Some] f have "\<not> occurs x f" by auto
  then show ?thesis using Some by (auto simp: eigW_def intro!: mapn_cong)
qed

lemma lineBody_good:
  assumes run: "lineBody (mkCtx P) bk \<tau> (lineNumber l) pv cnt = (its, e, f, c)"
      and cor: "lemmonCorrect P" and l: "l \<in> set P"
      and d: "distinctNums F" and w: "within F its p" and wo: "worldOK (mkCtx P) \<tau>"
      and pv: "\<forall>a \<in> references l. provOK F p (mkCtx P) \<tau> pv cnt a"
      and bk: "banked F P bk cnt (lineNumber l)"
      and hs: "headsOK F p (mkCtx P) \<tau> (references l)"
      and pr: "premsOK F P"
  shows "allGood F its p \<and> f = mapn \<tau> (formula l)"
proof -
  let ?C = "mkCtx P"
  let ?j = "justification l"
  let ?\<tau> = "eigW ?C \<tau> (lineEigen P (formula l) ?j)"
  have sl: "srcLine ?C (lineNumber l) = l" by (rule src_srcLine [OF cor l])
  have wo': "worldOK ?C ?\<tau>" by (rule eigW_worldOK [OF cor l wo])
  have phi: "mapn ?\<tau> (formula l) = mapn \<tau> (formula l)" by (rule eigW_agrees [OF cor l]) simp
  have pv': "\<forall>a \<in> references l. provOK F p ?C ?\<tau> pv cnt a"
  proof
    fix a assume a: "a \<in> references l"
    have "mapn ?\<tau> (cfFm ?C a) = mapn \<tau> (cfFm ?C a)" using eigW_agrees [OF cor l] a by blast
    with pv a show "provOK F p ?C ?\<tau> pv cnt a" by (simp add: provOK_def)
  qed
  show ?thesis
  proof (cases "?j = Assumption")
    case True
    with src_refs [OF cor l] have "references l = {lineNumber l}" by (simp add: depsOf_def)
    with pv obtain n where n: "map_of pv (lineNumber l) = Some (n, mapn \<tau> (formula l))" "n < cnt"
        "avail F p n (mapn \<tau> (formula l))"
      by (auto simp: provOK_def src_cfFm [OF cor l])
    from run True sl phi n(1) have its: "its = [FLine cnt (mapn \<tau> (formula l)) (FReit n)]"
      and ff: "f = mapn \<tau> (formula l)"
      by (auto simp: lineBody_def Let_def provLine_def)
    have "allGood F its p"
      unfolding its
    proof (rule goodLine_intro [OF d])
      show "\<forall>m \<in> set (fCitedLines (FReit n)). m < cnt \<and> (\<exists>g. avail F p m g)" using n by auto
      show "ruleOK (\<delta> F) (mapn \<tau> (formula l)) (depFms (\<delta> F) (scopeOf F cnt)) (toLemmonRule (FReit n))"
        using avail_fmAt [OF d n(3)] by simp
    qed simp
    with ff show ?thesis by simp
  next
    case False
    obtain pits rs c1 where r: "parts ?C bk ?\<tau> (partsOf ?j) pv cnt = (pits, rs, c1)"
      by (metis prod_cases3)
    let ?r = "toFitchRule (reJ ?j rs)"
    from run False sl r phi have its: "its = pits @ [FLine c1 (mapn \<tau> (formula l)) ?r]"
      and ff: "f = mapn \<tau> (formula l)"
      by (auto simp: lineBody_def Let_def)
    from w its have wp: "within F pits p" and wl: "within F [FLine c1 (mapn \<tau> (formula l)) ?r] p"
      by simp_all
    have ok: "\<forall>pt \<in> set (partsOf ?j). partOK F p P bk ?\<tau> pv cnt pt"
    proof
      fix pt assume pt: "pt \<in> set (partsOf ?j)"
      from partsOf_facts [OF cor l False pt] show "partOK F p P bk ?\<tau> pv cnt pt"
        using pv' bk by (cases pt) (auto simp: partOK_def banked_def)
    qed
    from parts_good [OF r cor d wp wo' ok] have
      gp: "allGood F pits p" and rel: "partsRel F p ?\<tau> ?C c1 (partsOf ?j) rs" by auto
    have fm: "\<forall>i \<in> set (citedLines ?j). fmAt P i = Some (cfFm ?C i)"
      using src_cited [OF cor l] by (fastforce simp: cfFm_def fmAt_def)
    note pr_rule = partsRel_rule [OF False d rel fm, THEN conjunct1]
      partsRel_rule [OF False d rel fm, THEN conjunct2, THEN conjunct1]
      partsRel_rule [OF False d rel fm, THEN conjunct2, THEN conjunct2, THEN conjunct1]
      partsRel_rule [OF False d rel fm, THEN conjunct2, THEN conjunct2, THEN conjunct2]
      toLemmonRule_toFitchRule_reJ [OF False]
    have rule: "ruleOK (\<delta> F) (mapn \<tau> (formula l)) (depFms (\<delta> F) (scopeOf F c1)) (reJ ?j rs)"
    proof -
      have "ruleOK (\<delta> F) (mapn ?\<tau> (formula l)) (depFms (\<delta> F) (scopeOf F c1)) (reJ ?j rs)"
      proof (rule ruleOK_transfer [OF src_ruleOK [OF cor l] pr_rule(1,2) worldOK_inj [OF wo']])
        show "set (names (formula l)) \<subseteq> srcNames P"
          using names_cfFm [of P "lineNumber l"] src_cfFm [OF cor l] by simp
        show "\<forall>i \<in> set (citedLines ?j). \<forall>g. fmAt P i = Some g \<longrightarrow> set (names g) \<subseteq> srcNames P"
          using names_fmAt by blast
      next
        fix x assume x: "lineEigen P (formula l) ?j = Some x"
        have xE: "x \<in> set (cfE ?C)" and nx: "\<forall>a \<in> references l. \<not> occurs x (cfFm ?C a)"
          using src_eigen [OF cor l x] by auto
        have tx: "?\<tau> x = sig ?C x" using x by (simp add: eigW_def)
        show "arbitrary_in (?\<tau> x) (depFms (\<delta> F) (scopeOf F c1))"
          unfolding arbitrary_in_def tx
        proof
          fix g assume "g \<in> set (depFms (\<delta> F) (scopeOf F c1))"
          from depFms_scope [OF d within_line [OF wl] this] obtain fl'
            where fl': "fl' \<in> set (flatten F)" "flFm fl' = g"
              and k: "flRule fl' = FPremise \<or> flNum fl' \<in> set p" by blast
          from k show "\<not> occurs (sig ?C x) g"
          proof
            assume "flRule fl' = FPremise"
            with pr fl' have "set (names g) \<subseteq> srcNames P" by (auto simp: premsOK_def)
            with sig_fresh [OF xE] show ?thesis by auto
          next
            assume "flNum fl' \<in> set p"
            with hs fl' obtain a where a: "a \<in> references l" "g = mapn \<tau> (cfFm ?C a)"
              by (auto simp: headsOK_def)
            show ?thesis
            proof
              assume "occurs (sig ?C x) g"
              with a obtain b where b: "occurs b (cfFm ?C a)" "\<tau> b = sig ?C x"
                by (auto simp: occurs_mapn)
              from b(1) names_cfFm have "b \<in> srcNames P" by blast
              from worldOK_sep [OF wo this xE b(2)] b(1) nx a(1) show False by auto
            qed
          qed
        qed
      qed
      with phi show ?thesis by simp
    qed
    have "allGood F [FLine c1 (mapn \<tau> (formula l)) ?r] p"
    proof (rule goodLine_intro [OF d])
      show "\<forall>m \<in> set (fCitedLines ?r). m < c1 \<and> (\<exists>g. avail F p m g)" by (rule pr_rule(3))
      show "\<forall>(a, b) \<in> set (fCitedSubs ?r). b < c1 \<and> ((a, b), p) \<in> set (subrefs F)"
        by (rule pr_rule(4))
      show "ruleOK (\<delta> F) (mapn \<tau> (formula l)) (depFms (\<delta> F) (scopeOf F c1)) (toLemmonRule ?r)"
        using rule pr_rule(5) by simp
    qed
    with gp its ff show ?thesis by simp
  qed
qed

section \<open>Nested assumptions\<close>

lemma nest_good:
  assumes run: "nest (mkCtx P) bk \<tau> (lineNumber l) as pv cnt = (its, e, f, c)"
      and cor: "lemmonCorrect P" and l: "l \<in> set P"
      and d: "distinctNums F" and w: "within F its p" and wo: "worldOK (mkCtx P) \<tau>"
      and as: "set as \<subseteq> references l"
      and pv: "\<forall>a \<in> references l - set as. provOK F p (mkCtx P) \<tau> pv cnt a"
      and bk: "banked F P bk cnt (lineNumber l)"
      and hs: "headsOK F p (mkCtx P) \<tau> (references l)"
      and pr: "premsOK F P"
  shows "allGood F its p \<and> f = imps (map (\<lambda>a. mapn \<tau> (cfFm (mkCtx P) a)) as) (mapn \<tau> (formula l))"
  using run w as pv bk hs
proof (induction as arbitrary: p pv cnt its e f c)
  case Nil
  then show ?case
    using lineBody_good [OF _ cor l d _ wo _ _ _ pr] by (simp add: imps_def)
next
  case (Cons a as)
  let ?C = "mkCtx P"
  let ?hf = "mapn \<tau> (cfFm ?C a)"
  let ?pv = "(a, cnt, ?hf) # pv"
  obtain inner e' f' c1 where r: "nest ?C bk \<tau> (lineNumber l) as ?pv (Suc cnt) = (inner, e', f', c1)"
    by (metis prod_cases4)
  let ?s = "FSub (Subproof cnt ?hf inner)"
  let ?cp = "FLine c1 (Impl ?hf f') (FCP (cnt, e'))"
  have "nest ?C bk \<tau> (lineNumber l) (a # as) pv cnt = ([?s, ?cp], c1, Impl ?hf f', Suc c1)"
    using r by (simp add: Let_def)
  with Cons.prems(1) have its: "its = [?s, ?cp]" and ee: "e = c1" "f = Impl ?hf f'" "c = Suc c1"
    by simp_all
  have "block (inner, e', f', c1) (Suc cnt)"
    using nest_shape [of ?C bk \<tau> "lineNumber l" as ?pv "Suc cnt"] r by (simp only:)
  then have sh: "inner \<noteq> []" "Suc cnt \<le> e'" "c1 = Suc e'" "\<exists>r. last inner = FLine e' f' r"
    unfolding block_def by simp_all
  from Cons.prems(2) its have ws: "within F [?s] p" and wc: "within F [?cp] p"
    by (simp_all add: within_Cons [of F ?s "[?cp]"])
  from within_sub [OF ws] have wi: "within F inner (p @ [cnt])"
    and hd: "FL cnt ?hf FAssume (p @ [cnt]) \<in> set (flatten F)"
    and sr: "((cnt, subLastLine (Subproof cnt ?hf inner)), p) \<in> set (subrefs F)" by auto
  from sh obtain rr where lst: "last inner = FLine e' f' rr" by blast
  have sl: "subLastLine (Subproof cnt ?hf inner) = e'" by (rule subLastLine_end [OF sh(1) lst])
  have as': "set as \<subseteq> references l" using Cons.prems(3) by simp
  have aL: "a \<in> references l" using Cons.prems(3) by simp
  have pv': "\<forall>b \<in> references l - set as. provOK F (p @ [cnt]) ?C \<tau> ?pv (Suc cnt) b"
  proof
    fix b assume b: "b \<in> references l - set as"
    show "provOK F (p @ [cnt]) ?C \<tau> ?pv (Suc cnt) b"
    proof (cases "b = a")
      case True with hd show ?thesis by (auto simp: provOK_def avail_line)
    next
      case False
      with b Cons.prems(4) have "provOK F p ?C \<tau> pv cnt b" by auto
      from provOK_mono [OF this, of "Suc cnt" "[cnt]"] False show ?thesis
        by (simp add: provOK_def)
    qed
  qed
  have bk': "banked F P bk (Suc cnt) (lineNumber l)" using Cons.prems(5) banked_mono by fastforce
  have hs': "headsOK F (p @ [cnt]) ?C \<tau> (references l)"
    unfolding headsOK_def
  proof (intro ballI impI)
    fix fl' assume fl': "fl' \<in> set (flatten F)" and n: "flNum fl' \<in> set (p @ [cnt])"
    show "\<exists>a \<in> references l. flFm fl' = mapn \<tau> (cfFm ?C a)"
    proof (cases "flNum fl' = cnt")
      case True
      with flatten_unique [OF d fl' hd] aL show ?thesis by auto
    next
      case False
      with n fl' Cons.prems(6) show ?thesis by (auto simp: headsOK_def)
    qed
  qed
  from Cons.IH [OF r wi as' pv' bk' hs'] have
    gi: "allGood F inner (p @ [cnt])"
    and fi: "f' = imps (map (\<lambda>a. mapn \<tau> (cfFm ?C a)) as) (mapn \<tau> (formula l))" by auto
  have g1: "allGood F [?s] p" using gi by (rule allGood_sub)
  have fe: "fmAt (\<delta> F) e' = Some f'"
  proof -
    from wi sh(1) lst have "within F [FLine e' f' rr] (p @ [cnt])"
      by (metis append_butlast_last_id within_append)
    from delta_lookup_distinct(1) [OF d within_line [OF this]] show ?thesis by simp
  qed
  have g2: "allGood F [?cp] p"
  proof (rule goodLine_intro [OF d])
    show "\<forall>(x, y) \<in> set (fCitedSubs (FCP (cnt, e'))). y < c1 \<and> ((x, y), p) \<in> set (subrefs F)"
      using sr sl sh by simp
    show "ruleOK (\<delta> F) (Impl ?hf f') (depFms (\<delta> F) (scopeOf F c1)) (toLemmonRule (FCP (cnt, e')))"
      using head_isAssumptionLine [OF d hd] delta_lookup_distinct(1) [OF d hd] fe by simp
  qed simp
  from g1 g2 its have "allGood F its p" by (simp add: allGood_Cons [of F ?s "[?cp]"])
  with ee fi show ?case by (simp add: imps_def)
qed

end
