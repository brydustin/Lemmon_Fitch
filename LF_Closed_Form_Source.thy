theory LF_Closed_Form_Source
  imports LF_Closed_Form_Fresh
begin

section \<open>What a correct source supplies\<close>

lemma src_distinct: "lemmonCorrect P \<Longrightarrow> distinct (map lineNumber P)"
  by (simp add: lemmonCorrect_def strict_sorted_iff)

lemma src_lookup: "lemmonCorrect P \<Longrightarrow> l \<in> set P \<Longrightarrow> lookupLine P (lineNumber l) = Some l"
  by (rule lookupLine_mem [OF src_distinct])

lemma src_fmAt: "lemmonCorrect P \<Longrightarrow> l \<in> set P \<Longrightarrow> fmAt P (lineNumber l) = Some (formula l)"
  by (simp add: fmAt_def src_lookup)

lemma src_cfFm: "lemmonCorrect P \<Longrightarrow> l \<in> set P \<Longrightarrow> cfFm (mkCtx P) (lineNumber l) = formula l"
  by (simp add: cfFm_def src_fmAt)

lemma src_srcLine: "lemmonCorrect P \<Longrightarrow> l \<in> set P \<Longrightarrow> srcLine (mkCtx P) (lineNumber l) = l"
  by (simp add: srcLine_def src_lookup)

lemma src_depsAt: "lemmonCorrect P \<Longrightarrow> l \<in> set P \<Longrightarrow> depsAt P (lineNumber l) = references l"
  by (simp add: depsAt_def src_lookup)

lemma src_isAsm:
  "lemmonCorrect P \<Longrightarrow> l \<in> set P \<Longrightarrow> isAsm (mkCtx P) (lineNumber l) \<longleftrightarrow> justification l = Assumption"
  by (simp add: isAsm_def isAssumptionLine_def justAt_def src_lookup)

lemma src_facts: "lemmonCorrect P \<Longrightarrow> l \<in> set P \<Longrightarrow> lineFacts P l"
  by (rule lemmonCorrect_lineFacts)

lemma src_ruleOK:
  "lemmonCorrect P \<Longrightarrow> l \<in> set P \<Longrightarrow>
     ruleOK P (formula l) (depFms P (references l)) (justification l)"
  using src_facts unfolding lineFacts_def by blast

lemma src_refs:
  "lemmonCorrect P \<Longrightarrow> l \<in> set P \<Longrightarrow>
     references l = depsOf (depsAt P) (justification l) (lineNumber l)"
  using src_facts unfolding lineFacts_def by blast

lemma src_cited:
  "lemmonCorrect P \<Longrightarrow> l \<in> set P \<Longrightarrow> m \<in> set (citedLines (justification l)) \<Longrightarrow>
     m < lineNumber l \<and> lookupLine P m \<noteq> None"
  using src_facts unfolding lineFacts_def by blast

lemma src_refs_finite:
  assumes "lemmonCorrect P" "l \<in> set P" shows "finite (references l)"
proof -
  from src_facts [OF assms] have "references l \<subseteq> set (map lineNumber P)"
    unfolding lineFacts_def by blast
  then show ?thesis by (rule finite_subset) simp
qed

lemma depsAt_finite: "lemmonCorrect P \<Longrightarrow> finite (depsAt P k)"
  by (auto simp: depsAt_def split: option.splits dest: lookupLine_Some src_refs_finite)

lemma set_cfDeps: "lemmonCorrect P \<Longrightarrow> set (cfDeps (mkCtx P) k) = depsAt P k"
  by (simp add: cfDeps_def depsAt_finite)

lemma depsOf_cited:
  "j \<noteq> Assumption \<Longrightarrow> depsOf look j n \<subseteq> \<Union> (look ` set (citedLines j))"
  by (cases j) (auto simp: depsOf_def)

text \<open>A line rests only on assumption lines, none later than itself.\<close>

lemma src_refs_asm:
  assumes c: "lemmonCorrect P" and l: "l \<in> set P" and a: "a \<in> references l"
  shows "\<exists>la \<in> set P. lineNumber la = a \<and> justification la = Assumption \<and>
           references la = {a} \<and> a \<le> lineNumber l \<and>
           (justification l \<noteq> Assumption \<longrightarrow> a < lineNumber l)"
  using l a
proof (induction "lineNumber l" arbitrary: l a rule: less_induct)
  case less
  have cited: "\<forall>m \<in> set (citedLines (justification l)). m < lineNumber l \<and> lookupLine P m \<noteq> None"
    using src_cited [OF c less.prems(1)] by blast
  have refs: "references l = depsOf (depsAt P) (justification l) (lineNumber l)"
    by (rule src_refs [OF c less.prems(1)])
  show ?case
  proof (cases "justification l = Assumption")
    case True
    with refs less.prems show ?thesis by (auto simp: depsOf_def)
  next
    case False
    from depsOf_cited [OF False] refs less.prems(2) obtain m
      where m: "m \<in> set (citedLines (justification l))" and am: "a \<in> depsAt P m" by blast
    from cited m have lt: "m < lineNumber l" and ex: "lookupLine P m \<noteq> None" by auto
    from ex obtain lm where lm: "lookupLine P m = Some lm" by auto
    from lookupLine_Some [OF lm] have lmP: "lm \<in> set P" and nm: "lineNumber lm = m" by auto
    from am lm have "a \<in> references lm" by (simp add: depsAt_def)
    from less.hyps [OF _ lmP this] lt nm obtain la where
      "la \<in> set P" "lineNumber la = a" "justification la = Assumption" "references la = {a}" "a \<le> m"
      by auto
    with lt False show ?thesis by auto
  qed
qed

lemma src_ref_isAsm:
  assumes "lemmonCorrect P" "l \<in> set P" "a \<in> references l"
  shows "isAsm (mkCtx P) a" and "depsAt P a = {a}" and "lookupLine P a \<noteq> None"
  using src_refs_asm [OF assms] src_isAsm [OF assms(1)] src_depsAt [OF assms(1)]
    src_lookup [OF assms(1)] by force+

lemma src_ref_fm:
  assumes "lemmonCorrect P" "l \<in> set P" "a \<in> references l"
  shows "cfFm (mkCtx P) a \<in> set (depFms P (references l))"
proof -
  from src_refs_asm [OF assms] obtain la where la: "la \<in> set P" "lineNumber la = a" by blast
  with assms(3) show ?thesis
    using src_cfFm [OF assms(1) la(1)] by (force simp: depFms_def)
qed

section \<open>Eigenvariables\<close>

lemma src_eigen:
  assumes c: "lemmonCorrect P" and l: "l \<in> set P"
      and e: "lineEigen P (formula l) (justification l) = Some x"
  shows "x \<in> set (cfE (mkCtx P))"
    and "\<not> occurs x (formula l)"
    and "\<forall>a \<in> references l. \<not> occurs x (cfFm (mkCtx P) a)"
proof -
  show "x \<in> set (cfE (mkCtx P))" using l e by (auto simp: mem_map_filter)
  have ok: "ruleOK P (formula l) (depFms P (references l)) (justification l)"
    by (rule src_ruleOK [OF c l])
  have "\<not> occurs x (formula l) \<and> arbitrary_in x (depFms P (references l))"
  proof (cases "justification l")
    case (ForallIntro i)
    with ok obtain v p psi where phi: "formula l = Uni v p" and fi: "fmAt P i = Some psi"
        and g: "genOK v p psi (depFms P (references l))"
      by (auto split: fm.splits option.splits)
    from e ForallIntro phi fi obtain ws where ws: "instWitnesses v p psi = x # ws"
      by (auto simp: lineEigen_def split: list.splits)
    then have v: "v \<in> set (fvs p)"
      by (cases "v \<in> set (fvs p)") (simp_all add: instWitnesses_def)
    with g obtain b where b: "b \<in> set (instWitnesses v p psi)" "\<not> occurs b p"
        "arbitrary_in b (depFms P (references l))"
      by (auto simp: genOK_def)
    from instWitnesses_unique [OF b(1), of x] ws have "b = x" by simp
    with b phi show ?thesis by simp
  next
    case (ExistsElim m a k)
    with ok obtain v p psi where fm: "fmAt P m = Some (Exi v p)" and fa: "fmAt P a = Some psi"
        and w: "witOK v p psi (formula l) (depFms P (references l))"
      by (auto split: fm.splits option.splits)
    from e ExistsElim fm fa obtain ws where ws: "instWitnesses v p psi = x # ws"
      by (auto simp: lineEigen_def split: list.splits)
    then have v: "v \<in> set (fvs p)"
      by (cases "v \<in> set (fvs p)") (simp_all add: instWitnesses_def)
    with w obtain b where b: "b \<in> set (instWitnesses v p psi)" "\<not> occurs b (formula l)"
        "arbitrary_in b (depFms P (references l))"
      by (auto simp: witOK_def)
    from instWitnesses_unique [OF b(1), of x] ws have "b = x" by simp
    with b show ?thesis by simp
  qed (use e in \<open>simp_all add: lineEigen_def\<close>)
  then show "\<not> occurs x (formula l)"
    and "\<forall>a \<in> references l. \<not> occurs x (cfFm (mkCtx P) a)"
    using src_ref_fm [OF c l] by (auto simp: arbitrary_in_def)
qed

section \<open>The parts of a rule\<close>

lemma partsOf_facts:
  assumes c: "lemmonCorrect P" and l: "l \<in> set P" and j: "justification l \<noteq> Assumption"
      and pt: "pt \<in> set (partsOf (justification l))"
  shows "case pt of
           PCite i \<Rightarrow> i < lineNumber l \<and> lookupLine P i \<noteq> None \<and> depsAt P i \<subseteq> references l
         | PSub a k \<Rightarrow> k < lineNumber l \<and> lookupLine P k \<noteq> None \<and>
                       depsAt P k - {a} \<subseteq> references l \<and> isAssumptionLine P a"
proof -
  have cited: "\<forall>m \<in> set (citedLines (justification l)). m < lineNumber l \<and> lookupLine P m \<noteq> None"
    using src_cited [OF c l] by blast
  have refs: "references l = depsOf (depsAt P) (justification l) (lineNumber l)"
    by (rule src_refs [OF c l])
  have ok: "ruleOK P (formula l) (depFms P (references l)) (justification l)"
    by (rule src_ruleOK [OF c l])
  show ?thesis
    using j pt cited refs ok
    by (cases "justification l") (auto simp: partsOf_def depsOf_def split: fm.splits option.splits)
qed

section \<open>The premises\<close>

lemma set_cfPrem:
  "lemmonCorrect P \<Longrightarrow> P \<noteq> [] \<Longrightarrow> set (cfPrem (mkCtx P)) = references (last P)"
  by (simp add: src_refs_finite)

end
