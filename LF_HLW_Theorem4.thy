(* Propositions 5 and 18, Theorem 4 (forward) and Corollary 6 at the exact types. *)

theory LF_HLW_Theorem4
  imports LF_HLW_Erasure LF_HLW_Rule_Transfer LF_HLW_Fitch_Semantics
begin

section \<open>Proposition 18: citations point backwards to existing lines\<close>

theorem hl_proposition_18:
  assumes "hlCorrect P" and "l \<in> set P"
      and "m \<in> set (hlCitedLines (hlJustification l))"
  shows "m < hlLineNumber l" and "hlLookupLine P m \<noteq> None"
proof -
  have ok: "hlLineOK P l"
    using assms(1,2) by (simp add: hlCorrect_def list_all_iff)
  then show "m < hlLineNumber l"
    using assms(3) by (simp add: hlLineOK_def hlStructureOK_def)
  have "hlRuleOKG hlDepSrc P l"
    using ok by (simp add: hlLineOK_def hlRuleOKG_hlDepSrc)
  then show "hlLookupLine P m \<noteq> None"
    by (rule hlRuleOKG_cited_exists[OF _ assms(3)])
qed

section \<open>Proposition 5: reconstructed dependencies lie within scope\<close>

lemma hlFitchScopeRecord_numbers:
  "map fst (hlFitchScopeRecord S F) = hlFitchLineNumbers F"
  by (induction S F rule: hlFitchScopeRecord.induct) auto

lemma hlFitchLineNumbers_last_line:
  "F \<noteq> [] \<Longrightarrow> last F = HL_FLine c p r \<Longrightarrow>
   hlFitchLineNumbers F \<noteq> [] \<and> last (hlFitchLineNumbers F) = c"
  by (induction F) (auto split: if_splits)

lemma hlFitchScopeRecord_last_line:
  "F \<noteq> [] \<Longrightarrow> last F = HL_FLine c p r \<Longrightarrow>
   (c,S) \<in> set (hlFitchScopeRecord S F)"
  by (induction S F rule: hlFitchScopeRecord.induct) (auto split: if_splits)

lemma hlConcludesAtTop_last:
  assumes "hlConcludesAtTop F" "F \<noteq> []"
  obtains c p r where "last F = HL_FLine c p r"
  using assms unfolding hlConcludesAtTop_def
  by (cases "last F") auto

text \<open>The dependency sets of a Fitch proof satisfy one equation per line.
  Any family \<open>D\<close> satisfying those equations stays inside the scope record:
  at a line, inside the premises and the heads of the enclosing boxes.\<close>

lemma hlFitchNestingFrom_deps_in_scope:
  fixes D :: "int \<Rightarrow> int set"
  shows "hlFitchNestingFrom depth visible boxes F \<Longrightarrow>
    \<forall>t \<in> set (hlFlattenFitch F).
      D (fst t) = hlFitchDependenciesOf D (snd (snd t)) (fst t) \<Longrightarrow>
    \<forall>m \<in> visible. D m \<subseteq> S \<Longrightarrow>
    \<forall>q \<in> boxes. D (snd q) - {fst q} \<subseteq> S \<Longrightarrow>
    (depth = 0 \<longrightarrow> set (hlFitchPremiseNumbers F) \<subseteq> S) \<Longrightarrow>
    \<forall>q \<in> set (hlFitchScopeRecord S F). D (fst q) \<subseteq> snd q"
proof (induction depth visible boxes F arbitrary: S rule: hlFitchNestingFrom.induct)
  case (1 depth visible boxes)
  then show ?case by simp
next
  case (2 depth visible boxes n p r rest)
  from "2.prems"(1) have
    notAssume: "r \<noteq> HL_FAssume"
    and prem: "r = HL_FPremise \<longrightarrow> depth = 0"
    and cits: "set (hlFitchCitedLines r) \<subseteq> visible"
    and subs: "set (hlFitchCitedSubs r) \<subseteq> boxes"
    and tail: "hlFitchNestingFrom depth (insert n visible) boxes rest"
    by simp_all
  have eq: "D n = hlFitchDependenciesOf D r n"
    using "2.prems"(2) by simp
  have premS: "r = HL_FPremise \<Longrightarrow> n \<in> S"
    using prem "2.prems"(5) by simp
  have line: "D n \<subseteq> S"
    unfolding eq using notAssume premS cits subs "2.prems"(3,4)
    by (cases r) (fastforce simp: hlFitchDependenciesOf_def split: prod.splits)+
  have fixR: "\<forall>t \<in> set (hlFlattenFitch rest).
      D (fst t) = hlFitchDependenciesOf D (snd (snd t)) (fst t)"
    using "2.prems"(2) by simp
  have visR: "\<forall>m \<in> insert n visible. D m \<subseteq> S"
    using line "2.prems"(3) by simp
  have premR: "depth = 0 \<longrightarrow> set (hlFitchPremiseNumbers rest) \<subseteq> S"
    using "2.prems"(5) by (auto split: if_splits)
  from "2.IH"[OF tail fixR visR "2.prems"(4) premR] line
  show ?case by simp
next
  case (3 depth visible boxes a p body rest)
  let ?c = "hlSubLastLine (HL_Subproof a p body)"
  from "3.prems"(1) have
    top: "hlConcludesAtTop body"
    and body: "hlFitchNestingFrom (Suc depth) (insert a visible) {} body"
    and rest: "hlFitchNestingFrom depth visible (insert (a,?c) boxes) rest"
    by simp_all
  have head: "D a = {a}"
    using "3.prems"(2) by (simp add: hlFitchDependenciesOf_def)
  have fixB: "\<forall>t \<in> set (hlFlattenFitch body).
      D (fst t) = hlFitchDependenciesOf D (snd (snd t)) (fst t)"
    and fixR: "\<forall>t \<in> set (hlFlattenFitch rest).
      D (fst t) = hlFitchDependenciesOf D (snd (snd t)) (fst t)"
    using "3.prems"(2) by simp_all
  have visB: "\<forall>m \<in> insert a visible. D m \<subseteq> insert a S"
    using head "3.prems"(3) by auto
  have IHb: "\<forall>q \<in> set (hlFitchScopeRecord (insert a S) body). D (fst q) \<subseteq> snd q"
    by (rule "3.IH"(1)[OF body fixB visB]) simp_all
  have last: "D ?c - {a} \<subseteq> S"
  proof (cases "body = []")
    case True
    then show ?thesis using head by simp
  next
    case False
    from hlConcludesAtTop_last[OF top False]
    obtain c q r where l: "last body = HL_FLine c q r" by blast
    have "?c = c"
      using hlFitchLineNumbers_last_line[OF False l] by simp
    moreover have "(c,insert a S) \<in> set (hlFitchScopeRecord (insert a S) body)"
      by (rule hlFitchScopeRecord_last_line[OF False l])
    ultimately have "D ?c \<subseteq> insert a S" using IHb by fastforce
    then show ?thesis by auto
  qed
  have boxR: "\<forall>q \<in> insert (a,?c) boxes. D (snd q) - {fst q} \<subseteq> S"
    using last "3.prems"(4) by simp
  have premR: "depth = 0 \<longrightarrow> set (hlFitchPremiseNumbers rest) \<subseteq> S"
    using "3.prems"(5) by simp
  have IHr: "\<forall>q \<in> set (hlFitchScopeRecord S rest). D (fst q) \<subseteq> snd q"
    by (rule "3.IH"(2)[OF rest fixR "3.prems"(3) boxR premR])
  show ?case using head IHb IHr by auto
qed

text \<open>The dependency sets the erasure computes are such a family.\<close>

definition hlErasedDeps :: "hl_fitch_proof \<Rightarrow> int \<Rightarrow> int set" where
  "hlErasedDeps F m =
     (case hlLookupLine (\<delta>\<^sub>H F) m of Some k \<Rightarrow> hlReferences k | None \<Rightarrow> {})"

lemma hlErasedDeps_line:
  assumes dist: "distinct (hlFitchLineNumbers F)" and l: "l \<in> set (\<delta>\<^sub>H F)"
  shows "hlErasedDeps F (hlLineNumber l) = hlReferences l"
proof -
  have "distinct (map hlLineNumber (\<delta>\<^sub>H F))"
    using dist by (simp add: hlFitchToLemmon_numbers)
  from hlLookupLine_self[OF this l] show ?thesis by (simp add: hlErasedDeps_def)
qed

lemma hlErasedDeps_fixpoint:
  assumes nest: "hlFitchNestingFrom 0 {} {} F"
      and sorted: "sorted_wrt (<) (hlFitchLineNumbers F)"
  shows "\<forall>t \<in> set (hlFlattenFitch F).
     hlErasedDeps F (fst t) =
       hlFitchDependenciesOf (hlErasedDeps F) (snd (snd t)) (fst t)"
proof
  fix t assume t: "t \<in> set (hlFlattenFitch F)"
  have dist: "distinct (hlFitchLineNumbers F)"
    by (rule sorted_wrt_less_distinct[OF sorted])
  have len: "length (\<delta>\<^sub>H F) = length (hlFlattenFitch F)"
    using arg_cong[OF hlFitchToLemmon_triples[of F], of length] by simp
  from t obtain i where i: "i < length (hlFlattenFitch F)"
      and ti: "hlFlattenFitch F ! i = t"
    by (auto simp: in_set_conv_nth)
  let ?l = "\<delta>\<^sub>H F ! i"
  have lmem: "?l \<in> set (\<delta>\<^sub>H F)" using i len by simp
  have zipmem: "(?l,t) \<in> set (zip (\<delta>\<^sub>H F) (hlFlattenFitch F))"
    using i len ti by (auto simp: in_set_zip)
  have "map hlLineNumber (\<delta>\<^sub>H F) ! i = map fst (hlFlattenFitch F) ! i"
    by (simp add: hlFitchToLemmon_numbers hlFlattenFitch_numbers)
  then have num: "hlLineNumber ?l = fst t" using i len ti by simp
  have refs: "hlReferences ?l =
      hlFitchDependenciesOf (hlErasedDeps F) (snd (snd t)) (fst t)"
    using hlFitchToLemmon_references[OF nest sorted] zipmem
    unfolding hlErasedDeps_def by fastforce
  show "hlErasedDeps F (fst t) =
       hlFitchDependenciesOf (hlErasedDeps F) (snd (snd t)) (fst t)"
    using hlErasedDeps_line[OF dist lmem] num refs by simp
qed

lemma hlFitchScopeOf_record:
  assumes dist: "distinct (hlFitchLineNumbers F)"
      and mem: "(n,sc) \<in> set (hlFitchScopeRecord (set (hlFitchPremiseNumbers F)) F)"
  shows "hlFitchScopeOf F n = sc"
proof -
  have "distinct (map fst (hlFitchScopeRecord (set (hlFitchPremiseNumbers F)) F))"
    using dist by (simp add: hlFitchScopeRecord_numbers)
  from map_of_is_SomeI[OF this mem] show ?thesis by (simp add: hlFitchScopeOf_def)
qed

theorem hl_proposition_5:
  assumes wf: "hlFitchNestedWellFormed F" and l: "l \<in> set (\<delta>\<^sub>H F)"
  shows "hlReferences l \<subseteq> hlFitchScopeOf F (hlLineNumber l)"
proof -
  have nest: "hlFitchNestingFrom 0 {} {} F"
    and sorted: "sorted_wrt (<) (hlFitchLineNumbers F)"
    using wf by (simp_all add: hlFitchNestedWellFormed_def)
  have dist: "distinct (hlFitchLineNumbers F)"
    by (rule sorted_wrt_less_distinct[OF sorted])
  let ?S = "set (hlFitchPremiseNumbers F)"
  have inscope: "\<forall>q \<in> set (hlFitchScopeRecord ?S F). hlErasedDeps F (fst q) \<subseteq> snd q"
    by (rule hlFitchNestingFrom_deps_in_scope
          [OF nest hlErasedDeps_fixpoint[OF nest sorted]]) simp_all
  have "hlLineNumber l \<in> set (map fst (hlFitchScopeRecord ?S F))"
    using l hlFitchToLemmon_numbers[of F]
    by (metis hlFitchScopeRecord_numbers image_eqI set_map)
  then obtain sc where mem: "(hlLineNumber l,sc) \<in> set (hlFitchScopeRecord ?S F)"
    by auto
  have "hlErasedDeps F (hlLineNumber l) \<subseteq> sc" using inscope mem by fastforce
  then show ?thesis
    using hlErasedDeps_line[OF dist l] hlFitchScopeOf_record[OF dist mem] by simp
qed

section \<open>Theorem 4, forward\<close>

text \<open>A Fitch proof is checked on its own terms when it is nested well-formed
  and every line passes its rule with the eigenconstant conditions read
  against the assumptions in scope.\<close>

definition hlFitchScopeCorrect :: "hl_fitch_proof \<Rightarrow> bool" where
  "hlFitchScopeCorrect F \<longleftrightarrow>
     hlFitchNestedWellFormed F \<and> hlCorrectG (hlScopeSrc F) (\<delta>\<^sub>H F)"

lemma hlRuleEigenConstants_dep_scope:
  assumes wf: "hlFitchNestedWellFormed F" and l: "l \<in> set (\<delta>\<^sub>H F)"
  shows "hlRuleEigenConstants hlDepSrc (\<delta>\<^sub>H F) l \<subseteq>
         hlRuleEigenConstants (hlScopeSrc F) (\<delta>\<^sub>H F) l"
proof (cases "hlJustification l")
  case (HL_ForallIntro m)
  then show ?thesis
    using hl_proposition_5[OF wf l]
    by (auto simp: hlRuleEigenConstants_def hlDepSrc_def hlScopeSrc_def
          dest: hlAssumptionConstants_mono)
next
  case (HL_ExistsElim m a c)
  show ?thesis
  proof (cases "hlLookupLine (\<delta>\<^sub>H F) a")
    case None
    then show ?thesis using HL_ExistsElim by (simp add: hlRuleEigenConstants_def)
  next
    case (Some la)
    show ?thesis
    proof (cases "hlLookupLine (\<delta>\<^sub>H F) c")
      case None
      then show ?thesis using HL_ExistsElim Some by (simp add: hlRuleEigenConstants_def)
    next
      case lc: (Some lc)
      from hlLookupLine_SomeD[OF lc] have "lc \<in> set (\<delta>\<^sub>H F)" by simp
      from hl_proposition_5[OF wf this]
      have "hlReferences lc - {hlLineNumber la} \<subseteq>
            hlFitchScopeOf F (hlLineNumber lc) - {hlLineNumber la}" by auto
      from hlReferencedConstants_mono[OF this] show ?thesis
        using HL_ExistsElim Some lc
        by (simp add: hlRuleEigenConstants_def hlDepSrc_def hlScopeSrc_def)
    qed
  qed
qed (simp_all add: hlRuleEigenConstants_def)

theorem hl_theorem_4_forward:
  assumes "hlFitchScopeCorrect F"
  shows "hlVerifiedCorrect (\<delta>\<^sub>H F)"
proof -
  have wf: "hlFitchNestedWellFormed F"
    and scope: "hlCorrectG (hlScopeSrc F) (\<delta>\<^sub>H F)"
    using assms by (simp_all add: hlFitchScopeCorrect_def)
  have positive: "list_all (\<lambda>n. 0 < n) (hlFitchLineNumbers F)"
    and sorted: "sorted_wrt (<) (hlFitchLineNumbers F)"
    using wf by (simp_all add: hlFitchNestedWellFormed_def)
  have "hlLineOK (\<delta>\<^sub>H F) l" if l: "l \<in> set (\<delta>\<^sub>H F)" for l
  proof -
    have ok: "hlLineOKG (hlScopeSrc F) (\<delta>\<^sub>H F) l"
      using scope l by (simp add: hlCorrectG_def list_all_iff)
    then have "hlRuleOKG hlDepSrc (\<delta>\<^sub>H F) l"
      using hlRuleOKG_eigen_antitone hlRuleEigenConstants_dep_scope[OF wf l]
      by (auto simp: hlLineOKG_def)
    then show ?thesis
      using ok by (simp add: hlLineOKG_def hlLineOK_def hlRuleOKG_hlDepSrc)
  qed
  then have "hlCorrect (\<delta>\<^sub>H F)" by (simp add: hlCorrect_def list_all_iff)
  then show ?thesis
    unfolding hlVerifiedCorrect_def
    using hlFitchToLemmon_dependencyClosed hlFitchToLemmon_canonicalOrder[OF positive sorted]
    by simp
qed

section \<open>The displayed premises bound the sequent\<close>

lemma hlFitchPremiseNumbers_flatten:
  "n \<in> set (hlFitchPremiseNumbers F) \<Longrightarrow>
   \<exists>p. (n,p,HL_FPremise) \<in> set (hlFlattenFitch F) \<and> p \<in> set (hlFitchPremises F)"
  by (induction F rule: hlFitchPremiseNumbers.induct) (auto split: if_splits)

lemma hlFlattenFitch_formula_unique:
  assumes dist: "distinct (hlFitchLineNumbers F)"
      and "(n,p,r) \<in> set (hlFlattenFitch F)" "(n,p',r') \<in> set (hlFlattenFitch F)"
  shows "p = p'"
proof -
  have "distinct (map fst (hlFlattenFitch F))"
    using dist by (simp add: hlFlattenFitch_numbers)
  with assms(2,3) show ?thesis by (metis eq_key_imp_eq_value prod.inject)
qed

theorem hlFitchNestedWellFormed_premiseClosed:
  assumes wf: "hlFitchNestedWellFormed F"
  shows "hlFitchPremiseClosed F"
proof (cases "\<delta>\<^sub>H F = []")
  case True
  then show ?thesis by (simp add: hlFitchPremiseClosed_def hlOpenPremises_def)
next
  case nonempty: False
  have sorted: "sorted_wrt (<) (hlFitchLineNumbers F)"
    and top: "hlConcludesAtTop F"
    using wf by (simp_all add: hlFitchNestedWellFormed_def)
  have dist: "distinct (hlFitchLineNumbers F)"
    by (rule sorted_wrt_less_distinct[OF sorted])
  have Fne: "F \<noteq> []" using nonempty by (auto simp: hlFitchToLemmon_def)
  from hlConcludesAtTop_last[OF top Fne]
  obtain c q r where lastF: "last F = HL_FLine c q r" by blast
  let ?S = "set (hlFitchPremiseNumbers F)"
  let ?last = "last (\<delta>\<^sub>H F)"
  have lastmem: "?last \<in> set (\<delta>\<^sub>H F)" using nonempty by simp
  have "hlLineNumber ?last = last (map hlLineNumber (\<delta>\<^sub>H F))"
    using nonempty by (simp add: last_map)
  also have "\<dots> = c"
    using hlFitchLineNumbers_last_line[OF Fne lastF]
    by (simp add: hlFitchToLemmon_numbers)
  finally have lastnum: "hlLineNumber ?last = c" .
  have "hlFitchScopeOf F c = ?S"
    by (rule hlFitchScopeOf_record[OF dist hlFitchScopeRecord_last_line[OF Fne lastF]])
  with hl_proposition_5[OF wf lastmem] lastnum
  have deps: "hlReferences ?last \<subseteq> ?S" by simp
  show ?thesis
    unfolding hlFitchPremiseClosed_def
  proof
    fix p assume "p \<in> set (hlOpenPremises (\<delta>\<^sub>H F))"
    then obtain l where l: "l \<in> set (\<delta>\<^sub>H F)"
        and num: "hlLineNumber l \<in> hlReferences ?last" and p: "p = hlFormula l"
      using nonempty by (auto simp: hlOpenPremises_def)
    from num deps have "hlLineNumber l \<in> ?S" by auto
    from hlFitchPremiseNumbers_flatten[OF this]
    obtain p' where flat: "(hlLineNumber l,p',HL_FPremise) \<in> set (hlFlattenFitch F)"
        and p': "p' \<in> set (hlFitchPremises F)" by blast
    have "(hlLineNumber l,hlFormula l,hlJustification l) \<in>
          set (map (\<lambda>t. (fst t,fst (snd t),hlToLemmonRule (snd (snd t)))) (hlFlattenFitch F))"
      using l hlFitchToLemmon_triples[of F] by (metis (no_types, lifting) image_eqI set_map)
    then obtain r where "(hlLineNumber l,hlFormula l,r) \<in> set (hlFlattenFitch F)"
      by auto
    from hlFlattenFitch_formula_unique[OF dist this flat] p p'
    show "p \<in> set (hlFitchPremises F)" by simp
  qed
qed

section \<open>The two guards of \<open>hlFitchCorrect\<close> are redundant\<close>

theorem hlFitchCorrect_iff_scopeCorrect:
  "hlFitchCorrect F \<longleftrightarrow> hlFitchScopeCorrect F"
proof
  assume "hlFitchCorrect F"
  then show "hlFitchScopeCorrect F"
    by (simp add: hlFitchCorrect_def hlFitchVerified_def hlFitchScopeCorrect_def)
next
  assume sc: "hlFitchScopeCorrect F"
  then have wf: "hlFitchNestedWellFormed F"
    and scope: "hlCorrectG (hlScopeSrc F) (\<delta>\<^sub>H F)"
    by (simp_all add: hlFitchScopeCorrect_def)
  have "hlFitchWellFormed F"
    using wf hlFitchNestingFrom_scope[of 0 "{}" "{}" F "{}"]
    by (simp add: hlFitchNestedWellFormed_def hlFitchWellFormed_def)
  moreover have "hlConcludesAtTop F"
    using wf by (simp add: hlFitchNestedWellFormed_def)
  ultimately show "hlFitchCorrect F"
    using wf scope hlFitchNestedWellFormed_premiseClosed[OF wf] hl_theorem_4_forward[OF sc]
    by (simp add: hlFitchCorrect_def hlFitchVerified_def)
qed

corollary hlFitchScopeCorrect_sound:
  assumes "hlFitchScopeCorrect F"
      and "hlStandardInterpretation M"
      and "hlFitchConclusion F = Some goal"
      and "list_all (hlSatisfies M assignment) (hlFitchPremises F)"
  shows "hlSatisfies M assignment goal"
  using hlFitchCorrect_sound assms hlFitchCorrect_iff_scopeCorrect by blast

section \<open>Corollary 6: the erasure is not injective\<close>

text \<open>Two correct Fitch proofs with one erasure. The first encloses line 3 in
  a subproof that no rule discharges; the second writes that assumption as a
  premise. The containment of Proposition 5 is proper at line 3 of the first.\<close>

definition hl_cor6_wide :: hl_fitch_proof where
  "hl_cor6_wide =
     [ HL_FLine 1 hlP HL_FPremise,
       HL_FSub (HL_Subproof 2 hlQ
         [HL_FLine 3 (hlP \<or>\<^sub>H HL_Predicate (STR ''R'') []) (HL_FOrI 1)]),
       HL_FLine 4 (hlP \<or>\<^sub>H HL_Predicate (STR ''R'') []) (HL_FOrI 1) ]"

definition hl_cor6_narrow :: hl_fitch_proof where
  "hl_cor6_narrow =
     [ HL_FLine 1 hlP HL_FPremise,
       HL_FLine 2 hlQ HL_FPremise,
       HL_FLine 3 (hlP \<or>\<^sub>H HL_Predicate (STR ''R'') []) (HL_FOrI 1),
       HL_FLine 4 (hlP \<or>\<^sub>H HL_Predicate (STR ''R'') []) (HL_FOrI 1) ]"

theorem hl_corollary_6:
  "hlFitchCorrect hl_cor6_wide"
  "hlFitchCorrect hl_cor6_narrow"
  "hl_cor6_wide \<noteq> hl_cor6_narrow"
  "\<delta>\<^sub>H hl_cor6_wide = \<delta>\<^sub>H hl_cor6_narrow"
  by eval+

lemma hl_proposition_5_proper:
  "hlReferences (\<delta>\<^sub>H hl_cor6_wide ! 2) = {1}"
  "hlFitchScopeOf hl_cor6_wide 3 = {1,2}"
  by eval+

end
