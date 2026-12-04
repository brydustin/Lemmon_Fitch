(* Semantic soundness of the supplied checker itself: hlCorrect, with neither
   added invariant. *)

theory LF_HLW_Checker_Sound
  imports LF_HLW_Semantics
begin

section \<open>Line soundness without the ordering invariant\<close>

text \<open>Citations point to smaller numbers among finitely many lines. That is
  well-founded with no assumption on the sign or the physical order of the
  numbers.\<close>

theorem hlCorrect_closed_line_sound:
  assumes correct: "hlCorrect P"
      and dependency_closed: "hlDependencyClosed P"
      and lookup: "hlLookupLine P n = Some l"
      and standard: "hlStandardInterpretation M"
      and dependencies:
        "hlDependenciesTrue P M assignment (hlReferences l)"
  shows "hlSatisfies M assignment (hlFormula l)"
proof -
  define N where "N = hlLineNumber ` set P"
  define f where "f n = card {k \<in> N. k < n}" for n :: int
  define R where "R = {(m,n::int). m \<in> N \<and> m < n}"
  have finite: "finite N" by (simp add: N_def)
  have "(m,n) \<in> measure f" if "m \<in> N" "m < n" for m n
  proof -
    have "{k \<in> N. k < m} \<subset> {k \<in> N. k < n}" using that by auto
    moreover have "finite {k \<in> N. k < n}" using finite by simp
    ultimately show ?thesis by (simp add: f_def psubset_card_mono)
  qed
  then have "R \<subseteq> measure f" by (auto simp: R_def)
  then have well_founded: "wf R" by (rule wf_subset[OF wf_measure])
  have all_lines: "\<And>n l (N' :: 'a hl_interpretation) valuation.
      hlLookupLine P n = Some l \<Longrightarrow>
      hlStandardInterpretation N' \<Longrightarrow>
      hlDependenciesTrue P N' valuation (hlReferences l) \<Longrightarrow>
      hlSatisfies N' valuation (hlFormula l)"
  proof -
    fix n l and N' :: "'a hl_interpretation" and valuation
    assume line_lookup: "hlLookupLine P n = Some l"
      and N_standard: "hlStandardInterpretation N'"
      and line_dependencies:
        "hlDependenciesTrue P N' valuation (hlReferences l)"
    from well_founded line_lookup N_standard line_dependencies
    show "hlSatisfies N' valuation (hlFormula l)"
    proof (induction n arbitrary: l N' valuation rule: wf_induct_rule)
      case (less n)
      have member: "l \<in> set P"
        by (rule hlLookupLine_in_set[OF less.prems(1)])
      have line_ok: "hlLineOK P l"
        using correct member unfolding hlCorrect_def list_all_iff by blast
      then have line_structure: "hlStructureOK P l"
        and rule_ok: "hlRuleOK P l"
        unfolding hlLineOK_def by blast+
      have number: "hlLineNumber l = n"
        by (rule hlLookupLine_number[OF less.prems(1)])
      have current_lookup:
          "hlLookupLine P (hlLineNumber l) = Some l"
        using less.prems(1) number by simp
      show "hlSatisfies N' valuation (hlFormula l)"
      proof (rule hlRuleOK_sound
          [OF correct dependency_closed less.prems(2) current_lookup
              rule_ok less.prems(3)])
        fix m lm N''
        assume cited: "m \<in> set (hlCitedLines (hlJustification l))"
          and cited_lookup: "hlLookupLine P m = Some lm"
          and N''_standard: "hlStandardInterpretation N''"
          and cited_dependencies:
            "hlDependenciesTrue P N'' valuation (hlReferences lm)"
        have smaller: "m < n"
          using line_structure cited number unfolding hlStructureOK_def by blast
        have "m \<in> N"
          using hlLookupLine_in_set[OF cited_lookup]
                hlLookupLine_number[OF cited_lookup]
          by (auto simp: N_def)
        then have relation: "(m,n) \<in> R" using smaller by (simp add: R_def)
        show "hlSatisfies N'' valuation (hlFormula lm)"
          by (rule less.IH[OF relation cited_lookup N''_standard
                cited_dependencies])
      qed
    qed
  qed
  show ?thesis by (rule all_lines[OF lookup standard dependencies])
qed

section \<open>Dependencies that name no assumption can be erased\<close>

text \<open>The supplied checker lets an excluded-middle line carry any dependency
  set, so a dependency may name a line that is not an assumption, or no line at
  all. The sequent a proof reports reads only the assumption lines among the
  dependencies of its last line. Intersecting every dependency set with the
  assumption numbers therefore changes neither the reported sequent nor, as
  shown here, the checker's verdict.\<close>

definition hlAssumptionNumbers :: "hl_proof \<Rightarrow> int set" where
  "hlAssumptionNumbers P =
     hlLineNumber ` {a \<in> set P. hlJustification a = HL_Assumption}"

definition hlCleanLine :: "int set \<Rightarrow> hl_line \<Rightarrow> hl_line" where
  "hlCleanLine A l =
     HL_ProofLine (hlLineNumber l) (hlFormula l) (hlJustification l)
       (hlReferences l \<inter> A)"

definition hlCleanDependencies :: "hl_proof \<Rightarrow> hl_proof" where
  "hlCleanDependencies P = map (hlCleanLine (hlAssumptionNumbers P)) P"

lemma hlCleanLine_sel [simp]:
  "hlLineNumber (hlCleanLine A l) = hlLineNumber l"
  "hlFormula (hlCleanLine A l) = hlFormula l"
  "hlJustification (hlCleanLine A l) = hlJustification l"
  "hlReferences (hlCleanLine A l) = hlReferences l \<inter> A"
  by (simp_all add: hlCleanLine_def)

lemma hlLookupLine_clean:
  "hlLookupLine (map (hlCleanLine A) P) n =
   map_option (hlCleanLine A) (hlLookupLine P n)"
  by (induction P) auto

lemma hlFormulaAt_clean:
  "hlFormulaAt (map (hlCleanLine A) P) = hlFormulaAt P"
  by (rule ext) (simp add: hlFormulaAt_def hlLookupLine_clean option.map_comp comp_def)

lemma hlReferenceUnion_clean:
  "hlReferenceUnion (map (hlCleanLine A) P) ms = hlReferenceUnion P ms \<inter> A"
  by (induction ms)
     (auto simp: hlReferenceUnion_def hlReferencesAt_def hlLookupLine_clean
        split: option.splits)

lemma hlReferencedConstants_clean:
  "hlReferencedConstants (map (hlCleanLine A) P) G = hlReferencedConstants P G"
  by (auto simp: hlReferencedConstants_def)

lemma hlAssumptionConstants_clean:
  "hlAssumptionConstants (map (hlCleanLine (hlAssumptionNumbers P)) P)
     (G \<inter> hlAssumptionNumbers P) = hlAssumptionConstants P G"
  by (auto simp: hlAssumptionConstants_def hlAssumptionNumbers_def)

lemma hlReferencedConstants_subset:
  "A \<subseteq> B \<Longrightarrow> hlReferencedConstants P A \<subseteq> hlReferencedConstants P B"
  by (auto simp: hlReferencedConstants_def)

lemma hlAssumptionNumbers_clean:
  "hlAssumptionNumbers (map (hlCleanLine A) P) = hlAssumptionNumbers P"
proof (intro equalityI subsetI)
  fix x assume "x \<in> hlAssumptionNumbers (map (hlCleanLine A) P)"
  then obtain b where "b \<in> set P" "hlJustification b = HL_Assumption"
      "x = hlLineNumber b"
    by (auto simp: hlAssumptionNumbers_def)
  then show "x \<in> hlAssumptionNumbers P" by (auto simp: hlAssumptionNumbers_def)
next
  fix x assume "x \<in> hlAssumptionNumbers P"
  then obtain b where b: "b \<in> set P" "hlJustification b = HL_Assumption"
      "x = hlLineNumber b"
    by (auto simp: hlAssumptionNumbers_def)
  then have "hlCleanLine A b \<in> set (map (hlCleanLine A) P)"
      "hlJustification (hlCleanLine A b) = HL_Assumption"
      "hlLineNumber (hlCleanLine A b) = x"
    by auto
  then show "x \<in> hlAssumptionNumbers (map (hlCleanLine A) P)"
    unfolding hlAssumptionNumbers_def by blast
qed

lemma hlStructureOK_clean:
  "hlStructureOK (map (hlCleanLine A) P) (hlCleanLine A l) = hlStructureOK P l"
  by (simp add: hlStructureOK_def filter_map comp_def)

lemma hlRuleOK_clean:
  assumes ok: "hlRuleOK P l" and mem: "l \<in> set P"
  shows "hlRuleOK (map (hlCleanLine (hlAssumptionNumbers P)) P)
           (hlCleanLine (hlAssumptionNumbers P) l)"
proof -
  let ?A = "hlAssumptionNumbers P"
  let ?Q = "map (hlCleanLine ?A) P"
  note simps = hlRuleOK_def Let_def hlLookupLine_clean hlFormulaAt_clean
    hlReferenceUnion_clean hlReferencedConstants_clean hlAssumptionConstants_clean
  show ?thesis
  proof (cases "hlJustification l")
    case HL_Assumption
    then have "hlLineNumber l \<in> ?A"
      using mem by (auto simp: hlAssumptionNumbers_def)
    then show ?thesis using ok HL_Assumption by (auto simp: simps)
  next
    case (HL_ExistsElim m a c)
    have mono: "hlReferencedConstants P (G \<inter> ?A - X) \<subseteq>
                hlReferencedConstants P (G - X)" for G X
      by (rule hlReferencedConstants_subset) auto
    show ?thesis
      using ok HL_ExistsElim mono
      by (auto simp: simps split: option.splits prod.splits) blast+
  next
    case (HL_PropTaut ms)
    then show ?thesis
      using ok by (auto simp: simps list_all_iff)
  next
    case (HL_MP m n)
    then show ?thesis
      using ok by (auto simp: simps split: option.splits hl_formula.splits)
  next
    case (HL_MT m n)
    then show ?thesis
      using ok by (auto simp: simps split: option.splits hl_formula.splits)
  next
    case (HL_DN m)
    then show ?thesis
      using ok by (auto simp: simps split: option.splits)
  next
    case (HL_CP a c)
    then show ?thesis
      using ok by (auto simp: simps split: option.splits)
  next
    case (HL_AndIntro m n)
    then show ?thesis
      using ok by (auto simp: simps split: option.splits)
  next
    case (HL_AndElim m)
    then show ?thesis
      using ok by (auto simp: simps split: option.splits hl_formula.splits)
  next
    case (HL_OrIntro m)
    then show ?thesis
      using ok by (auto simp: simps split: option.splits hl_formula.splits)
  next
    case (HL_OrElim d a1 c1 a2 c2)
    then show ?thesis
      using ok by (auto simp: simps split: option.splits hl_formula.splits)
  next
    case (HL_RAA a c)
    then show ?thesis
      using ok by (auto simp: simps split: option.splits)
  next
    case (HL_ForallElim m)
    then show ?thesis
      using ok by (auto simp: simps split: option.splits prod.splits)
  next
    case (HL_ExistsIntro m)
    then show ?thesis
      using ok by (auto simp: simps split: option.splits prod.splits)
  next
    case (HL_ForallIntro m)
    then show ?thesis
      using ok by (auto simp: simps split: option.splits prod.splits)
  next
    case HL_EqIntro
    have "hlReferences l = {}"
    proof (cases "hlFormula l")
      case (HL_Predicate E ts)
      show ?thesis
      proof (cases ts)
        case terms_nil: Nil
        with ok HL_EqIntro HL_Predicate show ?thesis
          by (simp add: hlRuleOK_def Let_def)
      next
        case terms_cons: (Cons t rest)
        show ?thesis
        proof (cases rest)
          case rest_nil: Nil
          with ok HL_EqIntro HL_Predicate terms_cons show ?thesis
            by (cases t) (simp_all add: hlRuleOK_def Let_def)
        next
          case rest_cons: (Cons u tail)
          show ?thesis
          proof (cases tail)
            case tail_nil: Nil
            with ok HL_EqIntro HL_Predicate terms_cons rest_cons
            show ?thesis
              by (cases t; cases u; auto simp: hlRuleOK_def Let_def)
          next
            case tail_cons: (Cons v more)
            with ok HL_EqIntro HL_Predicate terms_cons rest_cons
            show ?thesis
              by (cases t; cases u; simp_all add: hlRuleOK_def Let_def)
          qed
        qed
      qed
    qed (use ok HL_EqIntro in \<open>auto simp: hlRuleOK_def Let_def\<close>)
    then have "hlCleanLine ?A l = l"
      by (cases l) (simp add: hlCleanLine_def)
    then show ?thesis
      using ok HL_EqIntro by (simp add: hlRuleOK_def)
  next
    case (HL_EqElim m n)
    then show ?thesis
      using ok by (auto simp: simps split: option.splits prod.splits hl_term.splits)
  next
    case HL_LEM
    then show ?thesis
      using ok by (auto simp: simps)
  next
    case (HL_IffIntro m n)
    then show ?thesis
      using ok by (auto simp: simps split: option.splits hl_formula.splits)
  next
    case (HL_IffElim m n)
    then show ?thesis
      using ok by (auto simp: simps split: option.splits hl_formula.splits)
  next
    case (HL_QN m)
    then show ?thesis
      using ok by (auto simp: simps split: option.splits)
  qed
qed

theorem hlCleanDependencies_correct:
  assumes correct: "hlCorrect P"
  shows "hlCorrect (hlCleanDependencies P)"
    and "hlDependencyClosed (hlCleanDependencies P)"
proof -
  let ?A = "hlAssumptionNumbers P"
  have "hlLineOK (map (hlCleanLine ?A) P) (hlCleanLine ?A l)" if "l \<in> set P" for l
  proof -
    have "hlLineOK P l"
      using correct that by (simp add: hlCorrect_def list_all_iff)
    then show ?thesis
      using hlRuleOK_clean[OF _ that]
      by (simp add: hlLineOK_def hlStructureOK_clean)
  qed
  then show "hlCorrect (hlCleanDependencies P)"
    by (simp add: hlCorrect_def hlCleanDependencies_def list_all_iff)
  show "hlDependencyClosed (hlCleanDependencies P)"
    using hlAssumptionNumbers_clean[of ?A P]
    by (auto simp: hlDependencyClosed_def hlCleanDependencies_def
          hlAssumptionNumbers_def)
qed

lemma hlConclusion_clean:
  "hlConclusion (hlCleanDependencies P) = hlConclusion P"
  by (simp add: hlConclusion_def hlCleanDependencies_def last_map)

lemma hlOpenPremises_clean:
  "hlOpenPremises (hlCleanDependencies P) = hlOpenPremises P"
proof (cases "P = []")
  case True
  then show ?thesis by (simp add: hlOpenPremises_def hlCleanDependencies_def)
next
  case False
  let ?A = "hlAssumptionNumbers P"
  have "filter (\<lambda>l. hlLineNumber l \<in> hlReferences (last P) \<inter> ?A \<and>
                    hlJustification l = HL_Assumption) P =
        filter (\<lambda>l. hlLineNumber l \<in> hlReferences (last P) \<and>
                    hlJustification l = HL_Assumption) P"
    by (rule filter_cong) (auto simp: hlAssumptionNumbers_def)
  then show ?thesis
    using False
    by (simp add: hlOpenPremises_def hlCleanDependencies_def last_map filter_map
          comp_def)
qed

section \<open>The supplied checker is sound\<close>

theorem hlCorrect_sound:
  assumes correct: "hlCorrect P"
      and standard: "hlStandardInterpretation M"
      and conclusion: "hlConclusion P = Some goal"
      and premises_true:
        "list_all (hlSatisfies M assignment) (hlOpenPremises P)"
  shows "hlSatisfies M assignment goal"
proof -
  let ?Q = "hlCleanDependencies P"
  have nonempty: "?Q \<noteq> []"
    using conclusion by (auto simp: hlConclusion_def hlCleanDependencies_def)
  note Q_correct = hlCleanDependencies_correct(1)[OF correct]
  note Q_closed = hlCleanDependencies_correct(2)[OF correct]
  have last_member: "last ?Q \<in> set ?Q" using nonempty by simp
  have last_lookup:
      "hlLookupLine ?Q (hlLineNumber (last ?Q)) = Some (last ?Q)"
    by (rule hlCorrect_lookup_self[OF Q_correct last_member])
  have last_closed: "hlReferences (last ?Q) \<subseteq> hlLineNumber `
      {a \<in> set ?Q. hlJustification a = HL_Assumption}"
    by (rule hlDependencyClosedD[OF Q_closed last_member])
  have "list_all (hlSatisfies M assignment)
      (hlAssumptionFormulas ?Q (hlReferences (last ?Q)))"
    using premises_true hlOpenPremises_as_assumption_formulas[OF nonempty]
    by (simp add: hlOpenPremises_clean)
  then have last_dependencies:
      "hlDependenciesTrue ?Q M assignment (hlReferences (last ?Q))"
    by (simp add: hlDependenciesTrue_assumption_formulas[OF Q_correct last_closed])
  have "hlSatisfies M assignment (hlFormula (last ?Q))"
    by (rule hlCorrect_closed_line_sound
        [OF Q_correct Q_closed last_lookup standard last_dependencies])
  moreover have "hlConclusion ?Q = Some goal"
    using conclusion by (simp add: hlConclusion_clean)
  ultimately show ?thesis
    using nonempty by (simp add: hlConclusion_def)
qed

end
