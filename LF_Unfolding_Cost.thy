(* A family of correct Lemmon proofs whose checked translation grows exponentially. *)

theory LF_Unfolding_Cost
  imports LF_Round_Trip
begin

declare One_nat_def [simp del]

section \<open>The direct translation is a positional image\<close>

lemma direct_positionalImage:
  assumes A: "lemmonToFitchDirect P = Inr F"
  shows "positionalImage F P"
proof -
  from A have corr: "lemmonCorrect P" and F: "F = buildItems (boxesOf P) P"
    by (auto simp: lemmonToFitchDirect_def split: option.splits if_splits)
  let ?k = "\<lambda>l. (lineNumber l, formula l,
                 if opensBox (boxesOf P) l then FAssume else toFitchRule (justification l))"
  have keys: "map (\<lambda>fl. (flNum fl, flFm fl, flRule fl)) (flatten F) = map ?k P"
    by (simp add: F flatten_bflat buildItems_keys)
  have len: "length (flatten F) = length P"
    using arg_cong [where f = length, OF keys] by simp
  show ?thesis
    unfolding positionalImage_def list_all2_conv_all_nth
  proof (intro conjI allI impI)
    show "length (flatten F) = length P" by (rule len)
    fix i assume i: "i < length (flatten F)"
    from keys have "map (\<lambda>fl. (flNum fl, flFm fl, flRule fl)) (flatten F) ! i = map ?k P ! i"
      by simp
    with i len have eq: "flNum (flatten F ! i) = lineNumber (P ! i)"
        "flFm (flatten F ! i) = formula (P ! i)"
        "flRule (flatten F ! i) = (if opensBox (boxesOf P) (P ! i) then FAssume
                                   else toFitchRule (justification (P ! i)))"
      by simp_all
    from i len have mem: "P ! i \<in> set P" by simp
    show "lineMatches (flatten F ! i) (P ! i)"
    proof (cases "opensBox (boxesOf P) (P ! i)")
      case True
      with eq opensBox_assumption [OF corr mem True] show ?thesis
        by (simp add: lineMatches_def ruleMatches_def)
    next
      case False
      with eq show ?thesis by (simp add: lineMatches_def)
    qed
  qed
qed

section \<open>Crossing discharges\<close>

text \<open>The argument of @{thm [source] theorem_10_ex11}, for any two discharges that
  cross: assumption \<open>a\<close> is made before \<open>b\<close> and discharged from a line \<open>c\<close> that lies
  in \<open>b\<close>'s subproof.\<close>

theorem crossing_no_image:
  assumes wf: "fitchWF F" and img: "fitchImage F P"
    and l1: "l1 \<in> set P" "justification l1 \<noteq> Assumption"
      "(a, c) \<in> set (dischargePairs (justification l1))"
    and l2: "l2 \<in> set P" "justification l2 \<noteq> Assumption"
      "(b, d) \<in> set (dischargePairs (justification l2))"
    and ord: "a < b" "b \<le> c" "c \<le> d"
  shows False
proof -
  from image_subproof [OF wf img l1] obtain s1 p1
    where s1: "(s1, p1) \<in> set (subs F)"
      "subAssumeLine s1 = a" "subLastLine s1 = c"
    by blast
  from image_subproof [OF wf img l2] obtain s2 p2
    where s2: "(s2, p2) \<in> set (subs F)"
      "subAssumeLine s2 = b" "subLastLine s2 = d"
    by blast
  from subs_subrefs_proof [OF s1(1)] s1(2,3)
  have r1: "((a, c), p1) \<in> set (subrefs F)" by simp
  from subs_subrefs_proof [OF s2(1)] s2(2,3)
  have r2: "((b, d), p2) \<in> set (subrefs F)" by simp
  from subrefs_lines [OF wf r1] obtain fc rc
    where ec: "FL c fc rc (p1 @ [a]) \<in> set (flatten F)"
    by blast
  from subrefs_lines [OF wf r2] obtain fb
    where eb: "FL b fb FAssume (p2 @ [b]) \<in> set (flatten F)"
    by blast
  from subs_span [OF wf s1(1) eb] s1(2,3) ord
  have A: "is_prefix (p1 @ [a]) (p2 @ [b])" by simp
  from subs_span [OF wf s2(1) ec] s2(2,3) ord
  have B: "is_prefix (p2 @ [b]) (p1 @ [a])" by simp
  from is_prefix_antisym [OF A B] ord(1) show False by simp
qed

section \<open>The family\<close>

text \<open>Example 11 with a chain between the assumptions and the conjunction.  Each
  step of the chain derives \<open>P \<and> P\<close> from the previous \<open>P\<close>, cited twice, and then
  \<open>P\<close> again.  The \<open>k\<close>th \<open>P\<close> of the chain stands at line @{term "pLine k"}.\<close>

definition pLine :: "nat \<Rightarrow> nat" where
  "pLine k = (if k = 0 then 1 else 2 * k + 2)"

definition doublingLine :: "nat \<Rightarrow> nat \<Rightarrow> pline" where
  "doublingLine n m =
     (if m = 1 then ProofLine 1 Pf Assumption {1}
      else if m = 2 then ProofLine 2 Qf Assumption {2}
      else if m < 2 * n + 3 \<and> odd m then
        ProofLine m (Conj Pf Pf) (AndIntro (pLine ((m - 3) div 2)) (pLine ((m - 3) div 2))) {1}
      else if m < 2 * n + 3 then ProofLine m Pf (AndElimL (m - 1)) {1}
      else if m = 2 * n + 3 then ProofLine m (Conj Pf Qf) (AndIntro (pLine n) 2) {1, 2}
      else if m = 2 * n + 4 then ProofLine m (Impl Pf (Conj Pf Qf)) (CP 1 (2 * n + 3)) {2}
      else ProofLine m (Impl Qf (Impl Pf (Conj Pf Qf))) (CP 2 (2 * n + 4)) {})"

definition doubling :: "nat \<Rightarrow> lemmon_proof" where
  "doubling n = map (doublingLine n) [1..<2 * n + 6]"

lemma doubling_0: "doubling 0 = ex11"
  by eval

lemma doubling_1:
  "doubling 1 =
     [ \<langle>{1}, 1, Pf, Assumption\<rangle>\<^sub>L
     , \<langle>{2}, 2, Qf, Assumption\<rangle>\<^sub>L
     , \<langle>{1}, 3, Pf \<and>\<^sub>o Pf, AndIntro 1 1\<rangle>\<^sub>L
     , \<langle>{1}, 4, Pf, AndElimL 3\<rangle>\<^sub>L
     , \<langle>{1, 2}, 5, Pf \<and>\<^sub>o Qf, AndIntro 4 2\<rangle>\<^sub>L
     , \<langle>{2}, 6, Pf \<longrightarrow>\<^sub>o (Pf \<and>\<^sub>o Qf), CP 1 5\<rangle>\<^sub>L
     , \<langle>{}, 7, Qf \<longrightarrow>\<^sub>o (Pf \<longrightarrow>\<^sub>o (Pf \<and>\<^sub>o Qf)), CP 2 6\<rangle>\<^sub>L ]"
  by eval

subsection \<open>The lines\<close>

lemma lineNumber_doublingLine [simp]: "lineNumber (doublingLine n m) = m"
  by (simp add: doublingLine_def)

lemma line_1: "doublingLine n 1 = ProofLine 1 Pf Assumption {1}"
  by (simp add: doublingLine_def)

lemma line_2: "doublingLine n 2 = ProofLine 2 Qf Assumption {2}"
  by (simp add: doublingLine_def)

lemma line_and:
  "k < n \<Longrightarrow> doublingLine n (2 * k + 3)
              = ProofLine (2 * k + 3) (Conj Pf Pf) (AndIntro (pLine k) (pLine k)) {1}"
  by (simp add: doublingLine_def)

lemma line_elim:
  "k < n \<Longrightarrow> doublingLine n (2 * k + 4) = ProofLine (2 * k + 4) Pf (AndElimL (2 * k + 3)) {1}"
  by (simp add: doublingLine_def)

lemma line_conj:
  "doublingLine n (2 * n + 3) = ProofLine (2 * n + 3) (Conj Pf Qf) (AndIntro (pLine n) 2) {1, 2}"
  by (simp add: doublingLine_def)

lemma line_cp1:
  "doublingLine n (2 * n + 4) = ProofLine (2 * n + 4) (Impl Pf (Conj Pf Qf)) (CP 1 (2 * n + 3)) {2}"
  by (simp add: doublingLine_def)

lemma line_cp2:
  "doublingLine n (2 * n + 5)
     = ProofLine (2 * n + 5) (Impl Qf (Impl Pf (Conj Pf Qf))) (CP 2 (2 * n + 4)) {}"
  by (simp add: doublingLine_def)

lemma pLine_line:
  assumes "k \<le> n"
  shows "formula (doublingLine n (pLine k)) = Pf"
    and "references (doublingLine n (pLine k)) = {1}"
    and "justification (doublingLine n (pLine k)) \<noteq> Assumption \<or> k = 0"
    and "1 \<le> pLine k" and "pLine k \<le> 2 * k + 2"
proof -
  have "formula (doublingLine n (pLine k)) = Pf \<and> references (doublingLine n (pLine k)) = {1}
        \<and> (justification (doublingLine n (pLine k)) \<noteq> Assumption \<or> k = 0)"
  proof (cases k)
    case 0 then show ?thesis by (simp add: pLine_def doublingLine_def)
  next
    case (Suc j)
    with assms have "j < n" by simp
    have "pLine k = 2 * j + 4" by (simp add: pLine_def Suc)
    with line_elim [OF \<open>j < n\<close>] show ?thesis by simp
  qed
  then show "formula (doublingLine n (pLine k)) = Pf"
    and "references (doublingLine n (pLine k)) = {1}"
    and "justification (doublingLine n (pLine k)) \<noteq> Assumption \<or> k = 0" by simp_all
  show "1 \<le> pLine k" and "pLine k \<le> 2 * k + 2" by (simp_all add: pLine_def)
qed

lemma doubling_line_cases:
  fixes m n :: nat
  assumes "1 \<le> m" "m < 2 * n + 6"
  obtains "m = 1" | "m = 2" | k where "k < n" "m = 2 * k + 3"
    | k where "k < n" "m = 2 * k + 4" | "m = 2 * n + 3" | "m = 2 * n + 4" | "m = 2 * n + 5"
proof -
  consider "m \<le> 2" | "3 \<le> m" "m < 2 * n + 3" "odd m" | "3 \<le> m" "m < 2 * n + 3" "even m"
    | "2 * n + 3 \<le> m" by linarith
  then show ?thesis
  proof cases
    case 1 with assms that show ?thesis by linarith
  next
    case 2
    from \<open>odd m\<close> obtain j where j: "m = 2 * j + 1" by (rule oddE)
    with 2 have "j - 1 < n" "m = 2 * (j - 1) + 3" by simp_all
    with that show ?thesis by blast
  next
    case 3
    from \<open>even m\<close> obtain j where j: "m = 2 * j" by (rule evenE)
    with 3 have "j - 2 < n" "m = 2 * (j - 2) + 4" by simp_all
    with that show ?thesis by blast
  next
    case 4 with assms that show ?thesis by linarith
  qed
qed

subsection \<open>Correctness\<close>

lemma lookupLine_append:
  "lookupLine (xs @ ys) m = (case lookupLine xs m of None \<Rightarrow> lookupLine ys m | Some l \<Rightarrow> Some l)"
  by (induction xs) auto

lemma lookup_prefix:
  "lookupLine (map (doublingLine n) [1..<k]) m
     = (if 1 \<le> m \<and> m < k then Some (doublingLine n m) else None)"
  by (induction k) (auto simp: lookupLine_append less_Suc_eq)

lemma checkFrom_snoc:
  "checkFrom_gen A E (xs @ [x]) \<longleftrightarrow> checkFrom_gen A E xs \<and> lineOK_gen A (E @ xs) x"
  by (induction xs arbitrary: E) auto

lemma checkFrom_upt:
  assumes "\<And>m. 1 \<le> m \<Longrightarrow> m < k \<Longrightarrow> lineOK_gen depSrc (map f [1..<m]) (f m)"
  shows "checkFrom_gen depSrc [] (map f [1..<k])"
  using assms by (induction k) (auto simp: checkFrom_snoc)

lemma doubling_lineOK:
  assumes m: "1 \<le> m" "m < 2 * n + 6"
  shows "lineOK_gen depSrc (map (doublingLine n) [1..<m]) (doublingLine n m)"
proof -
  note defs = lineOK_gen_def Let_def depsOf_def depsAt_def fmAt_def justAt_def
              isAssumptionLine_def lookup_prefix
  from m show ?thesis
  proof (cases rule: doubling_line_cases)
    case 1 then show ?thesis by (simp add: defs line_1)
  next
    case 2 then show ?thesis by (simp add: defs line_2)
  next
    case (3 k)
    then have "k \<le> n" by simp
    note p = pLine_line [OF this]
    from 3 p show ?thesis by (simp add: defs line_and)
  next
    case (4 k)
    from 4 show ?thesis by (simp add: defs line_elim line_and)
  next
    case 5
    note p = pLine_line [of n n, OF order_refl]
    from 5 p show ?thesis by (simp add: defs line_conj line_2 insert_commute)
  next
    case 6
    note p = pLine_line [OF order_refl]
    from 6 show ?thesis by (auto simp: defs line_cp1 line_conj line_1)
  next
    case 7
    from 7 show ?thesis by (auto simp: defs line_cp2 line_cp1 line_2)
  qed
qed

theorem doubling_correct: "lemmonCorrect (doubling n)"
proof -
  have "map lineNumber (doubling n) = [1..<2 * n + 6]"
    by (simp add: doubling_def comp_def)
  moreover have "checkFrom_gen depSrc [] (doubling n)"
    unfolding doubling_def by (rule checkFrom_upt) (rule doubling_lineOK)
  ultimately show ?thesis by (simp add: lemmonCorrect_def)
qed

subsection \<open>Unfolding\<close>

text \<open>The \<open>k\<close>th \<open>P\<close> of the chain unfolds to a tree with \<open>2\<^sup>k\<close> leaves.\<close>

fun chainTree :: "nat \<Rightarrow> deriv" where
  "chainTree 0 = Deriv Pf (DAssume 1)"
| "chainTree (Suc k) =
     Deriv Pf (DAndElimL (Deriv (Conj Pf Pf) (DAndIntro (chainTree k) (chainTree k))))"

definition doublingTree :: "nat \<Rightarrow> deriv" where
  "doublingTree n =
     Deriv (Impl Qf (Impl Pf (Conj Pf Qf))) (DCP 2 Qf
       (Deriv (Impl Pf (Conj Pf Qf)) (DCP 1 Pf
         (Deriv (Conj Pf Qf) (DAndIntro (chainTree n) (Deriv Qf (DAssume 2)))))))"

lemma doubling_mem: "1 \<le> m \<Longrightarrow> m < 2 * n + 6 \<Longrightarrow> doublingLine n m \<in> set (doubling n)"
  by (simp add: doubling_def)

lemma lookup_doubling:
  "1 \<le> m \<Longrightarrow> m < 2 * n + 6 \<Longrightarrow> lookupLine (doubling n) m = Some (doublingLine n m)"
  using lookup_prefix [of n "2 * n + 6" m] by (simp add: doubling_def)

lemma doubling_discharged:
  "1 \<in> set (dischargedAssumps (doubling n))" "2 \<in> set (dischargedAssumps (doubling n))"
proof -
  have m4: "doublingLine n (2 * n + 4) \<in> set (doubling n)" by (rule doubling_mem) simp_all
  have m5: "doublingLine n (2 * n + 5) \<in> set (doubling n)" by (rule doubling_mem) simp_all
  have "(1, 2 * n + 3) \<in> set (boxesOf (doubling n))"
    unfolding boxesOf_def using m4 by (force simp: line_cp1)
  then show "1 \<in> set (dischargedAssumps (doubling n))"
    unfolding dischargedAssumps_def by force
  have "(2, 2 * n + 4) \<in> set (boxesOf (doubling n))"
    unfolding boxesOf_def using m5 by (force simp: line_cp2)
  then show "2 \<in> set (dischargedAssumps (doubling n))"
    unfolding dischargedAssumps_def by force
qed

lemma unfold_chain:
  "k \<le> n \<Longrightarrow> pLine k < f \<Longrightarrow> unfoldD f (doubling n) (pLine k) = Some (chainTree k)"
proof (induction k arbitrary: f)
  case 0
  then obtain f' where f: "f = Suc f'" by (cases f) (auto simp: pLine_def)
  show ?case
    using doubling_discharged(1) by (simp add: f pLine_def lookup_doubling line_1)
next
  case (Suc k)
  then have kn: "k < n" by simp
  define a where "a = 2 * k + 3"
  have la: "lookupLine (doubling n) a
              = Some (ProofLine a (Conj Pf Pf) (AndIntro (pLine k) (pLine k)) {1})"
    using lookup_doubling [of a n] line_and [OF kn] kn by (simp add: a_def)
  have pl: "pLine (Suc k) = 2 * k + 4" by (simp add: pLine_def)
  have lb: "lookupLine (doubling n) (pLine (Suc k)) = Some (ProofLine (pLine (Suc k)) Pf (AndElimL a) {1})"
    unfolding pl using lookup_doubling [of "2 * k + 4" n] line_elim [OF kn] kn by (simp add: a_def)
  from Suc.prems obtain f' where f: "f = Suc f'" and f': "a < f'"
    by (cases f) (auto simp: pLine_def a_def)
  then obtain f'' where f'': "f' = Suc f''" by (cases f') auto
  have "pLine k < f''" using f' f'' pLine_line(5) [OF less_imp_le [OF kn]] by (simp add: a_def)
  with Suc.IH kn have ih: "unfoldD f'' (doubling n) (pLine k) = Some (chainTree k)" by simp
  show ?case by (simp add: f f'' lb la ih)
qed

theorem doubling_unfolds: "toDerivation (doubling n) = Inr (doublingTree n)"
proof -
  let ?P = "doubling n"
  have ne: "?P \<noteq> []" by (simp add: doubling_def)
  have root: "rootLine ?P = 2 * n + 5"
    by (simp add: rootLine_def doubling_def last_map)
  have q: "unfoldD f ?P 2 = Some (Deriv Qf (DAssume 2))" if "2 < f" for f
  proof -
    from that obtain f' where f: "f = Suc f'" by (cases f) auto
    show ?thesis using doubling_discharged(2) by (simp add: f lookup_doubling line_2)
  qed
  have pq: "unfoldD f ?P (2 * n + 3)
              = Some (Deriv (Conj Pf Qf) (DAndIntro (chainTree n) (Deriv Qf (DAssume 2))))"
    if "2 * n + 3 < f" for f
  proof -
    from that obtain f' where f: "f = Suc f'" by (cases f) auto
    with that have "pLine n < f'" "2 < f'" by (simp_all add: pLine_def)
    with unfold_chain [OF order_refl] q show ?thesis
      by (simp add: f lookup_doubling line_conj)
  qed
  have cp1: "unfoldD f ?P (2 * n + 4)
               = Some (Deriv (Impl Pf (Conj Pf Qf)) (DCP 1 Pf
                   (Deriv (Conj Pf Qf) (DAndIntro (chainTree n) (Deriv Qf (DAssume 2))))))"
    if "2 * n + 4 < f" for f
  proof -
    from that obtain f' where f: "f = Suc f'" by (cases f) auto
    with that have "2 * n + 3 < f'" by simp
    with pq show ?thesis by (simp add: f lookup_doubling line_cp1 fmAt_def line_1)
  qed
  have cp2: "unfoldD f ?P (2 * n + 5) = Some (doublingTree n)" if "2 * n + 5 < f" for f
  proof -
    from that obtain f' where f: "f = Suc f'" by (cases f) auto
    with that have "2 * n + 4 < f'" by simp
    with cp1 show ?thesis
      by (simp add: f lookup_doubling line_cp2 fmAt_def line_2 doublingTree_def)
  qed
  from cp2 [of "Suc (2 * n + 5)"] ne doubling_correct root show ?thesis
    by (simp add: toDerivation_def)
qed

subsection \<open>The emitted proof\<close>

lemma openAsms_chainTree: "set (openAsms (chainTree k)) \<subseteq> {(1, Pf)}"
  by (induction k) auto

lemma openAsms_doublingTree: "openAsms (doublingTree n) = []"
proof -
  have "filter (\<lambda>nf. fst nf \<noteq> 1) (openAsms (chainTree n)) = []"
    using openAsms_chainTree [of n] by (auto simp: filter_empty_conv)
  then show ?thesis by (simp add: doublingTree_def)
qed

lemma emit_chainTree:
  assumes "emit base G nx cnt (chainTree k) = (its, c, nx', cnt')"
  shows "nx' + 2 = nx + 2 ^ Suc k \<and> cnt' = cnt
         \<and> length (concat (map (\<lambda>it. flatItem it p) its)) + 2 = 2 ^ Suc k"
  using assms
proof (induction k arbitrary: nx cnt its c nx' cnt')
  case 0 then show ?case by simp
next
  case (Suc k)
  obtain i1 c1 n1 k1 where e1: "emit base G nx cnt (chainTree k) = (i1, c1, n1, k1)"
    by (cases "emit base G nx cnt (chainTree k)") auto
  obtain i2 c2 n2 k2 where e2: "emit base G n1 k1 (chainTree k) = (i2, c2, n2, k2)"
    by (cases "emit base G n1 k1 (chainTree k)") auto
  note h1 = Suc.IH [OF e1] and h2 = Suc.IH [OF e2]
  from Suc.prems e1 e2
  have its: "its = i1 @ i2 @ [FLine n2 (Conj Pf Pf) (FAndIntro c1 c2),
                              FLine (Suc n2) Pf (FAndElimL n2)]"
    and nx': "nx' = Suc (Suc n2)" and cnt': "cnt' = k2"
    by auto
  from h1 h2 show ?case by (simp add: its nx' cnt')
qed

lemma emit_doublingTree:
  "length (flatten (fst (emit base G nx cnt (doublingTree n)))) = 2 ^ Suc n + 3"
proof -
  obtain ic cc nc kc
    where e: "emit base ((1, Suc nx, Pf) # (2, nx, Qf) # G) (Suc (Suc nx)) cnt (chainTree n)
                = (ic, cc, nc, kc)"
    by (cases "emit base ((1, Suc nx, Pf) # (2, nx, Qf) # G) (Suc (Suc nx)) cnt (chainTree n)")
       auto
  from emit_chainTree [OF e, of "[nx, Suc nx]"]
  have L: "length (concat (map (\<lambda>it. flatItem it [nx, Suc nx]) ic)) + 2 = 2 ^ Suc n" by simp
  show ?thesis
    using e L by (simp add: doublingTree_def closeSub_def endsAt_def flatten_def)
qed

lemma derivationToFitch_emit:
  "derivationToFitch d
     = premLines (premEnv d)
       @ fst (emit (Suc (maxlen (namesD d))) (premEnv d) (Suc (length (premEnv d))) 0 d)"
  by (simp add: derivationToFitch_def Let_def split_def)

theorem doubling_fitch_length:
  "length (flatten (derivationToFitch (doublingTree n))) = 2 ^ Suc n + 3"
proof -
  have pe: "premEnv (doublingTree n) = []" by (simp add: premEnv_def openAsms_doublingTree)
  show ?thesis
    by (simp only: derivationToFitch_emit pe premLines_def list.map append_Nil emit_doublingTree)
qed

section \<open>The cost of unfolding is attained\<close>

text \<open>The Lemmon proof has \<open>2n + 5\<close> lines, and the checked translation returns
  a correct Fitch proof with \<open>2\<^sup>n\<^sup>+\<^sup>1 + 3\<close>.  The direct translation cannot be
  used, because the two discharges cross as in Example 11.\<close>

theorem doubling_translation_size:
  "lemmonCorrect (doubling n) \<and> length (doubling n) = 2 * n + 5 \<and>
   (\<exists>F. lemmonToFitchChecked (doubling n) = Inr (ViaTree, F) \<and> fitchCorrect F \<and>
        length (flatten F) = 2 ^ Suc n + 3)"
proof -
  let ?P = "doubling n"
  have ne: "?P \<noteq> []" by (simp add: doubling_def)
  have route: "lemmonToFitchChecked ?P = Inr (ViaTree, derivationToFitch (doublingTree n))"
  proof (cases "lemmonToFitchDirect ?P")
    case (Inl e)
    then show ?thesis by (simp add: lemmonToFitchChecked_def viaTree_def doubling_unfolds)
  next
    case (Inr F)
    have "\<not> fitchCorrect F"
    proof
      assume "fitchCorrect F"
      then have wf: "fitchWF F" by (simp add: fitchCorrect_def)
      have img: "fitchImage F ?P"
        by (rule positionalImage_fitchImage [OF direct_positionalImage [OF Inr]])
      have m4: "doublingLine n (2 * n + 4) \<in> set ?P" by (rule doubling_mem) simp_all
      have m5: "doublingLine n (2 * n + 5) \<in> set ?P" by (rule doubling_mem) simp_all
      show False
        by (rule crossing_no_image [OF wf img m4 _ _ m5, of 1 "2 * n + 3" 2 "2 * n + 4"])
           (simp_all add: line_cp1 line_cp2)
    qed
    with Inr show ?thesis
      by (simp add: lemmonToFitchChecked_def viaTree_def doubling_unfolds)
  qed
  from translation_total [OF doubling_correct ne] route
  have "fitchCorrect (derivationToFitch (doublingTree n))" by auto
  with route doubling_correct show ?thesis
    by (auto simp: doubling_fitch_length doubling_def)
qed

declare One_nat_def [simp]

end
