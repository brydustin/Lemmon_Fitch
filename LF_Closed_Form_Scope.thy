theory LF_Closed_Form_Scope
  imports LF_Closed_Form_Renaming
begin

section \<open>Item lists placed at a scope path\<close>

definition flatAt :: "fitch_item list \<Rightarrow> nat list \<Rightarrow> fline list" where
  "flatAt its path = concat (map (\<lambda>it. flatItem it path) its)"

definition subrefsAt :: "fitch_item list \<Rightarrow> nat list \<Rightarrow> (subref \<times> nat list) list" where
  "subrefsAt its path = concat (map (\<lambda>it. subrefsItem it path) its)"

lemma flatAt_simps [simp]:
  "flatAt [] path = []"
  "flatAt (it # its) path = flatItem it path @ flatAt its path"
  "flatAt (xs @ ys) path = flatAt xs path @ flatAt ys path"
  by (simp_all add: flatAt_def)

lemma subrefsAt_simps [simp]:
  "subrefsAt [] path = []"
  "subrefsAt (it # its) path = subrefsItem it path @ subrefsAt its path"
  "subrefsAt (xs @ ys) path = subrefsAt xs path @ subrefsAt ys path"
  by (simp_all add: subrefsAt_def)

lemma flatten_flatAt: "flatten F = flatAt F []"
  by (simp add: flatten_def flatAt_def)

lemma subrefs_subrefsAt: "subrefs F = subrefsAt F []"
  by (simp add: subrefs_def subrefsAt_def)

lemma flatSub_Subproof [simp]:
  "flatSub (Subproof a f body) path = FL a f FAssume (path @ [a]) # flatAt body (path @ [a])"
  by (simp add: flatAt_def)

section \<open>Items with no assumption line, premise, or subproof ending in a subproof\<close>

primrec cleanItem :: "fitch_item \<Rightarrow> bool" and cleanSub :: "subproof \<Rightarrow> bool" where
  "cleanItem (FLine n f r) \<longleftrightarrow> r \<noteq> FAssume \<and> r \<noteq> FPremise"
| "cleanItem (FSub s) \<longleftrightarrow> cleanSub s"
| "cleanSub (Subproof a f body) \<longleftrightarrow>
     list_all cleanItem body \<and> body \<noteq> [] \<and>
     (case last body of FLine _ _ _ \<Rightarrow> True | FSub _ \<Rightarrow> False)"

lemma clean_noAssume:
  "cleanItem it \<Longrightarrow> noAssumeLinesItem it"
  "cleanSub s \<Longrightarrow> noAssumeLinesSub s"
proof (induction it and s)
  case (Subproof a f body) then show ?case by (auto simp: list_all_iff)
qed auto

lemma clean_lastIsLine:
  "cleanItem it \<Longrightarrow> lastIsLineItem it"
  "cleanSub s \<Longrightarrow> lastIsLineSub s"
proof (induction it and s)
  case (Subproof a f body)
  then have "list_all lastIsLineItem body" by (auto simp: list_all_iff)
  with Subproof.prems show ?case by auto
qed auto

lemma clean_noPremise:
  "cleanItem it \<Longrightarrow> fl \<in> set (flatItem it p) \<Longrightarrow> flRule fl \<noteq> FPremise"
  "cleanSub s \<Longrightarrow> fl \<in> set (flatSub s p) \<Longrightarrow> flRule fl \<noteq> FPremise"
proof (induction it and s arbitrary: p and p)
  case (Subproof a f body)
  then show ?case by (auto simp: flatAt_def list_all_iff)
qed auto

lemma clean_list_noPremise:
  "list_all cleanItem its \<Longrightarrow> fl \<in> set (flatAt its p) \<Longrightarrow> flRule fl \<noteq> FPremise"
  by (induction its) (auto dest: clean_noPremise(1))

section \<open>Where items sit in the whole proof\<close>

definition within :: "fitch_proof \<Rightarrow> fitch_item list \<Rightarrow> nat list \<Rightarrow> bool" where
  "within F its path \<longleftrightarrow>
     set (flatAt its path) \<subseteq> set (flatten F) \<and> set (subrefsAt its path) \<subseteq> set (subrefs F)"

lemma within_append [simp]:
  "within F (xs @ ys) p \<longleftrightarrow> within F xs p \<and> within F ys p"
  by (auto simp: within_def)

lemma within_Cons:
  "within F (x # ys) p \<longleftrightarrow> within F [x] p \<and> within F ys p"
  by (auto simp: within_def)

lemma within_line: "within F [FLine n f r] p \<Longrightarrow> FL n f r p \<in> set (flatten F)"
  by (simp add: within_def)

lemma within_sub:
  assumes "within F [FSub (Subproof a f body)] p"
  shows "within F body (p @ [a])"
    and "FL a f FAssume (p @ [a]) \<in> set (flatten F)"
    and "((a, subLastLine (Subproof a f body)), p) \<in> set (subrefs F)"
  using assms by (auto simp: within_def subrefsAt_def flatAt_def)

lemma within_top: "within F F []"
  by (simp add: within_def flatten_flatAt subrefs_subrefsAt)

text \<open>A line in the whole proof that a line at \<open>path\<close> may cite.\<close>

definition avail :: "fitch_proof \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> fm \<Rightarrow> bool" where
  "avail F path n f \<longleftrightarrow>
     (\<exists>r sc. FL n f r sc \<in> set (flatten F) \<and> is_prefix sc path)"

lemma is_prefix_append [simp]: "is_prefix xs (xs @ ys)"
  by (induction xs) auto

lemma is_prefix_trans: "is_prefix xs ys \<Longrightarrow> is_prefix ys zs \<Longrightarrow> is_prefix xs zs"
  by (induction xs ys arbitrary: zs rule: is_prefix.induct) (auto elim: is_prefix.elims)

lemma avail_mono: "avail F p n f \<Longrightarrow> avail F (p @ q) n f"
  unfolding avail_def using is_prefix_trans [OF _ is_prefix_append [of p q]] by blast

lemma avail_line: "FL n f r p \<in> set (flatten F) \<Longrightarrow> avail F p n f"
  unfolding avail_def using is_prefix_refl by blast

lemma avail_top: "FL n f r [] \<in> set (flatten F) \<Longrightarrow> avail F p n f"
  unfolding avail_def using is_prefix.simps(1) by blast

section \<open>Reading the whole proof when its line numbers are distinct\<close>

abbreviation distinctNums :: "fitch_proof \<Rightarrow> bool" where
  "distinctNums F \<equiv> distinct (map flNum (flatten F))"

lemma flatten_unique:
  assumes "distinctNums F" "fl \<in> set (flatten F)" "fl' \<in> set (flatten F)" "flNum fl = flNum fl'"
  shows "fl = fl'"
  using assms by (metis distinct_map inj_on_eq_iff)

lemma delta_lookup_distinct:
  assumes d: "distinctNums F" and fl: "fl \<in> set (flatten F)"
  shows "fmAt (\<delta> F) (flNum fl) = Some (flFm fl)"
    and "justAt (\<delta> F) (flNum fl) = Some (toLemmonRule (flRule fl))"
proof -
  have "(flNum fl, flFm fl, toLemmonRule (flRule fl))
          \<in> set (map (\<lambda>l. (lineNumber l, formula l, justification l)) (\<delta> F))"
    unfolding delta_triples using fl by force
  then obtain l where l: "l \<in> set (\<delta> F)" and n: "lineNumber l = flNum fl"
    and f: "formula l = flFm fl" and j: "justification l = toLemmonRule (flRule fl)"
    by auto
  from d have "distinct (map lineNumber (\<delta> F))" by (simp add: delta_nums)
  from lookupLine_mem [OF this l] n have lk: "lookupLine (\<delta> F) (flNum fl) = Some l" by simp
  with f show "fmAt (\<delta> F) (flNum fl) = Some (flFm fl)" by (simp add: fmAt_def)
  from lk j show "justAt (\<delta> F) (flNum fl) = Some (toLemmonRule (flRule fl))"
    by (simp add: justAt_def)
qed

lemma avail_fmAt: "distinctNums F \<Longrightarrow> avail F p n f \<Longrightarrow> fmAt (\<delta> F) n = Some f"
  unfolding avail_def using delta_lookup_distinct(1) by fastforce

lemma head_isAssumptionLine:
  "distinctNums F \<Longrightarrow> FL a f FAssume sc \<in> set (flatten F) \<Longrightarrow> isAssumptionLine (\<delta> F) a"
  using delta_lookup_distinct(2) [of F "FL a f FAssume sc"] by (simp add: isAssumptionLine_def)

lemma avail_findFL:
  assumes "distinctNums F" "avail F p n f"
  shows "\<exists>fl'. findFL (flatten F) n = Some fl' \<and> is_prefix (flScope fl') p"
proof -
  from assms(2) obtain r sc where m: "FL n f r sc \<in> set (flatten F)" and pr: "is_prefix sc p"
    by (auto simp: avail_def)
  from findFL_mem [OF assms(1) m] pr show ?thesis by auto
qed

lemma scopeOf_line:
  assumes "distinctNums F" "FL n f r p \<in> set (flatten F)"
  shows "scopeOf F n = set (premiseLines F) \<union> set p"
  using findFL_mem [OF assms] by (simp add: scopeOf_def scopePath_def)

text \<open>The assumptions in scope at a line are the premises and the heads of its
  path.\<close>

lemma depFms_scope:
  assumes d: "distinctNums F" and m: "FL n f r p \<in> set (flatten F)"
      and g: "g \<in> set (depFms (\<delta> F) (scopeOf F n))"
  shows "\<exists>fl' \<in> set (flatten F). flFm fl' = g \<and> (flRule fl' = FPremise \<or> flNum fl' \<in> set p)"
proof -
  from g obtain l where l: "l \<in> set (\<delta> F)" and ln: "lineNumber l \<in> scopeOf F n"
      and lf: "formula l = g"
    by (auto simp: depFms_def)
  have "(lineNumber l, formula l, justification l)
          \<in> set (map (\<lambda>l. (lineNumber l, formula l, justification l)) (\<delta> F))"
    using l by force
  then obtain fl' where fl': "fl' \<in> set (flatten F)" and n': "flNum fl' = lineNumber l"
      and f': "flFm fl' = formula l"
    unfolding delta_triples by auto
  from ln scopeOf_line [OF d m] have "lineNumber l \<in> set (premiseLines F) \<or> lineNumber l \<in> set p"
    by simp
  then show ?thesis
  proof
    assume "lineNumber l \<in> set (premiseLines F)"
    then obtain fp where fp: "fp \<in> set (flatten F)" "flRule fp = FPremise" "flNum fp = lineNumber l"
      by (auto simp: premiseLines_def)
    with fl' n' flatten_unique [OF d] have "fp = fl'" by metis
    with fp fl' f' lf show ?thesis by auto
  next
    assume "lineNumber l \<in> set p"
    with fl' n' f' lf show ?thesis by auto
  qed
qed

section \<open>A line that checks\<close>

definition goodLine :: "fitch_proof \<Rightarrow> fline \<Rightarrow> bool" where
  "goodLine F fl \<longleftrightarrow> citationOK F fl \<and>
     (flRule fl \<noteq> FAssume \<longrightarrow> flRule fl \<noteq> FPremise \<longrightarrow>
        ruleOK (\<delta> F) (flFm fl) (depFms (\<delta> F) (scopeOf F (flNum fl))) (toLemmonRule (flRule fl)))"

definition allGood :: "fitch_proof \<Rightarrow> fitch_item list \<Rightarrow> nat list \<Rightarrow> bool" where
  "allGood F its p \<longleftrightarrow> (\<forall>fl \<in> set (flatAt its p). goodLine F fl)"

lemma allGood_simps [simp]:
  "allGood F [] p"
  "allGood F (xs @ ys) p \<longleftrightarrow> allGood F xs p \<and> allGood F ys p"
  by (auto simp: allGood_def)

lemma allGood_Cons: "allGood F (x # ys) p \<longleftrightarrow> allGood F [x] p \<and> allGood F ys p"
  by (auto simp: allGood_def)

lemma allGood_sub:
  assumes "allGood F body (p @ [a])" shows "allGood F [FSub (Subproof a f body)] p"
proof -
  have "goodLine F (FL a f FAssume (p @ [a]))" by (simp add: goodLine_def citationOK_def)
  with assms show ?thesis by (simp add: allGood_def flatAt_def)
qed

lemma goodLine_intro:
  assumes d: "distinctNums F"
      and lines: "\<forall>m \<in> set (fCitedLines r). m < n \<and> (\<exists>g. avail F p m g)"
      and subs: "\<forall>(a, c) \<in> set (fCitedSubs r). c < n \<and> ((a, c), p) \<in> set (subrefs F)"
      and rule: "r \<noteq> FAssume \<Longrightarrow> r \<noteq> FPremise \<Longrightarrow>
                 ruleOK (\<delta> F) f (depFms (\<delta> F) (scopeOf F n)) (toLemmonRule r)"
  shows "allGood F [FLine n f r] p"
proof -
  have "list_all (\<lambda>m. m < n \<and> (case findFL (flatten F) m of None \<Rightarrow> False
                    | Some fl' \<Rightarrow> is_prefix (flScope fl') p)) (fCitedLines r)"
    unfolding list_all_iff
  proof
    fix m assume "m \<in> set (fCitedLines r)"
    with lines obtain g where "m < n" "avail F p m g" by blast
    with avail_findFL [OF d] show "m < n \<and> (case findFL (flatten F) m of None \<Rightarrow> False
                    | Some fl' \<Rightarrow> is_prefix (flScope fl') p)" by fastforce
  qed
  moreover have "list_all (\<lambda>(a, c). c < n \<and> ((a, c), p) \<in> set (subrefs F)) (fCitedSubs r)"
    using subs by (auto simp: list_all_iff)
  ultimately have "goodLine F (FL n f r p)"
    using rule unfolding goodLine_def citationOK_def by (simp cong: option.case_cong)
  then show ?thesis by (simp add: allGood_def)
qed

end
