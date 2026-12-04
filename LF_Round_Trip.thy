(*  Title:      LF_Round_Trip.thy

    The two maps together: \<delta>, from Fitch proofs to Lemmon proofs, and the
    checked translation, from Lemmon proofs to Fitch proofs.
*)

theory LF_Round_Trip
  imports LF_Conjecture LF_Theorem10 "HOL-Library.Multiset"
begin

section \<open>The rule correspondence, both ways\<close>

lemma toFitch_toLemmon: "r \<noteq> FAssume \<Longrightarrow> toFitchRule (toLemmonRule r) = r"
  by (induction r rule: toLemmonRule.induct) auto

lemma dischargePairs_toLemmon: "dischargePairs (toLemmonRule r) = fCitedSubs r"
  by (induction r rule: toLemmonRule.induct) auto

lemma toLemmonRule_Assumption: "toLemmonRule r = Assumption \<longleftrightarrow> r = FPremise \<or> r = FAssume"
  by (induction r rule: toLemmonRule.induct) auto

text \<open>What \<open>\<delta>\<close> keeps of a line: its number, its formula, and its rule.  On the
  Lemmon side this is @{const stripDeps}.\<close>

definition fkey :: "fline \<Rightarrow> nat \<times> fm \<times> just" where
  "fkey fl = (flNum fl, flFm fl, toLemmonRule (flRule fl))"

lemma deltaAux_keys: "stripDeps (deltaAux acc fls) = stripDeps acc @ map fkey fls"
  by (induction fls arbitrary: acc) (simp_all add: stripDeps_def fkey_def)

lemma delta_keys: "stripDeps (\<delta> F) = map fkey (flatten F)"
  using deltaAux_keys [of "[]"] by (simp add: \<delta>_def stripDeps_def)

text \<open>\<open>\<delta>\<close> recomputes a correct proof from lines that carry its numbers, formulas,
  and rules: the dependency column is the only thing \<open>\<delta>\<close> supplies, and
  correctness fixes it.\<close>

lemma deltaAux_of_check:
  assumes "checkFrom_gen A E ls" and "map fkey fls = stripDeps ls"
  shows "deltaAux E fls = E @ ls"
proof -
  have "deltaAux acc gs = recomputeAux acc (map fkey gs)" for acc gs
    by (induction gs arbitrary: acc) (simp_all add: fkey_def)
  then show ?thesis using assms(2) recomputeAux_id [OF assms(1)] by simp
qed

section \<open>Lines that a correct proof discharges are assumption lines\<close>

lemma boxesOf_assumption:
  assumes corr: "lemmonCorrect P" and h: "ac \<in> set (boxesOf P)"
  shows "justAt P (fst ac) = Some Assumption"
proof -
  from boxesOf_source [OF h] obtain l
    where l: "l \<in> set P" and ac: "ac \<in> set (dischargePairs (justification l))" by blast
  from lemmonCorrect_lineFacts [OF corr l]
  have "ruleOK P (formula l) (depFms P (references l)) (justification l)"
    unfolding lineFacts_def by blast
  with ac show ?thesis
    by (cases "justification l") (auto simp: isAssumptionLine_def)
qed

lemma opensBox_assumption:
  assumes corr: "lemmonCorrect P" and l: "l \<in> set P" and ob: "opensBox (boxesOf P) l"
  shows "justification l = Assumption"
proof -
  from ob obtain ac where ac: "ac \<in> set (boxesOf P)" "fst ac = lineNumber l"
    by (auto simp: opensBox_def)
  from corr have "distinct (map lineNumber P)"
    by (simp add: lemmonCorrect_def strict_sorted_iff)
  from boxesOf_assumption [OF corr ac(1)] ac(2) lookupLine_mem [OF this l]
  show ?thesis by (simp add: justAt_def)
qed

section \<open>\<open>\<delta>\<close> undoes the direct translation\<close>

lemma buildItems_keys:
  "map (\<lambda>fl. (flNum fl, flFm fl, flRule fl)) (bflat (buildItems boxes ls) path)
     = map (\<lambda>l. (lineNumber l, formula l,
                 if opensBox boxes l then FAssume else toFitchRule (justification l))) ls"
proof -
  have triple: "map (\<lambda>x. (f x, g x, h x)) xs = zip (map f xs) (zip (map g xs) (map h xs))"
    for f :: "'a \<Rightarrow> 'b" and g :: "'a \<Rightarrow> 'c" and h :: "'a \<Rightarrow> 'd" and xs
    by (induction xs) simp_all
  show ?thesis
    by (simp only: triple buildItems_nums buildItems_fms buildItems_rules)
qed

text \<open>Round trip from Lemmon: erasing the direct translation of a proof gives the
  proof back.\<close>

theorem delta_direct:
  assumes A: "lemmonToFitchDirect P = Inr F"
  shows "\<delta> F = P"
proof -
  from A have corr: "lemmonCorrect P" and F: "F = buildItems (boxesOf P) P"
    by (auto simp: lemmonToFitchDirect_def split: option.splits if_splits)
  have rule: "toLemmonRule (if opensBox (boxesOf P) l then FAssume
                            else toFitchRule (justification l)) = justification l"
    if "l \<in> set P" for l
    using opensBox_assumption [OF corr that] by auto
  have "map fkey (flatten F)
          = map (\<lambda>t. (fst t, fst (snd t), toLemmonRule (snd (snd t))))
                (map (\<lambda>fl. (flNum fl, flFm fl, flRule fl)) (bflat (buildItems (boxesOf P) P) []))"
    by (simp add: F flatten_bflat fkey_def)
  also have "\<dots> = stripDeps P"
    unfolding buildItems_keys stripDeps_def map_map
    by (rule map_cong) (simp_all add: rule)
  finally have keys: "map fkey (flatten F) = stripDeps P" .
  from deltaAux_of_check [of depSrc "[]" P "flatten F"] corr keys show ?thesis
    by (simp add: \<delta>_def lemmonCorrect_def)
qed

section \<open>Every subproof discharged\<close>

text \<open>Some line of \<open>F\<close> cites the subproof \<open>s\<close> in a discharging rule.\<close>

definition citesSub :: "fitch_proof \<Rightarrow> subref \<Rightarrow> bool" where
  "citesSub F s \<longleftrightarrow> (\<exists>fl \<in> set (flatten F). s \<in> set (fCitedSubs (flRule fl)))"

text \<open>Every subproof of \<open>F\<close> is discharged by some line.\<close>

definition allDischarged :: "fitch_proof \<Rightarrow> bool" where
  "allDischarged F \<longleftrightarrow> (\<forall>r \<in> set (subrefs F). citesSub F (fst r))"

lemma allDischarged_iff:
  "allDischarged F \<longleftrightarrow>
     (\<forall>r \<in> set (subrefs F). \<exists>fl \<in> set (flatten F). fst r \<in> set (fCitedSubs (flRule fl)))"
  by (simp add: allDischarged_def citesSub_def)

text \<open>The direct translation opens a subproof only where the source discharges one.\<close>

theorem direct_allDischarged:
  assumes A: "lemmonToFitchDirect P = Inr F"
  shows "allDischarged F"
  unfolding allDischarged_iff
proof
  fix r assume r: "r \<in> set (subrefs F)"
  obtain a c p where rr: "r = ((a, c), p)" by (metis prod.exhaust)
  from A have corr: "lemmonCorrect P" and F: "F = buildItems (boxesOf P) P"
    by (auto simp: lemmonToFitchDirect_def split: option.splits if_splits)
  from corr have nd: "distinct (map lineNumber P)"
    by (simp add: lemmonCorrect_def strict_sorted_iff)
  from subrefs_subs_proof [of a c p F] r rr obtain s
    where sp: "(s, p) \<in> set (subs F)" and sa: "subAssumeLine s = a" and sc: "subLastLine s = c"
    by auto
  from accepted_subproof_box [OF A sp lemmonToFitchDirect_sorted [OF A]
         lemmonToFitchDirect_lastIsLine [OF A]] sa sc
  have box: "(a, c) \<in> set (boxesOf P)" by simp
  from boxesOf_source [OF box] obtain l
    where l: "l \<in> set P" and lac: "(a, c) \<in> set (dischargePairs (justification l))" by blast
  from lac have jl: "justification l \<noteq> Assumption" by auto
  from lemmonToFitchDirect_source_line [OF A l] obtain fl
    where fl: "fl \<in> set (flatten F)" and fln: "flNum fl = lineNumber l" by blast
  from fl F obtain l' where l': "l' \<in> set P" "flNum fl = lineNumber l'"
    and rule: "flRule fl = (if opensBox (boxesOf P) l' then FAssume
                            else toFitchRule (justification l'))"
    using buildItems_line [of fl "boxesOf P" P "[]"] by (auto simp: flatten_bflat)
  have "l' = l"
    using lookupLine_mem [OF nd l] lookupLine_mem [OF nd l'(1)] l'(2) fln by (metis option.inject)
  with rule jl opensBox_assumption [OF corr l] lac
  have "(a, c) \<in> set (fCitedSubs (flRule fl))"
    by (auto simp: fCitedSubs_toFitchRule)
  with fl rr show "\<exists>fl \<in> set (flatten F). fst r \<in> set (fCitedSubs (flRule fl))" by auto
qed

section \<open>Facts about a well-formed Fitch proof\<close>

lemma flatten_eq_of_num:
  assumes "fitchWF F" and "fl \<in> set (flatten F)" and "fl' \<in> set (flatten F)"
      and "flNum fl = flNum fl'"
  shows "fl = fl'"
  using findFL_mem [OF fitchWF_distinct [OF assms(1)] assms(2)]
        findFL_mem [OF fitchWF_distinct [OF assms(1)] assms(3)] assms(4)
  by (metis option.inject)

lemma sorted_wrt_concat_part:
  "sorted_wrt R (concat xss) \<Longrightarrow> xs \<in> set xss \<Longrightarrow> sorted_wrt R xs"
  by (induction xss) (auto simp: sorted_wrt_append)

lemma scope_sorted_item:
  "fl \<in> set (flatItem it path) \<Longrightarrow> sorted_wrt (<) path \<Longrightarrow>
     (\<forall>x \<in> set path. \<forall>g \<in> set (flatItem it path). x < flNum g) \<Longrightarrow>
     sorted_wrt (<) (map flNum (flatItem it path)) \<Longrightarrow> sorted_wrt (<) (flScope fl)"
  "fl \<in> set (flatSub s path) \<Longrightarrow> sorted_wrt (<) path \<Longrightarrow>
     (\<forall>x \<in> set path. \<forall>g \<in> set (flatSub s path). x < flNum g) \<Longrightarrow>
     sorted_wrt (<) (map flNum (flatSub s path)) \<Longrightarrow> sorted_wrt (<) (flScope fl)"
proof (induction it and s arbitrary: path and path)
  case (Subproof a fa body)
  let ?p = "path @ [a]"
  let ?rest = "concat (map (\<lambda>it. flatItem it ?p) body)"
  from Subproof.prems(4) have lt: "\<forall>g \<in> set ?rest. a < flNum g"
    and srt: "sorted_wrt (<) (map flNum ?rest)" by simp_all
  have sp: "sorted_wrt (<) ?p"
    using Subproof.prems(2,3) by (auto simp: sorted_wrt_append)
  from Subproof.prems(1) consider (asm) "fl = FL a fa FAssume ?p"
    | (body) it where "it \<in> set body" "fl \<in> set (flatItem it ?p)"
    by auto
  then show ?case
  proof cases
    case asm
    with sp show ?thesis by simp
  next
    case body
    have "map flNum (flatItem it ?p) \<in> set (map (\<lambda>it. map flNum (flatItem it ?p)) body)"
      using body(1) by simp
    with srt have "sorted_wrt (<) (map flNum (flatItem it ?p))"
      by (simp add: map_concat comp_def sorted_wrt_concat_part)
    moreover have "\<forall>x \<in> set ?p. \<forall>g \<in> set (flatItem it ?p). x < flNum g"
      using Subproof.prems(3) lt body(1) by fastforce
    ultimately show ?thesis using Subproof.IH [OF body(1) body(2) sp] by blast
  qed
qed auto

text \<open>A line's scope lists its enclosing assumptions in increasing order.\<close>

theorem flScope_sorted:
  assumes wf: "fitchWF F" and fl: "fl \<in> set (flatten F)"
  shows "sorted_wrt (<) (flScope fl)"
proof -
  from fl obtain it where it: "it \<in> set F" "fl \<in> set (flatItem it [])"
    by (auto simp: flatten_def)
  from wf have "sorted_wrt (<) (concat (map (\<lambda>it. map flNum (flatItem it [])) F))"
    by (simp add: fitchWF_def flatten_def map_concat comp_def)
  moreover from it(1)
  have "map flNum (flatItem it []) \<in> set (map (\<lambda>it. map flNum (flatItem it [])) F)" by simp
  ultimately have "sorted_wrt (<) (map flNum (flatItem it []))"
    by (rule sorted_wrt_concat_part)
  then show ?thesis using scope_sorted_item(1) [OF it(2)] by simp
qed

lemma sub_head_line:
  assumes "(s, p) \<in> set (subs F)"
  shows "FL (subAssumeLine s) (subAssumeForm s) FAssume (p @ [subAssumeLine s]) \<in> set (flatten F)"
proof -
  from subs_block_proof [OF assms] obtain as bs where "flatten F = as @ flatSub s p @ bs"
    by blast
  then show ?thesis by (simp add: flatSub_hd [of s p])
qed

lemma sub_head_le_last:
  assumes "fitchWF F" and "(s, p) \<in> set (subs F)"
  shows "subAssumeLine s \<le> subLastLine s"
  using subs_span [OF assms sub_head_line [OF assms(2)]] by simp

text \<open>A subproof's assumption is in a line's scope exactly when the line lies in
  the subproof.\<close>

lemma mem_scope_iff:
  assumes wf: "fitchWF F" and sp: "(s, p) \<in> set (subs F)" and fl: "fl \<in> set (flatten F)"
  shows "subAssumeLine s \<in> set (flScope fl)
           \<longleftrightarrow> subAssumeLine s \<le> flNum fl \<and> flNum fl \<le> subLastLine s"
proof -
  have "subAssumeLine s \<in> set (flScope fl) \<longleftrightarrow> is_prefix (p @ [subAssumeLine s]) (flScope fl)"
  proof
    assume "subAssumeLine s \<in> set (flScope fl)"
    from scope_mem_sub_proof [OF fl this] obtain s' q
      where sq: "(s', q) \<in> set (subs F)" and e: "subAssumeLine s' = subAssumeLine s"
        and in': "fl \<in> set (flatSub s' q)" by blast
    from subs_unique_proof [OF fitchWF_distinct [OF wf] sq sp e] in'
    show "is_prefix (p @ [subAssumeLine s]) (flScope fl)" by (auto dest: flatSub_scope)
  next
    assume "is_prefix (p @ [subAssumeLine s]) (flScope fl)"
    then show "subAssumeLine s \<in> set (flScope fl)" using is_prefix_set by fastforce
  qed
  with subs_span [OF wf sp fl] show ?thesis by simp
qed

section \<open>The boxes of an erasure are the discharged subproofs\<close>

lemma delta_rules: "map justification (\<delta> F) = map (\<lambda>fl. toLemmonRule (flRule fl)) (flatten F)"
  using arg_cong [where f = "map (\<lambda>t. snd (snd t))", OF delta_keys [of F]]
  by (simp add: stripDeps_def fkey_def comp_def)

lemma boxesOf_delta: "boxesOf (\<delta> F) = concat (map (\<lambda>fl. fCitedSubs (flRule fl)) (flatten F))"
proof -
  have "boxesOf (\<delta> F) = concat (map dischargePairs (map justification (\<delta> F)))"
    by (simp add: boxesOf_def comp_def)
  also have "\<dots> = concat (map (\<lambda>fl. fCitedSubs (flRule fl)) (flatten F))"
    by (simp only: delta_rules map_map comp_def dischargePairs_toLemmon)
  finally show ?thesis .
qed

lemma delta_box_sub:
  assumes wf: "fitchWF F" and h: "ac \<in> set (boxesOf (\<delta> F))"
  shows "\<exists>s p. (s, p) \<in> set (subs F) \<and> subAssumeLine s = fst ac \<and> subLastLine s = snd ac"
proof -
  from h obtain fl where fl: "fl \<in> set (flatten F)" and ac: "ac \<in> set (fCitedSubs (flRule fl))"
    by (auto simp: boxesOf_delta)
  from citationOK_subs [OF wf fl ac] have "(ac, flScope fl) \<in> set (subrefs F)" .
  then show ?thesis using subrefs_subs_proof [of "fst ac" "snd ac" "flScope fl" F] by auto
qed

lemma delta_sub_box:
  assumes "allDischarged F" and "(s, p) \<in> set (subs F)"
  shows "(subAssumeLine s, subLastLine s) \<in> set (boxesOf (\<delta> F))"
  using assms(1) subs_subrefs_proof [OF assms(2)]
  by (force simp: allDischarged_iff boxesOf_delta)

text \<open>All boxes opened at one line close at the same line.\<close>

lemma delta_box_close:
  assumes wf: "fitchWF F" and h: "ac \<in> set (boxesOf (\<delta> F))" and h': "ac' \<in> set (boxesOf (\<delta> F))"
      and e: "fst ac = fst ac'"
  shows "ac = ac'"
proof -
  from delta_box_sub [OF wf h] obtain s p where sp: "(s, p) \<in> set (subs F)"
    and sa: "subAssumeLine s = fst ac" and sc: "subLastLine s = snd ac" by blast
  from delta_box_sub [OF wf h'] obtain s' p' where sp': "(s', p') \<in> set (subs F)"
    and sa': "subAssumeLine s' = fst ac'" and sc': "subLastLine s' = snd ac'" by blast
  from subs_unique_proof [OF fitchWF_distinct [OF wf] sp sp'] sa sa' e have "s = s'" by simp
  with sa sc sa' sc' show ?thesis by (simp add: prod_eq_iff)
qed

lemma mem_delta:
  assumes "l \<in> set (\<delta> F)"
  shows "\<exists>fl \<in> set (flatten F). flNum fl = lineNumber l \<and> flFm fl = formula l
           \<and> toLemmonRule (flRule fl) = justification l"
proof -
  from assms have "(lineNumber l, formula l, justification l) \<in> set (stripDeps (\<delta> F))"
    by (force simp: stripDeps_def)
  then show ?thesis by (auto simp: delta_keys fkey_def)
qed

section \<open>Box paths of an erasure: each enclosing assumption, once per discharge\<close>

definition headCount :: "(nat \<times> nat) list \<Rightarrow> nat \<Rightarrow> nat" where
  "headCount B a = length (filter (\<lambda>ac. fst ac = a) B)"

text \<open>A scope with each assumption repeated once per box opened at it.\<close>

definition repScope :: "(nat \<times> nat) list \<Rightarrow> nat list \<Rightarrow> nat list" where
  "repScope B sc = concat (map (\<lambda>a. replicate (headCount B a) a) sc)"

lemma repScope_append: "repScope B (xs @ ys) = repScope B xs @ repScope B ys"
  by (simp add: repScope_def)

lemma mem_repScope: "x \<in> set (repScope B sc) \<Longrightarrow> x \<in> set sc"
  by (auto simp: repScope_def)

lemma repScope_sorted: "sorted_wrt (<) sc \<Longrightarrow> sorted (repScope B sc)"
  by (induction sc) (auto simp: repScope_def sorted_append)

lemma repScope_prefix: "is_prefix xs ys \<Longrightarrow> is_prefix (repScope B xs) (repScope B ys)"
  by (auto simp: repScope_append dest!: is_prefix_ex)

lemma count_repScope:
  "distinct sc \<Longrightarrow> count_list (repScope B sc) x = (if x \<in> set sc then headCount B x else 0)"
proof (induction sc)
  case (Cons a sc)
  have "count_list (replicate n a) x = (if a = x then n else 0)" for n
    by (induction n) auto
  with Cons show ?case by (auto simp: repScope_def)
qed (simp add: repScope_def)

lemma count_heads:
  assumes "\<forall>ac \<in> set B. fst ac = x \<longrightarrow> snd ac = cx"
  shows "count_list (map fst (filter (\<lambda>ac. fst ac \<le> n \<and> n \<le> snd ac) B)) x
           = (if x \<le> n \<and> n \<le> cx then headCount B x else 0)"
  using assms by (induction B) (auto simp: headCount_def)

text \<open>The boxes covering a line of \<open>\<delta> F\<close> are the subproofs enclosing it in \<open>F\<close>,
  each once per discharge.\<close>

theorem boxPath_delta:
  assumes wf: "fitchWF F" and fl: "fl \<in> set (flatten F)"
  shows "boxPath (\<delta> F) (flNum fl) = repScope (boxesOf (\<delta> F)) (flScope fl)"
proof -
  let ?B = "boxesOf (\<delta> F)"
  let ?xs = "map fst (filter (\<lambda>ac. fst ac \<le> flNum fl \<and> flNum fl \<le> snd ac) ?B)"
  have srt: "sorted_wrt (<) (flScope fl)" by (rule flScope_sorted [OF wf fl])
  then have dst: "distinct (flScope fl)" by (simp add: strict_sorted_iff)
  have "count_list ?xs x = count_list (repScope ?B (flScope fl)) x" for x
  proof (cases "\<exists>s p. (s, p) \<in> set (subs F) \<and> subAssumeLine s = x")
    case True
    then obtain s p where sp: "(s, p) \<in> set (subs F)" and sx: "subAssumeLine s = x" by blast
    have "\<forall>ac \<in> set ?B. fst ac = x \<longrightarrow> snd ac = subLastLine s"
    proof (intro ballI impI)
      fix ac assume ac: "ac \<in> set ?B" and ax: "fst ac = x"
      from delta_box_sub [OF wf ac] obtain s' p' where sp': "(s', p') \<in> set (subs F)"
        and sa': "subAssumeLine s' = fst ac" and sc': "subLastLine s' = snd ac" by blast
      from subs_unique_proof [OF fitchWF_distinct [OF wf] sp' sp] sa' ax sx have "s' = s" by simp
      with sc' show "snd ac = subLastLine s" by simp
    qed
    then show ?thesis
      using mem_scope_iff [OF wf sp fl] sx by (simp add: count_heads count_repScope [OF dst])
  next
    case False
    have vac: "\<forall>ac \<in> set ?B. fst ac = x \<longrightarrow> snd ac = 0"
      using delta_box_sub [OF wf] False by fastforce
    have "headCount ?B x = 0"
      using delta_box_sub [OF wf] False by (fastforce simp: headCount_def filter_empty_conv)
    then show ?thesis by (simp add: count_heads [OF vac] count_repScope [OF dst])
  qed
  then have ms: "mset ?xs = mset (repScope ?B (flScope fl))"
    by (simp only: multiset_eq_iff count_mset) simp
  show ?thesis
    unfolding boxPath_def by (rule properties_for_sort [OF ms [symmetric] repScope_sorted [OF srt]])
qed

section \<open>The seven checks pass on an erasure whose subproofs are all discharged\<close>

lemma sub_last_line:
  assumes "fitchWF F" and "(s, p) \<in> set (subs F)"
  shows "\<exists>f r. FL (subLastLine s) f r (p @ [subAssumeLine s]) \<in> set (flatten F)"
  using subrefs_lines [OF assms(1) subs_subrefs_proof [OF assms(2)]] by blast

lemma boxOrderError_delta:
  assumes wf: "fitchWF F"
  shows "boxOrderError (\<delta> F) = None"
proof -
  have "\<forall>ac \<in> set (boxesOf (\<delta> F)). \<not> snd ac < fst ac"
  proof
    fix ac assume "ac \<in> set (boxesOf (\<delta> F))"
    from delta_box_sub [OF wf this] obtain s p where "(s, p) \<in> set (subs F)"
      and "subAssumeLine s = fst ac" and "subLastLine s = snd ac" by blast
    with sub_head_le_last [OF wf] show "\<not> snd ac < fst ac" by fastforce
  qed
  then show ?thesis by (simp add: boxOrderError_def filter_False)
qed

lemma boxHeadError_delta:
  assumes wf: "fitchWF F"
  shows "boxHeadError (\<delta> F) = None"
proof -
  have "filter (\<lambda>x. fst (fst x) = fst (snd x) \<and> snd (fst x) \<noteq> snd (snd x))
          (List.product (boxesOf (\<delta> F)) (boxesOf (\<delta> F))) = []"
  proof (rule filter_False, rule ballI)
    fix x assume "x \<in> set (List.product (boxesOf (\<delta> F)) (boxesOf (\<delta> F)))"
    then have "fst x \<in> set (boxesOf (\<delta> F))" and "snd x \<in> set (boxesOf (\<delta> F))" by auto
    from delta_box_close [OF wf this]
    show "\<not> (fst (fst x) = fst (snd x) \<and> snd (fst x) \<noteq> snd (snd x))" by auto
  qed
  then show ?thesis by (simp add: boxHeadError_def)
qed

lemma nestingError_delta:
  assumes wf: "fitchWF F"
  shows "nestingError (\<delta> F) = None"
proof -
  have "\<not> overlapping ac b"
    if ac: "ac \<in> set (boxesOf (\<delta> F))" and b: "b \<in> set (boxesOf (\<delta> F))" for ac b
  proof
    assume ov: "overlapping ac b"
    from delta_box_sub [OF wf ac] obtain s p where sp: "(s, p) \<in> set (subs F)"
      and sa: "subAssumeLine s = fst ac" and sc: "subLastLine s = snd ac" by blast
    from delta_box_sub [OF wf b] obtain s' p' where sp': "(s', p') \<in> set (subs F)"
      and sa': "subAssumeLine s' = fst b" and sc': "subLastLine s' = snd b" by blast
    have pre: "is_prefix (p @ [subAssumeLine s]) (p' @ [subAssumeLine s'])"
      using subs_span [OF wf sp sub_head_line [OF sp']] ov sa sc sa'
      by (simp add: overlapping_def)
    from sub_last_line [OF wf sp'] obtain f r
      where "FL (subLastLine s') f r (p' @ [subAssumeLine s']) \<in> set (flatten F)" by blast
    from subs_span [OF wf sp this] pre have "subLastLine s' \<le> subLastLine s" by simp
    with ov sc sc' show False by (simp add: overlapping_def)
  qed
  then show ?thesis by (simp add: nestingError_def filter_False)
qed

text \<open>Lines that carry @{const FAssume} head subproofs.\<close>

lemma assume_line_sub:
  assumes wf: "fitchWF F" and fl: "fl \<in> set (flatten F)" and r: "flRule fl = FAssume"
  shows "\<exists>s p. (s, p) \<in> set (subs F) \<and> subAssumeLine s = flNum fl"
proof -
  from fl obtain it where it: "it \<in> set F" "fl \<in> set (flatItem it [])"
    by (auto simp: flatten_def)
  from wf it(1) have na: "noAssumeLinesItem it" by (auto simp: fitchWF_def list_all_iff)
  from it(2) r have "FL (flNum fl) (flFm fl) FAssume (flScope fl) \<in> set (flatItem it [])"
    by (metis fline.collapse)
  from flat_assume_scope(1) [OF this na] have "flNum fl \<in> set (flScope fl)" .
  from scope_mem_sub_proof [OF fl this] show ?thesis by blast
qed

lemma premiseError_delta:
  assumes wf: "fitchWF F" and hd: "allDischarged F"
  shows "premiseError (\<delta> F) = None"
proof -
  have "\<not> (justification l = Assumption \<and> lineNumber l \<notin> set (dischargedAssumps (\<delta> F))
           \<and> boxPath (\<delta> F) (lineNumber l) \<noteq> [])" if l: "l \<in> set (\<delta> F)" for l
  proof
    assume h: "justification l = Assumption \<and> lineNumber l \<notin> set (dischargedAssumps (\<delta> F))
                 \<and> boxPath (\<delta> F) (lineNumber l) \<noteq> []"
    from mem_delta [OF l] obtain fl where fl: "fl \<in> set (flatten F)"
      and num: "flNum fl = lineNumber l" and rule: "toLemmonRule (flRule fl) = justification l"
      by blast
    from rule h have "flRule fl = FPremise \<or> flRule fl = FAssume"
      by (simp add: toLemmonRule_Assumption)
    then show False
    proof
      assume "flRule fl = FPremise"
      with wf fl have "flScope fl = []" by (auto simp: fitchWF_def list_all_iff)
      with boxPath_delta [OF wf fl] num h show False by (simp add: repScope_def)
    next
      assume "flRule fl = FAssume"
      from assume_line_sub [OF wf fl this] obtain s p
        where sp: "(s, p) \<in> set (subs F)" and sa: "subAssumeLine s = flNum fl" by blast
      from delta_sub_box [OF hd sp] sa num
      have "lineNumber l \<in> set (dischargedAssumps (\<delta> F))"
        by (force simp: dischargedAssumps_def)
      with h show False by simp
    qed
  qed
  then show ?thesis by (simp add: premiseError_def filter_False)
qed

lemma scopeError_delta:
  assumes wf: "fitchWF F"
  shows "scopeError (\<delta> F) = None"
proof -
  have "is_prefix (boxPath (\<delta> F) m) (boxPath (\<delta> F) (lineNumber l))"
    if l: "l \<in> set (\<delta> F)" and m: "m \<in> set (fCitedLines (toFitchRule (justification l)))"
    for l m
  proof -
    from mem_delta [OF l] obtain fl where fl: "fl \<in> set (flatten F)"
      and num: "flNum fl = lineNumber l" and rule: "toLemmonRule (flRule fl) = justification l"
      by blast
    show ?thesis
    proof (cases "flRule fl = FAssume")
      case True
      with rule m show ?thesis by auto
    next
      case False
      with rule have "toFitchRule (justification l) = flRule fl" by (metis toFitch_toLemmon)
      with m have "m \<in> set (fCitedLines (flRule fl))" by simp
      from proposition_20(2) [OF wf fl this] obtain fl'
        where f': "findFL (flatten F) m = Some fl'" and pre: "is_prefix (flScope fl') (flScope fl)"
        by blast
      from findFL_Some [OF f'] have m': "flNum fl' = m" and fl': "fl' \<in> set (flatten F)"
        by simp_all
      from boxPath_delta [OF wf fl] boxPath_delta [OF wf fl'] num m' repScope_prefix [OF pre]
      show ?thesis by simp
    qed
  qed
  then have "badCitations (\<delta> F) = []" by (auto simp: badCitations_def filter_empty_conv)
  then show ?thesis by (simp add: scopeError_def)
qed

lemma subScopeError_delta:
  assumes wf: "fitchWF F"
  shows "subScopeError (\<delta> F) = None"
proof -
  let ?B = "boxesOf (\<delta> F)"
  have "boxPath (\<delta> F) (lineNumber l) = subLevel (\<delta> F) ac"
    if l: "l \<in> set (\<delta> F)" and ac: "ac \<in> set (dischargePairs (justification l))" for l ac
  proof -
    from mem_delta [OF l] obtain fl where fl: "fl \<in> set (flatten F)"
      and num: "flNum fl = lineNumber l" and rule: "toLemmonRule (flRule fl) = justification l"
      by blast
    from ac rule have "ac \<in> set (fCitedSubs (flRule fl))" by (metis dischargePairs_toLemmon)
    from citationOK_subs [OF wf fl this] obtain s
      where sp: "(s, flScope fl) \<in> set (subs F)" and sa: "subAssumeLine s = fst ac"
      using subrefs_subs_proof [of "fst ac" "snd ac" "flScope fl" F] by auto
    let ?a = "fst ac"
    have hh: "FL ?a (subAssumeForm s) FAssume (flScope fl @ [?a]) \<in> set (flatten F)"
      using sub_head_line [OF sp] sa by simp
    from flScope_sorted [OF wf hh] have "?a \<notin> set (flScope fl)"
      by (auto simp: sorted_wrt_append)
    then have na: "?a \<notin> set (repScope ?B (flScope fl))" by (auto dest: mem_repScope)
    have "removeAll ?a (replicate n ?a) = []" for n by (induction n) auto
    moreover have "boxPath (\<delta> F) ?a = repScope ?B (flScope fl) @ replicate (headCount ?B ?a) ?a"
      using boxPath_delta [OF wf hh] by (simp add: repScope_append repScope_def)
    ultimately have "subLevel (\<delta> F) ac = repScope ?B (flScope fl)"
      using na by (simp add: subLevel_def)
    with boxPath_delta [OF wf fl] num show ?thesis by simp
  qed
  then have "badSubCitations (\<delta> F) = []"
    by (auto simp: badSubCitations_def filter_empty_conv)
  then show ?thesis by (simp add: subScopeError_def)
qed

lemma isPremiseLine_delta:
  assumes wf: "fitchWF F" and hd: "allDischarged F" and fl: "fl \<in> set (flatten F)"
      and num: "flNum fl = lineNumber l" and rule: "toLemmonRule (flRule fl) = justification l"
  shows "isPremiseLine (\<delta> F) l \<longleftrightarrow> flRule fl = FPremise"
proof (cases "flRule fl = FPremise \<or> flRule fl = FAssume")
  case True
  then show ?thesis
  proof
    assume p: "flRule fl = FPremise"
    have "lineNumber l \<notin> set (dischargedAssumps (\<delta> F))"
    proof
      assume "lineNumber l \<in> set (dischargedAssumps (\<delta> F))"
      then obtain ac where ac: "ac \<in> set (boxesOf (\<delta> F))" "fst ac = lineNumber l"
        by (auto simp: dischargedAssumps_def)
      from delta_box_sub [OF wf ac(1)] obtain s p
        where sp: "(s, p) \<in> set (subs F)" and sa: "subAssumeLine s = fst ac" by blast
      from flatten_eq_of_num [OF wf sub_head_line [OF sp] fl] sa ac(2) num
      have "FL (subAssumeLine s) (subAssumeForm s) FAssume (p @ [subAssumeLine s]) = fl" by simp
      with p show False by auto
    qed
    with p rule show ?thesis by (auto simp: isPremiseLine_def)
  next
    assume a: "flRule fl = FAssume"
    from assume_line_sub [OF wf fl a] obtain s p
      where sp: "(s, p) \<in> set (subs F)" and sa: "subAssumeLine s = flNum fl" by blast
    from delta_sub_box [OF hd sp] sa num have "lineNumber l \<in> set (dischargedAssumps (\<delta> F))"
      by (force simp: dischargedAssumps_def)
    with a show ?thesis by (simp add: isPremiseLine_def)
  qed
next
  case False
  with rule have "justification l \<noteq> Assumption" by (auto simp: toLemmonRule_Assumption)
  with False show ?thesis by (simp add: isPremiseLine_def)
qed

lemma dropWhile_filter_nil:
  "filter p (dropWhile p xs) = [] \<longleftrightarrow> list_all Not (dropWhile id (map p xs))"
  by (induction xs) (auto simp: filter_empty_conv list_all_iff)

lemma premiseOrderError_delta:
  assumes wf: "fitchWF F" and hd: "allDischarged F"
  shows "premiseOrderError (\<delta> F) = None"
proof -
  have len: "length (\<delta> F) = length (flatten F)"
    using arg_cong [where f = length, OF delta_keys [of F]] by (simp add: stripDeps_def)
  have hmap: "map (isPremiseLine (\<delta> F)) (\<delta> F) = map (\<lambda>fl. flRule fl = FPremise) (flatten F)"
  proof (rule nth_equalityI)
    show "length (map (isPremiseLine (\<delta> F)) (\<delta> F))
            = length (map (\<lambda>fl. flRule fl = FPremise) (flatten F))"
      using len by simp
  next
    fix i assume "i < length (map (isPremiseLine (\<delta> F)) (\<delta> F))"
    then have i: "i < length (\<delta> F)" "i < length (flatten F)" using len by simp_all
    from arg_cong [where f = "\<lambda>xs. xs ! i", OF delta_keys [of F]] i
    have "flNum (flatten F ! i) = lineNumber (\<delta> F ! i)"
      and "toLemmonRule (flRule (flatten F ! i)) = justification (\<delta> F ! i)"
      by (simp_all add: stripDeps_def fkey_def)
    with isPremiseLine_delta [OF wf hd nth_mem [OF i(2)]] i
    show "map (isPremiseLine (\<delta> F)) (\<delta> F) ! i = map (\<lambda>fl. flRule fl = FPremise) (flatten F) ! i"
      by simp
  qed
  from wf have "list_all (\<lambda>fl. \<not> flRule fl = FPremise)
                  (dropWhile (\<lambda>fl. flRule fl = FPremise) (flatten F))"
    by (simp add: fitchWF_def premisesFirst_def)
  with hmap have "filter (isPremiseLine (\<delta> F)) (dropWhile (isPremiseLine (\<delta> F)) (\<delta> F)) = []"
    by (simp add: dropWhile_filter_nil dropWhile_map list.pred_map comp_def)
  then show ?thesis by (simp add: premiseOrderError_def Let_def)
qed

section \<open>The direct translation rebuilds the proof\<close>

lemma takeWhile_append_of_all:
  "\<forall>x \<in> set A. p x \<Longrightarrow> \<forall>x \<in> set B. \<not> p x \<Longrightarrow> takeWhile p (A @ B) = A"
  by (cases B) simp_all

lemma dropWhile_append_of_all:
  "\<forall>x \<in> set A. p x \<Longrightarrow> \<forall>x \<in> set B. \<not> p x \<Longrightarrow> dropWhile p (A @ B) = B"
  by (cases B) simp_all

lemma pkey_mem:
  assumes "stripDeps ls = map fkey fls" and "l \<in> set ls"
  shows "\<exists>fl \<in> set fls. flNum fl = lineNumber l"
proof -
  from assms(2) have "(lineNumber l, formula l, justification l) \<in> set (stripDeps ls)"
    by (force simp: stripDeps_def)
  with assms(1) show ?thesis by (auto simp: fkey_def)
qed

lemma fkey_mem:
  assumes "stripDeps ls = map fkey fls" and "fl \<in> set fls"
  shows "\<exists>l \<in> set ls. lineNumber l = flNum fl"
proof -
  from assms(2) have "fkey fl \<in> set (map fkey fls)" by simp
  with assms(1) [symmetric] show ?thesis by (auto simp: fkey_def stripDeps_def)
qed

text \<open>A list of items is rebuilt from its lines when each item is rebuilt from its
  own lines in front of any later lines.\<close>

lemma build_items_of_items:
  assumes IH: "\<And>it ls rest. it \<in> set its \<Longrightarrow>
                 set (subsItem it path) \<subseteq> set (subs F) \<Longrightarrow>
                 set (flatItem it path) \<subseteq> set (flatten F) \<Longrightarrow>
                 noAssumeLinesItem it \<Longrightarrow> lastIsLineItem it \<Longrightarrow>
                 sorted_wrt (<) (map flNum (flatItem it path)) \<Longrightarrow>
                 stripDeps ls = map fkey (flatItem it path) \<Longrightarrow>
                 \<forall>l \<in> set ls. \<forall>l' \<in> set rest. lineNumber l < lineNumber l' \<Longrightarrow>
                 buildItems B (ls @ rest) = it # buildItems B rest"
      and "set (concat (map (\<lambda>it. subsItem it path) its)) \<subseteq> set (subs F)"
      and "set (bflat its path) \<subseteq> set (flatten F)"
      and "list_all noAssumeLinesItem its" and "list_all lastIsLineItem its"
      and "sorted_wrt (<) (map flNum (bflat its path))"
      and "stripDeps ls = map fkey (bflat its path)"
  shows "buildItems B ls = its"
  using assms
proof (induction its arbitrary: ls)
  case Nil
  then show ?case by (simp add: stripDeps_def)
next
  case (Cons it its)
  from Cons.prems(7) obtain ls1 ls2 where ls: "ls = ls1 @ ls2"
    and k1: "stripDeps ls1 = map fkey (flatItem it path)"
    and k2: "stripDeps ls2 = map fkey (bflat its path)"
    by (auto simp: stripDeps_def map_eq_append_conv)
  have lt: "\<forall>l \<in> set ls1. \<forall>l' \<in> set ls2. lineNumber l < lineNumber l'"
  proof (intro ballI)
    fix l l' assume l: "l \<in> set ls1" and l': "l' \<in> set ls2"
    from pkey_mem [OF k1 l] obtain g where g: "g \<in> set (flatItem it path)" "flNum g = lineNumber l"
      by blast
    from pkey_mem [OF k2 l'] obtain g' where g': "g' \<in> set (bflat its path)" "flNum g' = lineNumber l'"
      by blast
    from Cons.prems(6) g(1) g'(1) have "flNum g < flNum g'"
      by (auto simp: sorted_wrt_append simp del: flNum_flatItem)
    with g(2) g'(2) show "lineNumber l < lineNumber l'" by simp
  qed
  have "buildItems B ls = it # buildItems B ls2"
    unfolding ls by (rule Cons.prems(1))
      (use Cons.prems k1 lt in \<open>auto simp: sorted_wrt_append simp del: flNum_flatItem\<close>)
  moreover have "buildItems B ls2 = its"
    by (rule Cons.IH) (use Cons.prems k2 in \<open>auto simp: sorted_wrt_append simp del: flNum_flatItem\<close>)
  ultimately show ?case by simp
qed

lemma build_item:
  assumes wf: "fitchWF F" and hd: "allDischarged F"
  shows "set (subsItem it path) \<subseteq> set (subs F) \<Longrightarrow> set (flatItem it path) \<subseteq> set (flatten F) \<Longrightarrow>
         noAssumeLinesItem it \<Longrightarrow> lastIsLineItem it \<Longrightarrow>
         sorted_wrt (<) (map flNum (flatItem it path)) \<Longrightarrow>
         stripDeps ls = map fkey (flatItem it path) \<Longrightarrow>
         \<forall>l \<in> set ls. \<forall>l' \<in> set rest. lineNumber l < lineNumber l' \<Longrightarrow>
         buildItems (boxesOf (\<delta> F)) (ls @ rest) = it # buildItems (boxesOf (\<delta> F)) rest"
    and "set (subsSub s path) \<subseteq> set (subs F) \<Longrightarrow> set (flatSub s path) \<subseteq> set (flatten F) \<Longrightarrow>
         noAssumeLinesSub s \<Longrightarrow> lastIsLineSub s \<Longrightarrow>
         sorted_wrt (<) (map flNum (flatSub s path)) \<Longrightarrow>
         stripDeps ls = map fkey (flatSub s path) \<Longrightarrow>
         \<forall>l \<in> set ls. \<forall>l' \<in> set rest. lineNumber l < lineNumber l' \<Longrightarrow>
         buildItems (boxesOf (\<delta> F)) (ls @ rest) = FSub s # buildItems (boxesOf (\<delta> F)) rest"
proof (induction it and s arbitrary: path ls rest and path ls rest)
  case (FLine n f r)
  let ?B = "boxesOf (\<delta> F)"
  from FLine.prems(6) obtain l where ls: "ls = [l]" and n: "lineNumber l = n"
    and f: "formula l = f" and j: "justification l = toLemmonRule r"
    by (cases ls) (auto simp: stripDeps_def fkey_def)
  from FLine.prems(3) have r: "r \<noteq> FAssume" by simp
  have "\<not> (\<exists>ac. ac \<in> set ?B \<and> fst ac = lineNumber l)"
  proof
    assume "\<exists>ac. ac \<in> set ?B \<and> fst ac = lineNumber l"
    then obtain ac where ac: "ac \<in> set ?B" "fst ac = lineNumber l" by blast
    from delta_box_sub [OF wf ac(1)] obtain s p
      where sp: "(s, p) \<in> set (subs F)" and sa: "subAssumeLine s = fst ac" by blast
    have "FL n f r path \<in> set (flatten F)" using FLine.prems(2) by simp
    from flatten_eq_of_num [OF wf sub_head_line [OF sp] this] sa ac(2) n
    have "FL (subAssumeLine s) (subAssumeForm s) FAssume (p @ [subAssumeLine s]) = FL n f r path"
      by simp
    with r show False by simp
  qed
  then have "find (\<lambda>ac. fst ac = lineNumber l) ?B = None" by (simp add: find_None_iff)
  with ls n f j r show ?case by (simp add: toFitch_toLemmon)
next
  case (FSub s)
  show ?case by (rule FSub.IH [of path]) (use FSub.prems in simp_all)
next
  case (Subproof a fa body)
  let ?B = "boxesOf (\<delta> F)" and ?s = "Subproof a fa body" and ?p = "path @ [a]"
  let ?c = "subLastLine ?s"
  from Subproof.prems(6) obtain l ls' where ls: "ls = l # ls'" and la: "lineNumber l = a"
    and lf: "formula l = fa" and keys: "stripDeps ls' = map fkey (bflat body ?p)"
    by (cases ls) (auto simp: stripDeps_def fkey_def bflat_def)
  have sp: "(?s, path) \<in> set (subs F)" using Subproof.prems(1) by simp
  have box: "(a, ?c) \<in> set ?B" using delta_sub_box [OF hd sp] by simp
  then obtain ac where fnd: "find (\<lambda>ac. fst ac = lineNumber l) ?B = Some ac"
    using la by (cases "find (\<lambda>ac. fst ac = lineNumber l) ?B") (auto simp: find_None_iff)
  from LF_Positional.find_Some_mem [OF fnd] la have ac: "ac \<in> set ?B" "fst ac = a" by simp_all
  from delta_box_close [OF wf ac(1) box] ac(2) have acc: "ac = (a, ?c)" by simp
  have inside: "\<forall>x \<in> set ls'. lineNumber x \<le> ?c"
  proof
    fix x assume x: "x \<in> set ls'"
    from pkey_mem [OF keys x] obtain g where g: "g \<in> set (bflat body ?p)" "flNum g = lineNumber x"
      by blast
    from g(1) Subproof.prems(2) have gF: "g \<in> set (flatten F)" by (auto simp: bflat_def)
    from g(1) obtain it where it: "it \<in> set body" "g \<in> set (flatItem it ?p)"
      by (auto simp: bflat_def)
    from flat_scope_prefix(1) [OF it(2)] have "is_prefix ?p (flScope g)" .
    with subs_span [OF wf sp gF] g(2) show "lineNumber x \<le> ?c" by simp
  qed
  have outside: "\<forall>x \<in> set rest. \<not> lineNumber x \<le> ?c"
  proof
    fix x assume x: "x \<in> set rest"
    from subLastLine_last [OF Subproof.prems(4), of path] obtain f0 r0
      where "last (flatSub ?s path) = FL ?c f0 r0 ?p" by blast
    then have "FL ?c f0 r0 ?p \<in> set (flatSub ?s path)"
      using last_in_set [of "flatSub ?s path"] by simp
    from fkey_mem [OF Subproof.prems(6) this] obtain l0 where "l0 \<in> set ls" "lineNumber l0 = ?c"
      by auto
    with Subproof.prems(7) x show "\<not> lineNumber x \<le> ?c" by fastforce
  qed
  have body: "buildItems ?B ls' = body"
  proof (rule build_items_of_items [where its = body and path = ?p])
    show "buildItems ?B (ls @ rest) = it # buildItems ?B rest"
      if "it \<in> set body" "set (subsItem it ?p) \<subseteq> set (subs F)"
        "set (flatItem it ?p) \<subseteq> set (flatten F)" "noAssumeLinesItem it" "lastIsLineItem it"
        "sorted_wrt (<) (map flNum (flatItem it ?p))" "stripDeps ls = map fkey (flatItem it ?p)"
        "\<forall>l \<in> set ls. \<forall>l' \<in> set rest. lineNumber l < lineNumber l'"
      for it ls rest
      using Subproof.IH that by blast
  qed (use Subproof.prems keys in \<open>auto simp: bflat_def\<close>)
  have "buildItems ?B (ls @ rest)
          = FSub (Subproof a fa (buildItems ?B (takeWhile (\<lambda>l'. lineNumber l' \<le> ?c) (ls' @ rest))))
              # buildItems ?B (dropWhile (\<lambda>l'. lineNumber l' \<le> ?c) (ls' @ rest))"
    using fnd acc ls la lf by simp
  also have "\<dots> = FSub ?s # buildItems ?B rest"
    using takeWhile_append_of_all [OF inside outside] dropWhile_append_of_all [OF inside outside]
      body by simp
  finally show ?case .
qed

lemma build_items:
  assumes wf: "fitchWF F" and hd: "allDischarged F"
      and "set (concat (map (\<lambda>it. subsItem it path) its)) \<subseteq> set (subs F)"
      and "set (bflat its path) \<subseteq> set (flatten F)"
      and "list_all noAssumeLinesItem its" and "list_all lastIsLineItem its"
      and "sorted_wrt (<) (map flNum (bflat its path))"
      and "stripDeps ls = map fkey (bflat its path)"
  shows "buildItems (boxesOf (\<delta> F)) ls = its"
proof (rule build_items_of_items [where its = its and path = path])
  show "buildItems (boxesOf (\<delta> F)) (ls @ rest) = it # buildItems (boxesOf (\<delta> F)) rest"
    if "it \<in> set its" "set (subsItem it path) \<subseteq> set (subs F)"
      "set (flatItem it path) \<subseteq> set (flatten F)" "noAssumeLinesItem it" "lastIsLineItem it"
      "sorted_wrt (<) (map flNum (flatItem it path))" "stripDeps ls = map fkey (flatItem it path)"
      "\<forall>l \<in> set ls. \<forall>l' \<in> set rest. lineNumber l < lineNumber l'"
    for it ls rest
    using build_item(1) [OF wf hd] that(2-) by blast
qed (use assms in simp_all)

theorem buildItems_delta:
  assumes wf: "fitchWF F" and hd: "allDischarged F"
  shows "buildItems (boxesOf (\<delta> F)) (\<delta> F) = F"
  using wf by (intro build_items [OF wf hd, where path = "[]"])
    (simp_all add: subs_def flatten_bflat [symmetric] fitchWF_def delta_keys)

text \<open>Round trip from Fitch: the direct translation recovers, from its erasure, a
  well-formed Fitch proof whose every subproof is discharged.\<close>

theorem direct_delta:
  assumes wf: "fitchWF F" and hd: "allDischarged F" and corr: "lemmonCorrect (\<delta> F)"
  shows "lemmonToFitchDirect (\<delta> F) = Inr F"
  by (simp add: lemmonToFitchDirect_def corr boxOrderError_delta [OF wf]
      boxHeadError_delta [OF wf] nestingError_delta [OF wf] premiseError_delta [OF wf hd]
      scopeError_delta [OF wf] subScopeError_delta [OF wf] premiseOrderError_delta [OF wf hd]
      buildItems_delta [OF wf hd])

section \<open>The tree route also discharges every subproof it opens\<close>

text \<open>The subproofs of an item, as citations name them.\<close>

primrec boxPairsItem :: "fitch_item \<Rightarrow> subref list"
    and boxPairsSub :: "subproof \<Rightarrow> subref list" where
  "boxPairsItem (FLine _ _ _) = []"
| "boxPairsItem (FSub s) = boxPairsSub s"
| "boxPairsSub (Subproof a fa body) =
     (a, subLastLine (Subproof a fa body)) # concat (map boxPairsItem body)"

text \<open>The subproofs an item's lines cite.\<close>

primrec dischItem :: "fitch_item \<Rightarrow> subref list"
    and dischSub :: "subproof \<Rightarrow> subref list" where
  "dischItem (FLine _ _ r) = fCitedSubs r"
| "dischItem (FSub s) = dischSub s"
| "dischSub (Subproof _ _ body) = concat (map dischItem body)"

lemma subrefsItem_fst:
  "map fst (subrefsItem it path) = boxPairsItem it"
  "map fst (subrefsSub s path) = boxPairsSub s"
  by (induction it and s arbitrary: path and path) (simp_all add: map_concat cong: map_cong)

lemma concat_concat: "concat (concat xss) = concat (map concat xss)"
  by (induction xss) simp_all

lemma flatItem_cited:
  "concat (map (\<lambda>fl. fCitedSubs (flRule fl)) (flatItem it path)) = dischItem it"
  "concat (map (\<lambda>fl. fCitedSubs (flRule fl)) (flatSub s path)) = dischSub s"
  by (induction it and s arbitrary: path and path)
    (simp_all add: map_concat concat_concat comp_def cong: map_cong)

text \<open>Every subproof is cited by some line.\<close>

definition closedItems :: "fitch_item list \<Rightarrow> bool" where
  "closedItems its \<longleftrightarrow> set (concat (map boxPairsItem its)) \<subseteq> set (concat (map dischItem its))"

lemma allDischarged_closed: "allDischarged F \<longleftrightarrow> closedItems F"
proof -
  have "concat (map boxPairsItem F) = map fst (subrefs F)"
    by (simp add: subrefs_def map_concat comp_def subrefsItem_fst(1))
  moreover have "concat (map dischItem F) = concat (map (\<lambda>fl. fCitedSubs (flRule fl)) (flatten F))"
    by (simp add: flatten_def map_concat concat_concat comp_def flatItem_cited(1))
  ultimately show ?thesis by (simp add: allDischarged_iff closedItems_def image_subset_iff)
qed

lemma closed_append: "closedItems A \<Longrightarrow> closedItems B \<Longrightarrow> closedItems (A @ B)"
  by (auto simp: closedItems_def)

lemma closed_line: "closedItems [FLine n f r]"
  by (simp add: closedItems_def)

lemma closed_nil: "closedItems []"
  by (simp add: closedItems_def)

lemma closed_closeSub: "closedItems b \<Longrightarrow> closedItems (fst (closeSub a psi b c nxt))"
  by (simp add: closeSub_def closed_append closed_line)

text \<open>A subproof closed by @{const closeSub}, followed by a line citing it.\<close>

lemma closed_sub_cited:
  assumes "closedItems b"
      and "(a, fst (snd (closeSub a psi b c nxt))) \<in> set (concat (map dischItem rest))"
  shows "set (boxPairsItem (FSub (Subproof a fa (fst (closeSub a psi b c nxt)))))
           \<subseteq> set (dischItem (FSub (Subproof a fa (fst (closeSub a psi b c nxt))))
                    @ concat (map dischItem rest))"
  using assms(2) closed_closeSub [OF assms(1), of a psi c nxt]
  by (auto simp: closedItems_def subLastLine_closeSub)

lemma closeSub_tuple:
  assumes "closeSub a psi b c nxt = (b', l, n')" and "closedItems b"
  shows "closedItems b' \<and> (\<forall>fa. subLastLine (Subproof a fa b') = l)"
  using closed_closeSub [OF assms(2), of a psi c nxt] subLastLine_closeSub [of a _ psi b c nxt]
    assms(1)
  by simp

lemma closed_sub:
  assumes "closedItems b" and "closedItems rest"
      and "(a, subLastLine (Subproof a fa b)) \<in> set (concat (map dischItem rest))"
  shows "closedItems (FSub (Subproof a fa b) # rest)"
  using assms by (auto simp: closedItems_def)

lemma emit_closed: "closedItems (fst (emit base G nx cnt d))"
proof (induction base G nx cnt d rule: emit.induct)
  case 3
  show ?case using "3.IH"(1) "3.IH"(2) [OF refl prod.collapse prod.collapse prod.collapse]
    by (simp add: Let_def split_def closed_append closed_line)
next
  case 4
  show ?case using closed_closeSub [OF "4.IH"]
    by (simp add: Let_def split_def closed_sub closed_line subLastLine_closeSub)
next
  case 5
  show ?case using closed_closeSub [OF "5.IH"]
    by (simp add: Let_def split_def closed_sub closed_line subLastLine_closeSub)
next
  case 7
  show ?case using "7.IH"(1) "7.IH"(2) [OF refl prod.collapse prod.collapse prod.collapse]
    by (simp add: Let_def split_def closed_append closed_line)
next
  case 8
  show ?case using "8.IH"(1) "8.IH"(2) [OF refl prod.collapse prod.collapse prod.collapse]
    by (simp add: Let_def split_def closed_append closed_line)
next
  case 13
  show ?case
    using "13.IH"(1)
      closed_closeSub [OF "13.IH"(2) [OF refl prod.collapse prod.collapse prod.collapse]]
      closed_closeSub [OF "13.IH"(3) [OF refl prod.collapse prod.collapse prod.collapse
        refl prod.collapse prod.collapse prod.collapse refl prod.collapse prod.collapse]]
    by (simp add: Let_def split_def closed_append closed_sub closed_line subLastLine_closeSub)
next
  case 14
  show ?case using "14.IH"(1) "14.IH"(2) [OF refl prod.collapse prod.collapse prod.collapse]
    by (simp add: Let_def split_def closed_append closed_line)
next
  case 20
  show ?case
    using "20.IH"(1)
      closed_closeSub [OF "20.IH"(2) [OF refl prod.collapse prod.collapse prod.collapse refl]]
    by (simp add: Let_def split_def closed_append closed_sub closed_line subLastLine_closeSub)
next
  case 22
  show ?case using "22.IH"(1) "22.IH"(2) [OF refl prod.collapse prod.collapse prod.collapse]
    by (simp add: Let_def split_def closed_append closed_line)
qed (simp_all add: Let_def split_def closed_append closed_line closed_nil)

lemma premLines_closed: "closedItems (premLines G)"
  by (simp add: closedItems_def premLines_def comp_def)

theorem derivationToFitch_allDischarged: "allDischarged (derivationToFitch d)"
  unfolding allDischarged_closed derivationToFitch_def
  by (simp add: Let_def split_def closed_append premLines_closed emit_closed)

section \<open>The two maps are mutually inverse on the normal forms\<close>

lemma viaTree_route:
  assumes "viaTree P = Inr (r, F)"
  shows "r = ViaTree \<and> (\<exists>d. toDerivation P = Inr d \<and> F = derivationToFitch d)"
  using assms by (auto simp: viaTree_def split: sum.splits)

text \<open>Whatever route the checked translation takes, its output is correct and
  discharges every subproof.\<close>

theorem checked_output:
  assumes h: "lemmonToFitchChecked P = Inr (r, F)"
  shows "lemmonCorrect P \<and> fitchCorrect F \<and> allDischarged F"
proof -
  have tree: "lemmonCorrect P \<and> fitchCorrect F \<and> allDischarged F" if v: "viaTree P = Inr (r, F)"
  proof -
    from viaTree_route [OF v] obtain d
      where d: "toDerivation P = Inr d" and F: "F = derivationToFitch d" by blast
    from d have ne: "P \<noteq> []" and corr: "lemmonCorrect P"
      by (auto simp: toDerivation_def split: if_splits)
    from conjecture_26 [OF corr ne] d F have "fitchCorrect F" by auto
    with corr F show ?thesis by (simp add: derivationToFitch_allDischarged)
  qed
  show ?thesis
  proof (cases "lemmonToFitchDirect P")
    case (Inl e)
    with h tree show ?thesis by (simp add: lemmonToFitchChecked_def)
  next
    case (Inr F')
    show ?thesis
    proof (cases "fitchCorrect F'")
      case True
      with h Inr have "F = F'" by (simp add: lemmonToFitchChecked_def)
      moreover from Inr have "lemmonCorrect P"
        by (auto simp: lemmonToFitchDirect_def split: option.splits if_splits)
      ultimately show ?thesis using True direct_allDischarged [OF Inr] by simp
    next
      case False
      with h Inr tree show ?thesis by (simp add: lemmonToFitchChecked_def)
    qed
  qed
qed

text \<open>The inverse theorem: the checked translation takes its direct route from \<open>P\<close>
  to \<open>F\<close> exactly when \<open>F\<close> is a correct Fitch proof whose every subproof is
  discharged and \<open>P\<close> is its erasure.\<close>

theorem checked_direct_iff:
  "lemmonToFitchChecked P = Inr (Direct, F) \<longleftrightarrow> fitchCorrect F \<and> allDischarged F \<and> \<delta> F = P"
proof
  assume h: "lemmonToFitchChecked P = Inr (Direct, F)"
  show "fitchCorrect F \<and> allDischarged F \<and> \<delta> F = P"
  proof (cases "lemmonToFitchDirect P")
    case (Inl e)
    with h viaTree_route [of P Direct F] show ?thesis by (simp add: lemmonToFitchChecked_def)
  next
    case (Inr F')
    show ?thesis
    proof (cases "fitchCorrect F'")
      case True
      with h Inr have "F = F'" by (simp add: lemmonToFitchChecked_def)
      with True Inr show ?thesis by (simp add: direct_allDischarged delta_direct)
    next
      case False
      with h Inr viaTree_route [of P Direct F] show ?thesis
        by (simp add: lemmonToFitchChecked_def)
    qed
  qed
next
  assume "fitchCorrect F \<and> allDischarged F \<and> \<delta> F = P"
  then have hc: "fitchCorrect F" and hd: "allDischarged F" and e: "\<delta> F = P" by simp_all
  from hc have "fitchWF F" by (simp add: fitchCorrect_def)
  from direct_delta [OF this hd theorem_4_forward [OF hc]] hc e
  show "lemmonToFitchChecked P = Inr (Direct, F)" by (simp add: lemmonToFitchChecked_def)
qed

text \<open>The checked translation inverts \<open>\<delta>\<close> on correct Fitch proofs whose every
  subproof is discharged.\<close>

theorem checked_delta:
  assumes "fitchCorrect F" and "allDischarged F"
  shows "lemmonToFitchChecked (\<delta> F) = Inr (Direct, F)"
  using assms checked_direct_iff by blast

text \<open>\<open>\<delta>\<close> inverts the checked translation wherever it takes the direct route.\<close>

theorem delta_checked:
  assumes "lemmonToFitchChecked P = Inr (Direct, F)"
  shows "\<delta> F = P"
  using assms checked_direct_iff by blast

text \<open>The pseudo-inverse law: translating, erasing, and translating again gives the
  first translation, now by the direct route.\<close>

theorem checked_delta_checked:
  assumes "lemmonToFitchChecked P = Inr (r, F)"
  shows "lemmonToFitchChecked (\<delta> F) = Inr (Direct, F)"
  using checked_output [OF assms] checked_delta by blast

text \<open>A Lemmon proof is a direct source exactly when erasing its translation gives it
  back.\<close>

theorem direct_iff_fixed:
  assumes h: "lemmonToFitchChecked P = Inr (r, F)"
  shows "r = Direct \<longleftrightarrow> \<delta> F = P"
proof
  assume "r = Direct"
  with h show "\<delta> F = P" by (simp add: delta_checked)
next
  assume "\<delta> F = P"
  with checked_delta_checked [OF h] h show "r = Direct" by simp
qed

text \<open>A correct Fitch proof is a translation exactly when every subproof is
  discharged.\<close>

theorem fixed_iff_discharged:
  assumes hc: "fitchCorrect F" and h: "lemmonToFitchChecked (\<delta> F) = Inr (r, F')"
  shows "F' = F \<longleftrightarrow> allDischarged F"
proof
  assume "F' = F"
  with checked_output [OF h] show "allDischarged F" by simp
next
  assume "allDischarged F"
  with checked_delta [OF hc this] h show "F' = F" by simp
qed

section \<open>Two retractions\<close>

lemma delta_ne_nil:
  assumes "F \<noteq> []"
  shows "\<delta> F \<noteq> []"
proof
  assume "\<delta> F = []"
  with delta_keys [of F] have "flatten F = []" by (simp add: stripDeps_def)
  with assms show False by (cases F) (simp_all add: flatten_def)
qed

text \<open>Erasing, then translating, is a retraction of the nonempty correct Fitch proofs
  onto those whose every subproof is discharged: it is defined on each, its value is
  such a proof and is fixed, and it fixes every such proof.\<close>

theorem normalise_retraction:
  assumes hc: "fitchCorrect F" and ne: "F \<noteq> []"
  shows "\<exists>r F'. lemmonToFitchChecked (\<delta> F) = Inr (r, F') \<and> fitchCorrect F' \<and>
           allDischarged F' \<and> lemmonToFitchChecked (\<delta> F') = Inr (Direct, F') \<and>
           (allDischarged F \<longrightarrow> F' = F)"
proof -
  from translation_total [OF theorem_4_forward [OF hc] delta_ne_nil [OF ne]] obtain r F'
    where h: "lemmonToFitchChecked (\<delta> F) = Inr (r, F')" by blast
  have "allDischarged F \<longrightarrow> F' = F" using fixed_iff_discharged [OF hc h] by simp
  with h checked_output [OF h] checked_delta_checked [OF h] show ?thesis by blast
qed

text \<open>Translating, then erasing, is a retraction of the nonempty correct Lemmon proofs
  onto the direct sources: its value is erased from a translation that takes the
  direct route, and it fixes every direct source.\<close>

theorem erase_translate_retraction:
  assumes "lemmonCorrect P" and "P \<noteq> []"
  shows "\<exists>r F. lemmonToFitchChecked P = Inr (r, F) \<and>
           lemmonToFitchChecked (\<delta> F) = Inr (Direct, F) \<and> (r = Direct \<longleftrightarrow> \<delta> F = P)"
proof -
  from translation_total [OF assms] obtain r F
    where h: "lemmonToFitchChecked P = Inr (r, F)" by blast
  with checked_delta_checked [OF h] direct_iff_fixed [OF h] show ?thesis by blast
qed

section \<open>A translation satisfying both laws\<close>

lemma conclusion_delta: "conclusion (\<delta> F) = fitchConclusion F"
proof (cases "flatten F = []")
  case True
  with delta_fms [of F] show ?thesis by (simp add: conclusion_def fitchConclusion_def)
next
  case False
  with delta_fms [of F] have ne: "\<delta> F \<noteq> []" by auto
  have "formula (last (\<delta> F)) = last (map formula (\<delta> F))" by (rule last_map [OF ne, symmetric])
  also have "\<dots> = last (map flFm (flatten F))" by (simp add: delta_fms)
  also have "\<dots> = flFm (last (flatten F))" by (rule last_map [OF False])
  finally show ?thesis using ne False by (simp add: conclusion_def fitchConclusion_def)
qed

text \<open>The preimage translation: the checked translation, except that on a source it
  translates by the tree route it returns a correct Fitch proof erasing to the
  source, when one exists.  The definition chooses that proof; it is not an
  algorithm.\<close>

definition preimageTranslation :: "lemmon_proof \<Rightarrow> fitch_proof option" where
  "preimageTranslation P =
     (case lemmonToFitchChecked P of
        Inr (Direct, F) \<Rightarrow> Some F
      | Inr (ViaTree, F) \<Rightarrow>
          if \<exists>F'. fitchCorrect F' \<and> \<delta> F' = P then Some (SOME F'. fitchCorrect F' \<and> \<delta> F' = P)
          else Some F
      | Inl _ \<Rightarrow> None)"

text \<open>The preimage translation returns a correct Fitch proof with the source's
  conclusion, for every nonempty correct source.\<close>

theorem preimageTranslation_total:
  assumes "lemmonCorrect P" and "P \<noteq> []"
  shows "\<exists>F. preimageTranslation P = Some F \<and> fitchCorrect F \<and> fitchConclusion F = conclusion P"
proof -
  from translation_total [OF assms] obtain r F where h: "lemmonToFitchChecked P = Inr (r, F)"
    and hc: "fitchCorrect F" and hcon: "fitchConclusion F = conclusion P" by blast
  show ?thesis
  proof (cases r)
    case Direct
    with h hc hcon show ?thesis by (simp add: preimageTranslation_def)
  next
    case ViaTree
    show ?thesis
    proof (cases "\<exists>F'. fitchCorrect F' \<and> \<delta> F' = P")
      case True
      from someI_ex [OF True] have "fitchCorrect (SOME F'. fitchCorrect F' \<and> \<delta> F' = P)"
        and "fitchConclusion (SOME F'. fitchCorrect F' \<and> \<delta> F' = P) = conclusion P"
        by (simp_all add: conclusion_delta [symmetric])
      with h ViaTree True show ?thesis by (simp add: preimageTranslation_def)
    next
      case False
      with h ViaTree hc hcon show ?thesis by (simp add: preimageTranslation_def if_not_P [OF False])
    qed
  qed
qed

text \<open>The outer law for the preimage translation: \<open>T\<^sup>+ \<delta> T\<^sup>+ = T\<^sup>+\<close>.\<close>

theorem preimage_delta_preimage:
  assumes h: "preimageTranslation P = Some F"
  shows "preimageTranslation (\<delta> F) = Some F"
proof (cases "lemmonToFitchChecked P")
  case (Inl e)
  with h show ?thesis by (simp add: preimageTranslation_def)
next
  case (Inr x)
  then obtain r F0 where hP: "lemmonToFitchChecked P = Inr (r, F0)" by (cases x) auto
  show ?thesis
  proof (cases r)
    case Direct
    with h hP have "F = F0" by (simp add: preimageTranslation_def)
    with hP Direct have "\<delta> F = P" by (simp add: delta_checked)
    with h show ?thesis by simp
  next
    case ViaTree
    show ?thesis
    proof (cases "\<exists>F'. fitchCorrect F' \<and> \<delta> F' = P")
      case True
      with h hP ViaTree have "F = (SOME F'. fitchCorrect F' \<and> \<delta> F' = P)"
        by (simp add: preimageTranslation_def)
      with someI_ex [OF True] have "\<delta> F = P" by simp
      with h show ?thesis by simp
    next
      case False
      with h hP ViaTree have "F = F0" by (simp add: preimageTranslation_def if_not_P [OF False])
      with checked_delta_checked [OF hP] show ?thesis by (simp add: preimageTranslation_def)
    qed
  qed
qed

text \<open>The inner law for the preimage translation: \<open>\<delta> T\<^sup>+ \<delta> = \<delta>\<close> on nonempty
  correct Fitch proofs.\<close>

theorem delta_preimage_delta:
  assumes hc: "fitchCorrect F" and ne: "F \<noteq> []"
  shows "\<exists>F'. preimageTranslation (\<delta> F) = Some F' \<and> \<delta> F' = \<delta> F"
proof -
  from translation_total [OF theorem_4_forward [OF hc] delta_ne_nil [OF ne]] obtain r F0
    where h: "lemmonToFitchChecked (\<delta> F) = Inr (r, F0)" by blast
  show ?thesis
  proof (cases r)
    case Direct
    with h have "\<delta> F0 = \<delta> F" using delta_checked [of "\<delta> F" F0] by simp
    with h Direct show ?thesis by (simp add: preimageTranslation_def)
  next
    case ViaTree
    have ex: "\<exists>F'. fitchCorrect F' \<and> \<delta> F' = \<delta> F" using hc by blast
    from someI_ex [OF ex] h ViaTree ex show ?thesis by (simp add: preimageTranslation_def)
  qed
qed

text \<open>The preimage translation agrees with the checked translation on every source
  that is not the erasure of a correct Fitch proof, and on every source of the
  direct route.\<close>

theorem preimage_eq_checked:
  assumes "lemmonToFitchChecked P = Inr (r, F)"
      and "r = Direct \<or> \<not> (\<exists>F'. fitchCorrect F' \<and> \<delta> F' = P)"
  shows "preimageTranslation P = Some F"
  using assms by (cases r) (auto simp: preimageTranslation_def)

text \<open>Where the preimage translation departs from the checked translation, it
  returns a correct Fitch proof erasing to the source.\<close>

theorem preimage_erases:
  assumes "lemmonToFitchChecked P = Inr (ViaTree, F\<^sub>0)" and ex: "\<exists>F'. fitchCorrect F' \<and> \<delta> F' = P"
  shows "\<exists>F. preimageTranslation P = Some F \<and> fitchCorrect F \<and> \<delta> F = P"
  using assms someI_ex [OF ex] by (simp add: preimageTranslation_def)

section \<open>The examples\<close>

text \<open>The tree route's outputs on Example 11 and on @{const premMid}.\<close>

definition ex11_tree :: fitch_proof where
  "ex11_tree =
     [ \<lbrakk>1 : Qf; [ \<lbrakk>2 : Pf; [\<langle>3, Pf \<and>\<^sub>o Qf, FAndIntro 2 1\<rangle>\<^sub>F]\<rbrakk>\<^sub>F
               , \<langle>4, Pf \<longrightarrow>\<^sub>o (Pf \<and>\<^sub>o Qf), FCP (2, 3)\<rangle>\<^sub>F ]\<rbrakk>\<^sub>F
     , \<langle>5, Qf \<longrightarrow>\<^sub>o (Pf \<longrightarrow>\<^sub>o (Pf \<and>\<^sub>o Qf)), FCP (1, 4)\<rangle>\<^sub>F ]"

definition premMid_tree :: fitch_proof where
  "premMid_tree = [\<langle>1, Pf, FPremise\<rangle>\<^sub>F, \<langle>2, Pf \<or>\<^sub>o Rf, FOrIntroL 1\<rangle>\<^sub>F]"

text \<open>Corollary 6 through the inverse theorem: the wide proof leaves its subproof
  undischarged, so the round trip replaces it by the narrow proof, which is a fixed
  point.\<close>

theorem cor6_normal_form:
  "\<not> allDischarged cor6_wide \<and> allDischarged cor6_narrow \<and>
   lemmonToFitchChecked (\<delta> cor6_wide) = Inr (Direct, cor6_narrow) \<and>
   lemmonToFitchChecked (\<delta> cor6_narrow) = Inr (Direct, cor6_narrow)"
  by eval

text \<open>The pseudo-inverse law on Example 11: the tree route's output is a fixed
  point, although erasing it does not give Example 11 back.\<close>

theorem ex11_pseudo_inverse:
  "lemmonToFitchChecked ex11 = Inr (ViaTree, ex11_tree) \<and> \<delta> ex11_tree \<noteq> ex11 \<and>
   lemmonToFitchChecked (\<delta> ex11_tree) = Inr (Direct, ex11_tree)"
  by eval

text \<open>The other law, \<open>\<delta> T \<delta> = \<delta>\<close>, fails: the erasure of this correct Fitch proof
  is not a direct source, and the tree route drops the undischarged assumption.\<close>

theorem delta_checked_delta_fails:
  "fitchCorrect premMid_image \<and> \<delta> premMid_image = premMid \<and>
   lemmonToFitchChecked premMid = Inr (ViaTree, premMid_tree) \<and> \<delta> premMid_tree \<noteq> premMid"
  by eval

text \<open>The preimage translation repairs that failure: on @{const premMid} it returns a
  correct Fitch proof erasing to @{const premMid}, so not the tree route's
  @{const premMid_tree}.\<close>

theorem preimage_premMid:
  "\<exists>F. preimageTranslation premMid = Some F \<and> fitchCorrect F \<and> \<delta> F = premMid
       \<and> F \<noteq> premMid_tree"
proof -
  have hc: "fitchCorrect premMid_image" and hd: "\<delta> premMid_image = premMid"
    and ht: "\<delta> premMid_tree \<noteq> premMid"
    using delta_checked_delta_fails by simp_all
  have "premMid_image \<noteq> []" by (simp add: premMid_image_def)
  from delta_preimage_delta [OF hc this] hd obtain F
    where F: "preimageTranslation premMid = Some F" and e: "\<delta> F = premMid" by auto
  have "premMid \<noteq> []" by (simp add: premMid_def)
  from preimageTranslation_total [OF direct_checks_not_necessary(1) this] F
  have "fitchCorrect F" by auto
  with F e ht show ?thesis by auto
qed

end
