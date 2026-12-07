(* With the undischarged assumptions first, the direct translation finds a positional
   image whenever there is one. *)

theory LF_Positional_Complete
  imports LF_Unfolding_Cost
begin

section \<open>Scope paths in a well-formed Fitch proof\<close>

lemma is_prefix_comparable:
  assumes "is_prefix xs zs" and "is_prefix ys zs"
  shows "is_prefix xs ys \<or> is_prefix ys xs"
proof -
  from assms(1) obtain u where u: "zs = xs @ u" by (auto simp: is_prefix_iff)
  from assms(2) obtain v where v: "zs = ys @ v" by (auto simp: is_prefix_iff)
  from u v have "xs @ u = ys @ v" by simp
  then show ?thesis by (auto simp: is_prefix_iff append_eq_append_conv2)
qed

text \<open>Each head on a line's scope path opens a subproof whose path, extended by
  the head, is a prefix of the line's path.\<close>

lemma scope_head:
  assumes wf: "fitchWF F" and fl: "fl \<in> set (flatten F)" and b: "b \<in> set (flScope fl)"
  shows "\<exists>s q f. (s, q) \<in> set (subs F) \<and> subAssumeLine s = b
           \<and> is_prefix (q @ [b]) (flScope fl) \<and> FL b f FAssume (q @ [b]) \<in> set (flatten F)"
proof -
  from scope_mem_sub_proof [OF fl b] obtain s q
    where sq: "(s, q) \<in> set (subs F)" "subAssumeLine s = b" "fl \<in> set (flatSub s q)"
    by blast
  from flatSub_scope [OF sq(3)] sq(2) have pre: "is_prefix (q @ [b]) (flScope fl)" by simp
  from subs_subrefs_proof [OF sq(1)] sq(2)
  have "((b, subLastLine s), q) \<in> set (subrefs F)" by simp
  from subrefs_lines [OF wf this] obtain f where "FL b f FAssume (q @ [b]) \<in> set (flatten F)"
    by blast
  with sq pre show ?thesis by blast
qed

text \<open>Along a scope path the heads increase: a head that the citing line's path
  adds to the cited line's path is larger than every head the two share.\<close>

lemma scope_prefix_less:
  assumes wf: "fitchWF F" and fm: "fm \<in> set (flatten F)" and fn: "fn \<in> set (flatten F)"
      and pre: "is_prefix (flScope fm) (flScope fn)"
      and a: "a \<in> set (flScope fm)" and b: "b \<in> set (flScope fn)"
      and nb: "b \<notin> set (flScope fm)"
  shows "a < b"
proof -
  from scope_head [OF wf fm a] obtain sa qa
    where A: "(sa, qa) \<in> set (subs F)" "subAssumeLine sa = a" "is_prefix (qa @ [a]) (flScope fm)"
    by blast
  from scope_head [OF wf fn b] obtain qb fb
    where B: "is_prefix (qb @ [b]) (flScope fn)" "FL b fb FAssume (qb @ [b]) \<in> set (flatten F)"
    by blast
  from is_prefix_trans [OF A(3) pre] have A': "is_prefix (qa @ [a]) (flScope fn)" .
  from is_prefix_comparable [OF A' B(1)] show ?thesis
  proof
    assume ab: "is_prefix (qa @ [a]) (qb @ [b])"
    from subs_span [OF wf A(1) B(2)] A(2) ab have "a \<le> b" by simp
    moreover from a nb have "a \<noteq> b" by blast
    ultimately show ?thesis by simp
  next
    assume "is_prefix (qb @ [b]) (qa @ [a])"
    then have "b \<in> set (qa @ [a])" using is_prefix_set by fastforce
    moreover from A(3) have "set (qa @ [a]) \<subseteq> set (flScope fm)" by (rule is_prefix_set)
    ultimately show ?thesis using nb by blast
  qed
qed

section \<open>The boxes of a source in a positional image\<close>

context
  fixes G :: fitch_proof and P :: lemmon_proof
  assumes wf: "fitchWF G" and img: "fitchImage G P"
begin

lemma box_line:
  assumes "ac \<in> set (boxesOf P)"
  shows "\<exists>l \<in> set P. justification l \<noteq> Assumption \<and> ac \<in> set (dischargePairs (justification l))"
proof -
  from boxesOf_source [OF assms] obtain l
    where "l \<in> set P" and d: "ac \<in> set (dischargePairs (justification l))" by blast
  moreover from d have "justification l \<noteq> Assumption" by auto
  ultimately show ?thesis by blast
qed

lemma box_sub:
  assumes "(a, c) \<in> set (boxesOf P)"
  shows "\<exists>s q. (s, q) \<in> set (subs G) \<and> subAssumeLine s = a \<and> subLastLine s = c"
proof -
  from box_line [OF assms] obtain l where "l \<in> set P" "justification l \<noteq> Assumption"
      "(a, c) \<in> set (dischargePairs (justification l))" by blast
  from image_subproof [OF wf img this] show ?thesis .
qed

text \<open>A line lies in the subproof of a box exactly when its number lies in the
  box.\<close>

lemma box_scope_iff:
  assumes box: "(a, c) \<in> set (boxesOf P)" and fl: "fl \<in> set (flatten G)"
  shows "a \<in> set (flScope fl) \<longleftrightarrow> a \<le> flNum fl \<and> flNum fl \<le> c"
proof -
  from box_sub [OF box] obtain s q
    where S: "(s, q) \<in> set (subs G)" "subAssumeLine s = a" "subLastLine s = c" by blast
  from subs_span [OF wf S(1) fl] S(2,3)
  have span: "is_prefix (q @ [a]) (flScope fl) \<longleftrightarrow> a \<le> flNum fl \<and> flNum fl \<le> c" by simp
  show ?thesis
  proof
    assume "a \<in> set (flScope fl)"
    from scope_mem_sub_proof [OF fl this] obtain s' q'
      where S': "(s', q') \<in> set (subs G)" "subAssumeLine s' = a" "fl \<in> set (flatSub s' q')"
      by blast
    from subs_unique_proof [OF fitchWF_distinct [OF wf] S(1) S'(1)] S(2) S'(2)
    have "s' = s \<and> q' = q" by simp
    with flatSub_scope [OF S'(3)] S(2) have "is_prefix (q @ [a]) (flScope fl)" by simp
    with span show "a \<le> flNum fl \<and> flNum fl \<le> c" by simp
  next
    assume "a \<le> flNum fl \<and> flNum fl \<le> c"
    with span have "is_prefix (q @ [a]) (flScope fl)" by simp
    then show "a \<in> set (flScope fl)" using is_prefix_set by fastforce
  qed
qed

text \<open>So the boxes a line sits inside, as the direct translation computes them,
  are the discharged heads on its scope path in the image.\<close>

lemma boxPath_scope:
  assumes fl: "fl \<in> set (flatten G)"
  shows "boxPath P (flNum fl)
           = filter (\<lambda>a. a \<in> set (flScope fl)) (sort (map fst (boxesOf P)))"
proof -
  have "filter (\<lambda>ac. fst ac \<le> flNum fl \<and> flNum fl \<le> snd ac) (boxesOf P)
          = filter (\<lambda>ac. fst ac \<in> set (flScope fl)) (boxesOf P)"
  proof (rule filter_cong [OF refl])
    fix ac assume ac: "ac \<in> set (boxesOf P)"
    obtain a c where acp: "ac = (a, c)" by (cases ac)
    from ac acp box_scope_iff [of a c fl] fl
    show "(fst ac \<le> flNum fl \<and> flNum fl \<le> snd ac) = (fst ac \<in> set (flScope fl))"
      by simp
  qed
  then show ?thesis
    unfolding boxPath_def by (simp add: filter_sort filter_map comp_def)
qed

end

lemma filter_sorted_prefix:
  fixes H :: "nat list"
  assumes "sorted H" and "A \<subseteq> C" and "\<forall>a \<in> A. \<forall>b \<in> C - A. a < b"
  shows "is_prefix (filter (\<lambda>x. x \<in> A) H) (filter (\<lambda>x. x \<in> C) H)"
  using assms
proof (induction H)
  case Nil
  then show ?case by simp
next
  case (Cons h H)
  from Cons.prems(1) have sH: "sorted H" and ge: "\<forall>x \<in> set H. h \<le> x" by simp_all
  have IH: "is_prefix (filter (\<lambda>x. x \<in> A) H) (filter (\<lambda>x. x \<in> C) H)"
    by (rule Cons.IH [OF sH Cons.prems(2,3)])
  show ?case
  proof (cases "h \<in> A")
    case True
    with Cons.prems(2) have "h \<in> C" by blast
    with True IH show ?thesis by simp
  next
    case hA: False
    show ?thesis
    proof (cases "h \<in> C")
      case hC: True
      have "filter (\<lambda>x. x \<in> A) H = []"
      proof (rule ccontr)
        assume "filter (\<lambda>x. x \<in> A) H \<noteq> []"
        then obtain x where x: "x \<in> set H" "x \<in> A" by (auto simp: filter_empty_conv)
        from Cons.prems(3) x(2) hC hA have "x < h" by blast
        moreover from ge x(1) have "h \<le> x" by blast
        ultimately show False by simp
      qed
      with hA show ?thesis by simp
    next
      case hC: False
      with hA IH show ?thesis by simp
    qed
  qed
qed

section \<open>Each test of the direct translation but the premise tests is necessary\<close>

context
  fixes G :: fitch_proof and P :: lemmon_proof
  assumes corr: "lemmonCorrect P" and wf: "fitchWF G" and pos: "positionalImage G P"
begin

lemma pos_img: "fitchImage G P"
  by (rule positionalImage_fitchImage [OF pos])

lemma image_boxOrderError: "boxOrderError P = None"
proof -
  have "filter (\<lambda>ac. snd ac < fst ac) (boxesOf P) = []"
  proof (rule ccontr)
    assume "filter (\<lambda>ac. snd ac < fst ac) (boxesOf P) \<noteq> []"
    then obtain a c where box: "(a, c) \<in> set (boxesOf P)" and lt: "c < a"
      by (auto simp: filter_empty_conv)
    from box_line [OF wf pos_img box] obtain l where "l \<in> set P" "justification l \<noteq> Assumption"
        "(a, c) \<in> set (dischargePairs (justification l))" by blast
    from image_subproof_ordered [OF wf pos_img this] lt show False by simp
  qed
  then show ?thesis unfolding boxOrderError_def by simp
qed

lemma image_boxHeadError: "boxHeadError P = None"
proof -
  have "filter (\<lambda>x. fst (fst x) = fst (snd x) \<and> snd (fst x) \<noteq> snd (snd x))
               (List.product (boxesOf P) (boxesOf P)) = []"
  proof (rule ccontr)
    assume "filter (\<lambda>x. fst (fst x) = fst (snd x) \<and> snd (fst x) \<noteq> snd (snd x))
                   (List.product (boxesOf P) (boxesOf P)) \<noteq> []"
    then obtain a c c' where b1: "(a, c) \<in> set (boxesOf P)" and b2: "(a, c') \<in> set (boxesOf P)"
        and ne: "c \<noteq> c'"
      by (auto simp: filter_empty_conv)
    from box_sub [OF wf pos_img b1] obtain s q
      where S: "(s, q) \<in> set (subs G)" "subAssumeLine s = a" "subLastLine s = c" by blast
    from box_sub [OF wf pos_img b2] obtain s' q'
      where S': "(s', q') \<in> set (subs G)" "subAssumeLine s' = a" "subLastLine s' = c'" by blast
    from subs_unique_proof [OF fitchWF_distinct [OF wf] S(1) S'(1)] S(2) S'(2)
    have "s = s'" by simp
    with S(3) S'(3) ne show False by simp
  qed
  then show ?thesis unfolding boxHeadError_def by simp
qed

lemma image_nestingError: "nestingError P = None"
proof -
  have "filter (\<lambda>ac. \<exists>b \<in> set (boxesOf P). overlapping ac b) (boxesOf P) = []"
  proof (rule ccontr)
    assume "filter (\<lambda>ac. \<exists>b \<in> set (boxesOf P). overlapping ac b) (boxesOf P) \<noteq> []"
    then obtain a c b d where b1: "(a, c) \<in> set (boxesOf P)" and b2: "(b, d) \<in> set (boxesOf P)"
        and ov: "overlapping (a, c) (b, d)"
      by (auto simp: filter_empty_conv)
    from box_line [OF wf pos_img b1] obtain l1 where l1: "l1 \<in> set P"
        "justification l1 \<noteq> Assumption" "(a, c) \<in> set (dischargePairs (justification l1))"
      by blast
    from box_line [OF wf pos_img b2] obtain l2 where l2: "l2 \<in> set P"
        "justification l2 \<noteq> Assumption" "(b, d) \<in> set (dischargePairs (justification l2))"
      by blast
    from ov have "a < b" "b \<le> c" "c \<le> d" by (simp_all add: overlapping_def)
    from crossing_no_image [OF wf pos_img l1 l2 this] show False .
  qed
  then show ?thesis unfolding nestingError_def by simp
qed

lemma image_line:
  assumes "l \<in> set P"
  shows "\<exists>fl \<in> set (flatten G). lineMatches fl l"
  by (rule fitchImage_line [OF pos_img assms])

lemma image_scopeError: "scopeError P = None"
proof -
  have "badCitations P = []"
  proof (rule ccontr)
    assume "badCitations P \<noteq> []"
    then obtain l m where l: "l \<in> set P"
        and m: "m \<in> set (fCitedLines (toFitchRule (justification l)))"
        and bad: "\<not> is_prefix (boxPath P m) (boxPath P (lineNumber l))"
      unfolding badCitations_def by (auto simp: filter_empty_conv)
    from image_line [OF l] obtain fl
      where fl: "fl \<in> set (flatten G)" and lm: "lineMatches fl l" by blast
    from m have ja: "justification l \<noteq> Assumption" by auto
    from lm ja have r: "flRule fl = toFitchRule (justification l)"
      unfolding lineMatches_def using ruleMatches_not_assumption by blast
    from lm have n: "flNum fl = lineNumber l" by (simp add: lineMatches_def)
    from m r have "m \<in> set (fCitedLines (flRule fl))" by simp
    from citationOK_lines [OF wf fl this] obtain fm
      where fnd: "findFL (flatten G) m = Some fm"
        and pre: "is_prefix (flScope fm) (flScope fl)" by blast
    from findFL_Some [OF fnd] have fm: "fm \<in> set (flatten G)" and mm: "flNum fm = m" by auto
    have "is_prefix (filter (\<lambda>x. x \<in> set (flScope fm)) (sort (map fst (boxesOf P))))
                    (filter (\<lambda>x. x \<in> set (flScope fl)) (sort (map fst (boxesOf P))))"
    proof (rule filter_sorted_prefix)
      show "sorted (sort (map fst (boxesOf P)))" by simp
      show "set (flScope fm) \<subseteq> set (flScope fl)" by (rule is_prefix_set [OF pre])
      show "\<forall>a \<in> set (flScope fm). \<forall>b \<in> set (flScope fl) - set (flScope fm). a < b"
        using scope_prefix_less [OF wf fm fl pre] by blast
    qed
    with boxPath_scope [OF wf pos_img fm] boxPath_scope [OF wf pos_img fl] mm n bad show False
      by simp
  qed
  then show ?thesis unfolding scopeError_def by simp
qed

lemma image_subScopeError: "subScopeError P = None"
proof -
  have "badSubCitations P = []"
  proof (rule ccontr)
    assume "badSubCitations P \<noteq> []"
    then obtain l a c where l: "l \<in> set P"
        and d: "(a, c) \<in> set (dischargePairs (justification l))"
        and bad: "boxPath P (lineNumber l) \<noteq> subLevel P (a, c)"
      unfolding badSubCitations_def by (auto simp: filter_empty_conv)
    from d have ja: "justification l \<noteq> Assumption" by auto
    from image_line [OF l] obtain fl
      where fl: "fl \<in> set (flatten G)" and lm: "lineMatches fl l" by blast
    from lm ja have r: "flRule fl = toFitchRule (justification l)"
      unfolding lineMatches_def using ruleMatches_not_assumption by blast
    from lm have n: "flNum fl = lineNumber l" by (simp add: lineMatches_def)
    from d r have "(a, c) \<in> set (fCitedSubs (flRule fl))" by (simp add: fCitedSubs_toFitchRule)
    from citationOK_subs [OF wf fl this] have sr: "((a, c), flScope fl) \<in> set (subrefs G)" .
    from subrefs_lines [OF wf sr] obtain f
      where fa: "FL a f FAssume (flScope fl @ [a]) \<in> set (flatten G)" by blast
    have box: "(a, c) \<in> set (boxesOf P)"
      using l d unfolding boxesOf_def by auto
    from dischargePairs_earlier(2) [OF corr l d] n have "c < flNum fl" by simp
    with box_scope_iff [OF wf pos_img box fl] have na: "a \<notin> set (flScope fl)" by simp
    have "subLevel P (a, c)
            = removeAll a (filter (\<lambda>x. x \<in> set (flScope fl @ [a])) (sort (map fst (boxesOf P))))"
      using boxPath_scope [OF wf pos_img fa] by (simp add: subLevel_def)
    also have "\<dots> = filter (\<lambda>x. x \<in> set (flScope fl)) (sort (map fst (boxesOf P)))"
      using na by (auto simp: removeAll_filter_not_eq filter_filter intro!: filter_cong)
    also have "\<dots> = boxPath P (lineNumber l)"
      using boxPath_scope [OF wf pos_img fl] n by simp
    finally show False using bad by simp
  qed
  then show ?thesis unfolding subScopeError_def by simp
qed

end

theorem image_passes_box_tests:
  assumes "lemmonCorrect P" and "fitchWF G" and "positionalImage G P"
  shows "boxOrderError P = None \<and> boxHeadError P = None \<and> nestingError P = None
           \<and> scopeError P = None \<and> subScopeError P = None"
  using image_boxOrderError [OF assms] image_boxHeadError [OF assms]
        image_nestingError [OF assms] image_scopeError [OF assms]
        image_subScopeError [OF assms]
  by blast

section \<open>The premise tests\<close>

text \<open>If the undischarged assumptions come first, no box contains one of them.\<close>

lemma premiseError_from_order:
  assumes corr: "lemmonCorrect P" and po: "premiseOrderError P = None"
  shows "premiseError P = None"
proof -
  have "filter (\<lambda>l. justification l = Assumption \<and> lineNumber l \<notin> set (dischargedAssumps P)
                     \<and> boxPath P (lineNumber l) \<noteq> []) P = []"
  proof (rule ccontr)
    assume "filter (\<lambda>l. justification l = Assumption \<and> lineNumber l \<notin> set (dischargedAssumps P)
                         \<and> boxPath P (lineNumber l) \<noteq> []) P \<noteq> []"
    then obtain l where l: "l \<in> set P" and ja: "justification l = Assumption"
        and nd: "lineNumber l \<notin> set (dischargedAssumps P)"
        and bp: "boxPath P (lineNumber l) \<noteq> []"
      by (auto simp: filter_empty_conv)
    from bp obtain x where "x \<in> set (boxPath P (lineNumber l))"
      by (cases "boxPath P (lineNumber l)") auto
    from boxPath_memD [OF this] obtain c
      where box: "(x, c) \<in> set (boxesOf P)" and xl: "x \<le> lineNumber l" by blast
    from box have xd: "x \<in> set (dischargedAssumps P)"
      unfolding dischargedAssumps_def by force
    from boxesOf_opens_at_a_line [OF corr box] obtain la
      where la: "la \<in> set P" and nla: "lineNumber la = x" by auto
    have pl: "isPremiseLine P l" using ja nd by (simp add: isPremiseLine_def)
    have npla: "\<not> isPremiseLine P la" using nla xd by (simp add: isPremiseLine_def)
    from premiseOrderError_None [OF po] pl
    have "l \<notin> set (dropWhile (isPremiseLine P) P)" by (auto simp: filter_empty_conv)
    with l have lt: "l \<in> set (takeWhile (isPremiseLine P) P)"
      by (metis Un_iff set_append takeWhile_dropWhile_id)
    from npla la have ld: "la \<in> set (dropWhile (isPremiseLine P) P)"
      by (metis Un_iff set_append set_takeWhileD takeWhile_dropWhile_id)
    from corr have "sorted_wrt (<) (map lineNumber P)" by (simp add: lemmonCorrect_def)
    then have "sorted_wrt (<) (map lineNumber (takeWhile (isPremiseLine P) P)
                                @ map lineNumber (dropWhile (isPremiseLine P) P))"
      by (metis map_append takeWhile_dropWhile_id)
    with lt ld have "lineNumber l < lineNumber la" by (auto simp: sorted_wrt_append)
    with nla xl show False by simp
  qed
  then show ?thesis unfolding premiseError_def by simp
qed

section \<open>Completeness\<close>

theorem direct_complete:
  assumes corr: "lemmonCorrect P" and po: "premiseOrderError P = None"
      and wf: "fitchWF G" and pos: "positionalImage G P"
  shows "lemmonToFitchDirect P = Inr (buildItems (boxesOf P) P)"
  using corr po premiseError_from_order [OF corr po]
        image_boxOrderError [OF corr wf pos] image_boxHeadError [OF corr wf pos]
        image_nestingError [OF corr wf pos] image_scopeError [OF corr wf pos]
        image_subScopeError [OF corr wf pos]
  by (simp add: lemmonToFitchDirect_def)

theorem positional_image_iff_direct:
  assumes corr: "lemmonCorrect P" and po: "premiseOrderError P = None"
  shows "(\<exists>G. fitchWF G \<and> positionalImage G P) \<longleftrightarrow> (\<exists>F. lemmonToFitchDirect P = Inr F)"
proof
  assume "\<exists>G. fitchWF G \<and> positionalImage G P"
  then obtain G where "fitchWF G" "positionalImage G P" by blast
  from direct_complete [OF corr po this] show "\<exists>F. lemmonToFitchDirect P = Inr F" by blast
next
  assume "\<exists>F. lemmonToFitchDirect P = Inr F"
  then obtain F where F: "lemmonToFitchDirect P = Inr F" by blast
  from lemmonToFitchDirect_fitchWF [OF F] direct_positionalImage [OF F]
  show "\<exists>G. fitchWF G \<and> positionalImage G P" by blast
qed

end
