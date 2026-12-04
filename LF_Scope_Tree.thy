(*  Title:      LF_Scope_Tree.thy

    The scope tree of a Fitch proof (Definition 19) and Proposition 20,
    corrected.  The scope tree is a rooted tree, and the citation graph is a
    DAG.  A cited line is visible to the citing line.  A cited subproof is a
    child of the node the citing line belongs to, and its lines are not
    visible: Proposition 20 as stated fails on the Section 2 proof.  Scope is
    the device Lemmon lacks.  A line of a closed subproof cannot be cited
    again, while every Lemmon line can.
*)

theory LF_Scope_Tree
  imports LF_Graph LF_Round_Trip
begin

section \<open>Subproofs and their nesting\<close>

lemma subs_heads_item:
  "subseq (map (subAssumeLine \<circ> fst) (subsItem it path)) (map flNum (flatItem it path))"
  "subseq (map (subAssumeLine \<circ> fst) (subsSub s path)) (map flNum (flatSub s path))"
proof (induction it and s arbitrary: path and path)
  case (Subproof a fa body)
  have "subseq (concat (map (\<lambda>it. map (subAssumeLine \<circ> fst) (subsItem it (path @ [a]))) body))
               (concat (map (\<lambda>it. map flNum (flatItem it (path @ [a]))) body))"
    by (rule flatMap_sublist) (rule Subproof.IH)
  then show ?case by (simp add: map_concat comp_def del: flNum_flatItem)
qed simp_all

text \<open>Distinct subproofs open at distinct lines.\<close>

lemma subs_heads_nodup:
  assumes "fitchWF F"
  shows "distinct (map (subAssumeLine \<circ> fst) (subs F))"
proof -
  have "subseq (concat (map (\<lambda>it. map (subAssumeLine \<circ> fst) (subsItem it [])) F))
               (concat (map (\<lambda>it. map flNum (flatItem it [])) F))"
    by (rule flatMap_sublist) (rule subs_heads_item(1))
  then have "subseq (map (subAssumeLine \<circ> fst) (subs F)) (map flNum (flatten F))"
    by (simp add: subs_def flatten_def map_concat comp_def del: flNum_flatItem)
  then show ?thesis using fitchWF_distinct [OF assms] by (rule subseq_distinct)
qed

lemma subs_parent_item:
  "(s, p) \<in> set (subsItem it path) \<Longrightarrow>
     p = path \<or> (\<exists>s' p'. (s', p') \<in> set (subsItem it path) \<and> p = p' @ [subAssumeLine s'])"
  "(s, p) \<in> set (subsSub t path) \<Longrightarrow>
     p = path \<or> (\<exists>s' p'. (s', p') \<in> set (subsSub t path) \<and> p = p' @ [subAssumeLine s'])"
proof (induction it and t arbitrary: path and path)
  case (Subproof a fa body)
  show ?case
  proof (cases "(s, p) = (Subproof a fa body, path)")
    case True
    then show ?thesis by simp
  next
    case False
    with Subproof.prems obtain it'
      where it': "it' \<in> set body" "(s, p) \<in> set (subsItem it' (path @ [a]))" by auto
    from Subproof.IH [OF it'] show ?thesis
    proof
      assume "p = path @ [a]"
      then show ?thesis by (intro disjI2 exI [of _ "Subproof a fa body"] exI [of _ path]) simp
    next
      assume "\<exists>s' p'. (s', p') \<in> set (subsItem it' (path @ [a])) \<and> p = p' @ [subAssumeLine s']"
      with it'(1) show ?thesis by auto
    qed
  qed
qed auto

text \<open>A subproof sits at the top level or immediately inside another subproof.\<close>

lemma subs_parent:
  assumes "(s, p) \<in> set (subs F)"
  shows "p = [] \<or> (\<exists>s' p'. (s', p') \<in> set (subs F) \<and> p = p' @ [subAssumeLine s'])"
proof -
  from assms obtain it where it: "it \<in> set F" "(s, p) \<in> set (subsItem it [])"
    by (auto simp: subs_def)
  from subs_parent_item(1) [OF it(2)] it(1) show ?thesis by (auto simp: subs_def)
qed

section \<open>Definition 19\<close>

text \<open>Definition 19.  The scope tree of a Fitch proof.  The root \<open>[]\<close> stands for the
  whole proof.  Each subproof is named by the assumption lines of the subproofs
  around it and then its own.  An edge runs from each node to the subproofs
  immediately inside it.\<close>

definition scopeTree :: "fitch_proof \<Rightarrow> nat list graph" where
  "scopeTree F =
     Graph ([] # map (\<lambda>sp. snd sp @ [subAssumeLine (fst sp)]) (subs F))
           (map (\<lambda>sp. (snd sp, snd sp @ [subAssumeLine (fst sp)])) (subs F))"

text \<open>Definition 19.  A line belongs to the node its scope names.  Line \<open>m\<close> is
  visible to line \<open>n\<close> when the node \<open>m\<close> belongs to lies on the path from the root
  to the node \<open>n\<close> belongs to.\<close>

definition visible :: "fitch_proof \<Rightarrow> fline \<Rightarrow> fline \<Rightarrow> bool" where
  "visible F m n \<longleftrightarrow> (\<exists>p. pathFromTo (scopeTree F) [] (flScope n) p \<and> flScope m \<in> set p)"

lemma mem_scopeTree_nodes:
  "q \<in> set (nodes (scopeTree F)) \<longleftrightarrow>
     q = [] \<or> (\<exists>s p. (s, p) \<in> set (subs F) \<and> q = p @ [subAssumeLine s])"
  by (force simp: scopeTree_def)

lemma mem_scopeTree_edges:
  "e \<in> set (edges (scopeTree F)) \<longleftrightarrow>
     (\<exists>s p. (s, p) \<in> set (subs F) \<and> e = (p, p @ [subAssumeLine s]))"
  by (force simp: scopeTree_def)

lemma scopeTree_closed: "closed (scopeTree F)"
  unfolding closed_def
proof
  fix e assume "e \<in> set (edges (scopeTree F))"
  then obtain s p where h: "(s, p) \<in> set (subs F)" and e: "e = (p, p @ [subAssumeLine s])"
    by (auto simp: mem_scopeTree_edges)
  have "p \<in> set (nodes (scopeTree F))"
    using subs_parent [OF h] by (auto simp: mem_scopeTree_nodes)
  moreover have "p @ [subAssumeLine s] \<in> set (nodes (scopeTree F))"
    using h by (auto simp: mem_scopeTree_nodes)
  ultimately show "fst e \<in> set (nodes (scopeTree F)) \<and> snd e \<in> set (nodes (scopeTree F))"
    by (simp add: e)
qed

lemma scopeTree_root_reaches: "reaches (scopeTree F) [] []"
  unfolding reaches_def pathFromTo_def
  by (intro exI [of _ "[[]]"]) (simp add: mem_scopeTree_nodes)

lemma scopeTree_reach:
  "(s, p) \<in> set (subs F) \<Longrightarrow> reaches (scopeTree F) [] (p @ [subAssumeLine s])"
proof (induction "length p" arbitrary: s p)
  case 0
  then have p: "p = []" by simp
  have "([], [subAssumeLine s]) \<in> set (edges (scopeTree F))"
    using "0.prems" p by (auto simp: mem_scopeTree_edges)
  moreover have "[subAssumeLine s] \<in> set (nodes (scopeTree F))"
    using "0.prems" p by (auto simp: mem_scopeTree_nodes)
  ultimately show ?case using reaches_edge [OF scopeTree_root_reaches] p by simp
next
  case (Suc x)
  from subs_parent [OF Suc.prems] Suc.hyps(2) obtain s' p'
    where h': "(s', p') \<in> set (subs F)" and p: "p = p' @ [subAssumeLine s']" by auto
  with Suc.hyps(2) have "x = length p'" by simp
  from Suc.hyps(1) [OF this h'] have "reaches (scopeTree F) [] p" by (simp add: p)
  moreover have "(p, p @ [subAssumeLine s]) \<in> set (edges (scopeTree F))"
    using Suc.prems by (auto simp: mem_scopeTree_edges)
  moreover have "p @ [subAssumeLine s] \<in> set (nodes (scopeTree F))"
    using Suc.prems by (auto simp: mem_scopeTree_nodes)
  ultimately show ?case by (rule reaches_edge)
qed

lemma length_filter_mono:
  "(\<And>x. P x \<Longrightarrow> Q x) \<Longrightarrow> length (filter P xs) \<le> length (filter Q xs)"
  by (induction xs) auto

text \<open>Proposition 20, first half.  The scope tree of a well-formed Fitch proof is a
  rooted tree.\<close>

theorem scopeTree_rooted:
  assumes wf: "fitchWF F"
  shows "isRootedTree (scopeTree F) []"
  unfolding isRootedTree_def
proof (intro conjI ballI impI)
  show "isDAG (scopeTree F)"
  proof (rule dag_of_rank_lt [of _ length])
    show "\<forall>e \<in> set (edges (scopeTree F)). length (fst e) < length (snd e)"
      by (auto simp: mem_scopeTree_edges)
  qed
  show "[] \<in> set (nodes (scopeTree F))" by (simp add: mem_scopeTree_nodes)
next
  fix q assume "q \<in> set (nodes (scopeTree F))" and "q \<noteq> []"
  then obtain s p where h: "(s, p) \<in> set (subs F)" and q: "q = p @ [subAssumeLine s]"
    by (auto simp: mem_scopeTree_nodes)
  have pc: "parentCount (scopeTree F) q
              = length (filter (\<lambda>sp. snd sp @ [subAssumeLine (fst sp)] = q) (subs F))"
    by (simp add: parentCount_def inEdges_def scopeTree_def filter_map comp_def)
  show "parentCount (scopeTree F) q = 1"
  proof (rule antisym)
    have "length (filter (\<lambda>sp. snd sp @ [subAssumeLine (fst sp)] = q) (subs F))
            \<le> length (filter (\<lambda>sp. subAssumeLine s = subAssumeLine (fst sp)) (subs F))"
      by (rule length_filter_mono) (auto simp: q)
    also have "\<dots> = count_list (map (subAssumeLine \<circ> fst) (subs F)) (subAssumeLine s)"
      by (simp add: count_list_eq_length_filter filter_map comp_def)
    also have "\<dots> = 1"
      using h by (force simp: count_list_distinct [OF subs_heads_nodup [OF wf]])
    finally show "parentCount (scopeTree F) q \<le> 1" by (simp add: pc)
  next
    have "(s, p) \<in> set (filter (\<lambda>sp. snd sp @ [subAssumeLine (fst sp)] = q) (subs F))"
      using h q by simp
    then have "0 < length (filter (\<lambda>sp. snd sp @ [subAssumeLine (fst sp)] = q) (subs F))"
      by (rule length_pos_if_in_set)
    then show "1 \<le> parentCount (scopeTree F) q" by (simp add: pc Suc_le_eq)
  qed
next
  fix q assume "q \<in> set (nodes (scopeTree F))"
  then show "reaches (scopeTree F) [] q"
    by (auto simp: mem_scopeTree_nodes intro: scopeTree_root_reaches scopeTree_reach)
qed

section \<open>Visibility is the prefix order on scopes\<close>

lemma scopeTree_edge_prefix:
  "(u, v) \<in> set (edges (scopeTree F)) \<Longrightarrow> \<exists>a. v = u @ [a]"
  by (auto simp: mem_scopeTree_edges)

text \<open>Every node on a path is a prefix of the last.\<close>

lemma path_prefix:
  "isPath (scopeTree F) p \<Longrightarrow> x \<in> set p \<Longrightarrow> is_prefix x (last p)"
proof (induction p arbitrary: x rule: induct_list012)
  case (3 u v rest)
  from "3.prems"(1) have uv: "(u, v) \<in> set (edges (scopeTree F))"
    and p': "isPath (scopeTree F) (v # rest)" by simp_all
  show ?case
  proof (cases "x = u")
    case True
    from scopeTree_edge_prefix [OF uv] obtain a where v: "v = u @ [a]" by blast
    have "is_prefix v (last (v # rest))" by (rule "3.IH"(2) [OF p']) simp
    then have "is_prefix u (last (v # rest))"
      by (rule LF_WellFormed.is_prefix_trans [rotated]) (simp add: v)
    with True show ?thesis by simp
  next
    case False
    with "3.prems"(2) have "x \<in> set (v # rest)" by simp
    from "3.IH"(2) [OF p' this] show ?thesis by simp
  qed
qed simp_all

text \<open>A prefix of the last node, extending the first, lies on the path.\<close>

lemma prefix_on_path:
  "isPath (scopeTree F) p \<Longrightarrow> is_prefix (hd p) x \<Longrightarrow> is_prefix x (last p) \<Longrightarrow> x \<in> set p"
proof (induction p rule: induct_list012)
  case (2 a)
  then show ?case by (simp add: is_prefix_antisym)
next
  case (3 a b rest)
  show ?case
  proof (cases "x = a")
    case True
    then show ?thesis by simp
  next
    case False
    from "3.prems"(1) have ab: "(a, b) \<in> set (edges (scopeTree F))"
      and p': "isPath (scopeTree F) (b # rest)" by simp_all
    from scopeTree_edge_prefix [OF ab] obtain c where b: "b = a @ [c]" by blast
    from "3.prems"(2) obtain zs where x: "x = a @ zs" by (auto simp: is_prefix_iff)
    with False have zs: "zs \<noteq> []" by auto
    from "3.prems"(3) obtain w2 where y2: "last (b # rest) = x @ w2"
      by (auto simp: is_prefix_iff)
    have "is_prefix b (last (b # rest))" by (rule path_prefix [OF p']) simp
    then obtain w1 where y1: "last (b # rest) = b @ w1" by (auto simp: is_prefix_iff)
    from y1 y2 b x have "c # w1 = zs @ w2" by simp
    with zs obtain zs' where "zs = c # zs'" by (cases zs) auto
    with b x have "x = b @ zs'" by simp
    then have bx: "is_prefix (hd (b # rest)) x" by simp
    from "3.prems"(3) have "is_prefix x (last (b # rest))" by simp
    from "3.IH"(2) [OF p' bx this] show ?thesis by simp
  qed
qed simp

lemma scope_last_eq:
  assumes wf: "fitchWF F" and hfl: "fl \<in> set (flatten F)" and hs: "flScope fl = A @ [x]"
  shows "\<exists>s q. (s, q) \<in> set (subs F) \<and> subAssumeLine s = x \<and> q = A"
proof -
  have "x \<in> set (flScope fl)" by (simp add: hs)
  from scope_mem_sub_proof [OF hfl this] obtain s q
    where h: "(s, q) \<in> set (subs F)" and a: "subAssumeLine s = x"
      and f: "fl \<in> set (flatSub s q)" by blast
  from flatSub_scope [OF f] hs a have pre: "is_prefix (q @ [x]) (A @ [x])" by simp
  from flScope_sorted [OF wf hfl] hs have xA: "x \<notin> set A" by (auto simp: sorted_wrt_append)
  from pre obtain zs where e: "A @ [x] = q @ [x] @ zs" by (auto simp: is_prefix_iff)
  have "zs = []"
  proof (rule ccontr)
    assume "zs \<noteq> []"
    then obtain zs' z where "zs = zs' @ [z]" by (cases zs rule: rev_cases) auto
    with e have "A = q @ [x] @ zs'" by simp
    with xA show False by simp
  qed
  with e have "q = A" by simp
  with h a show ?thesis by blast
qed

text \<open>The scope of a line names a node of the scope tree.\<close>

lemma flScope_node:
  assumes wf: "fitchWF F" and hfl: "fl \<in> set (flatten F)"
  shows "flScope fl \<in> set (nodes (scopeTree F))"
proof (cases "flScope fl" rule: rev_cases)
  case Nil
  then show ?thesis by (simp add: mem_scopeTree_nodes)
next
  case (snoc A x)
  from scope_last_eq [OF wf hfl snoc] obtain s
    where "(s, A) \<in> set (subs F)" and "subAssumeLine s = x" by blast
  with snoc show ?thesis by (auto simp: mem_scopeTree_nodes)
qed

text \<open>Visibility is the prefix order.  Line \<open>m\<close> is visible to line \<open>n\<close> exactly
  when the scope of \<open>m\<close> is a prefix of the scope of \<open>n\<close>.\<close>

theorem visible_iff:
  assumes wf: "fitchWF F" and hfl: "fl \<in> set (flatten F)"
  shows "visible F fm fl \<longleftrightarrow> is_prefix (flScope fm) (flScope fl)"
proof
  assume "visible F fm fl"
  then obtain p where "isPath (scopeTree F) p" "last p = flScope fl" "flScope fm \<in> set p"
    by (auto simp: visible_def pathFromTo_def)
  then show "is_prefix (flScope fm) (flScope fl)" using path_prefix by metis
next
  assume pre: "is_prefix (flScope fm) (flScope fl)"
  from scopeTree_rooted [OF wf] flScope_node [OF wf hfl]
  obtain p where hp: "pathFromTo (scopeTree F) [] (flScope fl) p"
    by (auto simp: isRootedTree_def reaches_def)
  then have "flScope fm \<in> set p"
    using prefix_on_path [of F p "flScope fm"] pre by (simp add: pathFromTo_def)
  with hp show "visible F fm fl" by (auto simp: visible_def)
qed

section \<open>Proposition 20, corrected\<close>

text \<open>The citation graph of a Fitch proof: an edge \<open>m \<rightarrow> n\<close> for each line \<open>m\<close>
  that line \<open>n\<close> cites, a subproof citation \<open>a\<close>--\<open>c\<close> citing lines \<open>a\<close> and \<open>c\<close>.\<close>

definition fitchCitationGraph :: "fitch_proof \<Rightarrow> nat graph" where
  "fitchCitationGraph F =
     Graph (map flNum (flatten F))
       (concat (map (\<lambda>fl. map (\<lambda>m. (m, flNum fl))
          (fCitedLines (flRule fl) @ concat (map (\<lambda>s. [fst s, snd s]) (fCitedSubs (flRule fl)))))
          (flatten F)))"

lemma citedSubs_lt:
  assumes wf: "fitchWF F" and hfl: "fl \<in> set (flatten F)"
      and hs: "s \<in> set (fCitedSubs (flRule fl))"
  shows "fst s \<le> snd s \<and> snd s < flNum fl"
proof -
  obtain a c where s: "s = (a, c)" by (cases s)
  from wf hfl have "citationOK F fl" by (auto simp: fitchWF_def list_all_iff)
  with hs s have lt: "c < flNum fl" by (auto simp: citationOK_def list_all_iff)
  from citationOK_subs [OF wf hfl hs] s have "((a, c), flScope fl) \<in> set (subrefs F)" by simp
  from subrefs_subs_proof [OF this] obtain t where tp: "(t, flScope fl) \<in> set (subs F)"
    and ta: "subAssumeLine t = a" and tc: "subLastLine t = c" by blast
  from sub_head_le_last [OF wf tp] ta tc lt s show ?thesis by simp
qed

text \<open>Proposition 20, corrected.  For a well-formed Fitch proof: the scope tree is
  a rooted tree and the citation graph is a DAG; every cited line is visible to
  the citing line; and every cited subproof is a child of the node the citing line
  belongs to.\<close>

theorem proposition_20_graph:
  assumes wf: "fitchWF F"
  shows "isRootedTree (scopeTree F) [] \<and> isDAG (fitchCitationGraph F) \<and>
    (\<forall>fl \<in> set (flatten F). \<forall>m \<in> set (fCitedLines (flRule fl)).
       \<exists>fm \<in> set (flatten F). flNum fm = m \<and> visible F fm fl) \<and>
    (\<forall>fl \<in> set (flatten F). \<forall>s \<in> set (fCitedSubs (flRule fl)).
       (flScope fl, flScope fl @ [fst s]) \<in> set (edges (scopeTree F)))"
proof (intro conjI ballI)
  show "isRootedTree (scopeTree F) []" by (rule scopeTree_rooted [OF wf])
  show "isDAG (fitchCitationGraph F)"
  proof (rule dag_of_rank_lt [of _ id])
    show "\<forall>e \<in> set (edges (fitchCitationGraph F)). id (fst e) < id (snd e)"
    proof
      fix e assume "e \<in> set (edges (fitchCitationGraph F))"
      then obtain fl m where hfl: "fl \<in> set (flatten F)" and e: "e = (m, flNum fl)"
        and hm: "m \<in> set (fCitedLines (flRule fl))
                 \<or> (\<exists>s \<in> set (fCitedSubs (flRule fl)). m = fst s \<or> m = snd s)"
        by (auto simp: fitchCitationGraph_def)
      from hm have "m < flNum fl"
      proof
        assume "m \<in> set (fCitedLines (flRule fl))"
        then show ?thesis by (rule proposition_20(1) [OF wf hfl])
      next
        assume "\<exists>s \<in> set (fCitedSubs (flRule fl)). m = fst s \<or> m = snd s"
        then obtain s where "s \<in> set (fCitedSubs (flRule fl))" and "m = fst s \<or> m = snd s"
          by blast
        with citedSubs_lt [OF wf hfl] show ?thesis by fastforce
      qed
      with e show "id (fst e) < id (snd e)" by simp
    qed
  qed
next
  fix fl m assume hfl: "fl \<in> set (flatten F)" and hm: "m \<in> set (fCitedLines (flRule fl))"
  from proposition_20(2) [OF wf hfl hm] obtain fm
    where f: "findFL (flatten F) m = Some fm" and pre: "is_prefix (flScope fm) (flScope fl)"
    by blast
  from findFL_Some [OF f] have "flNum fm = m" and "fm \<in> set (flatten F)" by simp_all
  with pre visible_iff [OF wf hfl]
  show "\<exists>fm \<in> set (flatten F). flNum fm = m \<and> visible F fm fl" by blast
next
  fix fl s assume hfl: "fl \<in> set (flatten F)" and hs: "s \<in> set (fCitedSubs (flRule fl))"
  obtain a c where s: "s = (a, c)" by (cases s)
  from citationOK_subs [OF wf hfl hs] s have "((a, c), flScope fl) \<in> set (subrefs F)" by simp
  from subrefs_subs_proof [OF this] obtain t
    where tp: "(t, flScope fl) \<in> set (subs F)" and ta: "subAssumeLine t = a" by blast
  from tp ta s show "(flScope fl, flScope fl @ [fst s]) \<in> set (edges (scopeTree F))"
    by (auto simp: mem_scopeTree_edges)
qed

text \<open>Proposition 20 as stated fails: \<open>CP 2\<close>--\<open>3\<close> in the Section 2 proof cites
  line 3, which belongs to the closed subproof and is not visible to line 4.\<close>

theorem proposition_20_literal_fails:
  "fitchWF sec2_fitch \<and> (3, 4) \<in> set (edges (fitchCitationGraph sec2_fitch)) \<and>
   (\<exists>fm \<in> set (flatten sec2_fitch). \<exists>fl \<in> set (flatten sec2_fitch).
      flNum fm = 3 \<and> flNum fl = 4 \<and> \<not> visible sec2_fitch fm fl)"
proof -
  have wf: "fitchWF sec2_fitch" using correct_sources(5) by (simp add: fitchCorrect_def)
  let ?fm = "FL 3 (Pf \<and>\<^sub>o Qf) (FAndIntro 1 2) [2]"
  let ?fl = "FL 4 (Qf \<longrightarrow>\<^sub>o (Pf \<and>\<^sub>o Qf)) (FCP (2, 3)) []"
  have m: "?fm \<in> set (flatten sec2_fitch)" "?fl \<in> set (flatten sec2_fitch)"
    by (simp_all add: sec2_fitch_def flatten_def)
  have "\<not> visible sec2_fitch ?fm ?fl" using visible_iff [OF wf m(2)] by simp
  moreover have "(3, 4) \<in> set (edges (fitchCitationGraph sec2_fitch))"
    by (simp add: fitchCitationGraph_def sec2_fitch_def flatten_def)
  ultimately show ?thesis using wf m by force
qed

text \<open>Scope is the device Lemmon lacks.  Line 3 of the Section 2 proof cannot be
  cited by a new last line in Fitch; in the Lemmon proof it can
  (Proposition 18).\<close>

theorem fitch_line_unavailable:
  "fitchCorrect sec2_fitch \<and>
   \<not> fitchCorrect (sec2_fitch @ [\<langle>5, (Pf \<and>\<^sub>o Qf) \<or>\<^sub>o Rf, FOrIntroL 3\<rangle>\<^sub>F]) \<and>
   lemmonCorrect (sec2_lemmon @ [\<langle>{1, 2}, 5, (Pf \<and>\<^sub>o Qf) \<or>\<^sub>o Rf, OrIntroL 3\<rangle>\<^sub>L])"
  by eval

end
