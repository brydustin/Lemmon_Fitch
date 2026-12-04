(*  Title:      LF_Graph.thy

    Definitions 14-16 of the paper: directed graphs, DAGs, rooted trees, and
    unfolding, with the three facts the paper states about unfolding.  The
    unfolding of a rooted tree repeats no node and contains every node.  A
    shared node appears more than once.  The unfolding may be exponentially
    larger than the graph.

    The edges form a list, so an edge listed twice is two edges.  Definition 14
    has a set; LF_Citation_Graph shows that the citation graph needs the
    multiplicity.
*)

theory LF_Graph
  imports "HOL-Library.Multiset" "HOL-Library.Sublist"
begin

section \<open>Finite trees with ordered children\<close>

text \<open>A finite tree with labelled nodes, each node's children in order.\<close>

datatype 'a rtree = Node 'a "'a rtree list"

text \<open>The labels, the root first and then each subtree in turn.\<close>

primrec rtLabels :: "'a rtree \<Rightarrow> 'a list" where
  "rtLabels (Node a ts) = a # concat (map rtLabels ts)"

text \<open>The number of nodes.\<close>

definition rtSize :: "'a rtree \<Rightarrow> nat" where
  "rtSize t = length (rtLabels t)"

section \<open>Some arithmetic on lists of numbers\<close>

lemma sum_comm:
  "(\<Sum>a\<leftarrow>xs. \<Sum>b\<leftarrow>ys. f a b) = (\<Sum>b\<leftarrow>ys. \<Sum>a\<leftarrow>xs. f a b :: nat)"
  by (induction xs) (simp_all add: sum_list_addf)

lemma le_sum_map: "x \<in> set L \<Longrightarrow> f x \<le> (\<Sum>y\<leftarrow>L. f y :: nat)"
  by (induction L) auto

lemma length_le_sum_map:
  "(\<And>x. x \<in> set L \<Longrightarrow> 1 \<le> f x) \<Longrightarrow> length L \<le> (\<Sum>x\<leftarrow>L. f x :: nat)"
  by (induction L) (auto, fastforce)

lemma nodup_of_count_le_one: "(\<And>a. count_list L a \<le> 1) \<Longrightarrow> distinct L"
proof (induction L)
  case (Cons x L)
  from Cons.prems [of x] have "x \<notin> set L" by (simp add: count_list_0_iff)
  moreover have "count_list L a \<le> 1" for a
    using Cons.prems [of a] by (simp split: if_splits)
  ultimately show ?case using Cons.IH by simp
qed simp

lemma count_list_distinct: "distinct L \<Longrightarrow> count_list L a = (if a \<in> set L then 1 else 0)"
  by (simp add: distinct_count_atmost_1 flip: count_mset)

lemma count_list_concat: "count_list (concat xss) x = (\<Sum>xs\<leftarrow>xss. count_list xs x)"
  by (induction xss) simp_all

text \<open>Sublists, which the scope tree and the citation graph use.\<close>

lemma subseq_distinct: "subseq xs ys \<Longrightarrow> distinct ys \<Longrightarrow> distinct xs"
  by (induction rule: list_emb.induct) (auto dest: list_emb_set)

lemma flatMap_sublist:
  "(\<And>x. x \<in> set L \<Longrightarrow> subseq (f x) (g x)) \<Longrightarrow> subseq (concat (map f L)) (concat (map g L))"
  by (induction L) (simp_all add: list_emb_append_mono)

section \<open>Definitions 14 and 15\<close>

text \<open>Definition 14, finite: nodes, and edges as ordered pairs.  The pair \<open>(m, n)\<close>
  is an edge \<open>m \<rightarrow> n\<close>, and \<open>m\<close> is a parent of \<open>n\<close>.  An edge listed twice is two
  edges.\<close>

datatype 'a graph = Graph (nodes: "'a list") (edges: "('a \<times> 'a) list")

text \<open>The nodes \<open>n\<close> points to, in order, once per edge.\<close>

definition succ :: "'a graph \<Rightarrow> 'a \<Rightarrow> 'a list" where
  "succ G n = map snd (filter (\<lambda>e. fst e = n) (edges G))"

text \<open>The edges into \<open>n\<close>.\<close>

definition inEdges :: "'a graph \<Rightarrow> 'a \<Rightarrow> ('a \<times> 'a) list" where
  "inEdges G n = filter (\<lambda>e. snd e = n) (edges G)"

text \<open>The number of parents of \<open>n\<close>, an edge listed twice counting twice.\<close>

definition parentCount :: "'a graph \<Rightarrow> 'a \<Rightarrow> nat" where
  "parentCount G n = length (inEdges G n)"

text \<open>A node is shared when it has more than one parent.\<close>

definition shared :: "'a graph \<Rightarrow> 'a \<Rightarrow> bool" where
  "shared G n \<longleftrightarrow> 2 \<le> parentCount G n"

text \<open>Every edge joins two nodes.\<close>

definition closed :: "'a graph \<Rightarrow> bool" where
  "closed G \<longleftrightarrow> (\<forall>e \<in> set (edges G). fst e \<in> set (nodes G) \<and> snd e \<in> set (nodes G))"

text \<open>A path: a nonempty sequence of nodes, each joined to the next by an edge.\<close>

fun isPath :: "'a graph \<Rightarrow> 'a list \<Rightarrow> bool" where
  "isPath G [] \<longleftrightarrow> False"
| "isPath G [n] \<longleftrightarrow> n \<in> set (nodes G)"
| "isPath G (m # n # rest) \<longleftrightarrow>
     m \<in> set (nodes G) \<and> (m, n) \<in> set (edges G) \<and> isPath G (n # rest)"

text \<open>A path from \<open>r\<close> to \<open>n\<close>.\<close>

definition pathFromTo :: "'a graph \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a list \<Rightarrow> bool" where
  "pathFromTo G r n p \<longleftrightarrow> isPath G p \<and> hd p = r \<and> last p = n"

text \<open>A cycle: a path with at least one edge that returns to its first node.\<close>

definition isCycle :: "'a graph \<Rightarrow> 'a list \<Rightarrow> bool" where
  "isCycle G p \<longleftrightarrow> isPath G p \<and> 2 \<le> length p \<and> hd p = last p"

text \<open>Definition 15.  A directed acyclic graph has no cycle.\<close>

definition isDAG :: "'a graph \<Rightarrow> bool" where
  "isDAG G \<longleftrightarrow> (\<forall>p. \<not> isCycle G p)"

definition reaches :: "'a graph \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool" where
  "reaches G r n \<longleftrightarrow> (\<exists>p. pathFromTo G r n p)"

text \<open>Definition 15.  A rooted tree: a DAG with a root from which every node is
  reachable, every node other than the root having exactly one parent.\<close>

definition isRootedTree :: "'a graph \<Rightarrow> 'a \<Rightarrow> bool" where
  "isRootedTree G r \<longleftrightarrow>
     isDAG G \<and> r \<in> set (nodes G) \<and>
     (\<forall>n \<in> set (nodes G). n \<noteq> r \<longrightarrow> parentCount G n = 1) \<and>
     (\<forall>n \<in> set (nodes G). reaches G r n)"

text \<open>Definition 16.  The unfolding from \<open>r\<close>, cut at depth \<open>k\<close>.  Its nodes are the
  paths from \<open>r\<close>: a node listed twice among the successors of \<open>m\<close> gives two
  subtrees.\<close>

fun graphUnfold :: "'a graph \<Rightarrow> nat \<Rightarrow> 'a \<Rightarrow> 'a rtree" where
  "graphUnfold G 0 r = Node r []"
| "graphUnfold G (Suc k) r = Node r (map (graphUnfold G k) (succ G r))"

text \<open>The copies of \<open>n\<close> in the unfolding from \<open>r\<close>.\<close>

definition copies :: "'a graph \<Rightarrow> nat \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> nat" where
  "copies G k r n = count_list (rtLabels (graphUnfold G k r)) n"

text \<open>The graph on \<open>ns\<close> in which each \<open>n\<close> points to the entries of \<open>f n\<close>, in
  order.\<close>

definition ofSucc :: "'a list \<Rightarrow> ('a \<Rightarrow> 'a list) \<Rightarrow> 'a graph" where
  "ofSucc ns f = Graph ns (concat (map (\<lambda>n. map (\<lambda>m. (n, m)) (f n)) ns))"

text \<open>The graph with every edge turned round.\<close>

definition reverse :: "'a graph \<Rightarrow> 'a graph" where
  "reverse G = Graph (nodes G) (map prod.swap (edges G))"

text \<open>Definition 14 as written: the edges as a set, each listed once.\<close>

definition simple :: "'a graph \<Rightarrow> 'a graph" where
  "simple G = Graph (nodes G) (remdups (edges G))"

section \<open>Paths\<close>

lemma mem_succ: "n \<in> set (succ G m) \<longleftrightarrow> (m, n) \<in> set (edges G)"
  by (force simp: succ_def)

lemma mem_inEdges: "e \<in> set (inEdges G n) \<longleftrightarrow> e \<in> set (edges G) \<and> snd e = n"
  by (simp add: inEdges_def)

lemma isPath_append_edge:
  "isPath G p \<Longrightarrow> last p = m \<Longrightarrow> (m, n) \<in> set (edges G) \<Longrightarrow> n \<in> set (nodes G)
     \<Longrightarrow> isPath G (p @ [n])"
  by (induction G p rule: isPath.induct) auto

lemma reaches_edge:
  assumes "reaches G r m" and "(m, n) \<in> set (edges G)" and "n \<in> set (nodes G)"
  shows "reaches G r n"
proof -
  from assms(1) obtain p where p: "isPath G p" "hd p = r" "last p = m"
    by (auto simp: reaches_def pathFromTo_def)
  then have "p \<noteq> []" by auto
  with p assms(2,3) have "pathFromTo G r n (p @ [n])"
    by (simp add: pathFromTo_def isPath_append_edge)
  then show ?thesis by (auto simp: reaches_def)
qed

section \<open>A rank that rises along every edge rules out cycles\<close>

lemma rank_lt_of_path:
  assumes h: "\<forall>e \<in> set (edges G). rank (fst e) < (rank (snd e) :: nat)"
  shows "isPath G p \<Longrightarrow> 2 \<le> length p \<Longrightarrow> rank (hd p) < rank (last p)"
proof (induction p rule: induct_list012)
  case (3 x y zs)
  from "3.prems"(1) have e: "(x, y) \<in> set (edges G)" and p: "isPath G (y # zs)" by simp_all
  from h e have xy: "rank x < rank y" by auto
  show ?case
  proof (cases zs)
    case Nil
    with xy show ?thesis by simp
  next
    case (Cons z zs')
    from "3.IH"(2) [OF p] Cons have "rank y < rank (last (y # zs))" by simp
    with xy Cons show ?thesis by simp
  qed
qed simp_all

lemma rank_gt_of_path:
  assumes h: "\<forall>e \<in> set (edges G). rank (snd e) < (rank (fst e) :: nat)"
  shows "isPath G p \<Longrightarrow> 2 \<le> length p \<Longrightarrow> rank (last p) < rank (hd p)"
proof (induction p rule: induct_list012)
  case (3 x y zs)
  from "3.prems"(1) have e: "(x, y) \<in> set (edges G)" and p: "isPath G (y # zs)" by simp_all
  from h e have xy: "rank y < rank x" by auto
  show ?case
  proof (cases zs)
    case Nil
    with xy show ?thesis by simp
  next
    case (Cons z zs')
    from "3.IH"(2) [OF p] Cons have "rank (last (y # zs)) < rank y" by simp
    with xy Cons show ?thesis by simp
  qed
qed simp_all

lemma dag_of_rank_lt:
  assumes "\<forall>e \<in> set (edges G). rank (fst e) < (rank (snd e) :: nat)"
  shows "isDAG G"
  unfolding isDAG_def isCycle_def using rank_lt_of_path [OF assms] by fastforce

lemma dag_of_rank_gt:
  assumes "\<forall>e \<in> set (edges G). rank (snd e) < (rank (fst e) :: nat)"
  shows "isDAG G"
  unfolding isDAG_def isCycle_def using rank_gt_of_path [OF assms] by fastforce

section \<open>Counting the copies of a node in the unfolding\<close>

lemma labels_unfold_succ:
  "rtLabels (graphUnfold G (Suc k) r)
     = r # concat (map (\<lambda>m. rtLabels (graphUnfold G k m)) (succ G r))"
  by (simp add: comp_def)

lemma copies_zero: "copies G 0 r n = (if r = n then 1 else 0)"
  by (simp add: copies_def)

text \<open>Counting by the first edge of a path.\<close>

lemma copies_succ:
  "copies G (Suc k) r n = (if r = n then 1 else 0) + (\<Sum>m\<leftarrow>succ G r. copies G k m n)"
  by (simp add: copies_def count_list_concat comp_def)

lemma filter_count_swap:
  "(\<Sum>e\<leftarrow>filter (\<lambda>e. fst e = r) E. if snd e = n then 1 else 0)
     = (\<Sum>e\<leftarrow>filter (\<lambda>e. snd e = n) E. if r = fst e then 1 else (0 :: nat))"
  by (induction E) auto

lemma succ_count:
  "(\<Sum>m\<leftarrow>succ G r. if m = n then 1 else 0)
     = (\<Sum>e\<leftarrow>inEdges G n. if r = fst e then 1 else (0 :: nat))"
  using filter_count_swap [where E = "edges G"] by (simp add: succ_def inEdges_def comp_def)

text \<open>Counting by the last edge of a path: a copy of \<open>n\<close> is the root, or a copy of
  a parent of \<open>n\<close> one level up.\<close>

lemma copies_last:
  "copies G (Suc k) r n
     = (if r = n then 1 else 0) + (\<Sum>e\<leftarrow>inEdges G n. copies G k r (fst e))"
proof (induction k arbitrary: r)
  case 0
  show ?case by (simp add: copies_succ copies_zero succ_count)
next
  case (Suc k)
  have "copies G (Suc (Suc k)) r n
      = (if r = n then 1 else 0)
        + (\<Sum>m\<leftarrow>succ G r. (if m = n then 1 else 0) + (\<Sum>e\<leftarrow>inEdges G n. copies G k m (fst e)))"
    by (simp add: copies_succ [of G "Suc k"] Suc.IH)
  also have "\<dots> = (if r = n then 1 else 0)
        + ((\<Sum>m\<leftarrow>succ G r. if m = n then 1 else 0)
           + (\<Sum>m\<leftarrow>succ G r. \<Sum>e\<leftarrow>inEdges G n. copies G k m (fst e)))"
    by (simp only: sum_list_addf)
  also have "\<dots> = (if r = n then 1 else 0)
        + ((\<Sum>e\<leftarrow>inEdges G n. if r = fst e then 1 else 0)
           + (\<Sum>e\<leftarrow>inEdges G n. \<Sum>m\<leftarrow>succ G r. copies G k m (fst e)))"
    by (simp only: succ_count sum_comm [where xs = "succ G r"])
  also have "\<dots> = (if r = n then 1 else 0) + (\<Sum>e\<leftarrow>inEdges G n. copies G (Suc k) r (fst e))"
    by (simp only: copies_succ sum_list_addf)
  finally show ?case .
qed

lemma copies_pos_of_path:
  "pathFromTo G r n p \<Longrightarrow> length p \<le> k + 1 \<Longrightarrow> 1 \<le> copies G k r n"
proof (induction p arbitrary: k r)
  case Nil
  then show ?case by (simp add: pathFromTo_def)
next
  case (Cons a p)
  from Cons.prems(1) have r: "r = a" by (simp add: pathFromTo_def)
  show ?case
  proof (cases p)
    case Nil
    with Cons.prems(1) r have "n = r" by (simp add: pathFromTo_def)
    then show ?thesis by (cases k) (simp_all add: copies_zero copies_succ)
  next
    case p: (Cons b rest)
    from Cons.prems(1) p r have e: "(a, b) \<in> set (edges G)" and pb: "pathFromTo G b n p"
      by (simp_all add: pathFromTo_def)
    from Cons.prems(2) p obtain k' where k: "k = Suc k'" by (cases k) auto
    have ih: "1 \<le> copies G k' b n"
      by (rule Cons.IH [OF pb]) (use Cons.prems(2) k in simp)
    from e have "b \<in> set (succ G a)" by (simp add: mem_succ)
    then have "copies G k' b n \<le> (\<Sum>m\<leftarrow>succ G a. copies G k' m n)" by (rule le_sum_map)
    with ih k r show ?thesis by (simp add: copies_succ)
  qed
qed

lemma labels_unfold_mem:
  assumes hc: "closed G"
  shows "r \<in> set (nodes G) \<Longrightarrow> x \<in> set (rtLabels (graphUnfold G k r)) \<Longrightarrow> x \<in> set (nodes G)"
proof (induction k arbitrary: r)
  case 0
  then show ?case by simp
next
  case (Suc k)
  from Suc.prems(2) consider "x = r"
    | m where "m \<in> set (succ G r)" "x \<in> set (rtLabels (graphUnfold G k m))"
    by (auto simp: labels_unfold_succ)
  then show ?case
  proof cases
    case 1
    with Suc.prems(1) show ?thesis by simp
  next
    case 2
    from 2(1) hc have "m \<in> set (nodes G)" by (auto simp: mem_succ closed_def)
    from Suc.IH [OF this 2(2)] show ?thesis .
  qed
qed

section \<open>The unfolding of a rooted tree is the tree itself\<close>

lemma root_no_parent:
  assumes T: "isRootedTree G r" and hc: "closed G"
  shows "inEdges G r = []"
proof (rule ccontr)
  assume "inEdges G r \<noteq> []"
  then obtain e where "e \<in> set (inEdges G r)" by (cases "inEdges G r") auto
  then have pe: "(fst e, r) \<in> set (edges G)" by (auto simp: mem_inEdges)
  with hc have "fst e \<in> set (nodes G)" by (auto simp: closed_def)
  with T obtain path where hp: "isPath G path" "hd path = r" "last path = fst e"
    by (auto simp: isRootedTree_def reaches_def pathFromTo_def)
  then have ne: "path \<noteq> []" by auto
  from T have rm: "r \<in> set (nodes G)" by (simp add: isRootedTree_def)
  from isPath_append_edge [OF hp(1) hp(3) pe rm] hp(2) ne
  have "isCycle G (path @ [r])" by (simp add: isCycle_def Suc_le_eq)
  with T show False by (simp add: isRootedTree_def isDAG_def)
qed

text \<open>In a rooted tree no node is repeated in the unfolding.\<close>

lemma tree_copies_le_one:
  assumes T: "isRootedTree G r" and hc: "closed G"
  shows "copies G k r n \<le> 1"
proof (induction k arbitrary: n)
  case 0
  show ?case by (simp add: copies_zero)
next
  case (Suc k)
  show ?case
  proof (cases "r = n")
    case True
    with root_no_parent [OF T hc] show ?thesis by (simp add: copies_last)
  next
    case rn: False
    show ?thesis
    proof (cases "n \<in> set (nodes G)")
      case True
      with T rn have "parentCount G n = 1" by (auto simp: isRootedTree_def)
      then obtain e where "inEdges G n = [e]" by (auto simp: parentCount_def length_Suc_conv)
      with rn Suc.IH [of "fst e"] show ?thesis by (simp add: copies_last)
    next
      case False
      have "inEdges G n = []"
      proof (rule ccontr)
        assume "inEdges G n \<noteq> []"
        then obtain e where "e \<in> set (inEdges G n)" by (cases "inEdges G n") auto
        with hc False show False by (auto simp: mem_inEdges closed_def)
      qed
      with rn show ?thesis by (simp add: copies_last)
    qed
  qed
qed

theorem tree_unfold_nodup:
  assumes "isRootedTree G r" and "closed G"
  shows "distinct (rtLabels (graphUnfold G k r))"
  by (rule nodup_of_count_le_one) (use tree_copies_le_one [OF assms] in \<open>simp add: copies_def\<close>)

text \<open>The unfolding of a tree is itself: deep enough, the unfolding of a rooted
  tree lists each node exactly once.\<close>

theorem tree_unfold_perm:
  assumes T: "isRootedTree G r" and hc: "closed G" and hd: "distinct (nodes G)"
  shows "\<exists>k0. \<forall>k \<ge> k0. mset (rtLabels (graphUnfold G k r)) = mset (nodes G)"
proof -
  from T have "\<forall>n \<in> set (nodes G). \<exists>p. pathFromTo G r n p"
    by (simp add: isRootedTree_def reaches_def)
  then obtain pf where pf: "\<And>n. n \<in> set (nodes G) \<Longrightarrow> pathFromTo G r n (pf n)"
    by metis
  define k0 where "k0 = (\<Sum>n\<leftarrow>nodes G. length (pf n))"
  have "mset (rtLabels (graphUnfold G k r)) = mset (nodes G)" if k: "k0 \<le> k" for k
  proof (rule multiset_eqI)
    fix a
    show "count (mset (rtLabels (graphUnfold G k r))) a = count (mset (nodes G)) a"
    proof (cases "a \<in> set (nodes G)")
      case True
      have "length (pf a) \<le> k0" unfolding k0_def using True by (rule le_sum_map)
      with k have "1 \<le> copies G k r a" by (intro copies_pos_of_path [OF pf [OF True]]) simp
      moreover have "copies G k r a \<le> 1" by (rule tree_copies_le_one [OF T hc])
      ultimately show ?thesis using hd True by (simp add: copies_def count_mset count_list_distinct)
    next
      case False
      moreover have "a \<notin> set (rtLabels (graphUnfold G k r))"
        using labels_unfold_mem [OF hc] T False by (auto simp: isRootedTree_def)
      ultimately show ?thesis by (simp add: count_mset)
    qed
  qed
  then show ?thesis by blast
qed

text \<open>Sharing repeats a node: a node with two parents reachable from the root
  appears twice in the unfolding.\<close>

theorem shared_copies:
  assumes hs: "shared G n"
      and hr: "\<forall>e \<in> set (inEdges G n). \<exists>p. pathFromTo G r (fst e) p \<and> length p \<le> k + 1"
  shows "2 \<le> copies G (Suc k) r n"
proof -
  have "length (inEdges G n) \<le> (\<Sum>e\<leftarrow>inEdges G n. copies G k r (fst e))"
  proof (rule length_le_sum_map)
    fix e assume "e \<in> set (inEdges G n)"
    with hr obtain p where "pathFromTo G r (fst e) p" and "length p \<le> k + 1" by blast
    then show "1 \<le> copies G k r (fst e)" by (rule copies_pos_of_path)
  qed
  with hs show ?thesis by (simp add: copies_last shared_def parentCount_def)
qed

theorem shared_not_nodup:
  assumes "shared G n"
      and "\<forall>e \<in> set (inEdges G n). \<exists>p. pathFromTo G r (fst e) p \<and> length p \<le> k + 1"
  shows "\<not> distinct (rtLabels (graphUnfold G (Suc k) r))"
proof
  assume d: "distinct (rtLabels (graphUnfold G (Suc k) r))"
  have "copies G (Suc k) r n \<le> 1" unfolding copies_def count_list_distinct [OF d] by simp
  with shared_copies [OF assms] show False by simp
qed

section \<open>Graphs given by successor lists\<close>

lemma succ_ofSucc:
  assumes "distinct ns" and "n \<in> set ns"
  shows "succ (ofSucc ns f) n = f n"
  using assms
proof (induction ns)
  case (Cons m ns)
  show ?case
  proof (cases "m = n")
    case True
    with Cons.prems(1) have "n \<notin> set ns" by simp
    then have "filter (\<lambda>e. fst e = n) (concat (map (\<lambda>x. map (Pair x) (f x)) ns)) = []"
      by (auto simp: filter_empty_conv)
    with True show ?thesis by (simp add: succ_def ofSucc_def filter_map comp_def)
  next
    case False
    with Cons have "succ (ofSucc ns f) n = f n" by simp
    with False show ?thesis by (simp add: succ_def ofSucc_def filter_map comp_def)
  qed
qed simp

section \<open>The unfolding may be exponentially larger\<close>

text \<open>Node \<open>2j+2\<close> points to \<open>2j+1\<close> and to \<open>2j\<close>; node \<open>2j+1\<close> points to \<open>2j\<close>.\<close>

definition ladderSucc :: "nat \<Rightarrow> nat list" where
  "ladderSucc m = (if m = 0 then [] else if m mod 2 = 1 then [m - 1] else [m - 1, m - 2])"

text \<open>A ladder of \<open>n\<close> rungs: \<open>2n+1\<close> nodes and \<open>3n\<close> edges.\<close>

definition ladder :: "nat \<Rightarrow> nat graph" where
  "ladder n = ofSucc [0..<2 * n + 1] ladderSucc"

definition ladderSize :: "nat \<Rightarrow> nat" where
  "ladderSize m = (if m mod 2 = 0 then 3 * 2 ^ (m div 2) - 2 else 3 * 2 ^ (m div 2) - 1)"

lemma ladderSize_even: "m mod 2 = 0 \<Longrightarrow> ladderSize m = 3 * 2 ^ (m div 2) - 2"
  by (simp add: ladderSize_def)

lemma ladderSize_odd: "m mod 2 = 1 \<Longrightarrow> ladderSize m = 3 * 2 ^ (m div 2) - 1"
  by (simp add: ladderSize_def)

lemma size_unfold_succ:
  "rtSize (graphUnfold G (Suc k) r) = 1 + (\<Sum>m\<leftarrow>succ G r. rtSize (graphUnfold G k m))"
  by (simp add: rtSize_def length_concat comp_def)

lemma ladder_unfold_size_aux:
  "m \<le> 2 * n \<Longrightarrow> m < k \<Longrightarrow> rtSize (graphUnfold (ladder n) k m) = ladderSize m"
proof (induction m arbitrary: k rule: less_induct)
  case (less m)
  from less.prems(2) obtain k' where k: "k = Suc k'" by (cases k) auto
  have hs: "succ (ladder n) m = ladderSucc m"
    unfolding ladder_def using less.prems(1) by (intro succ_ofSucc) auto
  have sz: "rtSize (graphUnfold (ladder n) k m)
              = 1 + (\<Sum>x\<leftarrow>ladderSucc m. rtSize (graphUnfold (ladder n) k' x))"
    by (simp only: k size_unfold_succ hs)
  show ?case
  proof (cases "m = 0")
    case True
    with sz show ?thesis by (simp add: ladderSucc_def ladderSize_def)
  next
    case m0: False
    show ?thesis
    proof (cases "m mod 2 = 1")
      case True
      have ih: "rtSize (graphUnfold (ladder n) k' (m - 1)) = ladderSize (m - 1)"
        using less.prems k m0 by (intro less.IH) auto
      have m1: "(m - 1) mod 2 = 0" "(m - 1) div 2 = m div 2" using True m0 by presburger+
      obtain x :: nat where x: "2 ^ (m div 2) = x" "1 \<le> x" by simp
      have "rtSize (graphUnfold (ladder n) k m) = 1 + ladderSize (m - 1)"
        using sz ih True m0 by (simp add: ladderSucc_def)
      also have "\<dots> = 1 + (3 * x - 2)" using m1 x(1) by (simp add: ladderSize_def)
      also have "\<dots> = 3 * x - 1" using x(2) by arith
      also have "\<dots> = ladderSize m" using True x(1) by (simp add: ladderSize_def)
      finally show ?thesis .
    next
      case False
      then have ev: "m mod 2 = 0" by presburger
      have ih1: "rtSize (graphUnfold (ladder n) k' (m - 1)) = ladderSize (m - 1)"
        using less.prems k m0 by (intro less.IH) auto
      have ih2: "rtSize (graphUnfold (ladder n) k' (m - 2)) = ladderSize (m - 2)"
        using less.prems k m0 by (intro less.IH) auto
      from ev m0 obtain j where j: "m div 2 = Suc j" by (cases "m div 2") auto
      have m2: "(m - 1) mod 2 = 1" "(m - 1) div 2 = j" "(m - 2) mod 2 = 0" "(m - 2) div 2 = j"
        using ev m0 j by presburger+
      obtain y :: nat where y: "2 ^ j = y" "1 \<le> y" by simp
      have "rtSize (graphUnfold (ladder n) k m) = 1 + (ladderSize (m - 1) + ladderSize (m - 2))"
        using sz ih1 ih2 ev m0 by (simp add: ladderSucc_def)
      also have "\<dots> = 1 + ((3 * y - 1) + (3 * y - 2))" using m2 y(1) by (simp add: ladderSize_def)
      also have "\<dots> = 3 * (2 * y) - 2" using y(2) by arith
      also have "\<dots> = ladderSize m" using ev j y(1) by (simp add: ladderSize_def)
      finally show ?thesis .
    qed
  qed
qed

text \<open>Exponential unfolding.  The ladder of \<open>n\<close> rungs has \<open>2n+1\<close> nodes; its
  unfolding from the top has \<open>3\<cdot>2\<^sup>n \<minus> 2\<close>.\<close>

theorem ladder_unfold_size:
  "length (nodes (ladder n)) = 2 * n + 1 \<and> isDAG (ladder n)
   \<and> rtSize (graphUnfold (ladder n) (2 * n + 1) (2 * n)) = 3 * 2 ^ n - 2"
proof (intro conjI)
  show "length (nodes (ladder n)) = 2 * n + 1" by (simp add: ladder_def ofSucc_def)
  show "isDAG (ladder n)"
  proof (rule dag_of_rank_gt [of _ id])
    show "\<forall>e \<in> set (edges (ladder n)). id (snd e) < id (fst e)"
      by (auto simp: ladder_def ofSucc_def ladderSucc_def split: if_splits)
  qed
  show "rtSize (graphUnfold (ladder n) (2 * n + 1) (2 * n)) = 3 * 2 ^ n - 2"
    by (subst ladder_unfold_size_aux [of "2 * n" n "2 * n + 1"]) (simp_all add: ladderSize_def)
qed

end
