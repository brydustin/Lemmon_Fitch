(*  Title:      LF_Citation_Graph.thy

    The citation graph of a Lemmon proof (Definition 17).  It is a DAG, and
    every line is available to every later line (Proposition 18).  The
    derivation that the unfolding translation builds is the unfolding of this
    graph from the last line, once two corrections are made.  A citation counts
    once per argument position (line 4 of Example 12 cites line 2 twice).  The
    citation of a discharged assumption, the 2 of "2,4 CP", is left out, since
    it binds rather than supplies a subderivation.
*)

theory LF_Citation_Graph
  imports LF_Graph LF_Round_Trip
begin

section \<open>Definition 17 and Proposition 18\<close>

text \<open>Definition 17.  The citation graph of a Lemmon proof: the lines, with an edge
  \<open>m \<rightarrow> n\<close> for each citation of line \<open>m\<close> by line \<open>n\<close>.\<close>

definition citationGraph :: "lemmon_proof \<Rightarrow> nat graph" where
  "citationGraph P =
     Graph (map lineNumber P)
       (concat (map (\<lambda>l. map (\<lambda>m. (m, lineNumber l)) (citedLines (justification l))) P))"

lemma mem_citationGraph_edges:
  "e \<in> set (edges (citationGraph P)) \<longleftrightarrow>
     (\<exists>l \<in> set P. \<exists>m \<in> set (citedLines (justification l)). e = (m, lineNumber l))"
  by (auto simp: citationGraph_def)

text \<open>Proposition 18, first half.  The citation graph of a correct Lemmon proof is
  a DAG whose edges join lines of the proof.\<close>

theorem citationGraph_dag:
  assumes corr: "lemmonCorrect P"
  shows "isDAG (citationGraph P) \<and> closed (citationGraph P)"
proof
  show "isDAG (citationGraph P)"
  proof (rule dag_of_rank_lt [of _ id])
    show "\<forall>e \<in> set (edges (citationGraph P)). id (fst e) < id (snd e)"
      using proposition_18(1) [OF corr] by (auto simp: mem_citationGraph_edges)
  qed
  show "closed (citationGraph P)"
    unfolding closed_def
  proof
    fix e assume "e \<in> set (edges (citationGraph P))"
    then obtain l m where hl: "l \<in> set P" and hm: "m \<in> set (citedLines (justification l))"
      and e: "e = (m, lineNumber l)" by (auto simp: mem_citationGraph_edges)
    from proposition_18(2) [OF corr hl hm] obtain l' where "lookupLine P m = Some l'" by auto
    from lookupLine_Some [OF this] have "m \<in> set (map lineNumber P)" by force
    with hl e show "fst e \<in> set (nodes (citationGraph P)) \<and> snd e \<in> set (nodes (citationGraph P))"
      by (auto simp: citationGraph_def)
  qed
qed

lemma checkFromGen_append:
  "checkFrom_gen A E (P @ [l]) \<longleftrightarrow> checkFrom_gen A E P \<and> lineOK_gen A (E @ P) l"
  by (induction P arbitrary: E) simp_all

text \<open>Proposition 18, second half.  Any line of a correct Lemmon proof may be cited
  by a new last line; nothing in the notation makes a line unavailable.\<close>

theorem lemmon_line_available:
  assumes corr: "lemmonCorrect P" and hl: "l \<in> set P"
      and hN: "\<forall>l' \<in> set P. lineNumber l' < N"
  shows "lemmonCorrect (P @ [ProofLine N (Disj (formula l) \<psi>) (OrIntroL (lineNumber l))
                                (depsOf (depsAt P) (OrIntroL (lineNumber l)) N)])"
proof -
  have nd: "distinct (map lineNumber P)"
    using corr by (simp add: lemmonCorrect_def sorted_wrt_less_distinct)
  have "sorted_wrt (<) (map lineNumber (P @ [ProofLine N (Disj (formula l) \<psi>) (OrIntroL (lineNumber l))
                                (depsOf (depsAt P) (OrIntroL (lineNumber l)) N)]))"
    using corr hN by (auto simp: lemmonCorrect_def sorted_wrt_append)
  moreover have "checkFrom [] (P @ [ProofLine N (Disj (formula l) \<psi>) (OrIntroL (lineNumber l))
                                (depsOf (depsAt P) (OrIntroL (lineNumber l)) N)])"
    using corr lookupLine_mem [OF nd hl]
    by (simp add: lemmonCorrect_def checkFromGen_append lineOK_gen_def fmAt_def)
  ultimately show ?thesis by (simp add: lemmonCorrect_def)
qed

section \<open>The graph the derivation unfolds\<close>

text \<open>The lines a justification takes as subderivations: its citations, less those
  of the assumptions it discharges, in order.\<close>

fun premCites :: "just \<Rightarrow> nat list" where
  "premCites (CP _ c) = [c]"
| "premCites (RAA _ c) = [c]"
| "premCites (OrElim d _ c1 _ c2) = [d, c1, c2]"
| "premCites (ExistsElim m _ c) = [m, c]"
| "premCites j = citedLines j"

lemma premCites_sublist: "subseq (premCites j) (citedLines j)"
  by (cases j) simp_all

text \<open>A citation that is not a subderivation is a discharged assumption.\<close>

lemma mem_citedLines:
  "m \<in> set (citedLines j) \<longleftrightarrow> m \<in> set (premCites j) \<or> m \<in> set (map fst (dischargePairs j))"
  by (cases j) auto

text \<open>The subderivations of line \<open>n\<close>.\<close>

definition premSucc :: "lemmon_proof \<Rightarrow> nat \<Rightarrow> nat list" where
  "premSucc P n = (case lookupLine P n of None \<Rightarrow> [] | Some l \<Rightarrow> premCites (justification l))"

text \<open>The graph the derivation unfolds: each line points to its subderivations,
  once per argument position.  It is Definition 17's graph turned round, without
  the citations of discharged assumptions.\<close>

definition derivGraph :: "lemmon_proof \<Rightarrow> nat graph" where
  "derivGraph P = ofSucc (map lineNumber P) (premSucc P)"

lemma derivGraph_edges:
  assumes nd: "distinct (map lineNumber P)"
  shows "edges (derivGraph P) =
           concat (map (\<lambda>l. map (\<lambda>m. (lineNumber l, m)) (premCites (justification l))) P)"
proof -
  have "\<And>l. l \<in> set P \<Longrightarrow> premSucc P (lineNumber l) = premCites (justification l)"
    by (simp add: premSucc_def lookupLine_mem [OF nd])
  then show ?thesis by (simp add: derivGraph_def ofSucc_def comp_def cong: map_cong)
qed

text \<open>The derivation graph is a sublist of the citation graph turned round.\<close>

theorem derivGraph_sublist:
  assumes nd: "distinct (map lineNumber P)"
  shows "subseq (edges (derivGraph P)) (edges (reverse (citationGraph P)))"
proof -
  have "edges (reverse (citationGraph P))
          = concat (map (\<lambda>l. map (\<lambda>m. (lineNumber l, m)) (citedLines (justification l))) P)"
    by (simp add: reverse_def citationGraph_def map_concat comp_def)
  moreover have "subseq
      (concat (map (\<lambda>l. map (\<lambda>m. (lineNumber l, m)) (premCites (justification l))) P))
      (concat (map (\<lambda>l. map (\<lambda>m. (lineNumber l, m)) (citedLines (justification l))) P))"
    by (rule flatMap_sublist) (rule subseq_map, rule premCites_sublist)
  ultimately show ?thesis by (simp add: derivGraph_edges [OF nd])
qed

section \<open>The unfolding theorem\<close>

text \<open>A derivation as a tree of formulas, children in order.\<close>

fun toTree :: "deriv \<Rightarrow> fm rtree" where
  "toTree (Deriv \<phi> r) = Node \<phi> (map toTree (subDerivs r))"

text \<open>The formula of line \<open>n\<close>.\<close>

definition fmOf :: "lemmon_proof \<Rightarrow> nat \<Rightarrow> fm" where
  "fmOf P n = (case fmAt P n of Some \<phi> \<Rightarrow> \<phi> | None \<Rightarrow> Bot)"

text \<open>One step of unfolding builds a node whose children are the
  subderivations.\<close>

lemma unfoldD_Suc_tree:
  assumes h: "unfoldD (Suc k) P n = Some d"
  shows "\<exists>l ds. lookupLine P n = Some l
           \<and> map (unfoldD k P) (premCites (justification l)) = map Some ds
           \<and> toTree d = Node (formula l) (map toTree ds)"
proof -
  from h obtain l where l: "lookupLine P n = Some l" by (cases "lookupLine P n") auto
  have "\<exists>ds. map (unfoldD k P) (premCites (justification l)) = map Some ds
           \<and> toTree d = Node (formula l) (map toTree ds)"
    using h l by (cases "justification l")
      (auto simp: Cons_eq_map_conv split: option.splits if_splits)
  with l show ?thesis by blast
qed

lemma map_some_eq:
  "map f L = map Some ds \<Longrightarrow> (\<forall>m \<in> set L. \<forall>d. f m = Some d \<longrightarrow> g d = h m)
     \<Longrightarrow> map g ds = map h L"
proof (induction L arbitrary: ds)
  case (Cons m L)
  from Cons.prems(1) obtain d ds' where ds: "ds = d # ds'" and fm: "f m = Some d"
    and rest: "map f L = map Some ds'" by (cases ds) auto
  from Cons.prems(2) fm have "g d = h m" by simp
  moreover have "map g ds' = map h L" using Cons.prems(2) by (intro Cons.IH [OF rest]) simp
  ultimately show ?case by (simp add: ds)
qed simp

theorem unfoldD_tree:
  assumes nd: "distinct (map lineNumber P)"
  shows "unfoldD k P n = Some d
           \<Longrightarrow> toTree d = map_rtree (fmOf P) (graphUnfold (derivGraph P) k n)"
proof (induction k arbitrary: n d)
  case 0
  then show ?case by simp
next
  case (Suc k)
  from unfoldD_Suc_tree [OF Suc.prems] obtain l ds
    where hl: "lookupLine P n = Some l"
      and hds: "map (unfoldD k P) (premCites (justification l)) = map Some ds"
      and ht: "toTree d = Node (formula l) (map toTree ds)" by blast
  from lookupLine_Some [OF hl] have ln: "lineNumber l = n" and lm: "l \<in> set P" by simp_all
  have "n \<in> set (map lineNumber P)" using ln lm by force
  then have "succ (derivGraph P) n = premSucc P n"
    unfolding derivGraph_def by (rule succ_ofSucc [OF nd])
  with hl have hs: "succ (derivGraph P) n = premCites (justification l)"
    by (simp add: premSucc_def)
  have hf: "fmOf P n = formula l" by (simp add: fmOf_def fmAt_def hl)
  have "map toTree ds
          = map (\<lambda>m. map_rtree (fmOf P) (graphUnfold (derivGraph P) k m)) (premCites (justification l))"
    by (rule map_some_eq [OF hds]) (use Suc.IH in blast)
  with ht hs hf show ?case by (simp add: comp_def)
qed

text \<open>The unfolding theorem.  The derivation of a correct Lemmon proof is the
  unfolding of its derivation graph from the last line, each node carrying its
  line's formula.\<close>

theorem toDerivation_unfolds:
  assumes h: "toDerivation P = Inr d"
  shows "toTree d = map_rtree (fmOf P) (graphUnfold (derivGraph P) (Suc (rootLine P)) (rootLine P))"
proof -
  from h have corr: "lemmonCorrect P"
    and u: "unfoldD (Suc (rootLine P)) P (rootLine P) = Some d"
    by (auto simp: toDerivation_def simp del: unfoldD.simps split: if_splits option.splits)
  have nd: "distinct (map lineNumber P)"
    using corr by (simp add: lemmonCorrect_def sorted_wrt_less_distinct)
  from unfoldD_tree [OF nd u] show ?thesis .
qed

section \<open>The two corrections, on the paper's examples\<close>

text \<open>The derivation the unfolding translation builds, as a tree of formulas.\<close>

definition derivTree :: "lemmon_proof \<Rightarrow> fm rtree" where
  "derivTree P = (case toDerivation P of Inr d \<Rightarrow> toTree d | Inl _ \<Rightarrow> Node Bot [])"

text \<open>Example 12 unfolded: line 4 cites line 2 twice, so the tree has two copies
  of it.\<close>

definition ex12_deriv :: deriv where
  "ex12_deriv =
     Deriv ((Pf \<or>\<^sub>o Rf) \<and>\<^sub>o (Qf \<longrightarrow>\<^sub>o (Qf \<and>\<^sub>o Qf)))
       (DAndIntro (Deriv (Pf \<or>\<^sub>o Rf) (DOrIntroL (Deriv Pf (DPremise 1))))
          (Deriv (Qf \<longrightarrow>\<^sub>o (Qf \<and>\<^sub>o Qf))
             (DCP 2 Qf (Deriv (Qf \<and>\<^sub>o Qf) (DAndIntro (Deriv Qf (DAssume 2)) (Deriv Qf (DAssume 2)))))))"

lemma ex12_unfolds: "toDerivation ex12 = Inr ex12_deriv"
  by eval

text \<open>Line 4 of Example 12 cites line 2 twice, and the derivation has two copies of
  it: seven nodes.  With each edge listed once, the unfolding has six.\<close>

theorem ex12_needs_multiplicity:
  "rtSize (derivTree ex12) = 7 \<and>
   rtSize (graphUnfold (derivGraph ex12) (Suc (rootLine ex12)) (rootLine ex12)) = 7 \<and>
   rtSize (graphUnfold (simple (derivGraph ex12)) (Suc (rootLine ex12)) (rootLine ex12)) = 6"
  by eval

text \<open>In \<open>2,3 CP\<close> the \<open>2\<close> binds: it is not a subderivation.  With it as an edge, the
  unfolding of the Section 2 proof has five nodes; the derivation has four.\<close>

theorem sec2_binder_not_child:
  "rtSize (derivTree sec2_lemmon) = 4 \<and>
   rtSize (graphUnfold (reverse (citationGraph sec2_lemmon))
             (Suc (rootLine sec2_lemmon)) (rootLine sec2_lemmon)) = 5"
  by eval

text \<open>Definitions 16 and 17 as written (edges as a set, every citation an edge)
  unfold neither example into its derivation.\<close>

theorem literal_unfolding_fails:
  "rtLabels (map_rtree (fmOf sec2_lemmon)
      (graphUnfold (simple (reverse (citationGraph sec2_lemmon)))
         (Suc (rootLine sec2_lemmon)) (rootLine sec2_lemmon)))
     \<noteq> rtLabels (derivTree sec2_lemmon) \<and>
   rtLabels (map_rtree (fmOf ex12)
      (graphUnfold (simple (reverse (citationGraph ex12))) (Suc (rootLine ex12)) (rootLine ex12)))
     \<noteq> rtLabels (derivTree ex12)"
  by eval

end
