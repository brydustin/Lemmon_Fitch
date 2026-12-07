theory LF_Closed_Form_Fresh
  imports LF_Closed_Form_Scope
begin

section \<open>The context read off a source\<close>

lemma mkCtx_sel [simp]:
  "cfP (mkCtx P) = P"
  "cfE (mkCtx P) = remdups (List.map_filter (\<lambda>l. lineEigen P (formula l) (justification l)) P)"
  "cfPre (mkCtx P) = fresh_for (concat (map (\<lambda>l. names (formula l)) P))"
  "cfVb (mkCtx P) = maxlen (concat (map (\<lambda>l. allVars (formula l)) P))"
  "cfPrem (mkCtx P) = (if P = [] then [] else sorted_list_of_set (references (last P)))"
  by (simp_all add: mkCtx_def)

definition srcNames :: "lemmon_proof \<Rightarrow> nm set" where
  "srcNames P = set (concat (map (\<lambda>l. names (formula l)) P))"

definition srcVars :: "lemmon_proof \<Rightarrow> vr set" where
  "srcVars P = set (concat (map (\<lambda>l. allVars (formula l)) P))"

lemma fmAt_Some_mem: "fmAt P k = Some f \<Longrightarrow> \<exists>l \<in> set P. formula l = f \<and> lineNumber l = k"
  by (auto simp: fmAt_def dest: lookupLine_Some)

lemma names_cfFm: "set (names (cfFm (mkCtx P) k)) \<subseteq> srcNames P"
  by (auto simp: cfFm_def srcNames_def split: option.splits dest!: fmAt_Some_mem)

lemma allVars_cfFm: "set (allVars (cfFm (mkCtx P) k)) \<subseteq> srcVars P"
  by (auto simp: cfFm_def srcVars_def split: option.splits dest!: fmAt_Some_mem)

lemma names_fmAt: "fmAt P k = Some f \<Longrightarrow> set (names f) \<subseteq> srcNames P"
  by (auto simp: srcNames_def dest!: fmAt_Some_mem)

lemma instWitnesses_names: "a \<in> set (instWitnesses x p q) \<Longrightarrow> occurs a q"
  by (cases "x \<in> set (fvs p)") (auto simp: instWitnesses_def)

lemma lineEigen_names:
  assumes "lineEigen P phi j = Some c" shows "c \<in> srcNames P"
proof (cases j)
  case (ForallIntro i)
  with assms obtain x p psi ws where f: "fmAt P i = Some psi" and w: "instWitnesses x p psi = c # ws"
    by (auto simp: lineEigen_def split: fm.splits option.splits list.splits)
  from w have "occurs c psi" using instWitnesses_names [of c x p psi] by simp
  with names_fmAt [OF f] show ?thesis by auto
next
  case (ExistsElim m a k)
  with assms obtain x p psi ws where f: "fmAt P a = Some psi" and w: "instWitnesses x p psi = c # ws"
    by (auto simp: lineEigen_def split: fm.splits option.splits list.splits)
  from w have "occurs c psi" using instWitnesses_names [of c x p psi] by simp
  with names_fmAt [OF f] show ?thesis by auto
qed (use assms in \<open>simp_all add: lineEigen_def\<close>)

lemma mem_map_filter: "c \<in> set (List.map_filter f xs) \<longleftrightarrow> (\<exists>x \<in> set xs. f x = Some c)"
  by (induction xs) (auto simp: List.map_filter_simps split: option.splits)

lemma cfE_names: "set (cfE (mkCtx P)) \<subseteq> srcNames P"
  by (auto simp: mem_map_filter dest: lineEigen_names)

section \<open>Fresh names and variables\<close>

lemma nlen_plus: "nlen (a + b) = nlen a + nlen b"
  by (simp add: nlen_def String.plus_literal.rep_eq)

lemma pre_long: "b \<in> srcNames P \<Longrightarrow> nlen b < nlen (cfPre (mkCtx P))"
  using maxlen_ge [of b "concat (map (\<lambda>l. names (formula l)) P)"]
  by (simp add: srcNames_def)

lemma sig_fresh:
  assumes "e \<in> set (cfE (mkCtx P))" shows "sig (mkCtx P) e \<notin> srcNames P"
proof
  assume "sig (mkCtx P) e \<in> srcNames P"
  from pre_long [OF this] assms show False by (simp add: sig_def nlen_plus)
qed

lemma sig_inj:
  assumes b: "b \<in> srcNames P" and e: "e \<in> set (cfE (mkCtx P))"
      and eq: "sig (mkCtx P) b = sig (mkCtx P) e"
  shows "b = e"
proof (cases "b \<in> set (cfE (mkCtx P))")
  case True
  with e eq have "String.explode (cfPre (mkCtx P) + b) = String.explode (cfPre (mkCtx P) + e)"
    by (simp add: sig_def)
  then show ?thesis by (simp add: String.plus_literal.rep_eq String.explode_inject)
next
  case False
  with e eq have "b = sig (mkCtx P) e" by (simp add: sig_def)
  with b sig_fresh [OF e] show ?thesis by simp
qed

lemma nlen_zv: "nlen (zv C i) = cfVb C + 1 + i"
  by (simp add: nlen_def zv_def)

lemma zv_inj: "inj (zv C)"
proof (rule injI)
  fix i j assume "zv C i = zv C j"
  then have "nlen (zv C i) = nlen (zv C j)" by simp
  then show "i = j" by (simp add: nlen_zv)
qed

lemma zv_fresh: "x \<in> srcVars P \<Longrightarrow> zv (mkCtx P) i \<noteq> x"
  using maxlen_ge [of x "concat (map (\<lambda>l. allVars (formula l)) P)"] nlen_zv [of "mkCtx P" i]
  by (auto simp: srcVars_def)

section \<open>Renamings of eigenvariables\<close>

text \<open>A renaming that sends each eigenvariable to itself or to its fresh copy,
  and fixes every other name.\<close>

definition worldOK :: "cf_ctx \<Rightarrow> (nm \<Rightarrow> nm) \<Rightarrow> bool" where
  "worldOK C \<tau> \<longleftrightarrow> (\<forall>b. \<tau> b = b \<or> (b \<in> set (cfE C) \<and> \<tau> b = sig C b))"

lemma worldOK_id: "worldOK C id"
  by (simp add: worldOK_def)

lemma worldOK_sig: "worldOK C (sig C)"
  by (simp add: worldOK_def sig_def)

lemma worldOK_upd: "worldOK C \<tau> \<Longrightarrow> c \<in> set (cfE C) \<Longrightarrow> worldOK C (\<tau>(c := sig C c))"
  by (simp add: worldOK_def)

lemma worldOK_sep:
  assumes w: "worldOK (mkCtx P) \<tau>" and b: "b \<in> srcNames P" and e: "e \<in> set (cfE (mkCtx P))"
      and eq: "\<tau> b = sig (mkCtx P) e"
  shows "b = e"
  using w b e eq sig_fresh [OF e] sig_inj [OF b e] unfolding worldOK_def by metis

lemma worldOK_inj:
  assumes w: "worldOK (mkCtx P) \<tau>" shows "inj_on \<tau> (srcNames P)"
proof (rule inj_onI)
  fix a b assume a: "a \<in> srcNames P" and b: "b \<in> srcNames P" and eq: "\<tau> a = \<tau> b"
  from w have "\<tau> a = a \<or> (a \<in> set (cfE (mkCtx P)) \<and> \<tau> a = sig (mkCtx P) a)"
    by (simp add: worldOK_def)
  then show "a = b"
  proof
    assume ta: "\<tau> a = a"
    from w have "\<tau> b = b \<or> (b \<in> set (cfE (mkCtx P)) \<and> \<tau> b = sig (mkCtx P) b)"
      by (simp add: worldOK_def)
    then show ?thesis
    proof
      assume "\<tau> b = b" with ta eq show ?thesis by simp
    next
      assume "b \<in> set (cfE (mkCtx P)) \<and> \<tau> b = sig (mkCtx P) b"
      with ta eq a sig_fresh show ?thesis by metis
    qed
  next
    assume "a \<in> set (cfE (mkCtx P)) \<and> \<tau> a = sig (mkCtx P) a"
    with eq have "\<tau> b = sig (mkCtx P) a" "a \<in> set (cfE (mkCtx P))" by simp_all
    from worldOK_sep [OF w b this(2) this(1)] show ?thesis by simp
  qed
qed

lemma worldOK_fix: "worldOK C \<tau> \<Longrightarrow> b \<notin> set (cfE C) \<Longrightarrow> \<tau> b = b"
  by (auto simp: worldOK_def)

section \<open>Instantiating the generalised closed form\<close>

lemma uniDepth_abst [simp]: "uniDepth (abst a z f) = uniDepth f"
  by (induction f) auto

lemma fold_genStep_uniDepth: "uniDepth (fold (genStep C) L f) = length L + uniDepth f"
  by (induction L arbitrary: f) (simp_all add: genStep_def)

lemma closedGen_uniDepth: "length (cfE C) \<le> uniDepth (closedGen C k)"
  by (simp add: closedGen_def fold_genStep_uniDepth)

lemma foldr_rn_imps:
  "foldr (\<lambda>ie h. rn (s (snd ie)) (t (snd ie)) h) L (imps As B)
     = imps (map (foldr (\<lambda>ie h. rn (s (snd ie)) (t (snd ie)) h) L) As)
            (foldr (\<lambda>ie h. rn (s (snd ie)) (t (snd ie)) h) L B)"
  by (induction L) (simp_all add: rn_imps comp_def)

theorem closedGen_inst:
  assumes w: "worldOK (mkCtx P) \<tau>"
  shows "instAll (closedGen (mkCtx P) k) (map \<tau> (rev (cfE (mkCtx P))))
           = imps (map (\<lambda>a. mapn \<tau> (cfFm (mkCtx P) a)) (cfDeps (mkCtx P) k))
                  (mapn \<tau> (cfFm (mkCtx P) k))"
proof -
  let ?C = "mkCtx P"
  let ?E = "cfE ?C"
  let ?L = "enumerate 0 ?E"
  let ?R = "foldr (\<lambda>ie h. rn (sig ?C (snd ie)) (\<tau> (snd ie)) h) ?L"
  have sndL: "map snd ?L = ?E" and fstL: "map fst ?L = [0..<length ?E]"
    by (simp_all add: enumerate_eq_zip)
  have sE: "snd ` set ?L = set ?E" using sndL by (simp add: set_map [symmetric] del: set_map)
  have distE: "distinct ?E" by simp
  have EN: "set ?E \<subseteq> srcNames P" by (rule cfE_names)
  have zf: "\<forall>ie \<in> set ?L. zv ?C (fst ie) \<notin> set (allVars (closedCopy ?C k))"
  proof
    fix ie assume "ie \<in> set ?L"
    have "set (allVars (closedCopy ?C k)) \<subseteq> srcVars P"
      using allVars_cfFm [of P] by (auto simp: closedCopy_def allVars_imps)
    with zv_fresh show "zv ?C (fst ie) \<notin> set (allVars (closedCopy ?C k))" by blast
  qed
  have comm: "\<forall>e \<in> snd ` set ?L. \<forall>e' \<in> snd ` set ?L. e \<noteq> e' \<longrightarrow>
                sig ?C e' \<noteq> sig ?C e \<and> \<tau> e' \<noteq> sig ?C e"
  proof (intro ballI impI)
    fix e e' assume e: "e \<in> snd ` set ?L" and e': "e' \<in> snd ` set ?L" and ne: "e \<noteq> e'"
    from e e' sE have eE: "e \<in> set ?E" and e'E: "e' \<in> set ?E" by simp_all
    with EN have e'N: "e' \<in> srcNames P" by auto
    from sig_inj [OF e'N eE] ne show "sig ?C e' \<noteq> sig ?C e \<and> \<tau> e' \<noteq> sig ?C e"
      using worldOK_sep [OF w e'N eE] by auto
  qed
  have step1: "instAll (closedGen ?C k) (map \<tau> (rev ?E)) = ?R (closedCopy ?C k)"
    using instAll_fold_abst [of ?L "zv ?C" "closedCopy ?C k" "sig ?C" \<tau>] zf zv_inj fstL sndL
          distE comm
    by (simp add: closedGen_def genStep_def [abs_def])
  have one: "?R (mapn (sig ?C) phi) = mapn \<tau> phi" if phiN: "set (names phi) \<subseteq> srcNames P" for phi
  proof -
    have "?R (mapn (sig ?C) phi)
            = mapn (\<lambda>b. if b \<in> snd ` set ?L then \<tau> b else sig ?C b) phi"
    proof (rule foldr_rn_mapn [OF phiN])
      show "snd ` set ?L \<subseteq> srcNames P" using EN sE by simp
      show "distinct (map snd ?L)" using sndL by simp
      show "\<forall>b \<in> srcNames P. \<forall>e \<in> snd ` set ?L. sig ?C b = sig ?C e \<longrightarrow> b = e"
        using sig_inj sE by simp
      show "\<forall>b \<in> srcNames P. \<forall>e \<in> snd ` set ?L. \<tau> b = sig ?C e \<longrightarrow> b = e"
        using worldOK_sep [OF w] sE by simp
    qed
    also have "\<dots> = mapn \<tau> phi"
    proof (rule mapn_cong)
      fix b assume "occurs b phi"
      show "(if b \<in> snd ` set ?L then \<tau> b else sig ?C b) = \<tau> b"
        using worldOK_fix [OF w, of b] sE by (auto simp: sig_def)
    qed
    finally show ?thesis .
  qed
  show ?thesis
    unfolding step1 closedCopy_def foldr_rn_imps
    using one names_cfFm [of P] by (simp add: comp_def)
qed

end
