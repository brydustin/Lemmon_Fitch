theory LF_Closed_Form_Steps
  imports LF_Closed_Form_Lines
begin

section \<open>Shapes of the steps\<close>

lemma snd_mem_enumerate: "ie \<in> set (enumerate n xs) \<Longrightarrow> snd ie \<in> set xs"
  by (metis image_eqI list.set_map map_snd_enumerate)

lemma nest_block:
  assumes "nest C bk \<tau> m as pv cnt = (its, e, f, c)"
  shows "numbered its cnt c" "its \<noteq> []" "cnt \<le> e" "c = Suc e" "\<exists>r. last its = FLine e f r"
  using nest_shape [of C bk \<tau> m as pv cnt] unfolding assms block_def by auto

lemma bankStep_shape:
  "bankStep C bk m cnt = (its, bk', c) \<Longrightarrow>
     numbered its cnt c \<and> (isAsm C m \<longrightarrow> bk' = bk) \<and>
     (\<not> isAsm C m \<longrightarrow> (\<exists>u. bk' = (m, u) # bk))"
proof -
  assume run: "bankStep C bk m cnt = (its, bk', c)"
  show ?thesis
  proof (cases "isAsm C m")
    case True with run show ?thesis by (auto simp: bankStep_def)
  next
    case False
    obtain b e f c1 where r1: "nest C bk (sig C) m (cfDeps C m) [] cnt = (b, e, f, c1)"
      by (metis prod_cases4)
    obtain g u h c2 where r2: "genLines C e f (enumerate 0 (cfE C)) c1 = (g, u, h, c2)"
      by (metis prod_cases4)
    from run False r1 r2 have its: "its = b @ g" "bk' = (m, u) # bk" "c = c2"
      by (auto simp: bankStep_def)
    have "numbered b cnt c1" by (rule nest_block(1) [OF r1])
    with genLines_shape [OF r2] its False show ?thesis by (auto intro: numbered_append)
  qed
qed

lemma srcStep_shape:
  "srcStep C pv0 bk m cnt = (its, c) \<Longrightarrow> numbered its cnt c"
proof -
  assume run: "srcStep C pv0 bk m cnt = (its, c)"
  show ?thesis
  proof (cases "m \<in> set (cfPrem C)")
    case True with run show ?thesis by (auto simp: srcStep_def)
  next
    case False
    obtain s e f c' where r: "nest C bk id m (filter (\<lambda>a. a \<notin> set (cfPrem C)) (cfDeps C m)) pv0 cnt
                               = (s, e, f, c')"
      by (metis prod_cases4)
    from run False r have "its = s" "c = c'" by (auto simp: srcStep_def)
    with nest_block(1) [OF r] show ?thesis by simp
  qed
qed

lemma cfSteps_shape: "cfSteps C pv0 bk cnt ls = (its, c) \<Longrightarrow> numbered its cnt c"
proof (induction ls arbitrary: bk cnt its c)
  case Nil then show ?case by simp
next
  case (Cons l ls)
  obtain b bk1 c1 where r1: "bankStep C bk (lineNumber l) cnt = (b, bk1, c1)" by (metis prod_cases3)
  obtain s c2 where r2: "srcStep C pv0 bk1 (lineNumber l) c1 = (s, c2)"
    using surj_pair [of "srcStep C pv0 bk1 (lineNumber l) c1"] by blast
  obtain rest c3 where r3: "cfSteps C pv0 bk1 c2 ls = (rest, c3)"
    using surj_pair [of "cfSteps C pv0 bk1 c2 ls"] by blast
  from Cons.prems r1 r2 r3 have "its = b @ s @ rest" "c = c3" by auto
  with bankStep_shape [OF r1] srcStep_shape [OF r2] Cons.IH [OF r3] show ?case
    by (auto intro: numbered_append)
qed

section \<open>The steps check\<close>

lemma bankStep_good:
  assumes run: "bankStep (mkCtx P) bk (lineNumber l) cnt = (its, bk', c)"
      and cor: "lemmonCorrect P" and l: "l \<in> set P"
      and d: "distinctNums F" and w: "within F its []"
      and bk: "banked F P bk cnt (lineNumber l)" and pr: "premsOK F P"
  shows "allGood F its [] \<and>
         (\<not> isAsm (mkCtx P) (lineNumber l) \<longrightarrow> bankOK F (mkCtx P) bk' c (lineNumber l))"
proof (cases "isAsm (mkCtx P) (lineNumber l)")
  case True with run show ?thesis by (auto simp: bankStep_def)
next
  case False
  let ?C = "mkCtx P"
  let ?m = "lineNumber l"
  let ?L = "enumerate 0 (cfE ?C)"
  obtain b e f c1 where r1: "nest ?C bk (sig ?C) ?m (cfDeps ?C ?m) [] cnt = (b, e, f, c1)"
    by (metis prod_cases4)
  obtain g u h c2 where r2: "genLines ?C e f ?L c1 = (g, u, h, c2)"
    by (metis prod_cases4)
  from run False r1 r2 have its: "its = b @ g" and bb: "bk' = (?m, u) # bk" "c = c2"
    by (auto simp: bankStep_def)
  from w its have wb: "within F b []" and wg: "within F g []" by simp_all
  have deps: "set (cfDeps ?C ?m) = references l"
    using set_cfDeps [OF cor] src_depsAt [OF cor l] by simp
  from nest_good [OF r1 cor l d wb worldOK_sig] deps bk pr
  have gb: "allGood F b []"
    and fb: "f = imps (map (\<lambda>a. mapn (sig ?C) (cfFm ?C a)) (cfDeps ?C ?m)) (mapn (sig ?C) (formula l))"
    by (auto simp: headsOK_def)
  then have fc: "f = closedCopy ?C ?m" by (simp add: closedCopy_def src_cfFm [OF cor l])
  from nest_block(5) [OF r1] obtain r where sh: "b \<noteq> []" "last b = FLine e f r" "c1 = Suc e"
    using nest_block(2,4) [OF r1] by blast
  have eav: "avail F [] e f"
  proof -
    from sh have "within F [FLine e f r] []" using wb by (metis append_butlast_last_id within_append)
    then show ?thesis by (rule avail_line [OF within_line])
  qed
  have zf: "\<forall>ie \<in> set ?L. zv ?C (fst ie) \<notin> set (allVars f)"
  proof
    fix ie assume "ie \<in> set ?L"
    have "set (allVars f) \<subseteq> srcVars P"
      using allVars_cfFm [of P] by (auto simp: fc closedCopy_def allVars_imps)
    with zv_fresh show "zv ?C (fst ie) \<notin> set (allVars f)" by blast
  qed
  have dist: "distinct (map fst ?L)" by (simp add: enumerate_eq_zip)
  have fresh: "\<forall>ie \<in> set ?L. \<forall>fl' \<in> set (flatten F). flRule fl' = FPremise \<longrightarrow>
                 \<not> occurs (sig ?C (snd ie)) (flFm fl')"
  proof (intro ballI impI)
    fix ie fl' assume ie: "ie \<in> set ?L" and fl': "fl' \<in> set (flatten F)" "flRule fl' = FPremise"
    from ie have "snd ie \<in> set (cfE ?C)" by (rule snd_mem_enumerate)
    from sig_fresh [OF this] pr fl' show "\<not> occurs (sig ?C (snd ie)) (flFm fl')"
      by (auto simp: premsOK_def)
  qed
  from genLines_good [OF r2 d wg _ eav zf dist fresh] sh have
    gg: "allGood F g []" "u < c2" "avail F [] u h" "h = fold (genStep ?C) ?L f" by auto
  have hc: "h = closedGen ?C ?m" using gg(4) fc by (simp add: closedGen_def)
  from gg(3) obtain r' sc where "FL u h r' sc \<in> set (flatten F)" "is_prefix sc []"
    by (auto simp: avail_def)
  then have "FL u (closedGen ?C ?m) r' [] \<in> set (flatten F)" using hc by (cases sc) auto
  with gg(2) bb have "bankOK F ?C bk' c ?m" by (auto simp: bankOK_def)
  with gb gg(1) its False show ?thesis by simp
qed

lemma srcStep_good:
  assumes run: "srcStep (mkCtx P) pv0 bk (lineNumber l) cnt = (its, c)"
      and cor: "lemmonCorrect P" and l: "l \<in> set P"
      and d: "distinctNums F" and w: "within F its []"
      and bk: "banked F P bk cnt (lineNumber l)" and pr: "premsOK F P"
      and pv0: "\<forall>a \<in> set (cfPrem (mkCtx P)). provOK F [] (mkCtx P) id pv0 cnt a"
  shows "allGood F its []"
proof (cases "lineNumber l \<in> set (cfPrem (mkCtx P))")
  case True with run show ?thesis by (auto simp: srcStep_def)
next
  case False
  let ?C = "mkCtx P"
  let ?as = "filter (\<lambda>a. a \<notin> set (cfPrem ?C)) (cfDeps ?C (lineNumber l))"
  obtain s e f c' where r: "nest ?C bk id (lineNumber l) ?as pv0 cnt = (s, e, f, c')"
    by (metis prod_cases4)
  from run False r have its: "its = s" by (auto simp: srcStep_def)
  have deps: "set (cfDeps ?C (lineNumber l)) = references l"
    using set_cfDeps [OF cor] src_depsAt [OF cor l] by simp
  have as: "set ?as \<subseteq> references l" using deps by auto
  have pv: "\<forall>a \<in> references l - set ?as. provOK F [] ?C id pv0 cnt a"
    using pv0 deps by auto
  from nest_good [OF r cor l d w [unfolded its] worldOK_id as pv bk _ pr] its show ?thesis
    by (simp add: headsOK_def)
qed

lemma src_sorted_before:
  assumes cor: "lemmonCorrect P" and P: "P = pre @ l # ls"
      and k: "lookupLine P k \<noteq> None" and lt: "k < lineNumber l"
  shows "k \<in> lineNumber ` set pre"
proof -
  from k obtain lk where lk: "lk \<in> set P" "lineNumber lk = k" by (auto dest: lookupLine_Some)
  from cor P have s: "sorted_wrt (<) (map lineNumber (pre @ l # ls))" by (simp add: lemmonCorrect_def)
  have "lk \<notin> set (l # ls)"
  proof
    assume "lk \<in> set (l # ls)"
    then have "lineNumber l \<le> lineNumber lk"
      using s by (auto simp: sorted_wrt_append less_imp_le)
    with lk lt show False by simp
  qed
  with lk P show ?thesis by auto
qed

lemma cfSteps_good:
  assumes run: "cfSteps (mkCtx P) pv0 bk cnt ls = (its, c)"
      and cor: "lemmonCorrect P" and P: "P = pre @ ls"
      and d: "distinctNums F" and w: "within F its []" and pr: "premsOK F P"
      and prior: "\<forall>k \<in> lineNumber ` set pre. \<not> isAsm (mkCtx P) k \<longrightarrow> bankOK F (mkCtx P) bk cnt k"
      and pv0: "\<forall>a \<in> set (cfPrem (mkCtx P)). provOK F [] (mkCtx P) id pv0 cnt a"
  shows "allGood F its []"
  using run P w prior pv0
proof (induction ls arbitrary: pre bk cnt its c)
  case Nil then show ?case by simp
next
  case (Cons l ls)
  let ?C = "mkCtx P"
  obtain b bk1 c1 where r1: "bankStep ?C bk (lineNumber l) cnt = (b, bk1, c1)" by (metis prod_cases3)
  obtain s c2 where r2: "srcStep ?C pv0 bk1 (lineNumber l) c1 = (s, c2)"
    using surj_pair [of "srcStep ?C pv0 bk1 (lineNumber l) c1"] by blast
  obtain rest c3 where r3: "cfSteps ?C pv0 bk1 c2 ls = (rest, c3)"
    using surj_pair [of "cfSteps ?C pv0 bk1 c2 ls"] by blast
  from Cons.prems(1) r1 r2 r3 have its: "its = b @ s @ rest" by auto
  from Cons.prems(3) its have wb: "within F b []" and ws: "within F s []" and wr: "within F rest []"
    by simp_all
  have l: "l \<in> set P" using Cons.prems(2) by simp
  have bkd: "banked F P bk cnt (lineNumber l)"
    unfolding banked_def
    using src_sorted_before [OF cor Cons.prems(2)] Cons.prems(4) by blast
  from bankStep_good [OF r1 cor l d wb bkd pr] have
    gb: "allGood F b []"
    and new: "\<not> isAsm ?C (lineNumber l) \<longrightarrow> bankOK F ?C bk1 c1 (lineNumber l)" by auto
  from bankStep_shape [OF r1] have c1: "cnt \<le> c1" and bk1:
    "isAsm ?C (lineNumber l) \<longrightarrow> bk1 = bk" "\<not> isAsm ?C (lineNumber l) \<longrightarrow> (\<exists>u. bk1 = (lineNumber l, u) # bk)"
    by (auto simp: numbered_def)
  have keep: "bankOK F ?C bk1 c1 k" if "k \<in> lineNumber ` set pre" "\<not> isAsm ?C k" for k
  proof -
    from that Cons.prems(4) have o: "bankOK F ?C bk cnt k" by blast
    from cor Cons.prems(2) that(1) have "k \<noteq> lineNumber l"
      by (auto simp: lemmonCorrect_def sorted_wrt_append)
    with bk1 have "map_of bk1 k = map_of bk k" by (cases "isAsm ?C (lineNumber l)") auto
    with bankOK_mono [OF o c1] show ?thesis by (simp add: bankOK_def)
  qed
  have bkd1: "banked F P bk1 c1 (lineNumber l)"
    unfolding banked_def using src_sorted_before [OF cor Cons.prems(2)] keep by blast
  have pv1: "\<forall>a \<in> set (cfPrem ?C). provOK F [] ?C id pv0 c1 a"
    using Cons.prems(5) c1 provOK_cnt by blast
  have gs: "allGood F s []" by (rule srcStep_good [OF r2 cor l d ws bkd1 pr pv1])
  from srcStep_shape [OF r2] have c2: "c1 \<le> c2" by (simp add: numbered_def)
  have prior': "\<forall>k \<in> lineNumber ` set (pre @ [l]). \<not> isAsm ?C k \<longrightarrow> bankOK F ?C bk1 c2 k"
  proof (intro ballI impI)
    fix k assume k: "k \<in> lineNumber ` set (pre @ [l])" and na: "\<not> isAsm ?C k"
    have "bankOK F ?C bk1 c1 k"
    proof (cases "k = lineNumber l")
      case True with new na show ?thesis by simp
    next
      case False with k na keep show ?thesis by auto
    qed
    from bankOK_mono [OF this c2] show "bankOK F ?C bk1 c2 k" .
  qed
  have pv2: "\<forall>a \<in> set (cfPrem ?C). provOK F [] ?C id pv0 c2 a"
    using pv1 c2 provOK_cnt by blast
  have P': "P = (pre @ [l]) @ ls" using Cons.prems(2) by simp
  from Cons.IH [OF r3 P' wr prior' pv2] have "allGood F rest []" .
  with gb gs its show ?case by simp
qed

end
