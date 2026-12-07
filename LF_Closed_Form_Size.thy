theory LF_Closed_Form_Size
  imports LF_Closed_Form_Kept
begin

section \<open>How many lines each step adds\<close>

lemma chainMP_count: "chainMP s f ps cnt = (its, e, h, c) \<Longrightarrow> c = cnt + length ps"
proof (induction ps arbitrary: s f cnt its e h c)
  case Nil then show ?case by simp
next
  case (Cons q ps)
  obtain its' e' h' c' where r: "chainMP cnt (consq f) ps (Suc cnt) = (its', e', h', c')"
    by (metis prod_cases4)
  from Cons.prems r have "c = c'" by simp
  with Cons.IH [OF r] show ?case by simp
qed

lemma chainAE_count: "chainAE s f ts cnt = (its, e, h, c) \<Longrightarrow> c = cnt + length ts"
proof (induction ts arbitrary: s f cnt its e h c)
  case Nil then show ?case by simp
next
  case (Cons t ts)
  obtain its' e' h' c' where r: "chainAE cnt (instTop f t) ts (Suc cnt) = (its', e', h', c')"
    by (metis prod_cases4)
  from Cons.prems r have "c = c'" by simp
  with Cons.IH [OF r] show ?case by simp
qed

lemma genLines_count: "genLines C s f L cnt = (its, e, h, c) \<Longrightarrow> c = cnt + length L"
proof (induction L arbitrary: s f cnt its e h c)
  case Nil then show ?case by simp
next
  case (Cons ie L)
  obtain its' e' h' c' where r: "genLines C cnt (genStep C ie f) L (Suc cnt) = (its', e', h', c')"
    by (metis prod_cases4)
  from Cons.prems r have "c = c'" by simp
  with Cons.IH [OF r] show ?case by simp
qed

lemma cite_count:
  "cite C bk \<tau> k pv cnt = (its, e, f, c) \<Longrightarrow> c \<le> cnt + length (cfE C) + length (cfDeps C k)"
proof -
  assume run: "cite C bk \<tau> k pv cnt = (its, e, f, c)"
  show ?thesis
  proof (cases "isAsm C k")
    case True with run show ?thesis by (simp add: cite_def)
  next
    case False
    obtain its1 e1 f1 c1 where r1:
      "chainAE (bankLine bk k) (closedGen C k) (map \<tau> (rev (cfE C))) cnt = (its1, e1, f1, c1)"
      by (metis prod_cases4)
    obtain its2 e2 f2 c2 where r2:
      "chainMP e1 f1 (map (\<lambda>a. fst (provLine pv a)) (cfDeps C k)) c1 = (its2, e2, f2, c2)"
      by (metis prod_cases4)
    from run False r1 r2 have "c = c2" by (simp add: cite_def)
    with chainAE_count [OF r1] chainMP_count [OF r2] show ?thesis by simp
  qed
qed

lemma dsub_count:
  "dsub C bk \<tau> a k pv cnt = (s, h, e, c) \<Longrightarrow> c \<le> cnt + 2 + length (cfE C) + length (cfDeps C k)"
proof -
  assume run: "dsub C bk \<tau> a k pv cnt = (s, h, e, c)"
  let ?hf = "mapn \<tau> (cfFm C a)"
  obtain its e' f c1 where r: "cite C bk \<tau> k ((a, cnt, ?hf) # pv) (Suc cnt) = (its, e', f, c1)"
    by (metis prod_cases4)
  from run r have "c = Suc c1" by (simp add: dsub_def Let_def)
  with cite_count [OF r] show ?thesis by simp
qed

lemma partsOf_length: "length (partsOf j) \<le> 3"
  by (cases j) (simp_all add: partsOf_def)

lemma parts_count:
  assumes "parts C bk \<tau> ps pv cnt = (its, rs, c)"
      and dN: "\<forall>k. length (cfDeps C k) \<le> N" and eN: "length (cfE C) \<le> N"
  shows "c \<le> cnt + length ps * (2 * N + 2)"
  using assms(1)
proof (induction ps arbitrary: cnt its rs c)
  case Nil then show ?case by simp
next
  case (Cons pt ps)
  show ?case
  proof (cases pt)
    case (PCite i)
    obtain a e f c1 where r: "cite C bk \<tau> i pv cnt = (a, e, f, c1)" by (metis prod_cases4)
    obtain b rs' c2 where r2: "parts C bk \<tau> ps pv c1 = (b, rs', c2)" by (metis prod_cases3)
    from Cons.prems PCite r r2 have "c = c2" by auto
    with cite_count [OF r] Cons.IH [OF r2] dN [rule_format, of i] eN show ?thesis by simp
  next
    case (PSub a k)
    obtain s h e c1 where r: "dsub C bk \<tau> a k pv cnt = (s, h, e, c1)" by (metis prod_cases4)
    obtain b rs' c2 where r2: "parts C bk \<tau> ps pv c1 = (b, rs', c2)" by (metis prod_cases3)
    from Cons.prems PSub r r2 have "c = c2" by auto
    with dsub_count [OF r] Cons.IH [OF r2] dN [rule_format, of k] eN show ?thesis by simp
  qed
qed

lemma lineBody_count:
  assumes run: "lineBody C bk \<tau> m pv cnt = (its, e, f, c)"
      and dN: "\<forall>k. length (cfDeps C k) \<le> N" and eN: "length (cfE C) \<le> N"
  shows "c \<le> cnt + 6 * N + 7"
proof -
  let ?l = "srcLine C m"
  let ?j = "justification ?l"
  let ?\<tau> = "eigW C \<tau> (lineEigen (cfP C) (formula ?l) ?j)"
  obtain pits rs c1 where r: "parts C bk ?\<tau> (partsOf ?j) pv cnt = (pits, rs, c1)"
    by (metis prod_cases3)
  have "c1 \<le> cnt + length (partsOf ?j) * (2 * N + 2)" by (rule parts_count [OF r dN eN])
  also have "\<dots> \<le> cnt + 3 * (2 * N + 2)" using mult_le_mono1 [OF partsOf_length [of ?j], of "2 * N + 2"] by linarith
  finally have c1: "c1 \<le> cnt + 6 * N + 6" by simp
  from run r have "c = Suc cnt \<or> c = Suc c1" by (auto simp: lineBody_def Let_def split: if_splits)
  with c1 show ?thesis by auto
qed

lemma nest_count:
  assumes "nest C bk \<tau> m as pv cnt = (its, e, f, c)"
      and dN: "\<forall>k. length (cfDeps C k) \<le> N" and eN: "length (cfE C) \<le> N"
  shows "c \<le> cnt + 2 * length as + 6 * N + 7"
  using assms(1)
proof (induction as arbitrary: pv cnt its e f c)
  case Nil then show ?case using lineBody_count [OF _ dN eN] by simp
next
  case (Cons a as)
  let ?hf = "mapn \<tau> (cfFm C a)"
  obtain inner e' f' c1 where r: "nest C bk \<tau> m as ((a, cnt, ?hf) # pv) (Suc cnt) = (inner, e', f', c1)"
    by (metis prod_cases4)
  have "nest C bk \<tau> m (a # as) pv cnt =
          ([FSub (Subproof cnt ?hf inner), FLine c1 (Impl ?hf f') (FCP (cnt, e'))],
           c1, Impl ?hf f', Suc c1)"
    using r by (simp add: Let_def)
  with Cons.prems have "c = Suc c1" by simp
  with Cons.IH [OF r] show ?case by simp
qed

lemma bankStep_count:
  assumes run: "bankStep C bk m cnt = (its, bk', c)"
      and dN: "\<forall>k. length (cfDeps C k) \<le> N" and eN: "length (cfE C) \<le> N"
  shows "c \<le> cnt + 9 * N + 7"
proof (cases "isAsm C m")
  case True with run show ?thesis by (simp add: bankStep_def)
next
  case False
  obtain b e f c1 where r1: "nest C bk (sig C) m (cfDeps C m) [] cnt = (b, e, f, c1)"
    by (metis prod_cases4)
  obtain g u h c2 where r2: "genLines C e f (enumerate 0 (cfE C)) c1 = (g, u, h, c2)"
    by (metis prod_cases4)
  from run False r1 r2 have "c = c2" by (simp add: bankStep_def)
  with nest_count [OF r1 dN eN] genLines_count [OF r2] dN [rule_format, of m] eN
  show ?thesis by simp
qed

lemma srcStep_count:
  assumes run: "srcStep C pv0 bk m cnt = (its, c)"
      and dN: "\<forall>k. length (cfDeps C k) \<le> N" and eN: "length (cfE C) \<le> N"
  shows "c \<le> cnt + 8 * N + 7"
proof (cases "m \<in> set (cfPrem C)")
  case True with run show ?thesis by (simp add: srcStep_def)
next
  case False
  let ?as = "filter (\<lambda>a. a \<notin> set (cfPrem C)) (cfDeps C m)"
  obtain s e f c' where r: "nest C bk id m ?as pv0 cnt = (s, e, f, c')"
    by (metis prod_cases4)
  from run False r have "c = c'" by (simp add: srcStep_def)
  moreover have "length ?as \<le> N" using length_filter_le [of _ "cfDeps C m"] dN by (meson le_trans)
  ultimately show ?thesis using nest_count [OF r dN eN] by simp
qed

lemma cfSteps_count:
  assumes "cfSteps C pv0 bk cnt ls = (its, c)"
      and dN: "\<forall>k. length (cfDeps C k) \<le> N" and eN: "length (cfE C) \<le> N"
  shows "c \<le> cnt + length ls * (17 * N + 14)"
  using assms(1)
proof (induction ls arbitrary: bk cnt its c)
  case Nil then show ?case by simp
next
  case (Cons l ls)
  obtain b bk1 c1 where r1: "bankStep C bk (lineNumber l) cnt = (b, bk1, c1)" by (metis prod_cases3)
  obtain s c2 where r2: "srcStep C pv0 bk1 (lineNumber l) c1 = (s, c2)"
    using surj_pair [of "srcStep C pv0 bk1 (lineNumber l) c1"] by blast
  obtain rest c3 where r3: "cfSteps C pv0 bk1 c2 ls = (rest, c3)"
    using surj_pair [of "cfSteps C pv0 bk1 c2 ls"] by blast
  from Cons.prems r1 r2 r3 have "c = c3" by auto
  with bankStep_count [OF r1 dN eN] srcStep_count [OF r2 dN eN] Cons.IH [OF r3] show ?case
    by simp
qed

section \<open>The sizes of the context\<close>

lemma src_refs_sub:
  assumes "lemmonCorrect P" "l \<in> set P" shows "references l \<subseteq> lineNumber ` set P"
proof -
  from src_facts [OF assms] have "references l \<subseteq> set (map lineNumber P)"
    unfolding lineFacts_def by blast
  then show ?thesis by simp
qed

lemma card_le_length: "S \<subseteq> lineNumber ` set P \<Longrightarrow> card S \<le> length P"
proof -
  assume "S \<subseteq> lineNumber ` set P"
  then have "card S \<le> card (lineNumber ` set P)" by (rule card_mono [OF finite_imageI [OF finite_set]])
  also have "\<dots> \<le> length P" using card_image_le [of "set P" lineNumber] card_length [of P] by simp
  finally show ?thesis .
qed

lemma length_cfDeps: "lemmonCorrect P \<Longrightarrow> length (cfDeps (mkCtx P) k) \<le> length P"
  by (auto simp: cfDeps_def depsAt_def split: option.splits
           dest!: lookupLine_Some intro: card_le_length [OF src_refs_sub])

lemma length_map_filter: "length (List.map_filter f xs) \<le> length xs"
  by (induction xs) (auto simp: List.map_filter_simps split: option.splits)

lemma length_cfE: "length (cfE (mkCtx P)) \<le> length P"
  unfolding mkCtx_sel(2) by (rule le_trans [OF length_remdups_leq length_map_filter])

lemma length_cfPrem: "lemmonCorrect P \<Longrightarrow> length (cfPrem (mkCtx P)) \<le> length P"
  by (auto simp: mkCtx_sel(5) intro: card_le_length [OF src_refs_sub])

end
