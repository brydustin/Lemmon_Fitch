theory LF_Closed_Form_Numbering
  imports LF_Closed_Form_Source
begin

section \<open>Every builder numbers its lines consecutively\<close>

text \<open>The output of a builder that starts counting at \<open>cnt\<close> and stops at \<open>c\<close>.\<close>

definition numbered :: "fitch_item list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "numbered its cnt c \<longleftrightarrow>
     cnt \<le> c \<and> (\<forall>p. map flNum (flatAt its p) = [cnt..<c]) \<and> list_all cleanItem its"

lemma numbered_Nil_iff [simp]: "numbered [] a b \<longleftrightarrow> a = b"
  by (auto simp: numbered_def dest: sym [THEN upt_eq_Nil_conv [THEN iffD1]])

lemma numbered_append:
  assumes "numbered xs a b" "numbered ys b c" shows "numbered (xs @ ys) a c"
proof -
  from assms have ab: "a \<le> b" and bc: "b \<le> c" by (simp_all add: numbered_def)
  have "[a..<c] = [a..<b] @ [b..<c]"
    using upt_add_eq_append [OF ab, of "c - b"] ab bc by simp
  with assms show ?thesis by (simp add: numbered_def)
qed

lemma numbered_line:
  "r \<noteq> FAssume \<Longrightarrow> r \<noteq> FPremise \<Longrightarrow> numbered [FLine n f r] n (Suc n)"
  by (simp add: numbered_def)

lemma numbered_Cons_line:
  "r \<noteq> FAssume \<Longrightarrow> r \<noteq> FPremise \<Longrightarrow> numbered its (Suc n) c \<Longrightarrow>
     numbered (FLine n f r # its) n c"
  using numbered_append [of "[FLine n f r]" n "Suc n" its c] numbered_line by simp

lemma numbered_sub:
  assumes "numbered body (Suc a) c" "body \<noteq> []" "\<exists>n g r. last body = FLine n g r"
  shows "numbered [FSub (Subproof a f body)] a c"
proof -
  have "map flNum (flatAt body (p @ [a])) = [Suc a..<c]" for p
    using assms(1) by (simp add: numbered_def)
  with assms show ?thesis
    by (auto simp: numbered_def upt_conv_Cons flatAt_def list_all_iff split: fitch_item.splits)
qed

lemma subLastLine_end:
  assumes "body \<noteq> []" "last body = FLine e g r"
  shows "subLastLine (Subproof a f body) = e"
proof -
  from assms obtain xs where b: "body = xs @ [FLine e g r]"
    by (metis append_butlast_last_id)
  show ?thesis by (simp add: subLastLine_def b flatAt_def)
qed

section \<open>Chains\<close>

lemma chainMP_shape:
  "chainMP s f ps cnt = (its, e, h, c) \<Longrightarrow>
     c = cnt + length ps \<and> numbered its cnt c \<and>
     (if ps = [] then its = [] \<and> e = s \<and> h = f
      else e = c - 1 \<and> (\<exists>g r. last its = FLine e g r))"
proof (induction ps arbitrary: s f cnt its e h c)
  case Nil then show ?case by simp
next
  case (Cons q ps)
  obtain its' e' h' c' where r: "chainMP cnt (consq f) ps (Suc cnt) = (its', e', h', c')"
    by (metis prod_cases4)
  with Cons.prems have its: "its = FLine cnt (consq f) (FMP s q) # its'"
    and ee: "e = e'" "h = h'" "c = c'" by auto
  from Cons.IH [OF r] have ih: "c' = Suc cnt + length ps" "numbered its' (Suc cnt) c'"
    and tl: "if ps = [] then its' = [] \<and> e' = cnt \<and> h' = consq f
             else e' = c' - 1 \<and> (\<exists>g r. last its' = FLine e' g r)" by auto
  have "numbered its cnt c"
    using its ee ih by (auto intro: numbered_Cons_line)
  with ih tl its ee show ?case by (cases "ps = []") auto
qed

lemma chainAE_shape:
  "chainAE s f ts cnt = (its, e, h, c) \<Longrightarrow>
     c = cnt + length ts \<and> numbered its cnt c \<and> h = instAll f ts \<and>
     (if ts = [] then its = [] \<and> e = s
      else e = c - 1 \<and> (\<exists>g r. last its = FLine e g r))"
proof (induction ts arbitrary: s f cnt its e h c)
  case Nil then show ?case by simp
next
  case (Cons t ts)
  obtain its' e' h' c' where r: "chainAE cnt (instTop f t) ts (Suc cnt) = (its', e', h', c')"
    by (metis prod_cases4)
  with Cons.prems have its: "its = FLine cnt (instTop f t) (FForallElim s) # its'"
    and ee: "e = e'" "h = h'" "c = c'" by auto
  from Cons.IH [OF r] have ih: "c' = Suc cnt + length ts" "numbered its' (Suc cnt) c'"
      "h' = instAll (instTop f t) ts"
    and tl: "if ts = [] then its' = [] \<and> e' = cnt
             else e' = c' - 1 \<and> (\<exists>g r. last its' = FLine e' g r)" by auto
  have "numbered its cnt c"
    using its ee ih by (auto intro: numbered_Cons_line)
  with ih tl its ee show ?case by (cases "ts = []") auto
qed

lemma genLines_shape:
  "genLines C s f L cnt = (its, e, h, c) \<Longrightarrow>
     c = cnt + length L \<and> numbered its cnt c \<and> h = fold (genStep C) L f \<and>
     (if L = [] then its = [] \<and> e = s
      else e = c - 1 \<and> (\<exists>r. last its = FLine e h r))"
proof (induction L arbitrary: s f cnt its e h c)
  case Nil then show ?case by simp
next
  case (Cons ie L)
  obtain its' e' h' c' where r: "genLines C cnt (genStep C ie f) L (Suc cnt) = (its', e', h', c')"
    by (metis prod_cases4)
  with Cons.prems have its: "its = FLine cnt (genStep C ie f) (FForallIntro s) # its'"
    and ee: "e = e'" "h = h'" "c = c'" by auto
  from Cons.IH [OF r] have ih: "c' = Suc cnt + length L" "numbered its' (Suc cnt) c'"
      "h' = fold (genStep C) L (genStep C ie f)"
    and tl: "if L = [] then its' = [] \<and> e' = cnt
             else e' = c' - 1 \<and> (\<exists>r. last its' = FLine e' h' r)" by auto
  have "numbered its cnt c"
    using its ee ih by (auto intro: numbered_Cons_line)
  with ih tl its ee show ?case by (cases "L = []") auto
qed

section \<open>Citations, subproofs, and parts\<close>

lemma cite_shape:
  "cite C bk \<tau> k pv cnt = (its, e, f, c) \<Longrightarrow>
     cnt \<le> c \<and> numbered its cnt c \<and> (its \<noteq> [] \<longrightarrow> e = c - 1)"
proof -
  assume run: "cite C bk \<tau> k pv cnt = (its, e, f, c)"
  show ?thesis
  proof (cases "isAsm C k")
    case True with run show ?thesis by (auto simp: cite_def)
  next
    case False
    obtain its1 e1 f1 c1 where r1:
        "chainAE (bankLine bk k) (closedGen C k) (map \<tau> (rev (cfE C))) cnt = (its1, e1, f1, c1)"
      by (metis prod_cases4)
    obtain its2 e2 f2 c2 where r2:
        "chainMP e1 f1 (map (\<lambda>a. fst (provLine pv a)) (cfDeps C k)) c1 = (its2, e2, f2, c2)"
      by (metis prod_cases4)
    from run False r1 r2 have its: "its = its1 @ its2" and ee: "e = e2" "c = c2"
      by (auto simp: cite_def)
    from chainAE_shape [OF r1] have a: "c1 = cnt + length (cfE C)" "numbered its1 cnt c1"
      and ae: "its1 \<noteq> [] \<longrightarrow> e1 = c1 - 1" by (auto split: if_splits)
    from chainMP_shape [OF r2] have m: "c2 = c1 + length (cfDeps C k)" "numbered its2 c1 c2"
      and me: "if cfDeps C k = [] then its2 = [] \<and> e2 = e1 else e2 = c2 - 1"
      by (auto split: if_splits)
    from a m have "numbered its cnt c" using its ee by (auto intro: numbered_append)
    moreover have "its \<noteq> [] \<longrightarrow> e = c - 1"
      using its ee ae me m(1) by (auto split: if_splits)
    ultimately show ?thesis using a m ee by simp
  qed
qed

lemma dsub_shape:
  "dsub C bk \<tau> a k pv cnt = (s, h, e, c) \<Longrightarrow>
     h = cnt \<and> h < e \<and> c = Suc e \<and> numbered [s] cnt c \<and>
     (\<exists>hf body. s = FSub (Subproof cnt hf body) \<and> hf = mapn \<tau> (cfFm C a) \<and>
                subLastLine (Subproof cnt hf body) = e)"
proof -
  assume run: "dsub C bk \<tau> a k pv cnt = (s, h, e, c)"
  obtain its e1 f1 c1 where r:
      "cite C bk \<tau> k ((a, cnt, mapn \<tau> (cfFm C a)) # pv) (Suc cnt) = (its, e1, f1, c1)"
    by (metis prod_cases4)
  from run r have s: "s = FSub (Subproof cnt (mapn \<tau> (cfFm C a)) (its @ [FLine c1 f1 (FReit e1)]))"
    and ee: "h = cnt" "e = c1" "c = Suc c1" by (auto simp: dsub_def Let_def)
  from cite_shape [OF r] have c1: "Suc cnt \<le> c1" "numbered its (Suc cnt) c1" by auto
  have "numbered (its @ [FLine c1 f1 (FReit e1)]) (Suc cnt) (Suc c1)"
    using c1 by (auto intro: numbered_append numbered_line)
  then have "numbered [s] cnt c" using s ee by (auto intro!: numbered_sub)
  moreover have "subLastLine (Subproof cnt (mapn \<tau> (cfFm C a)) (its @ [FLine c1 f1 (FReit e1)])) = e"
    using ee by (simp add: subLastLine_end)
  ultimately show ?thesis using s ee c1 by auto
qed

lemma parts_shape:
  "parts C bk \<tau> ps pv cnt = (its, rs, c) \<Longrightarrow> cnt \<le> c \<and> numbered its cnt c"
proof (induction ps arbitrary: cnt its rs c)
  case Nil then show ?case by simp
next
  case (Cons pt ps)
  show ?case
  proof (cases pt)
    case (PCite i)
    obtain a e f c1 where r: "cite C bk \<tau> i pv cnt = (a, e, f, c1)" by (metis prod_cases4)
    obtain b rs' c2 where r2: "parts C bk \<tau> ps pv c1 = (b, rs', c2)" by (metis prod_cases3)
    from Cons.prems PCite r r2 have "its = a @ b" "c = c2" by auto
    with cite_shape [OF r] Cons.IH [OF r2] show ?thesis by (auto intro: numbered_append)
  next
    case (PSub a k)
    obtain s h e c1 where r: "dsub C bk \<tau> a k pv cnt = (s, h, e, c1)" by (metis prod_cases4)
    obtain b rs' c2 where r2: "parts C bk \<tau> ps pv c1 = (b, rs', c2)" by (metis prod_cases3)
    from Cons.prems PSub r r2 have its: "its = s # b" and cc: "c = c2" by auto
    from dsub_shape [OF r] have "numbered [s] cnt c1" by blast
    moreover from Cons.IH [OF r2] have "numbered b c1 c2" by blast
    ultimately have "numbered ([s] @ b) cnt c2" by (rule numbered_append)
    with its cc show ?thesis by (simp add: numbered_def)
  qed
qed

section \<open>Lines and blocks\<close>

text \<open>A block ends in a line at its own level, and that line carries its
  result.\<close>

definition block :: "cf_out \<Rightarrow> nat \<Rightarrow> bool" where
  "block out cnt \<longleftrightarrow>
     (case out of (its, e, f, c) \<Rightarrow>
        numbered its cnt c \<and> its \<noteq> [] \<and> cnt \<le> e \<and> c = Suc e \<and> (\<exists>r. last its = FLine e f r))"

lemma toFitchRule_reJ_clean:
  "j \<noteq> Assumption \<Longrightarrow> toFitchRule (reJ j rs) \<noteq> FAssume \<and> toFitchRule (reJ j rs) \<noteq> FPremise"
  by (cases j) auto

lemma lineBody_shape: "block (lineBody C bk \<tau> m pv cnt) cnt"
proof -
  let ?l = "srcLine C m"
  let ?j = "justification ?l"
  let ?\<tau> = "eigW C \<tau> (lineEigen (cfP C) (formula ?l) ?j)"
  show ?thesis
  proof (cases "?j = Assumption")
    case True
    then show ?thesis by (simp add: lineBody_def Let_def block_def numbered_line)
  next
    case False
    obtain its rs c1 where r: "parts C bk ?\<tau> (partsOf ?j) pv cnt = (its, rs, c1)"
      by (metis prod_cases3)
    from parts_shape [OF r] have "cnt \<le> c1" "numbered its cnt c1" by auto
    with False r toFitchRule_reJ_clean [OF False, of rs] show ?thesis
      by (simp add: lineBody_def Let_def block_def)
         (auto intro: numbered_append numbered_line)
  qed
qed

lemma nest_shape: "block (nest C bk \<tau> m as pv cnt) cnt"
proof (induction as arbitrary: pv cnt)
  case Nil then show ?case by (simp add: lineBody_shape)
next
  case (Cons a as)
  let ?hf = "mapn \<tau> (cfFm C a)"
  obtain inner e f c1 where r: "nest C bk \<tau> m as ((a, cnt, ?hf) # pv) (Suc cnt) = (inner, e, f, c1)"
    by (metis prod_cases4)
  from Cons.IH [of "(a, cnt, ?hf) # pv" "Suc cnt"] r
  have ib: "numbered inner (Suc cnt) c1" "inner \<noteq> []" "Suc cnt \<le> e" "c1 = Suc e"
      "\<exists>r. last inner = FLine e f r"
    by (auto simp: block_def)
  then have "numbered [FSub (Subproof cnt ?hf inner)] cnt c1" by (auto intro!: numbered_sub)
  then have "numbered [FSub (Subproof cnt ?hf inner), FLine c1 (Impl ?hf f) (FCP (cnt, e))] cnt (Suc c1)"
    using numbered_append [of "[FSub (Subproof cnt ?hf inner)]" cnt c1
                              "[FLine c1 (Impl ?hf f) (FCP (cnt, e))]" "Suc c1"]
    by (simp add: numbered_line)
  with r ib show ?case by (simp add: block_def Let_def)
qed

end
