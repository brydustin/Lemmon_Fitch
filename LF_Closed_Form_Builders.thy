theory LF_Closed_Form_Builders
  imports LF_Closed_Form_Numbering
begin

section \<open>What a builder may cite\<close>

text \<open>The line that stands for assumption \<open>a\<close>, renamed by \<open>\<tau>\<close>.\<close>

definition provOK :: "fitch_proof \<Rightarrow> nat list \<Rightarrow> cf_ctx \<Rightarrow> (nm \<Rightarrow> nm) \<Rightarrow> prov \<Rightarrow> nat \<Rightarrow> nat
                        \<Rightarrow> bool" where
  "provOK F p C \<tau> pv cnt a \<longleftrightarrow>
     (\<exists>n. map_of pv a = Some (n, mapn \<tau> (cfFm C a)) \<and> n < cnt \<and> avail F p n (mapn \<tau> (cfFm C a)))"

text \<open>The generalised closed form of line \<open>k\<close>, at the outermost level.\<close>

definition bankOK :: "fitch_proof \<Rightarrow> cf_ctx \<Rightarrow> bank \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "bankOK F C bk cnt k \<longleftrightarrow>
     (\<exists>u r. map_of bk k = Some u \<and> u < cnt \<and> FL u (closedGen C k) r [] \<in> set (flatten F))"

lemma provOK_mono:
  "provOK F p C \<tau> pv cnt a \<Longrightarrow> cnt \<le> cnt' \<Longrightarrow> provOK F (p @ q) C \<tau> pv cnt' a"
  by (auto simp: provOK_def intro: avail_mono)

lemma provOK_cnt:
  "provOK F p C \<tau> pv cnt a \<Longrightarrow> cnt \<le> cnt' \<Longrightarrow> provOK F p C \<tau> pv cnt' a"
  using provOK_mono [of F p C \<tau> pv cnt a cnt' "[]"] by simp

lemma bankOK_mono: "bankOK F C bk cnt k \<Longrightarrow> cnt \<le> cnt' \<Longrightarrow> bankOK F C bk cnt' k"
  by (auto simp: bankOK_def)

section \<open>Chains\<close>

lemma chainMP_good:
  assumes "chainMP s f ps cnt = (its, e, h, c)"
      and "distinctNums F" and "within F its p"
      and "s < cnt" and "avail F p s f" and "f = imps As B"
      and "list_all2 (\<lambda>q A. q < cnt \<and> avail F p q A) ps As"
  shows "allGood F its p \<and> e < c \<and> avail F p e B \<and> h = B"
  using assms
proof (induction ps arbitrary: s f As cnt its e h c)
  case Nil then show ?case by (simp add: imps_def)
next
  case (Cons q ps)
  from Cons.prems(7) obtain A As' where As: "As = A # As'" and q: "q < cnt" "avail F p q A"
      and rest: "list_all2 (\<lambda>q A. q < cnt \<and> avail F p q A) ps As'"
    by (auto simp: list_all2_Cons1)
  have f: "f = Impl A (imps As' B)" using Cons.prems(6) As by (simp add: imps_def)
  then have cf: "consq f = imps As' B" by (simp add: consq_def)
  obtain its' e' h' c' where r: "chainMP cnt (consq f) ps (Suc cnt) = (its', e', h', c')"
    by (metis prod_cases4)
  with Cons.prems(1) have its: "its = FLine cnt (consq f) (FMP s q) # its'"
    and ee: "e = e'" "h = h'" "c = c'" by auto
  from Cons.prems(3) its have w1: "within F [FLine cnt (consq f) (FMP s q)] p"
    and w2: "within F its' p" by (simp_all add: within_Cons [of F _ its'])
  have g1: "allGood F [FLine cnt (consq f) (FMP s q)] p"
  proof (rule goodLine_intro [OF Cons.prems(2)])
    show "\<forall>m \<in> set (fCitedLines (FMP s q)). m < cnt \<and> (\<exists>g. avail F p m g)"
      using Cons.prems(4,5) q by auto
    show "ruleOK (\<delta> F) (consq f) (depFms (\<delta> F) (scopeOf F cnt)) (toLemmonRule (FMP s q))"
      using avail_fmAt [OF Cons.prems(2) Cons.prems(5)] avail_fmAt [OF Cons.prems(2) q(2)] f cf
      by simp
  qed simp
  have av: "avail F p cnt (consq f)"
    using within_line [OF w1] by (rule avail_line)
  have rest': "list_all2 (\<lambda>q A. q < Suc cnt \<and> avail F p q A) ps As'"
    using rest by (rule list_all2_mono) simp
  note ih = Cons.IH [OF r Cons.prems(2) w2 lessI av cf rest']
  with g1 its ee show ?case by (simp add: allGood_Cons [of F _ its'])
qed

lemma chainAE_good:
  assumes "chainAE s f ts cnt = (its, e, h, c)"
      and "distinctNums F" and "within F its p"
      and "s < cnt" and "avail F p s f" and "length ts \<le> uniDepth f"
  shows "allGood F its p \<and> e < c \<and> avail F p e (instAll f ts) \<and> h = instAll f ts"
  using assms
proof (induction ts arbitrary: s f cnt its e h c)
  case Nil then show ?case by simp
next
  case (Cons t ts)
  from Cons.prems(6) obtain x q where f: "f = Uni x q" by (cases f) auto
  then have it: "instTop f t = inst x t q" by (simp add: instTop_def)
  obtain its' e' h' c' where r: "chainAE cnt (instTop f t) ts (Suc cnt) = (its', e', h', c')"
    by (metis prod_cases4)
  with Cons.prems(1) have its: "its = FLine cnt (instTop f t) (FForallElim s) # its'"
    and ee: "e = e'" "h = h'" "c = c'" by auto
  from Cons.prems(3) its have w1: "within F [FLine cnt (instTop f t) (FForallElim s)] p"
    and w2: "within F its' p" by (simp_all add: within_Cons [of F _ its'])
  have g1: "allGood F [FLine cnt (instTop f t) (FForallElim s)] p"
  proof (rule goodLine_intro [OF Cons.prems(2)])
    show "\<forall>m \<in> set (fCitedLines (FForallElim s)). m < cnt \<and> (\<exists>g. avail F p m g)"
      using Cons.prems(4,5) by auto
    show "ruleOK (\<delta> F) (instTop f t) (depFms (\<delta> F) (scopeOf F cnt)) (toLemmonRule (FForallElim s))"
      using avail_fmAt [OF Cons.prems(2) Cons.prems(5)] f it by (simp add: instOK_inst)
  qed simp
  have av: "avail F p cnt (instTop f t)" using within_line [OF w1] by (simp add: avail_line)
  have dep: "length ts \<le> uniDepth (instTop f t)" using Cons.prems(6) f it by simp
  note ih = Cons.IH [OF r Cons.prems(2) w2 lessI av dep]
  with g1 its ee show ?case by (simp add: allGood_Cons [of F _ its'])
qed

lemma genLines_good:
  assumes "genLines C s f L cnt = (its, e, h, c)"
      and "distinctNums F" and "within F its []"
      and "s < cnt" and "avail F [] s f"
      and "\<forall>ie \<in> set L. zv C (fst ie) \<notin> set (allVars f)" and "distinct (map fst L)"
      and "\<forall>ie \<in> set L. \<forall>fl' \<in> set (flatten F). flRule fl' = FPremise \<longrightarrow>
             \<not> occurs (sig C (snd ie)) (flFm fl')"
  shows "allGood F its [] \<and> e < c \<and> avail F [] e h \<and> h = fold (genStep C) L f"
  using assms
proof (induction L arbitrary: s f cnt its e h c)
  case Nil then show ?case by simp
next
  case (Cons ie L)
  obtain i x where ie: "ie = (i, x)" by (cases ie)
  let ?g = "genStep C ie f"
  obtain its' e' h' c' where r: "genLines C cnt ?g L (Suc cnt) = (its', e', h', c')"
    by (metis prod_cases4)
  with Cons.prems(1) have its: "its = FLine cnt ?g (FForallIntro s) # its'"
    and ee: "e = e'" "h = h'" "c = c'" by auto
  from Cons.prems(3) its have w1: "within F [FLine cnt ?g (FForallIntro s)] []"
    and w2: "within F its' []" by (simp_all add: within_Cons [of F _ its'])
  have z: "zv C i \<notin> set (allVars f)" using Cons.prems(6) ie by auto
  have g1: "allGood F [FLine cnt ?g (FForallIntro s)] []"
  proof (rule goodLine_intro [OF Cons.prems(2)])
    show "\<forall>m \<in> set (fCitedLines (FForallIntro s)). m < cnt \<and> (\<exists>g. avail F [] m g)"
      using Cons.prems(4,5) by auto
    have fresh: "arbitrary_in (sig C x) (depFms (\<delta> F) (scopeOf F cnt))"
      unfolding arbitrary_in_def
    proof
      fix g assume "g \<in> set (depFms (\<delta> F) (scopeOf F cnt))"
      from depFms_scope [OF Cons.prems(2) within_line [OF w1] this] Cons.prems(8) ie
      show "\<not> occurs (sig C x) g" by auto
    qed
    show "ruleOK (\<delta> F) ?g (depFms (\<delta> F) (scopeOf F cnt)) (toLemmonRule (FForallIntro s))"
      using avail_fmAt [OF Cons.prems(2) Cons.prems(5)] genOK_abst [OF z fresh] ie
      by (simp add: genStep_def)
  qed simp
  have av: "avail F [] cnt ?g" using within_line [OF w1] by (simp add: avail_line)
  have zf: "\<forall>ie' \<in> set L. zv C (fst ie') \<notin> set (allVars ?g)"
  proof
    fix ie' assume m: "ie' \<in> set L"
    with Cons.prems(7) ie have "fst ie' \<noteq> i" by force
    with zv_inj have "zv C (fst ie') \<noteq> zv C i" by (auto dest: injD)
    with Cons.prems(6) m allVars_abst [of "sig C x" "zv C i" f] ie
    show "zv C (fst ie') \<notin> set (allVars ?g)" by (auto simp: genStep_def)
  qed
  have dist': "distinct (map fst L)" using Cons.prems(7) by simp
  have fresh': "\<forall>ie \<in> set L. \<forall>fl' \<in> set (flatten F). flRule fl' = FPremise \<longrightarrow>
                  \<not> occurs (sig C (snd ie)) (flFm fl')" using Cons.prems(8) by simp
  note ih = Cons.IH [OF r Cons.prems(2) w2 lessI av zf dist' fresh']
  with g1 its ee show ?case by (auto simp: allGood_Cons [of F _ its'])
qed

section \<open>Citations\<close>

lemma asm_depsAt:
  assumes "lemmonCorrect P" "lookupLine P k \<noteq> None" "isAsm (mkCtx P) k"
  shows "depsAt P k = {k}"
proof -
  from assms(2) obtain lk where lk: "lookupLine P k = Some lk" by auto
  from lookupLine_Some [OF lk] have l: "lk \<in> set P" and n: "lineNumber lk = k" by auto
  from assms(3) src_isAsm [OF assms(1) l] n have "justification lk = Assumption" by simp
  with src_refs [OF assms(1) l] n lk show ?thesis by (simp add: depsAt_def depsOf_def)
qed

lemma cite_good:
  assumes run: "cite (mkCtx P) bk \<tau> k pv cnt = (its, e, f, c)"
      and cor: "lemmonCorrect P" and d: "distinctNums F" and w: "within F its p"
      and wo: "worldOK (mkCtx P) \<tau>"
      and pv: "\<forall>a \<in> depsAt P k. provOK F p (mkCtx P) \<tau> pv cnt a"
      and bk: "\<not> isAsm (mkCtx P) k \<Longrightarrow> bankOK F (mkCtx P) bk cnt k"
      and kl: "lookupLine P k \<noteq> None"
  shows "allGood F its p \<and> e < c \<and> avail F p e (mapn \<tau> (cfFm (mkCtx P) k)) \<and>
         f = mapn \<tau> (cfFm (mkCtx P) k)"
proof (cases "isAsm (mkCtx P) k")
  case True
  with asm_depsAt [OF cor kl] pv have "provOK F p (mkCtx P) \<tau> pv cnt k" by simp
  then obtain n where n: "map_of pv k = Some (n, mapn \<tau> (cfFm (mkCtx P) k))" "n < cnt"
      "avail F p n (mapn \<tau> (cfFm (mkCtx P) k))"
    by (auto simp: provOK_def)
  with run True show ?thesis by (simp add: cite_def provLine_def)
next
  case False
  let ?C = "mkCtx P"
  from bk [OF False] obtain u r where u: "map_of bk k = Some u" "u < cnt"
      "FL u (closedGen ?C k) r [] \<in> set (flatten F)"
    by (auto simp: bankOK_def)
  let ?ts = "map \<tau> (rev (cfE ?C))"
  let ?ps = "map (\<lambda>a. fst (provLine pv a)) (cfDeps ?C k)"
  obtain its1 e1 f1 c1 where r1: "chainAE (bankLine bk k) (closedGen ?C k) ?ts cnt = (its1, e1, f1, c1)"
    by (metis prod_cases4)
  obtain its2 e2 f2 c2 where r2: "chainMP e1 f1 ?ps c1 = (its2, e2, f2, c2)"
    by (metis prod_cases4)
  from run False r1 r2 have its: "its = its1 @ its2" and ee: "e = e2" "f = f2" "c = c2"
    by (auto simp: cite_def)
  from w its have w1: "within F its1 p" and w2: "within F its2 p" by simp_all
  from u have bl: "bankLine bk k = u" by (simp add: bankLine_def)
  have a1: "allGood F its1 p \<and> e1 < c1 \<and> avail F p e1 (instAll (closedGen ?C k) ?ts) \<and>
            f1 = instAll (closedGen ?C k) ?ts"
    using chainAE_good [OF r1 d w1] u bl avail_top [OF u(3)] closedGen_uniDepth [of ?C k] by simp
  have cnt1: "cnt \<le> c1" using chainAE_shape [OF r1] by simp
  have f1: "f1 = imps (map (\<lambda>a. mapn \<tau> (cfFm ?C a)) (cfDeps ?C k)) (mapn \<tau> (cfFm ?C k))"
    using a1 closedGen_inst [OF wo] by simp
  have prov: "list_all2 (\<lambda>q A. q < c1 \<and> avail F p q A) ?ps
                (map (\<lambda>a. mapn \<tau> (cfFm ?C a)) (cfDeps ?C k))"
  proof (rule list_all2_all_nthI)
    fix i assume i: "i < length ?ps"
    let ?a = "cfDeps ?C k ! i"
    have "?a \<in> depsAt P k" using i set_cfDeps [OF cor, of k] by (metis length_map nth_mem)
    with pv obtain n where "map_of pv ?a = Some (n, mapn \<tau> (cfFm ?C ?a))" "n < cnt"
        "avail F p n (mapn \<tau> (cfFm ?C ?a))"
      by (auto simp: provOK_def)
    with i cnt1 show "?ps ! i < c1 \<and> avail F p (?ps ! i) (map (\<lambda>a. mapn \<tau> (cfFm ?C a)) (cfDeps ?C k) ! i)"
      by (simp add: provLine_def)
  qed simp
  from chainMP_good [OF r2 d w2 _ _ f1 prov] a1 have
    "allGood F its2 p \<and> e2 < c2 \<and> avail F p e2 (mapn \<tau> (cfFm ?C k)) \<and> f2 = mapn \<tau> (cfFm ?C k)"
    by simp
  with a1 its ee show ?thesis by simp
qed

section \<open>Subproofs and parts\<close>

lemma dsub_good:
  assumes run: "dsub (mkCtx P) bk \<tau> a k pv cnt = (s, h, e, c)"
      and cor: "lemmonCorrect P" and d: "distinctNums F" and w: "within F [s] p"
      and wo: "worldOK (mkCtx P) \<tau>"
      and pv: "\<forall>b \<in> depsAt P k - {a}. provOK F p (mkCtx P) \<tau> pv cnt b"
      and bk: "\<not> isAsm (mkCtx P) k \<Longrightarrow> bankOK F (mkCtx P) bk cnt k"
      and kl: "lookupLine P k \<noteq> None"
  shows "allGood F [s] p \<and> ((h, e), p) \<in> set (subrefs F) \<and> isAssumptionLine (\<delta> F) h \<and>
         fmAt (\<delta> F) h = Some (mapn \<tau> (cfFm (mkCtx P) a)) \<and>
         fmAt (\<delta> F) e = Some (mapn \<tau> (cfFm (mkCtx P) k)) \<and> e < c \<and> h < c"
proof -
  let ?C = "mkCtx P"
  let ?hf = "mapn \<tau> (cfFm ?C a)"
  let ?pv = "(a, cnt, ?hf) # pv"
  obtain its e1 f1 c1 where r: "cite ?C bk \<tau> k ?pv (Suc cnt) = (its, e1, f1, c1)"
    by (metis prod_cases4)
  let ?body = "its @ [FLine c1 f1 (FReit e1)]"
  from run r have s: "s = FSub (Subproof cnt ?hf ?body)" and ee: "h = cnt" "e = c1" "c = Suc c1"
    by (auto simp: dsub_def Let_def)
  from dsub_shape [OF run] s have last: "subLastLine (Subproof cnt ?hf ?body) = e" by auto
  from within_sub [OF w [unfolded s]] have wb: "within F ?body (p @ [cnt])"
    and hd: "FL cnt ?hf FAssume (p @ [cnt]) \<in> set (flatten F)"
    and sr: "((cnt, subLastLine (Subproof cnt ?hf ?body)), p) \<in> set (subrefs F)" by auto
  from wb have w1: "within F its (p @ [cnt])" and w2: "within F [FLine c1 f1 (FReit e1)] (p @ [cnt])"
    by simp_all
  have pv': "\<forall>b \<in> depsAt P k. provOK F (p @ [cnt]) ?C \<tau> ?pv (Suc cnt) b"
  proof
    fix b assume b: "b \<in> depsAt P k"
    show "provOK F (p @ [cnt]) ?C \<tau> ?pv (Suc cnt) b"
    proof (cases "b = a")
      case True
      with hd show ?thesis by (auto simp: provOK_def avail_line)
    next
      case False
      with b pv have "provOK F p ?C \<tau> pv cnt b" by blast
      from provOK_mono [OF this, of "Suc cnt" "[cnt]"] False show ?thesis
        by (simp add: provOK_def)
    qed
  qed
  have bk': "\<not> isAsm ?C k \<Longrightarrow> bankOK F ?C bk (Suc cnt) k"
    using bk bankOK_mono by fastforce
  from cite_good [OF r cor d w1 wo pv' bk' kl] have
    c: "allGood F its (p @ [cnt])" "e1 < c1" "avail F (p @ [cnt]) e1 (mapn \<tau> (cfFm ?C k))"
       "f1 = mapn \<tau> (cfFm ?C k)" by auto
  have g2: "allGood F [FLine c1 f1 (FReit e1)] (p @ [cnt])"
  proof (rule goodLine_intro [OF d])
    show "\<forall>m \<in> set (fCitedLines (FReit e1)). m < c1 \<and> (\<exists>g. avail F (p @ [cnt]) m g)"
      using c by auto
    show "ruleOK (\<delta> F) f1 (depFms (\<delta> F) (scopeOf F c1)) (toLemmonRule (FReit e1))"
      using avail_fmAt [OF d c(3)] c(4) by simp
  qed simp
  from c(1) g2 have "allGood F ?body (p @ [cnt])" by simp
  then have "allGood F [s] p" using s by (simp add: allGood_sub)
  moreover have "fmAt (\<delta> F) e = Some (mapn \<tau> (cfFm ?C k))"
    using delta_lookup_distinct(1) [OF d within_line [OF w2]] ee c(4) by simp
  moreover have "fmAt (\<delta> F) h = Some ?hf"
    using delta_lookup_distinct(1) [OF d hd] ee by simp
  ultimately show ?thesis
    using sr last ee head_isAssumptionLine [OF d hd] c(2) dsub_shape [OF run] by simp
qed

text \<open>What the parts of a rule deliver, position by position.\<close>

fun partsRel :: "fitch_proof \<Rightarrow> nat list \<Rightarrow> (nm \<Rightarrow> nm) \<Rightarrow> cf_ctx \<Rightarrow> nat \<Rightarrow> part list
                   \<Rightarrow> nat list \<Rightarrow> bool" where
  "partsRel F p \<tau> C c [] rs \<longleftrightarrow> rs = []"
| "partsRel F p \<tau> C c (PCite i # ps) rs \<longleftrightarrow>
     (\<exists>e rs'. rs = e # rs' \<and> e < c \<and> avail F p e (mapn \<tau> (cfFm C i)) \<and> partsRel F p \<tau> C c ps rs')"
| "partsRel F p \<tau> C c (PSub a k # ps) rs \<longleftrightarrow>
     (\<exists>h e rs'. rs = h # e # rs' \<and> e < c \<and> h < c \<and> ((h, e), p) \<in> set (subrefs F) \<and>
        isAssumptionLine (\<delta> F) h \<and> fmAt (\<delta> F) h = Some (mapn \<tau> (cfFm C a)) \<and>
        fmAt (\<delta> F) e = Some (mapn \<tau> (cfFm C k)) \<and> partsRel F p \<tau> C c ps rs')"

definition partOK :: "fitch_proof \<Rightarrow> nat list \<Rightarrow> lemmon_proof \<Rightarrow> bank \<Rightarrow> (nm \<Rightarrow> nm) \<Rightarrow> prov
                        \<Rightarrow> nat \<Rightarrow> part \<Rightarrow> bool" where
  "partOK F p P bk \<tau> pv cnt pt \<longleftrightarrow>
     (case pt of
        PCite i \<Rightarrow> lookupLine P i \<noteq> None \<and> (\<forall>a \<in> depsAt P i. provOK F p (mkCtx P) \<tau> pv cnt a) \<and>
                   (\<not> isAsm (mkCtx P) i \<longrightarrow> bankOK F (mkCtx P) bk cnt i)
      | PSub a k \<Rightarrow> lookupLine P k \<noteq> None \<and>
                   (\<forall>b \<in> depsAt P k - {a}. provOK F p (mkCtx P) \<tau> pv cnt b) \<and>
                   (\<not> isAsm (mkCtx P) k \<longrightarrow> bankOK F (mkCtx P) bk cnt k))"

lemma partOK_mono: "partOK F p P bk \<tau> pv cnt pt \<Longrightarrow> cnt \<le> cnt' \<Longrightarrow> partOK F p P bk \<tau> pv cnt' pt"
  by (cases pt) (auto simp: partOK_def intro: provOK_cnt bankOK_mono)

lemma parts_good:
  assumes "parts (mkCtx P) bk \<tau> ps pv cnt = (its, rs, c)"
      and "lemmonCorrect P" and "distinctNums F" and "within F its p"
      and "worldOK (mkCtx P) \<tau>"
      and "\<forall>pt \<in> set ps. partOK F p P bk \<tau> pv cnt pt"
  shows "allGood F its p \<and> partsRel F p \<tau> (mkCtx P) c ps rs"
  using assms
proof (induction ps arbitrary: cnt its rs c)
  case Nil then show ?case by simp
next
  case (Cons pt ps)
  show ?case
  proof (cases pt)
    case (PCite i)
    obtain a e f c1 where r: "cite (mkCtx P) bk \<tau> i pv cnt = (a, e, f, c1)" by (metis prod_cases4)
    obtain b rs' c2 where r2: "parts (mkCtx P) bk \<tau> ps pv c1 = (b, rs', c2)" by (metis prod_cases3)
    from Cons.prems(1) PCite r r2 have its: "its = a @ b" and rr: "rs = e # rs'" "c = c2" by auto
    from Cons.prems(4) its have wa: "within F a p" and wb: "within F b p" by simp_all
    from Cons.prems(6) PCite have ok: "partOK F p P bk \<tau> pv cnt (PCite i)" by simp
    from cite_good [OF r Cons.prems(2,3) wa Cons.prems(5)] ok have
      ca: "allGood F a p" "e < c1" "avail F p e (mapn \<tau> (cfFm (mkCtx P) i))"
      by (auto simp: partOK_def)
    have c1: "cnt \<le> c1" using cite_shape [OF r] by simp
    have ok': "\<forall>pt \<in> set ps. partOK F p P bk \<tau> pv c1 pt"
      using Cons.prems(6) c1 partOK_mono by auto
    from Cons.IH [OF r2 Cons.prems(2,3) wb Cons.prems(5) ok'] have
      "allGood F b p" "partsRel F p \<tau> (mkCtx P) c2 ps rs'" by auto
    moreover have "c1 \<le> c2" using parts_shape [OF r2] by simp
    ultimately show ?thesis using ca its rr PCite by auto
  next
    case (PSub a k)
    obtain s h e c1 where r: "dsub (mkCtx P) bk \<tau> a k pv cnt = (s, h, e, c1)" by (metis prod_cases4)
    obtain b rs' c2 where r2: "parts (mkCtx P) bk \<tau> ps pv c1 = (b, rs', c2)" by (metis prod_cases3)
    from Cons.prems(1) PSub r r2 have its: "its = s # b" and rr: "rs = h # e # rs'" "c = c2" by auto
    from Cons.prems(4) its have ws: "within F [s] p" and wb: "within F b p"
      by (simp_all add: within_Cons [of F s b])
    from Cons.prems(6) PSub have ok: "partOK F p P bk \<tau> pv cnt (PSub a k)" by simp
    from dsub_good [OF r Cons.prems(2,3) ws Cons.prems(5)] ok have
      ds: "allGood F [s] p" "((h, e), p) \<in> set (subrefs F)" "isAssumptionLine (\<delta> F) h"
          "fmAt (\<delta> F) h = Some (mapn \<tau> (cfFm (mkCtx P) a))"
          "fmAt (\<delta> F) e = Some (mapn \<tau> (cfFm (mkCtx P) k))" "e < c1" "h < c1"
      by (auto simp: partOK_def)
    have c1: "cnt \<le> c1" using dsub_shape [OF r] by simp
    have ok': "\<forall>pt \<in> set ps. partOK F p P bk \<tau> pv c1 pt"
      using Cons.prems(6) c1 partOK_mono by auto
    from Cons.IH [OF r2 Cons.prems(2,3) wb Cons.prems(5) ok'] have
      "allGood F b p" "partsRel F p \<tau> (mkCtx P) c2 ps rs'" by auto
    moreover have "c1 \<le> c2" using parts_shape [OF r2] by simp
    ultimately show ?thesis using ds its rr PSub by (auto simp: allGood_Cons [of F s b])
  qed
qed

end
