theory LF_Closed_Form_Renaming
  imports LF_Closed_Form
begin

section \<open>Renaming by a function\<close>

lemma names_mapn_t: "names_t (mapn_t f t) = map f (names_t t)"
  by (cases t) auto

lemma names_mapn: "names (mapn f p) = map f (names p)"
  by (induction p) (auto simp: names_mapn_t map_concat comp_def)

lemma fvs_mapn_t [simp]: "fvs_t (mapn_t f t) = fvs_t t"
  by (cases t) auto

lemma fvs_mapn [simp]: "fvs (mapn f p) = fvs p"
  by (induction p) (auto simp: comp_def)

lemma allVars_mapn [simp]: "allVars (mapn f p) = allVars p"
proof -
  have t: "vars_t (mapn_t f t) = vars_t t" for t by (cases t) auto
  show ?thesis by (induction p) (auto simp: t comp_def)
qed

lemma mapn_inst: "mapn f (inst x a p) = inst x (f a) (mapn f p)"
proof -
  have t: "mapn_t f (inst_t x a t) = inst_t x (f a) (mapn_t f t)" for t by (cases t) auto
  show ?thesis by (induction p) (auto simp: t)
qed

lemma mapn_ident [simp]: "mapn (\<lambda>a. a) p = p"
proof -
  have t: "mapn_t (\<lambda>a. a) t = t" for t by (cases t) auto
  have tl: "map (mapn_t (\<lambda>a. a)) ts = ts" for ts by (induction ts) (auto simp: t)
  show ?thesis by (induction p) (auto simp: t tl)
qed

lemma mapn_id [simp]: "mapn id p = p"
  by (simp add: id_def)

lemma mapn_cong: "(\<And>a. occurs a p \<Longrightarrow> f a = g a) \<Longrightarrow> mapn f p = mapn g p"
proof -
  have t: "(\<And>a. a \<in> set (names_t t) \<Longrightarrow> f a = g a) \<Longrightarrow> mapn_t f t = mapn_t g t" for t
    by (cases t) auto
  show "(\<And>a. occurs a p \<Longrightarrow> f a = g a) \<Longrightarrow> mapn f p = mapn g p"
    by (induction p) (auto intro!: map_cong t)
qed

lemma mapn_comp: "mapn f (mapn g p) = mapn (\<lambda>a. f (g a)) p"
proof -
  have t: "mapn_t f (mapn_t g t) = mapn_t (\<lambda>a. f (g a)) t" for t by (cases t) auto
  show ?thesis by (induction p) (auto simp: t)
qed

lemma occurs_mapn: "occurs b (mapn f p) \<longleftrightarrow> (\<exists>a. occurs a p \<and> f a = b)"
  by (auto simp: names_mapn)

lemma rn_mapn: "rn a b p = mapn (\<lambda>c. if c = a then b else c) p"
proof -
  have t: "rn_t a b t = mapn_t (\<lambda>c. if c = a then b else c) t" for t by (cases t) auto
  show ?thesis by (induction p) (auto simp: t)
qed

section \<open>Abstraction of a name to a variable\<close>

lemma occurs_abst: "occurs b (abst a z p) \<longleftrightarrow> occurs b p \<and> b \<noteq> a"
proof -
  have t: "b \<in> set (names_t (abst_t a z t)) \<longleftrightarrow> b \<in> set (names_t t) \<and> b \<noteq> a" for t
    by (cases t) auto
  show ?thesis by (induction p) (auto simp: t)
qed

lemma fvs_abst_iff:
  assumes "z \<notin> set (allVars p)"
  shows "z \<in> set (fvs (abst a z p)) \<longleftrightarrow> occurs a p"
proof -
  have t: "z \<notin> set (vars_t t) \<Longrightarrow> z \<in> set (fvs_t (abst_t a z t)) \<longleftrightarrow> a \<in> set (names_t t)" for t
    by (cases t) auto
  from assms show ?thesis by (induction p) (auto simp: t)
qed

lemma allVars_abst: "set (allVars (abst a z p)) \<subseteq> insert z (set (allVars p))"
proof -
  have t: "set (vars_t (abst_t a z t)) \<subseteq> insert z (set (vars_t t))" for t by (cases t) auto
  show ?thesis by (induction p) (use t in fastforce)+
qed

text \<open>Instantiating an abstraction renames.\<close>

lemma inst_abst:
  assumes "z \<notin> set (allVars p)"
  shows "inst z t (abst a z p) = rn a t p"
proof -
  have tt: "z \<notin> set (vars_t u) \<Longrightarrow> inst_t z t (abst_t a z u) = rn_t a t u" for u
    by (cases u) auto
  from assms show ?thesis by (induction p) (auto simp: tt intro!: map_cong)
qed

lemma inst_abst_self:
  assumes "z \<notin> set (allVars p)"
  shows "inst z a (abst a z p) = p"
  using inst_abst [OF assms] by simp

lemma rn_abst_commute:
  assumes "a \<noteq> b" and "c \<noteq> b"
  shows "rn a c (abst b z p) = abst b z (rn a c p)"
proof -
  have t: "rn_t a c (abst_t b z u) = abst_t b z (rn_t a c u)" for u
    using assms by (cases u) auto
  show ?thesis by (induction p) (auto simp: t)
qed

lemma allVars_rn [simp]: "allVars (rn a b p) = allVars p"
  by (simp add: rn_mapn)

section \<open>The witness of an instance is unique\<close>

lemma inst_t_witness_unique:
  "x \<in> set (fvs_t t) \<Longrightarrow> inst_t x a t = inst_t x b t \<Longrightarrow> a = b"
  by (cases t) auto

lemma inst_witness_unique:
  "x \<in> set (fvs p) \<Longrightarrow> inst x a p = inst x b p \<Longrightarrow> a = b"
proof (induction p)
  case (Atom P ts)
  then obtain t where t: "t \<in> set ts" "x \<in> set (fvs_t t)" by auto
  from Atom.prems(2) have "map (inst_t x a) ts = map (inst_t x b) ts" by simp
  with t have "inst_t x a t = inst_t x b t" by (simp add: map_eq_conv)
  with t inst_t_witness_unique show ?case by blast
next
  case (Eqf t u) then show ?case using inst_t_witness_unique by auto
qed (auto split: if_splits)

lemma instWitnesses_unique:
  assumes "a \<in> set (instWitnesses x p q)" and "b \<in> set (instWitnesses x p q)"
  shows "a = b"
proof -
  from assms(1) have x: "x \<in> set (fvs p)"
    by (cases "x \<in> set (fvs p)") (simp_all add: instWitnesses_def)
  from instWitnesses_sound [OF assms(1)] have ia: "inst x a p = q" .
  from instWitnesses_sound [OF assms(2)] have ib: "inst x b p = q" .
  from ia ib have "inst x a p = inst x b p" by simp
  with x show ?thesis by (rule inst_witness_unique)
qed

section \<open>The rule checks survive renaming and redirection\<close>

lemma eqsub_t_mapn: "eqsub_t a b t u \<Longrightarrow> eqsub_t (f a) (f b) (mapn_t f t) (mapn_t f u)"
  by (cases t; cases u) auto

lemma eqsub_mapn: "eqsub a b p q \<Longrightarrow> eqsub (f a) (f b) (mapn f p) (mapn f q)"
proof (induction p arbitrary: q)
  case (Atom P ts)
  then obtain us where q: "q = Atom P us" and r: "list_all2 (eqsub_t a b) ts us"
    by (cases q) auto
  from r have "list_all2 (eqsub_t (f a) (f b)) (map (mapn_t f) ts) (map (mapn_t f) us)"
    by (simp add: list_all2_map1 list_all2_map2 list_all2_mono eqsub_t_mapn)
  with q show ?case by simp
next
  case (Eqf t u) then show ?case by (cases q) (auto simp: eqsub_t_mapn)
qed (case_tac q; auto)+

lemma instWitnesses_mapn:
  assumes "a \<in> set (instWitnesses x p q)"
  shows "f a \<in> set (instWitnesses x (mapn f p) (mapn f q))"
proof -
  from assms have x: "x \<in> set (fvs p)"
    by (cases "x \<in> set (fvs p)") (simp_all add: instWitnesses_def)
  from instWitnesses_sound [OF assms] have "inst x a p = q" .
  then have "inst x (f a) (mapn f p) = mapn f q" by (auto simp: mapn_inst)
  with x show ?thesis by (simp add: instWitnesses_complete)
qed

lemma instOK_mapn:
  assumes "instOK x p q" shows "instOK x (mapn f p) (mapn f q)"
proof (cases "x \<in> set (fvs p)")
  case True
  with assms have "instWitnesses x p q \<noteq> []" by (simp add: instOK_def)
  then obtain a where "a \<in> set (instWitnesses x p q)"
    by (cases "instWitnesses x p q") auto
  from instWitnesses_mapn [OF this, of f] True show ?thesis
    by (auto simp: instOK_def)
next
  case False
  with assms show ?thesis by (simp add: instOK_def)
qed

text \<open>The positions at which a discharging rule cites an assumption.\<close>

definition headPos :: "just \<Rightarrow> nat list" where
  "headPos j =
     (case j of CP _ _ \<Rightarrow> [0] | RAA _ _ \<Rightarrow> [0] | OrElim _ _ _ _ _ \<Rightarrow> [1, 3]
      | ExistsElim _ _ _ \<Rightarrow> [1] | _ \<Rightarrow> [])"

text \<open>A rule check transfers to a renamed copy of the line that cites, at each
  position, a line carrying the renamed formula, provided the renaming is
  injective and keeps the eigenvariable out of the new assumptions.\<close>

lemma ruleOK_transfer:
  assumes ok: "ruleOK P phi As j"
      and fms: "list_all2 (\<lambda>r i. fmAt E r = map_option (mapn \<tau>) (fmAt P i)) rs (citedLines j)"
      and hd: "\<forall>k \<in> set (headPos j). isAssumptionLine E (rs ! k)"
      and inj: "inj_on \<tau> N"
      and Nphi: "set (names phi) \<subseteq> N"
      and Ncited: "\<forall>i \<in> set (citedLines j). \<forall>f. fmAt P i = Some f \<longrightarrow> set (names f) \<subseteq> N"
      and eig: "\<And>c. lineEigen P phi j = Some c \<Longrightarrow> arbitrary_in (\<tau> c) Bs"
  shows "ruleOK E (mapn \<tau> phi) Bs (reJ j rs)"
proof (cases j)
  case (ForallIntro i)
  from ok ForallIntro obtain x p psi where phi: "phi = Uni x p" and fi: "fmAt P i = Some psi"
      and g: "genOK x p psi As"
    by (auto split: fm.splits option.splits)
  from fms ForallIntro obtain r where rs: "rs = [r]" and fr: "fmAt E r = Some (mapn \<tau> psi)"
    using fi by (auto simp: list_all2_Cons2)
  show ?thesis
  proof (cases "x \<in> set (fvs p)")
    case True
    from g True obtain a where a: "a \<in> set (instWitnesses x p psi)" and na: "\<not> occurs a p"
      by (auto simp: genOK_def)
    obtain c cs where ws: "instWitnesses x p psi = c # cs"
      using a by (cases "instWitnesses x p psi") auto
    from a ws instWitnesses_unique [of a x p psi c] have ac: "a = c" by simp
    from ws ForallIntro phi fi have "lineEigen P phi j = Some c"
      by (simp add: lineEigen_def)
    from eig [OF this] ac have fresh: "arbitrary_in (\<tau> a) Bs" by simp
    from instWitnesses_sound [OF a] have psi: "psi = inst x a p" by simp
    have aN: "a \<in> N"
      using Ncited ForallIntro fi True psi by (auto simp: occurs_inst)
    have pN: "set (names p) \<subseteq> N" using Nphi phi by simp
    have "\<not> occurs (\<tau> a) (mapn \<tau> p)"
    proof
      assume "occurs (\<tau> a) (mapn \<tau> p)"
      then obtain b where b: "occurs b p" and tb: "\<tau> b = \<tau> a" by (auto simp: occurs_mapn)
      from b pN have "b \<in> N" by auto
      with tb aN inj have "b = a" by (auto dest: inj_onD)
      with b na show False by simp
    qed
    with instWitnesses_mapn [OF a, of \<tau>] fresh True
    show ?thesis using ForallIntro phi rs fr by (auto simp: genOK_def)
  next
    case False
    with g have "psi = p" by (simp add: genOK_def)
    with False show ?thesis using ForallIntro phi rs fr by (simp add: genOK_def)
  qed
next
  case (ExistsElim m a c)
  from ok ExistsElim have aa: "isAssumptionLine P a" and fc: "fmAt P c = Some phi"
    by auto
  from ok ExistsElim obtain x p psi where fm: "fmAt P m = Some (Exi x p)"
      and fa: "fmAt P a = Some psi" and w: "witOK x p psi phi As"
    by (auto split: fm.splits option.splits)
  from fms ExistsElim fm fa fc obtain r0 r1 r2 where rs: "rs = [r0, r1, r2]"
      and f0: "fmAt E r0 = Some (Exi x (mapn \<tau> p))"
      and f1: "fmAt E r1 = Some (mapn \<tau> psi)"
      and f2: "fmAt E r2 = Some (mapn \<tau> phi)"
    by (auto simp: list_all2_Cons2)
  from hd ExistsElim rs have h1: "isAssumptionLine E r1" by (simp add: headPos_def)
  show ?thesis
  proof (cases "x \<in> set (fvs p)")
    case True
    from w True obtain b where b: "b \<in> set (instWitnesses x p psi)"
        and nbp: "\<not> occurs b p" and nbf: "\<not> occurs b phi"
      by (auto simp: witOK_def)
    obtain c' cs where ws: "instWitnesses x p psi = c' # cs"
      using b by (cases "instWitnesses x p psi") auto
    from b ws instWitnesses_unique [of b x p psi c'] have bc: "b = c'" by simp
    from ws ExistsElim fm fa have "lineEigen P phi j = Some c'"
      by (simp add: lineEigen_def)
    from eig [OF this] bc have fresh: "arbitrary_in (\<tau> b) Bs" by simp
    from instWitnesses_sound [OF b] have psi: "psi = inst x b p" by simp
    have bN: "b \<in> N"
      using Ncited ExistsElim fa True psi by (auto simp: occurs_inst)
    have pN: "set (names p) \<subseteq> N" using Ncited ExistsElim fm by auto
    have nb1: "\<not> occurs (\<tau> b) (mapn \<tau> p)"
    proof
      assume "occurs (\<tau> b) (mapn \<tau> p)"
      then obtain d where d: "occurs d p" and td: "\<tau> d = \<tau> b" by (auto simp: occurs_mapn)
      from d pN have "d \<in> N" by auto
      with td bN inj have "d = b" by (auto dest: inj_onD)
      with d nbp show False by simp
    qed
    have nb2: "\<not> occurs (\<tau> b) (mapn \<tau> phi)"
    proof
      assume "occurs (\<tau> b) (mapn \<tau> phi)"
      then obtain d where d: "occurs d phi" and td: "\<tau> d = \<tau> b" by (auto simp: occurs_mapn)
      from d Nphi have "d \<in> N" by auto
      with td bN inj have "d = b" by (auto dest: inj_onD)
      with d nbf show False by simp
    qed
    from instWitnesses_mapn [OF b, of \<tau>] fresh True nb1 nb2
    have "witOK x (mapn \<tau> p) (mapn \<tau> psi) (mapn \<tau> phi) Bs"
      by (auto simp: witOK_def)
    with ExistsElim rs f0 f1 f2 h1 show ?thesis by simp
  next
    case False
    with w have "psi = p" by (simp add: witOK_def)
    with False ExistsElim rs f0 f1 f2 h1 show ?thesis by (simp add: witOK_def)
  qed
next
  case (EqElim i k)
  from ok EqElim obtain a b psi where fi: "fmAt P i = Some (Eqf (Nm a) (Nm b))"
      and fk: "fmAt P k = Some psi" and e: "eqsub a b psi phi"
    by (auto split: fm.splits option.splits trm.splits)
  from fms EqElim fi fk obtain r0 r1 where "rs = [r0, r1]"
      and "fmAt E r0 = Some (Eqf (Nm (\<tau> a)) (Nm (\<tau> b)))" and "fmAt E r1 = Some (mapn \<tau> psi)"
    by (auto simp: list_all2_Cons2)
  with EqElim eqsub_mapn [OF e, of \<tau>] show ?thesis by simp
next
  case EqIntro
  from ruleOK_EqIntro [THEN iffD1, OF ok [unfolded EqIntro]]
  obtain a where "phi = Eqf (Nm a) (Nm a)" by blast
  with EqIntro show ?thesis by simp
next
  case (ForallElim i)
  from ok ForallElim obtain x p where fi: "fmAt P i = Some (Uni x p)" and o: "instOK x p phi"
    by (auto split: fm.splits option.splits)
  from fms ForallElim fi obtain r where "rs = [r]" and "fmAt E r = Some (Uni x (mapn \<tau> p))"
    by (auto simp: list_all2_Cons2)
  with ForallElim instOK_mapn [OF o, of \<tau>] show ?thesis by simp
next
  case (ExistsIntro i)
  from ok ExistsIntro obtain x p psi where phi: "phi = Exi x p" and fi: "fmAt P i = Some psi"
      and o: "instOK x p psi"
    by (auto split: fm.splits option.splits)
  from fms ExistsIntro fi obtain r where "rs = [r]" and "fmAt E r = Some (mapn \<tau> psi)"
    by (auto simp: list_all2_Cons2)
  with ExistsIntro phi instOK_mapn [OF o, of \<tau>] show ?thesis by simp
qed (use ok fms hd in \<open>auto simp: list_all2_Cons2 headPos_def split: fm.splits option.splits\<close>)

section \<open>Generalising and instantiating closed forms\<close>

lemma abst_notoccurs: "\<not> occurs a f \<Longrightarrow> abst a z f = f"
proof -
  have t: "a \<notin> set (names_t u) \<Longrightarrow> abst_t a z u = u" for u by (cases u) auto
  show "\<not> occurs a f \<Longrightarrow> abst a z f = f" by (induction f) (auto simp: t intro!: map_idI)
qed

lemma instOK_inst: "instOK x p (inst x t p)"
proof (cases "x \<in> set (fvs p)")
  case True
  then have "t \<in> set (instWitnesses x p (inst x t p))" by (simp add: instWitnesses_complete)
  with True show ?thesis by (auto simp: instOK_def)
next
  case False then show ?thesis by (simp add: instOK_def inst_notfree)
qed

text \<open>Generalising a name that a variable fresh for the formula replaces is
  universal introduction.\<close>

lemma genOK_abst:
  assumes z: "z \<notin> set (allVars f)" and fresh: "arbitrary_in a As"
  shows "genOK z (abst a z f) f As"
proof (cases "z \<in> set (fvs (abst a z f))")
  case True
  have "inst z a (abst a z f) = f" by (rule inst_abst_self [OF z])
  with True have "a \<in> set (instWitnesses z (abst a z f) f)"
    by (simp add: instWitnesses_complete)
  with True fresh show ?thesis by (auto simp: genOK_def occurs_abst)
next
  case False
  with fvs_abst_iff [OF z] have "\<not> occurs a f" by simp
  with False show ?thesis by (simp add: genOK_def abst_notoccurs)
qed

fun uniDepth :: "fm \<Rightarrow> nat" where
  "uniDepth (Uni x p) = Suc (uniDepth p)"
| "uniDepth _ = 0"

lemma uniDepth_inst [simp]: "uniDepth (inst x t p) = uniDepth p"
  by (induction p) auto

definition instAll :: "fm \<Rightarrow> nm list \<Rightarrow> fm" where
  "instAll f ts = fold (\<lambda>t g. instTop g t) ts f"

lemma instAll_simps [simp]:
  "instAll f [] = f"
  "instAll f (t # ts) = instAll (instTop f t) ts"
  "instAll f (ts @ [t]) = instTop (instAll f ts) t"
  by (simp_all add: instAll_def)

lemma rn_imps: "rn a b (imps As B) = imps (map (rn a b) As) (rn a b B)"
  by (induction As) (simp_all add: imps_def)

lemma allVars_imps: "set (allVars (imps As B)) = \<Union> (set (map (set \<circ> allVars) As)) \<union> set (allVars B)"
  by (induction As) (auto simp: imps_def)

text \<open>Instantiating the generalised formula, outermost quantifier first, renames
  each abstracted name to its instance.\<close>

lemma instAll_fold_abst:
  fixes zs :: "nat \<Rightarrow> vr" and s t :: "nm \<Rightarrow> nm"
  defines "g \<equiv> \<lambda>ie f. Uni (zs (fst ie)) (abst (s (snd ie)) (zs (fst ie)) f)"
  assumes zfresh: "\<forall>ie \<in> set L. zs (fst ie) \<notin> set (allVars f)"
      and zinj: "inj zs" and dist: "distinct (map fst L)" and distE: "distinct (map snd L)"
      and comm: "\<forall>e \<in> snd ` set L. \<forall>e' \<in> snd ` set L. e \<noteq> e' \<longrightarrow> s e' \<noteq> s e \<and> t e' \<noteq> s e"
  shows "instAll (fold g L f) (map t (rev (map snd L)))
           = foldr (\<lambda>ie h. rn (s (snd ie)) (t (snd ie)) h) L f"
  using zfresh dist distE comm
proof (induction L arbitrary: f)
  case Nil then show ?case by simp
next
  case (Cons ie L)
  obtain i e where ie: "ie = (i, e)" by (cases ie)
  let ?R = "foldr (\<lambda>ie h. rn (s (snd ie)) (t (snd ie)) h) L"
  have rnUni: "?R (Uni x h) = Uni x (?R h)" for x h by (induction L) auto
  have rnAbst: "?R (abst (s e) (zs i) h) = abst (s e) (zs i) (?R h)" for h
    using Cons.prems(3,4) ie
  proof (induction L)
    case (Cons ie' L')
    obtain i' e' where ie': "ie' = (i', e')" by (cases ie')
    from Cons.prems ie ie' have "e' \<noteq> e" by auto
    with Cons.prems ie ie' have "s e' \<noteq> s e" "t e' \<noteq> s e" by force+
    with Cons ie' show ?case by (simp add: rn_abst_commute)
  qed simp
  have avR: "allVars (?R h) = allVars h" for h by (induction L) auto
  have zf': "\<forall>ie' \<in> set L. zs (fst ie') \<notin> set (allVars (g (i, e) f))"
  proof
    fix ie' assume m: "ie' \<in> set L"
    with Cons.prems(2) ie have "fst ie' \<noteq> i" by force
    with zinj have "zs (fst ie') \<noteq> zs i" by (auto dest: injD)
    moreover from Cons.prems(1) m have "zs (fst ie') \<notin> set (allVars f)" by auto
    ultimately show "zs (fst ie') \<notin> set (allVars (g (i, e) f))"
      using allVars_abst [of "s e" "zs i" f] by (auto simp: g_def)
  qed
  have IH: "instAll (fold g L (g (i, e) f)) (map t (rev (map snd L))) = ?R (g (i, e) f)"
    using Cons.IH [OF zf'] Cons.prems by auto
  from Cons.prems(1) ie have z: "zs i \<notin> set (allVars (?R f))" by (simp add: avR)
  have "instAll (fold g (ie # L) f) (map t (rev (map snd (ie # L))))
          = instTop (?R (g (i, e) f)) (t e)"
    using IH ie by simp
  also have "\<dots> = rn (s e) (t e) (?R f)"
    by (simp add: g_def rnUni rnAbst instTop_def inst_abst [OF z])
  finally show ?case using ie by simp
qed

text \<open>A sequence of renamings of distinct names to fresh ones and back is one
  renaming.\<close>

lemma foldr_rn_mapn:
  fixes s t :: "nm \<Rightarrow> nm"
  assumes names: "set (names phi) \<subseteq> N" and EN: "snd ` set L \<subseteq> N"
      and distE: "distinct (map snd L)"
      and sinj: "\<forall>b \<in> N. \<forall>e \<in> snd ` set L. s b = s e \<longrightarrow> b = e"
      and tsep: "\<forall>b \<in> N. \<forall>e \<in> snd ` set L. t b = s e \<longrightarrow> b = e"
  shows "foldr (\<lambda>ie h. rn (s (snd ie)) (t (snd ie)) h) L (mapn s phi)
           = mapn (\<lambda>b. if b \<in> snd ` set L then t b else s b) phi"
  using EN distE sinj tsep
proof (induction L)
  case Nil then show ?case by simp
next
  case (Cons ie L)
  obtain i e where ie: "ie = (i, e)" by (cases ie)
  let ?r = "\<lambda>b. if b \<in> snd ` set L then t b else s b"
  have IH: "foldr (\<lambda>ie h. rn (s (snd ie)) (t (snd ie)) h) L (mapn s phi) = mapn ?r phi"
    using Cons by auto
  from Cons.prems(2) ie have eL: "e \<notin> snd ` set L" by auto
  have "rn (s e) (t e) (mapn ?r phi)
          = mapn (\<lambda>b. if b \<in> snd ` set (ie # L) then t b else s b) phi"
    unfolding rn_mapn mapn_comp
  proof (rule mapn_cong)
    fix b assume "occurs b phi"
    with names have bN: "b \<in> N" by auto
    show "(if ?r b = s e then t e else ?r b)
            = (if b \<in> snd ` set (ie # L) then t b else s b)"
    proof (cases "b = e")
      case True with eL ie show ?thesis by simp
    next
      case False
      have "?r b \<noteq> s e"
      proof (cases "b \<in> snd ` set L")
        case True
        with Cons.prems(4) bN ie False show ?thesis by auto
      next
        case False'': False
        with Cons.prems(3) bN ie \<open>b \<noteq> e\<close> show ?thesis by auto
      qed
      with False ie show ?thesis by auto
    qed
  qed
  with IH ie show ?case by simp
qed

end
