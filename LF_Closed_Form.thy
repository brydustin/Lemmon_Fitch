(* A translation of polynomial size that keeps every source line and redirects
   citations to auxiliary lines. *)

theory LF_Closed_Form
  imports LF_Conjecture27 LF_Check
begin

section \<open>Renaming names, and abstracting a name to a variable\<close>

fun mapn_t :: "(nm \<Rightarrow> nm) \<Rightarrow> trm \<Rightarrow> trm" where
  "mapn_t f (Nm a) = Nm (f a)"
| "mapn_t f (Vr x) = Vr x"

fun mapn :: "(nm \<Rightarrow> nm) \<Rightarrow> fm \<Rightarrow> fm" where
  "mapn f (Atom p ts) = Atom p (map (mapn_t f) ts)"
| "mapn f (Eqf t u) = Eqf (mapn_t f t) (mapn_t f u)"
| "mapn f Bot = Bot"
| "mapn f (Neg p) = Neg (mapn f p)"
| "mapn f (Conj p q) = Conj (mapn f p) (mapn f q)"
| "mapn f (Disj p q) = Disj (mapn f p) (mapn f q)"
| "mapn f (Impl p q) = Impl (mapn f p) (mapn f q)"
| "mapn f (Iff p q) = Iff (mapn f p) (mapn f q)"
| "mapn f (Uni x p) = Uni x (mapn f p)"
| "mapn f (Exi x p) = Exi x (mapn f p)"

fun abst_t :: "nm \<Rightarrow> vr \<Rightarrow> trm \<Rightarrow> trm" where
  "abst_t a z (Nm b) = (if b = a then Vr z else Nm b)"
| "abst_t a z (Vr x) = Vr x"

fun abst :: "nm \<Rightarrow> vr \<Rightarrow> fm \<Rightarrow> fm" where
  "abst a z (Atom p ts) = Atom p (map (abst_t a z) ts)"
| "abst a z (Eqf t u) = Eqf (abst_t a z t) (abst_t a z u)"
| "abst a z Bot = Bot"
| "abst a z (Neg p) = Neg (abst a z p)"
| "abst a z (Conj p q) = Conj (abst a z p) (abst a z q)"
| "abst a z (Disj p q) = Disj (abst a z p) (abst a z q)"
| "abst a z (Impl p q) = Impl (abst a z p) (abst a z q)"
| "abst a z (Iff p q) = Iff (abst a z p) (abst a z q)"
| "abst a z (Uni x p) = Uni x (abst a z p)"
| "abst a z (Exi x p) = Exi x (abst a z p)"

fun vars_t :: "trm \<Rightarrow> vr list" where
  "vars_t (Nm a) = []"
| "vars_t (Vr x) = [x]"

text \<open>Every variable of a formula, bound or free.\<close>

fun allVars :: "fm \<Rightarrow> vr list" where
  "allVars (Atom p ts) = concat (map vars_t ts)"
| "allVars (Eqf t u) = vars_t t @ vars_t u"
| "allVars Bot = []"
| "allVars (Neg p) = allVars p"
| "allVars (Conj p q) = allVars p @ allVars q"
| "allVars (Disj p q) = allVars p @ allVars q"
| "allVars (Impl p q) = allVars p @ allVars q"
| "allVars (Iff p q) = allVars p @ allVars q"
| "allVars (Uni x p) = x # allVars p"
| "allVars (Exi x p) = x # allVars p"

definition imps :: "fm list \<Rightarrow> fm \<Rightarrow> fm" where
  "imps As B = foldr Impl As B"

section \<open>Rules with their citations replaced\<close>

text \<open>The rule \<open>j\<close> citing the lines \<open>rs\<close>, position by position.\<close>

fun reJ :: "just \<Rightarrow> nat list \<Rightarrow> just" where
  "reJ Assumption rs = Assumption"
| "reJ (MP _ _) rs = MP (rs ! 0) (rs ! 1)"
| "reJ (CP _ _) rs = CP (rs ! 0) (rs ! 1)"
| "reJ (RAA _ _) rs = RAA (rs ! 0) (rs ! 1)"
| "reJ (DN _) rs = DN (rs ! 0)"
| "reJ (BotI _ _) rs = BotI (rs ! 0) (rs ! 1)"
| "reJ (AndIntro _ _) rs = AndIntro (rs ! 0) (rs ! 1)"
| "reJ (AndElimL _) rs = AndElimL (rs ! 0)"
| "reJ (AndElimR _) rs = AndElimR (rs ! 0)"
| "reJ (OrIntroL _) rs = OrIntroL (rs ! 0)"
| "reJ (OrIntroR _) rs = OrIntroR (rs ! 0)"
| "reJ (OrElim _ _ _ _ _) rs = OrElim (rs ! 0) (rs ! 1) (rs ! 2) (rs ! 3) (rs ! 4)"
| "reJ (IffIntro _ _) rs = IffIntro (rs ! 0) (rs ! 1)"
| "reJ (IffElimL _) rs = IffElimL (rs ! 0)"
| "reJ (IffElimR _) rs = IffElimR (rs ! 0)"
| "reJ (ForallElim _) rs = ForallElim (rs ! 0)"
| "reJ (ForallIntro _) rs = ForallIntro (rs ! 0)"
| "reJ (ExistsIntro _) rs = ExistsIntro (rs ! 0)"
| "reJ (ExistsElim _ _ _) rs = ExistsElim (rs ! 0) (rs ! 1) (rs ! 2)"
| "reJ EqIntro rs = EqIntro"
| "reJ (EqElim _ _) rs = EqElim (rs ! 0) (rs ! 1)"
| "reJ (Reit _) rs = Reit (rs ! 0)"

text \<open>How the construction treats the citations of a rule: a discharged
  assumption and the line it ends at become a subproof, every other citation a
  line.\<close>

datatype part = PCite nat | PSub nat nat

definition partsOf :: "just \<Rightarrow> part list" where
  "partsOf j =
     (case j of
        CP a c \<Rightarrow> [PSub a c]
      | RAA a c \<Rightarrow> [PSub a c]
      | OrElim d a1 c1 a2 c2 \<Rightarrow> [PCite d, PSub a1 c1, PSub a2 c2]
      | ExistsElim m a c \<Rightarrow> [PCite m, PSub a c]
      | _ \<Rightarrow> map PCite (citedLines j))"

section \<open>The construction\<close>

text \<open>The name a universal introduction generalises on, or an existential
  elimination takes as its witness.\<close>

definition lineEigen :: "lemmon_proof \<Rightarrow> fm \<Rightarrow> just \<Rightarrow> nm option" where
  "lineEigen P phi j =
     (case j of
        ForallIntro i \<Rightarrow>
          (case (phi, fmAt P i) of
             (Uni x p, Some psi) \<Rightarrow>
               (case instWitnesses x p psi of [] \<Rightarrow> None | a # _ \<Rightarrow> Some a)
           | _ \<Rightarrow> None)
      | ExistsElim m a c \<Rightarrow>
          (case (fmAt P m, fmAt P a) of
             (Some (Exi x p), Some psi) \<Rightarrow>
               (case instWitnesses x p psi of [] \<Rightarrow> None | b # _ \<Rightarrow> Some b)
           | _ \<Rightarrow> None)
      | _ \<Rightarrow> None)"

text \<open>What the construction reads off the source: the source, its eigenvariables,
  a prefix that makes a name fresh, a bound on the length of its variables, and
  the assumptions its conclusion rests on.\<close>

datatype cf_ctx = CFCtx (cfP: lemmon_proof) (cfE: "nm list") (cfPre: nm) (cfVb: nat)
  (cfPrem: "nat list")

definition sig :: "cf_ctx \<Rightarrow> nm \<Rightarrow> nm" where
  "sig C a = (if a \<in> set (cfE C) then cfPre C + a else a)"

definition zv :: "cf_ctx \<Rightarrow> nat \<Rightarrow> vr" where
  "zv C i = String.implode (replicate (cfVb C + 1 + i) CHR ''z'')"

definition cfFm :: "cf_ctx \<Rightarrow> nat \<Rightarrow> fm" where
  "cfFm C k = (case fmAt (cfP C) k of Some p \<Rightarrow> p | None \<Rightarrow> Bot)"

definition cfDeps :: "cf_ctx \<Rightarrow> nat \<Rightarrow> nat list" where
  "cfDeps C k = sorted_list_of_set (depsAt (cfP C) k)"

definition isAsm :: "cf_ctx \<Rightarrow> nat \<Rightarrow> bool" where
  "isAsm C k \<longleftrightarrow> isAssumptionLine (cfP C) k"

text \<open>The closed form of line \<open>k\<close> with fresh eigenvariables, and its
  generalisation over them.\<close>

definition closedCopy :: "cf_ctx \<Rightarrow> nat \<Rightarrow> fm" where
  "closedCopy C k =
     imps (map (\<lambda>a. mapn (sig C) (cfFm C a)) (cfDeps C k)) (mapn (sig C) (cfFm C k))"

definition genStep :: "cf_ctx \<Rightarrow> nat \<times> nm \<Rightarrow> fm \<Rightarrow> fm" where
  "genStep C ie f = Uni (zv C (fst ie)) (abst (sig C (snd ie)) (zv C (fst ie)) f)"

definition closedGen :: "cf_ctx \<Rightarrow> nat \<Rightarrow> fm" where
  "closedGen C k = fold (genStep C) (enumerate 0 (cfE C)) (closedCopy C k)"

type_synonym prov = "(nat \<times> nat \<times> fm) list"
type_synonym bank = "(nat \<times> nat) list"
type_synonym cf_out = "fitch_item list \<times> nat \<times> fm \<times> nat"

definition provLine :: "prov \<Rightarrow> nat \<Rightarrow> nat \<times> fm" where
  "provLine pv a = (case map_of pv a of Some r \<Rightarrow> r | None \<Rightarrow> (0, Bot))"

definition bankLine :: "bank \<Rightarrow> nat \<Rightarrow> nat" where
  "bankLine bk k = (case map_of bk k of Some u \<Rightarrow> u | None \<Rightarrow> 0)"

definition consq :: "fm \<Rightarrow> fm" where
  "consq f = (case f of Impl _ b \<Rightarrow> b | _ \<Rightarrow> f)"

definition instTop :: "fm \<Rightarrow> nm \<Rightarrow> fm" where
  "instTop f t = (case f of Uni z b \<Rightarrow> inst z t b | _ \<Rightarrow> f)"

fun chainMP :: "nat \<Rightarrow> fm \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> cf_out" where
  "chainMP s f [] cnt = ([], s, f, cnt)"
| "chainMP s f (p # ps) cnt =
     (let (its, e, h, c) = chainMP cnt (consq f) ps (Suc cnt)
      in (FLine cnt (consq f) (FMP s p) # its, e, h, c))"

fun chainAE :: "nat \<Rightarrow> fm \<Rightarrow> nm list \<Rightarrow> nat \<Rightarrow> cf_out" where
  "chainAE s f [] cnt = ([], s, f, cnt)"
| "chainAE s f (t # ts) cnt =
     (let (its, e, h, c) = chainAE cnt (instTop f t) ts (Suc cnt)
      in (FLine cnt (instTop f t) (FForallElim s) # its, e, h, c))"

text \<open>A line with the formula of source line \<open>k\<close>, renamed by \<open>\<tau>\<close>: the provider
  of an assumption, or the generalised closed form of \<open>k\<close> instantiated by \<open>\<tau>\<close>
  and detached.\<close>

definition cite :: "cf_ctx \<Rightarrow> bank \<Rightarrow> (nm \<Rightarrow> nm) \<Rightarrow> nat \<Rightarrow> prov \<Rightarrow> nat \<Rightarrow> cf_out" where
  "cite C bk \<tau> k pv cnt =
     (if isAsm C k then ([], fst (provLine pv k), snd (provLine pv k), cnt)
      else
        (let (its1, e1, f1, c1) =
               chainAE (bankLine bk k) (closedGen C k) (map \<tau> (rev (cfE C))) cnt;
             (its2, e2, f2, c2) =
               chainMP e1 f1 (map (\<lambda>a. fst (provLine pv a)) (cfDeps C k)) c1
         in (its1 @ its2, e2, f2, c2)))"

text \<open>The subproof a discharge cites: an assumption with the formula of source
  line \<open>a\<close>, a line with the formula of \<open>c\<close>, and its reiteration.\<close>

definition dsub :: "cf_ctx \<Rightarrow> bank \<Rightarrow> (nm \<Rightarrow> nm) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> prov \<Rightarrow> nat
                      \<Rightarrow> fitch_item \<times> nat \<times> nat \<times> nat" where
  "dsub C bk \<tau> a c pv cnt =
     (let hf = mapn \<tau> (cfFm C a);
          (its, e, f, c1) = cite C bk \<tau> c ((a, cnt, hf) # pv) (Suc cnt)
      in (FSub (Subproof cnt hf (its @ [FLine c1 f (FReit e)])), cnt, c1, Suc c1))"

fun parts :: "cf_ctx \<Rightarrow> bank \<Rightarrow> (nm \<Rightarrow> nm) \<Rightarrow> part list \<Rightarrow> prov \<Rightarrow> nat
                \<Rightarrow> fitch_item list \<times> nat list \<times> nat" where
  "parts C bk \<tau> [] pv cnt = ([], [], cnt)"
| "parts C bk \<tau> (PCite i # ps) pv cnt =
     (let (a, e, _, c1) = cite C bk \<tau> i pv cnt;
          (b, rs, c2) = parts C bk \<tau> ps pv c1
      in (a @ b, e # rs, c2))"
| "parts C bk \<tau> (PSub a c # ps) pv cnt =
     (let (s, h, e, c1) = dsub C bk \<tau> a c pv cnt;
          (b, rs, c2) = parts C bk \<tau> ps pv c1
      in (s # b, h # e # rs, c2))"

definition srcLine :: "cf_ctx \<Rightarrow> nat \<Rightarrow> pline" where
  "srcLine C m =
     (case lookupLine (cfP C) m of Some l \<Rightarrow> l | None \<Rightarrow> ProofLine 0 Bot Assumption {})"

definition eigW :: "cf_ctx \<Rightarrow> (nm \<Rightarrow> nm) \<Rightarrow> nm option \<Rightarrow> nm \<Rightarrow> nm" where
  "eigW C \<tau> c = (case c of None \<Rightarrow> \<tau> | Some e \<Rightarrow> \<tau>(e := sig C e))"

text \<open>Source line \<open>m\<close> renamed by \<open>\<tau>\<close>, with its eigenvariable made fresh.\<close>

definition lineBody :: "cf_ctx \<Rightarrow> bank \<Rightarrow> (nm \<Rightarrow> nm) \<Rightarrow> nat \<Rightarrow> prov \<Rightarrow> nat \<Rightarrow> cf_out" where
  "lineBody C bk \<tau> m pv cnt =
     (let l = srcLine C m;
          j = justification l;
          \<tau>' = eigW C \<tau> (lineEigen (cfP C) (formula l) j);
          phi = mapn \<tau>' (formula l)
      in if j = Assumption
         then ([FLine cnt phi (FReit (fst (provLine pv m)))], cnt, phi, Suc cnt)
         else
           (let (its, rs, c1) = parts C bk \<tau>' (partsOf j) pv cnt
            in (its @ [FLine c1 phi (toFitchRule (reJ j rs))], c1, phi, Suc c1)))"

text \<open>Open a subproof for each assumption in the list, build the body, and
  discharge them in turn.\<close>

fun nest :: "cf_ctx \<Rightarrow> bank \<Rightarrow> (nm \<Rightarrow> nm) \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> prov \<Rightarrow> nat \<Rightarrow> cf_out" where
  "nest C bk \<tau> m [] pv cnt = lineBody C bk \<tau> m pv cnt"
| "nest C bk \<tau> m (a # as) pv cnt =
     (let hf = mapn \<tau> (cfFm C a);
          (inner, e, f, c1) = nest C bk \<tau> m as ((a, cnt, hf) # pv) (Suc cnt)
      in ([FSub (Subproof cnt hf inner), FLine c1 (Impl hf f) (FCP (cnt, e))],
          c1, Impl hf f, Suc c1))"

fun genLines :: "cf_ctx \<Rightarrow> nat \<Rightarrow> fm \<Rightarrow> (nat \<times> nm) list \<Rightarrow> nat \<Rightarrow> cf_out" where
  "genLines C s f [] cnt = ([], s, f, cnt)"
| "genLines C s f (ie # rest) cnt =
     (let (its, e, h, c) = genLines C cnt (genStep C ie f) rest (Suc cnt)
      in (FLine cnt (genStep C ie f) (FForallIntro s) # its, e, h, c))"

text \<open>The closed form of a derived line, proved with fresh eigenvariables and
  generalised; then the line itself, under the assumptions it rests on that are
  not premises.\<close>

definition bankStep :: "cf_ctx \<Rightarrow> bank \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> fitch_item list \<times> bank \<times> nat" where
  "bankStep C bk m cnt =
     (if isAsm C m then ([], bk, cnt)
      else
        (let (b, e, f, c1) = nest C bk (sig C) m (cfDeps C m) [] cnt;
             (g, u, _, c2) = genLines C e f (enumerate 0 (cfE C)) c1
         in (b @ g, (m, u) # bk, c2)))"

definition srcStep :: "cf_ctx \<Rightarrow> prov \<Rightarrow> bank \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> fitch_item list \<times> nat" where
  "srcStep C pv0 bk m cnt =
     (if m \<in> set (cfPrem C) then ([], cnt)
      else
        (let (s, _, _, c) =
               nest C bk id m (filter (\<lambda>a. a \<notin> set (cfPrem C)) (cfDeps C m)) pv0 cnt
         in (s, c)))"

fun cfSteps :: "cf_ctx \<Rightarrow> prov \<Rightarrow> bank \<Rightarrow> nat \<Rightarrow> lemmon_proof \<Rightarrow> fitch_item list \<times> nat" where
  "cfSteps C pv0 bk cnt [] = ([], cnt)"
| "cfSteps C pv0 bk cnt (l # ls) =
     (let (b, bk1, c1) = bankStep C bk (lineNumber l) cnt;
          (s, c2) = srcStep C pv0 bk1 (lineNumber l) c1;
          (rest, c3) = cfSteps C pv0 bk1 c2 ls
      in (b @ s @ rest, c3))"

definition mkCtx :: "lemmon_proof \<Rightarrow> cf_ctx" where
  "mkCtx P =
     CFCtx P
       (remdups (List.map_filter (\<lambda>l. lineEigen P (formula l) (justification l)) P))
       (fresh_for (concat (map (\<lambda>l. names (formula l)) P)))
       (maxlen (concat (map (\<lambda>l. allVars (formula l)) P)))
       (if P = [] then [] else sorted_list_of_set (references (last P)))"

definition premProv :: "cf_ctx \<Rightarrow> prov" where
  "premProv C = map (\<lambda>(i, a). (a, Suc i, cfFm C a)) (enumerate 0 (cfPrem C))"

definition closedFormTranslation :: "lemmon_proof \<Rightarrow> fitch_proof" where
  "closedFormTranslation P =
     (let C = mkCtx P;
          (bodyItems, cnt) = cfSteps C (premProv C) [] (Suc (length (cfPrem C))) P;
          m = lineNumber (last P)
      in map (\<lambda>(i, a). FLine (Suc i) (cfFm C a) FPremise) (enumerate 0 (cfPrem C))
         @ bodyItems
         @ (if P \<noteq> [] \<and> isAsm C m
            then [FLine cnt (cfFm C m) (FReit (fst (provLine (premProv C) m)))] else []))"

end
