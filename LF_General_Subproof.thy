(* Universal introduction by a general subproof: Theorem 22 has an analogue. *)

theory LF_General_Subproof
  imports LF_Positional_Complete
begin

section \<open>Fitch proofs with general subproofs\<close>

text \<open>In Fitch's own formulation, universal introduction cites a subproof that is
  general with respect to a name and has no assumption.  No formula containing
  the name may be brought into that subproof: a line inside it may not cite a
  line outside it whose formula contains the name.  The other rules cite as in
  @{typ fitch_item}.\<close>

datatype gen_item =
    GLine nat fm fitch_rule
  | GAsm nat fm "gen_item list"
  | GGen nm "gen_item list"

type_synonym gen_proof = "gen_item list"

type_synonym gen_line = "nat \<times> fm \<times> fitch_rule"

abbreviation gNum :: "gen_line \<Rightarrow> nat" where "gNum l \<equiv> fst l"
abbreviation gFm :: "gen_line \<Rightarrow> fm" where "gFm l \<equiv> fst (snd l)"
abbreviation gRule :: "gen_line \<Rightarrow> fitch_rule" where "gRule l \<equiv> snd (snd l)"

fun gLines :: "gen_item \<Rightarrow> gen_line list"
  and gLinesL :: "gen_item list \<Rightarrow> gen_line list" where
  "gLines (GLine n f r) = [(n, f, r)]"
| "gLines (GAsm n f body) = (n, f, FAssume) # gLinesL body"
| "gLines (GGen a body) = gLinesL body"
| "gLinesL [] = []"
| "gLinesL (it # its) = gLines it @ gLinesL its"

datatype block_kind = AsmBlock | GenBlock nm

type_synonym block = "block_kind \<times> nat \<times> nat"

text \<open>The subproofs of a proof, as intervals of positions in its list of lines:
  the subproof @{term "(k, i, j)"} holds the lines at positions @{term i} to
  @{term "j - 1"}.\<close>

fun gBlocks :: "nat \<Rightarrow> gen_item \<Rightarrow> block list"
  and gBlocksL :: "nat \<Rightarrow> gen_item list \<Rightarrow> block list" where
  "gBlocks off (GLine n f r) = []"
| "gBlocks off (GAsm n f body) =
     (AsmBlock, off, Suc off + length (gLinesL body)) # gBlocksL (Suc off) body"
| "gBlocks off (GGen a body) =
     (GenBlock a, off, off + length (gLinesL body)) # gBlocksL off body"
| "gBlocksL off [] = []"
| "gBlocksL off (it # its) = gBlocks off it @ gBlocksL (off + length (gLines it)) its"

definition inBlock :: "block \<Rightarrow> nat \<Rightarrow> bool" where
  "inBlock b p \<longleftrightarrow> fst (snd b) \<le> p \<and> p < snd (snd b)"

text \<open>Universal introduction cites a general subproof, not a line.\<close>

definition gCitedLines :: "fitch_rule \<Rightarrow> nat list" where
  "gCitedLines r = (case r of FForallIntro _ \<Rightarrow> [] | _ \<Rightarrow> fCitedLines r)"

text \<open>The position of the line with a given number.\<close>

fun gPos :: "gen_line list \<Rightarrow> nat \<Rightarrow> nat" where
  "gPos [] m = 0"
| "gPos (l # ls) m = (if gNum l = m then 0 else Suc (gPos ls m))"

text \<open>The line at position @{term p} may cite the line at position @{term q} if
  @{term q} comes first and every subproof around @{term q} is around @{term p}.
  Fitch's restriction: a general subproof around @{term p} but not @{term q}
  must have a name that does not occur in the cited formula.\<close>

definition gScopeOK :: "block list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "gScopeOK B p q \<longleftrightarrow> q < p \<and> (\<forall>b \<in> set B. inBlock b q \<longrightarrow> inBlock b p)"

definition gRestrictOK :: "gen_line list \<Rightarrow> block list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "gRestrictOK L B p q \<longleftrightarrow>
     (\<forall>b \<in> set B. inBlock b p \<and> \<not> inBlock b q \<longrightarrow>
        (case fst b of GenBlock a \<Rightarrow> \<not> occurs a (gFm (L ! q)) | AsmBlock \<Rightarrow> True))"

text \<open>A subproof cited at position @{term p} has closed before @{term p}, at the
  level of @{term p}: every other subproof is around its last line exactly when
  it is around @{term p}.\<close>

definition gLevel :: "block list \<Rightarrow> block \<Rightarrow> nat \<Rightarrow> bool" where
  "gLevel B b p \<longleftrightarrow>
     fst (snd b) < snd (snd b) \<and> snd (snd b) \<le> p \<and>
     (\<forall>b' \<in> set B. b' \<noteq> b \<longrightarrow> (inBlock b' (snd (snd b) - 1) \<longleftrightarrow> inBlock b' p))"

fun gAllIOK :: "block_kind \<Rightarrow> fm \<Rightarrow> fm \<Rightarrow> bool" where
  "gAllIOK (GenBlock a) (Uni x q) psi \<longleftrightarrow> inst x a q = psi \<and> \<not> occurs a q"
| "gAllIOK _ _ _ \<longleftrightarrow> False"

definition gLineOK :: "gen_line list \<Rightarrow> block list \<Rightarrow> nat \<Rightarrow> bool" where
  "gLineOK L B p \<longleftrightarrow>
     (\<forall>m \<in> set (gCitedLines (gRule (L ! p))).
        gScopeOK B p (gPos L m) \<and> gRestrictOK L B p (gPos L m)) \<and>
     (\<forall>s \<in> set (fCitedSubs (gRule (L ! p))).
        \<exists>b \<in> set B. fst b = AsmBlock \<and> gLevel B b p \<and>
          gNum (L ! fst (snd b)) = fst s \<and> gNum (L ! (snd (snd b) - 1)) = snd s) \<and>
     (case gRule (L ! p) of
        FForallIntro m \<Rightarrow>
          \<exists>b \<in> set B. gLevel B b p \<and> gNum (L ! (snd (snd b) - 1)) = m \<and>
            gAllIOK (fst b) (gFm (L ! p)) (gFm (L ! (snd (snd b) - 1)))
      | FPremise \<Rightarrow> (\<forall>b \<in> set B. \<not> inBlock b p)
      | _ \<Rightarrow> True)"

definition genWF :: "gen_proof \<Rightarrow> bool" where
  "genWF G \<longleftrightarrow>
     sorted_wrt (<) (map gNum (gLinesL G)) \<and>
     list_all (gLineOK (gLinesL G) (gBlocksL 0 G)) [0..<length (gLinesL G)]"

text \<open>Some textbooks require instead that the name occur nowhere outside the
  general subproof.\<close>

definition genStrict :: "gen_proof \<Rightarrow> bool" where
  "genStrict G \<longleftrightarrow> genWF G \<and>
     (\<forall>b \<in> set (gBlocksL 0 G). \<forall>p \<in> set [0..<length (gLinesL G)].
        \<not> inBlock b p \<longrightarrow>
        (case fst b of GenBlock a \<Rightarrow> \<not> occurs a (gFm (gLinesL G ! p)) | AsmBlock \<Rightarrow> True))"

definition genPositional :: "gen_proof \<Rightarrow> lemmon_proof \<Rightarrow> bool" where
  "genPositional G P \<longleftrightarrow>
     list_all2 (\<lambda>(n, f, r). lineMatches (FL n f r [])) (gLinesL G) P"

section \<open>An instance used inside and outside a generalisation\<close>

text \<open>Line 2 is cited by the line that universal introduction generalises and by a
  line after it.  The Lemmon side condition holds, since line 3 rests only on
  line 1.\<close>

definition ally_GG :: fm where
  "ally_GG = (\<forall>\<^sub>o yv. Gf (variableTerm yv) \<and>\<^sub>o Gf (variableTerm yv))"

definition sharedInstance :: lemmon_proof where
  "sharedInstance =
     [ \<langle>{1}, 1, allx_G, Assumption\<rangle>\<^sub>L
     , \<langle>{1}, 2, Gf (namedTerm an), ForallElim 1\<rangle>\<^sub>L
     , \<langle>{1}, 3, Gf (namedTerm an) \<and>\<^sub>o Gf (namedTerm an), AndIntro 2 2\<rangle>\<^sub>L
     , \<langle>{1}, 4, ally_GG, ForallIntro 3\<rangle>\<^sub>L
     , \<langle>{1}, 5, Gf (namedTerm an) \<and>\<^sub>o ally_GG, AndIntro 2 4\<rangle>\<^sub>L ]"

definition sharedInstance_fitch :: fitch_proof where
  "sharedInstance_fitch =
     [ \<langle>1, allx_G, FPremise\<rangle>\<^sub>F
     , \<langle>2, Gf (namedTerm an), FForallElim 1\<rangle>\<^sub>F
     , \<langle>3, Gf (namedTerm an) \<and>\<^sub>o Gf (namedTerm an), FAndIntro 2 2\<rangle>\<^sub>F
     , \<langle>4, ally_GG, FForallIntro 3\<rangle>\<^sub>F
     , \<langle>5, Gf (namedTerm an) \<and>\<^sub>o ally_GG, FAndIntro 2 4\<rangle>\<^sub>F ]"

theorem sharedInstance_direct:
  "lemmonCorrect sharedInstance"
  "lemmonToFitchDirect sharedInstance = Inr sharedInstance_fitch"
  "fitchCorrect sharedInstance_fitch"
  by eval+

theorem sharedInstance_no_general_image:
  "\<not> (\<exists>G. genWF G \<and> genPositional G sharedInstance)"
proof
  assume "\<exists>G. genWF G \<and> genPositional G sharedInstance"
  then obtain G where wf: "genWF G" and pos: "genPositional G sharedInstance" by blast
  define L where "L = gLinesL G"
  define B where "B = gBlocksL 0 G"
  from pos have la: "list_all2 (\<lambda>(n, f, r). lineMatches (FL n f r [])) L sharedInstance"
    by (simp add: genPositional_def L_def)
  then have len: "length L = 5" by (simp add: list_all2_lengthD sharedInstance_def)
  then obtain l1 l2 l3 l4 l5 where L5: "L = [l1, l2, l3, l4, l5]"
    by (auto simp: numeral_eq_Suc length_Suc_conv)
  from la have
    l2: "l2 = (2, Gf (namedTerm an), FForallElim 1)" and
    l3: "l3 = (3, Gf (namedTerm an) \<and>\<^sub>o Gf (namedTerm an), FAndIntro 2 2)" and
    l4: "l4 = (4, ally_GG, FForallIntro 3)" and
    l5: "l5 = (5, Gf (namedTerm an) \<and>\<^sub>o ally_GG, FAndIntro 2 4)" and
    n1: "gNum l1 = 1"
    by (auto simp: L5 sharedInstance_def lineMatches_def ruleMatches_def split: prod.splits)
  have pos2: "gPos L 2 = 1"
    using n1 by (simp add: L5 l2)
  from wf have ok: "\<forall>p < length L. gLineOK L B p"
    by (simp add: genWF_def L_def B_def list_all_iff)
  with len have ok2: "gLineOK L B 2" and ok3: "gLineOK L B 3" and ok4: "gLineOK L B 4"
    by simp_all
  \<comment> \<open>Universal introduction at line 4 cites a subproof general in a, ending at line 3.\<close>
  from ok3 obtain b where b: "b \<in> set B" and lev: "gLevel B b 3"
      and last: "gNum (L ! (snd (snd b) - 1)) = 3"
      and gen: "gAllIOK (fst b) ally_GG (gFm (L ! (snd (snd b) - 1)))"
    by (auto simp: gLineOK_def L5 l4)
  obtain k i j where bkij: "b = (k, i, j)" by (cases b) auto
  from lev have ij: "i < j" "j \<le> 3" by (simp_all add: gLevel_def bkij)
  have j3: "j = 3"
  proof -
    from ij have "j - 1 = 0 \<or> j - 1 = 1 \<or> j - 1 = 2" by arith
    with last n1 show ?thesis using ij by (auto simp: bkij L5 l2 l3)
  qed
  from gen have ka: "k = GenBlock an"
    by (cases k) (auto simp: bkij j3 L5 l3 ally_GG_def Gf_def)
  show False
  proof (cases "i \<le> 1")
    case True
    \<comment> \<open>Line 2 is inside the subproof, and line 5, after it, cites line 2.\<close>
    from ok4 have "gScopeOK B 4 (gPos L 2)"
      by (simp add: gLineOK_def L5 l5 gCitedLines_def)
    with b pos2 have "inBlock b 1 \<longrightarrow> inBlock b 4" by (simp add: gScopeOK_def)
    with True j3 show False by (simp add: inBlock_def bkij)
  next
    case False
    \<comment> \<open>Line 2 is outside the subproof, and line 3, inside it, cites line 2.\<close>
    with ij j3 have i2: "i = 2" by simp
    from ok2 have "gRestrictOK L B 2 (gPos L 2)"
      by (simp add: gLineOK_def L5 l3 gCitedLines_def)
    then have "gRestrictOK L B 2 1" by (simp only: pos2)
    then have "inBlock b 2 \<and> \<not> inBlock b 1 \<longrightarrow>
        (case fst b of GenBlock a \<Rightarrow> \<not> occurs a (gFm (L ! 1)) | AsmBlock \<Rightarrow> True)"
      unfolding gRestrictOK_def using b by blast
    with i2 j3 ka show False by (simp add: inBlock_def bkij L5 l2 Gf_def)
  qed
qed

section \<open>The proof of Theorem 22 under general subproofs\<close>

text \<open>Under Fitch's restriction the proof of Theorem 22 has a positional image,
  since line 3 cites only line 1, in which a does not occur.\<close>

definition thm22_general :: gen_proof where
  "thm22_general =
     [ GLine 1 allx_G FPremise
     , GAsm 2 (Ff an)
         [ GGen an [GLine 3 (Gf (namedTerm an)) (FForallElim 1)]
         , GLine 4 ally_G (FForallIntro 3)
         , GLine 5 (Ff an \<and>\<^sub>o ally_G) (FAndIntro 2 4) ]
     , GLine 6 (Ff an \<longrightarrow>\<^sub>o (Ff an \<and>\<^sub>o ally_G)) (FCP (2, 5)) ]"

theorem thm22_general_image:
  "genWF thm22_general" "genPositional thm22_general thm22_lemmon"
  by eval+

text \<open>When the name may occur nowhere outside its general subproof, it has none:
  line 6 mentions a.\<close>

theorem thm22_no_strict_image:
  "\<not> (\<exists>G. genStrict G \<and> genPositional G thm22_lemmon)"
proof
  assume "\<exists>G. genStrict G \<and> genPositional G thm22_lemmon"
  then obtain G where st: "genStrict G" and pos: "genPositional G thm22_lemmon" by blast
  define L where "L = gLinesL G"
  define B where "B = gBlocksL 0 G"
  from pos have la: "list_all2 (\<lambda>(n, f, r). lineMatches (FL n f r [])) L thm22_lemmon"
    by (simp add: genPositional_def L_def)
  then have len: "length L = 6" by (simp add: list_all2_lengthD thm22_lemmon_def)
  then obtain l1 l2 l3 l4 l5 l6 where L6: "L = [l1, l2, l3, l4, l5, l6]"
    by (auto simp: numeral_eq_Suc length_Suc_conv)
  from la have
    n1: "gNum l1 = 1" and n2: "gNum l2 = 2" and
    l3: "l3 = (3, Gf (namedTerm an), FForallElim 1)" and
    l4: "l4 = (4, ally_G, FForallIntro 3)" and
    l6: "l6 = (6, Ff an \<longrightarrow>\<^sub>o (Ff an \<and>\<^sub>o ally_G), FCP (2, 5))" and
    n5: "gNum l5 = 5"
    by (auto simp: L6 thm22_lemmon_def lineMatches_def ruleMatches_def split: prod.splits)
  from st have ok: "\<forall>p < length L. gLineOK L B p"
    by (simp add: genStrict_def genWF_def L_def B_def list_all_iff)
  from st have out: "\<forall>b \<in> set B. \<forall>p \<in> {0..<length L}. \<not> inBlock b p \<longrightarrow>
        (case fst b of GenBlock a \<Rightarrow> \<not> occurs a (gFm (L ! p)) | AsmBlock \<Rightarrow> True)"
    unfolding genStrict_def L_def B_def by simp
  from ok len have ok3: "gLineOK L B 3" by simp
  from ok3 obtain b where b: "b \<in> set B" and lev: "gLevel B b 3"
      and last: "gNum (L ! (snd (snd b) - 1)) = 3"
      and gen: "gAllIOK (fst b) ally_G (gFm (L ! (snd (snd b) - 1)))"
    by (auto simp: gLineOK_def L6 l4)
  obtain k i j where bkij: "b = (k, i, j)" by (cases b) auto
  from lev have ij: "i < j" "j \<le> 3" by (simp_all add: gLevel_def bkij)
  have j3: "j = 3"
  proof -
    from ij have "j - 1 = 0 \<or> j - 1 = 1 \<or> j - 1 = 2" by arith
    with last n1 n2 show ?thesis using ij by (auto simp: bkij L6 l3)
  qed
  from gen have ka: "k = GenBlock an"
    by (cases k) (auto simp: bkij j3 L6 l3 ally_G_def Gf_def)
  from out b len have "\<not> inBlock b 5 \<longrightarrow> \<not> occurs an (gFm (L ! 5))"
    by (auto simp: bkij ka)
  with j3 show False by (simp add: inBlock_def bkij L6 l6 Ff_def)
qed

corollary sharedInstance_no_strict_image:
  "\<not> (\<exists>G. genStrict G \<and> genPositional G sharedInstance)"
  using sharedInstance_no_general_image by (auto simp: genStrict_def)

end
