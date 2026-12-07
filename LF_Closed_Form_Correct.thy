theory LF_Closed_Form_Correct
  imports LF_Closed_Form_Size
begin

section \<open>The premise lines\<close>

lemma premLines_flat:
  "flatAt (map (\<lambda>(i, a). FLine (Suc i) (g a) FPremise) (enumerate n xs)) p =
     map (\<lambda>(i, a). FL (Suc i) (g a) FPremise p) (enumerate n xs)"
  by (induction xs arbitrary: n) auto

lemma premLines_nums:
  "map flNum (map (\<lambda>(i, a). FL (Suc i) (g a) FPremise p) (enumerate n xs)) = [Suc n..<Suc n + length xs]"
proof (induction xs arbitrary: n)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  have "[Suc n..<Suc n + length (x # xs)] = Suc n # [Suc (Suc n)..<Suc (Suc n) + length xs]"
    using upt_conv_Cons [of "Suc n" "Suc n + Suc (length xs)"] by simp
  with Cons.IH [of "Suc n"] show ?case by simp
qed

lemma premLines_mem:
  assumes "i < length xs"
  shows "FL (Suc (n + i)) (g (xs ! i)) FPremise p \<in> set (map (\<lambda>(i, a). FL (Suc i) (g a) FPremise p) (enumerate n xs))"
proof -
  have "(n + i, xs ! i) \<in> set (enumerate n xs)" using assms by (simp add: in_set_enumerate_eq)
  then show ?thesis by force
qed

lemma premProv_lookup:
  "distinct xs \<Longrightarrow> i < length xs \<Longrightarrow>
     map_of (map (\<lambda>(i, a). (a, Suc i, g a)) (enumerate n xs)) (xs ! i) = Some (Suc (n + i), g (xs ! i))"
proof (induction xs arbitrary: n i)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  show ?case
  proof (cases i)
    case 0 then show ?thesis by simp
  next
    case (Suc i')
    with Cons.prems have i': "i' < length xs" and ne: "xs ! i' \<noteq> x" and d: "distinct xs"
      by (auto simp: nth_mem)
    with Cons.IH [OF d i', of "Suc n"] Suc show ?thesis by simp
  qed
qed

lemma sorted_index_less:
  "sorted_wrt (<) xs \<Longrightarrow> i < length xs \<Longrightarrow> j < length xs \<Longrightarrow> xs ! i < xs ! j \<Longrightarrow> i < j"
  for xs :: "nat list"
proof -
  assume s: "sorted_wrt (<) xs" and i: "i < length xs" and j: "j < length xs" and lt: "xs ! i < xs ! j"
  show "i < j"
  proof (rule ccontr)
    assume "\<not> i < j"
    then have "j < i \<or> j = i" by auto
    then show False
    proof
      assume "j < i"
      from sorted_wrt_nth_less [OF s this i] lt show False by (meson less_asym)
    qed (use lt in simp)
  qed
qed

section \<open>The premises of the source\<close>

lemma depFms_sorted:
  assumes cor: "lemmonCorrect P" and S: "S \<subseteq> lineNumber ` set P"
  shows "depFms P S = map (cfFm (mkCtx P)) (sorted_list_of_set S)"
proof -
  let ?Q = "filter (\<lambda>l. lineNumber l \<in> S) P"
  from cor have srt: "sorted_wrt (<) (map lineNumber P)" by (simp add: lemmonCorrect_def)
  have q: "map lineNumber ?Q = filter (\<lambda>n. n \<in> S) (map lineNumber P)"
    by (simp add: filter_map comp_def)
  have "sorted_wrt (<) (map lineNumber ?Q)" unfolding q by (rule sorted_wrt_filter [OF srt])
  moreover have "set (map lineNumber ?Q) = S" using S unfolding q by auto
  ultimately have "sorted_list_of_set S = map lineNumber ?Q"
    by (metis sorted_list_of_set.idem_if_sorted_distinct strict_sorted_iff)
  moreover have "map (cfFm (mkCtx P)) (map lineNumber ?Q) = map formula ?Q"
    using src_cfFm [OF cor] by (auto simp: map_eq_conv)
  ultimately show ?thesis by (simp add: depFms_def)
qed

section \<open>The last line\<close>

lemma cfSteps_last:
  assumes "cfSteps C pv0 bk cnt ls = (its, c)" "ls \<noteq> []"
  shows "\<exists>pre bk' c' s. its = pre @ s \<and> srcStep C pv0 bk' (lineNumber (last ls)) c' = (s, c)"
  using assms
proof (induction ls arbitrary: bk cnt its c)
  case Nil then show ?case by simp
next
  case (Cons l ls)
  obtain b bk1 c1 where r1: "bankStep C bk (lineNumber l) cnt = (b, bk1, c1)" by (metis prod_cases3)
  obtain s c2 where r2: "srcStep C pv0 bk1 (lineNumber l) c1 = (s, c2)"
    using surj_pair [of "srcStep C pv0 bk1 (lineNumber l) c1"] by blast
  obtain rest c3 where r3: "cfSteps C pv0 bk1 c2 ls = (rest, c3)"
    using surj_pair [of "cfSteps C pv0 bk1 c2 ls"] by blast
  from Cons.prems(1) r1 r2 r3 have its: "its = b @ s @ rest" "c = c3" by auto
  show ?case
  proof (cases "ls = []")
    case True
    with r3 have "rest = []" "c3 = c2" by simp_all
    with its r2 True show ?thesis
      by (intro exI [of _ b] exI [of _ bk1] exI [of _ c1] exI [of _ s]) simp
  next
    case False
    from Cons.IH [OF r3 False] obtain pre bk' c' s' where
      "rest = pre @ s'" "srcStep C pv0 bk' (lineNumber (last ls)) c' = (s', c3)" by blast
    with its False show ?thesis
      by (intro exI [of _ "b @ s @ pre"] exI [of _ bk'] exI [of _ c'] exI [of _ s']) simp
  qed
qed

lemma cfSteps_conclusion:
  assumes run: "cfSteps (mkCtx P) pv0 bk cnt0 P = (body, cnt)"
      and cor: "lemmonCorrect P" and ne: "P \<noteq> []"
      and na: "\<not> isAsm (mkCtx P) (lineNumber (last P))"
  shows "body \<noteq> [] \<and> (\<exists>e r. last body = FLine e (formula (last P)) r)"
proof -
  let ?C = "mkCtx P"
  let ?m = "lineNumber (last P)"
  have lP: "last P \<in> set P" using ne by simp
  from cfSteps_last [OF run ne] obtain pre bk' c' s
    where b: "body = pre @ s" and r: "srcStep ?C pv0 bk' ?m c' = (s, cnt)" by blast
  have j: "justification (last P) \<noteq> Assumption" using na src_isAsm [OF cor lP] by simp
  have pr: "set (cfPrem ?C) = references (last P)" by (rule set_cfPrem [OF cor ne])
  have np: "?m \<notin> set (cfPrem ?C)"
  proof
    assume "?m \<in> set (cfPrem ?C)"
    with pr src_refs_asm [OF cor lP] j show False by fastforce
  qed
  have "set (cfDeps ?C ?m) = set (cfPrem ?C)"
    using set_cfDeps [OF cor] src_depsAt [OF cor lP] pr by simp
  then have as: "filter (\<lambda>a. a \<notin> set (cfPrem ?C)) (cfDeps ?C ?m) = []"
    by (simp add: filter_empty_conv)
  obtain s' e f c'' where rn: "nest ?C bk' id ?m [] pv0 c' = (s', e, f, c'')"
    by (metis prod_cases4)
  from r np as rn have ss: "s = s'" by (simp add: srcStep_def)
  from nest_block(2,5) [OF rn] obtain rr where sne: "s' \<noteq> []" and ls: "last s' = FLine e f rr"
    by blast
  from rn have "lineBody ?C bk' id ?m pv0 c' = (s', e, f, c'')" by simp
  from lineBody_fm [OF this] src_srcLine [OF cor lP] have
    "f = mapn (eigW ?C id (lineEigen P (formula (last P)) (justification (last P)))) (formula (last P))"
    by simp
  also have "\<dots> = formula (last P)" using eigW_agrees [OF cor lP, of "formula (last P)" id] by simp
  finally show ?thesis using b ss sne ls by auto
qed

text \<open>Each source line has a line of the Fitch proof that keeps it, and these
  lines come in source order, except that a premise may move above earlier lines.\<close>

definition keepsLines :: "fitch_proof \<Rightarrow> lemmon_proof \<Rightarrow> bool" where
  "keepsLines F P \<longleftrightarrow>
     (\<exists>\<rho>. \<forall>l \<in> set P. \<rho> l \<in> set (flatten F) \<and> lineKept (\<rho> l) l \<and>
        (\<forall>l' \<in> set P. lineNumber l < lineNumber l' \<longrightarrow>
           flRule (\<rho> l) = FPremise \<or> flRule (\<rho> l') \<noteq> FPremise \<longrightarrow> flNum (\<rho> l) < flNum (\<rho> l')))"

text \<open>Distinct source lines are kept by distinct lines.\<close>

lemma keepsLines_inj:
  assumes k: "keepsLines F P" and d: "distinct (map lineNumber P)"
  shows "\<exists>\<rho>. inj_on \<rho> (set P) \<and> (\<forall>l \<in> set P. \<rho> l \<in> set (flatten F) \<and> lineKept (\<rho> l) l)"
proof -
  from k obtain \<rho> where \<rho>: "\<forall>l \<in> set P. \<rho> l \<in> set (flatten F) \<and> lineKept (\<rho> l) l \<and>
        (\<forall>l' \<in> set P. lineNumber l < lineNumber l' \<longrightarrow>
           flRule (\<rho> l) = FPremise \<or> flRule (\<rho> l') \<noteq> FPremise \<longrightarrow> flNum (\<rho> l) < flNum (\<rho> l'))"
    unfolding keepsLines_def by blast
  have lt: "\<rho> l \<noteq> \<rho> l'" if "l \<in> set P" "l' \<in> set P" "lineNumber l < lineNumber l'" for l l'
  proof
    assume eq: "\<rho> l = \<rho> l'"
    have c: "flRule (\<rho> l) = FPremise \<or> flRule (\<rho> l') \<noteq> FPremise" using eq by auto
    from \<rho> that c have "flNum (\<rho> l) < flNum (\<rho> l')" by blast
    with eq show False by simp
  qed
  have "inj_on \<rho> (set P)"
  proof (rule inj_onI)
    fix l l' assume l: "l \<in> set P" and l': "l' \<in> set P" and eq: "\<rho> l = \<rho> l'"
    from d have inj: "inj_on lineNumber (set P)" by (simp add: distinct_map)
    show "l = l'"
    proof (rule ccontr)
      assume "l \<noteq> l'"
      with inj l l' have "lineNumber l < lineNumber l' \<or> lineNumber l' < lineNumber l"
        by (metis inj_on_eq_iff linorder_neqE_nat)
      with lt [OF l l'] lt [OF l' l] eq show False by auto
    qed
  qed
  with \<rho> show ?thesis by blast
qed

lemma premLines_fms:
  "map flFm (map (\<lambda>(i, a). FL (Suc i) (g a) FPremise p) (enumerate n xs)) = map g xs"
  by (induction xs arbitrary: n) auto

lemma conclusion_from_last:
  assumes "F \<noteq> []" "last F = FLine n f r"
  shows "concludesAtTop F \<and> fitchConclusion F = Some f"
proof -
  obtain xs where F: "F = xs @ [FLine n f r]"
    using append_butlast_last_id [OF assms(1), symmetric] assms(2) by auto
  show ?thesis by (simp add: F concludesAtTop_def fitchConclusion_def flatten_flatAt)
qed

theorem closedFormTranslation_correct:
  assumes cor: "lemmonCorrect P"
  shows "fitchCorrect (closedFormTranslation P)"
    and "fitchPremises (closedFormTranslation P) = openPremises P"
    and "fitchConclusion (closedFormTranslation P) = conclusion P"
    and "keepsLines (closedFormTranslation P) P"
    and "length (flatten (closedFormTranslation P)) \<le> 17 * (length P + 1)\<^sup>2"
proof -
  let ?C = "mkCtx P"
  let ?Pr = "cfPrem ?C"
  let ?k = "length ?Pr"
  let ?m = "lineNumber (last P)"
  let ?pv = "premProv ?C"
  obtain body cnt where run: "cfSteps ?C ?pv [] (Suc ?k) P = (body, cnt)"
    using surj_pair [of "cfSteps ?C ?pv [] (Suc ?k) P"] by blast
  let ?prems = "map (\<lambda>(i, a). FLine (Suc i) (cfFm ?C a) FPremise) (enumerate 0 ?Pr)"
  let ?tl = "if P \<noteq> [] \<and> isAsm ?C ?m
             then [FLine cnt (cfFm ?C ?m) (FReit (fst (provLine ?pv ?m)))] else []"
  let ?F = "closedFormTranslation P"
  have F: "?F = ?prems @ body @ ?tl"
    using run by (simp add: closedFormTranslation_def Let_def)
  have nb: "numbered body (Suc ?k) cnt" by (rule cfSteps_shape [OF run])
  have cl: "list_all cleanItem body" and nbody: "map flNum (flatAt body []) = [Suc ?k..<cnt]"
    and kc: "Suc ?k \<le> cnt"
    using nb by (simp_all add: numbered_def)
  have fpr: "flatAt ?prems p = map (\<lambda>(i, a). FL (Suc i) (cfFm ?C a) FPremise p) (enumerate 0 ?Pr)"
    for p by (rule premLines_flat)
  have flF: "flatten ?F = flatAt ?prems [] @ flatAt body [] @ flatAt ?tl []"
    by (simp add: flatten_flatAt F)
  have bnp: "fl \<in> set (flatAt body p) \<Longrightarrow> flRule fl \<noteq> FPremise" for fl p
    by (rule clean_list_noPremise [OF cl])
  have up: "[1..<cnt] = [1..<Suc ?k] @ [Suc ?k..<cnt]"
    using upt_add_eq_append [of 1 "Suc ?k" "cnt - Suc ?k"] kc by simp
  have nums: "map flNum (flatten ?F) = [1..<(if P \<noteq> [] \<and> isAsm ?C ?m then Suc cnt else cnt)]"
    using premLines_nums [of "cfFm ?C" "[]" 0 ?Pr] nbody up kc by (simp add: flF fpr)
  have srt: "sorted_wrt (<) (map flNum (flatten ?F))" unfolding nums by (simp add: strict_sorted_iff)
  have d: "distinctNums ?F" unfolding nums by simp
  have sPr: "sorted_wrt (<) ?Pr" by (simp add: mkCtx_sel(5))
  then have dPr: "distinct ?Pr" by (simp add: strict_sorted_iff)
  have pmem: "i < ?k \<Longrightarrow> FL (Suc i) (cfFm ?C (?Pr ! i)) FPremise [] \<in> set (flatten ?F)" for i
    using premLines_mem [of i ?Pr 0 "cfFm ?C" "[]"] by (simp add: flF fpr)
  have plook: "i < ?k \<Longrightarrow> map_of ?pv (?Pr ! i) = Some (Suc i, cfFm ?C (?Pr ! i))" for i
    using premProv_lookup [OF dPr, of i "cfFm ?C" 0] by (simp add: premProv_def)
  have fprem: "filter (\<lambda>fl. flRule fl = FPremise) (flatten ?F) = flatAt ?prems []"
  proof -
    have "filter (\<lambda>fl. flRule fl = FPremise) (flatAt ?prems []) = flatAt ?prems []"
      by (rule filter_True) (auto simp: fpr)
    moreover have "filter (\<lambda>fl. flRule fl = FPremise) (flatAt body []) = []"
      using bnp by (simp add: filter_empty_conv)
    ultimately show ?thesis by (simp add: flF)
  qed
  have pok: "premsOK ?F P"
    unfolding premsOK_def
  proof (intro ballI impI)
    fix fl assume "fl \<in> set (flatten ?F)" "flRule fl = FPremise"
    then have "fl \<in> set (filter (\<lambda>fl. flRule fl = FPremise) (flatten ?F))" by simp
    then obtain i a where "fl = FL (Suc i) (cfFm ?C a) FPremise []" by (auto simp: fprem fpr)
    with names_cfFm show "set (names (flFm fl)) \<subseteq> srcNames P" by simp
  qed
  have pv0: "\<forall>a \<in> set ?Pr. provOK ?F [] ?C id ?pv (Suc ?k) a"
  proof
    fix a assume "a \<in> set ?Pr"
    then obtain i where i: "i < ?k" "?Pr ! i = a" by (auto simp: in_set_conv_nth)
    from pmem [OF i(1)] i(2) have "avail ?F [] (Suc i) (cfFm ?C a)" by (auto intro: avail_line)
    with plook [OF i(1)] i show "provOK ?F [] ?C id ?pv (Suc ?k) a" by (auto simp: provOK_def)
  qed
  have "within ?F (?prems @ body @ ?tl) []" using within_top [of ?F] by (simp only: F [symmetric])
  then have wb: "within ?F body []" by simp
  have gb: "allGood ?F body []"
    using cfSteps_good [OF run cor append_Nil [symmetric] d wb pok _ pv0] by simp
  have gp: "allGood ?F ?prems []"
    by (auto simp: allGood_def fpr goodLine_def citationOK_def)
  have gt: "allGood ?F ?tl []"
  proof (cases "P \<noteq> [] \<and> isAsm ?C ?m")
    case False then show ?thesis by (simp only: if_False) simp
  next
    case True
    then have ne: "P \<noteq> []" and asm: "isAsm ?C ?m" by auto
    have lP: "last P \<in> set P" using ne by simp
    have j: "justification (last P) = Assumption" using asm src_isAsm [OF cor lP] by simp
    have "references (last P) = {?m}" using src_refs [OF cor lP] j by (simp add: depsOf_def)
    then have Pr: "?Pr = [?m]" using ne by (simp add: mkCtx_sel(5))
    have look: "map_of ?pv ?m = Some (1, cfFm ?C ?m)" using plook [of 0] Pr by simp
    have av: "avail ?F [] 1 (cfFm ?C ?m)" using pmem [of 0] Pr by (auto intro: avail_line)
    have c2: "1 < cnt" using kc Pr by simp
    have "allGood ?F [FLine cnt (cfFm ?C ?m) (FReit 1)] []"
    proof (rule goodLine_intro [OF d])
      show "\<forall>m' \<in> set (fCitedLines (FReit 1)). m' < cnt \<and> (\<exists>g. avail ?F [] m' g)"
        using c2 av by auto
      show "ruleOK (\<delta> ?F) (cfFm ?C ?m) (depFms (\<delta> ?F) (scopeOf ?F cnt)) (toLemmonRule (FReit 1))"
        using avail_fmAt [OF d av] by simp
    qed simp
    with True look show ?thesis by (simp add: provLine_def)
  qed
  have "allGood ?F (?prems @ body @ ?tl) []" using gp gb gt by simp
  then have allF: "allGood ?F ?F []" by (simp only: F [symmetric])
  have good: "fl \<in> set (flatten ?F) \<Longrightarrow> goodLine ?F fl" for fl
    using allF by (simp add: allGood_def flatten_flatAt)
  have concl: "concludesAtTop ?F \<and> fitchConclusion ?F = conclusion P"
  proof (cases "P = []")
    case True
    then have "?Pr = []" by (simp add: mkCtx_sel(5))
    moreover from run True have "body = []" by simp
    ultimately have "?F = []" using F True by simp
    with True show ?thesis
      by (simp add: concludesAtTop_def fitchConclusion_def conclusion_def flatten_flatAt)
  next
    case ne: False
    have lP: "last P \<in> set P" using ne by simp
    show ?thesis
    proof (cases "isAsm ?C ?m")
      case True
      let ?fl = "FLine cnt (cfFm ?C ?m) (FReit (fst (provLine ?pv ?m)))"
      from F ne True have F': "?F = (?prems @ body) @ [?fl]" by simp
      from conclusion_from_last [of ?F] F' src_cfFm [OF cor lP] ne show ?thesis
        by (simp add: conclusion_def)
    next
      case False
      from cfSteps_conclusion [OF run cor ne False] obtain e r
        where bne: "body \<noteq> []" and lb: "last body = FLine e (formula (last P)) r" by blast
      from F ne False have F': "?F = ?prems @ body" by simp
      with bne lb have "?F \<noteq> []" "last ?F = FLine e (formula (last P)) r" by simp_all
      from conclusion_from_last [OF this] ne show ?thesis by (simp add: conclusion_def)
    qed
  qed
  have wf: "fitchWF ?F"
    unfolding fitchWF_def
  proof (intro conjI)
    show "sorted_wrt (<) (map flNum (flatten ?F))" by (rule srt)
    show "list_all noAssumeLinesItem ?F"
      using cl clean_noAssume(1) by (auto simp: F list_all_iff)
    show "list_all (\<lambda>fl. flRule fl = FPremise \<longrightarrow> flScope fl = []) (flatten ?F)"
      using bnp by (auto simp: flF fpr list_all_iff)
    show "premisesFirst ?F"
    proof -
      let ?rest = "flatAt body [] @ flatAt ?tl []"
      have r: "\<forall>fl \<in> set ?rest. flRule fl \<noteq> FPremise" using bnp by auto
      have "dropWhile (\<lambda>fl. flRule fl = FPremise) (flatten ?F) =
              dropWhile (\<lambda>fl. flRule fl = FPremise) ?rest"
        unfolding flF by (rule dropWhile_append2) (auto simp: fpr)
      also have "\<dots> = ?rest" using r by (cases ?rest) auto
      finally show ?thesis using r by (simp add: premisesFirst_def list_all_iff)
    qed
    show "list_all lastIsLineItem ?F"
      using cl clean_lastIsLine(1) by (auto simp: F list_all_iff)
    show "concludesAtTop ?F" using concl by simp
    show "list_all (citationOK ?F) (flatten ?F)"
      using good by (auto simp: list_all_iff goodLine_def)
  qed
  show "fitchCorrect ?F"
  proof (rule fitchCorrect_ruleLines [OF wf])
    fix fl assume "fl \<in> set (flatten ?F)" "flRule fl \<noteq> FAssume" "flRule fl \<noteq> FPremise"
    with good show "ruleOK (\<delta> ?F) (flFm fl) (depFms (\<delta> ?F) (scopeOf ?F (flNum fl)))
                      (toLemmonRule (flRule fl))"
      by (auto simp: goodLine_def)
  qed
  show "fitchPremises ?F = openPremises P"
  proof -
    have "fitchPremises ?F = map flFm (flatAt ?prems [])" by (simp add: fitchPremises_def fprem)
    also have "\<dots> = map (cfFm ?C) ?Pr" by (simp only: fpr premLines_fms)
    also have "\<dots> = openPremises P"
    proof (cases "P = []")
      case True then show ?thesis by (simp add: openPremises_def mkCtx_sel(5))
    next
      case False
      then have "?Pr = sorted_list_of_set (references (last P))" by (simp add: mkCtx_sel(5))
      with False depFms_sorted [OF cor src_refs_sub [OF cor, of "last P"]] show ?thesis
        by (simp add: openPremises_def)
    qed
    finally show ?thesis .
  qed
  show "fitchConclusion ?F = conclusion P" using concl by simp
  show "keepsLines ?F P"
  proof -
    from cor have srtP: "sorted_wrt (<) (map lineNumber P)" by (simp add: lemmonCorrect_def)
    from cfSteps_keep [OF run cor subset_refl srtP] obtain \<rho>' where
      k1: "\<forall>l \<in> set P. lineNumber l \<notin> set ?Pr \<longrightarrow> \<rho>' l \<in> set (flatAt body []) \<and> lineKept (\<rho>' l) l"
      and k2: "\<forall>l \<in> set P. \<forall>l' \<in> set P. lineNumber l \<notin> set ?Pr \<longrightarrow> lineNumber l' \<notin> set ?Pr \<longrightarrow>
                 lineNumber l < lineNumber l' \<longrightarrow> flNum (\<rho>' l) < flNum (\<rho>' l')"
      by blast
    define pos where "pos a = (SOME i. i < ?k \<and> ?Pr ! i = a)" for a
    have pos: "pos a < ?k \<and> ?Pr ! pos a = a" if "a \<in> set ?Pr" for a
      unfolding pos_def by (rule someI_ex) (use that in \<open>auto simp: in_set_conv_nth\<close>)
    define \<rho> where "\<rho> l = (if lineNumber l \<in> set ?Pr
                            then FL (Suc (pos (lineNumber l))) (cfFm ?C (lineNumber l)) FPremise []
                            else \<rho>' l)" for l
    have mem: "\<rho> l \<in> set (flatten ?F) \<and> lineKept (\<rho> l) l" if l: "l \<in> set P" for l
    proof (cases "lineNumber l \<in> set ?Pr")
      case True
      from pos [OF True] pmem [of "pos (lineNumber l)"] True
      have m: "\<rho> l \<in> set (flatten ?F)" by (simp add: \<rho>_def)
      have ne: "P \<noteq> []" using True by (auto simp: mkCtx_sel(5))
      then have lP: "last P \<in> set P" by simp
      from True set_cfPrem [OF cor ne] have "lineNumber l \<in> references (last P)" by simp
      from src_ref_isAsm(1) [OF cor lP this] src_isAsm [OF cor l]
      have "justification l = Assumption" by simp
      with m True src_cfFm [OF cor l] show ?thesis
        by (simp add: \<rho>_def lineKept_def ruleKept_def)
    next
      case False
      with k1 l have "\<rho>' l \<in> set (flatAt body [])" "lineKept (\<rho>' l) l" by auto
      with False show ?thesis by (simp add: \<rho>_def flF)
    qed
    have ord: "flNum (\<rho> l) < flNum (\<rho> l')"
      if l: "l \<in> set P" and l': "l' \<in> set P" and lt: "lineNumber l < lineNumber l'"
        and c: "flRule (\<rho> l) = FPremise \<or> flRule (\<rho> l') \<noteq> FPremise" for l l'
    proof (cases "lineNumber l \<in> set ?Pr")
      case pl: True
      show ?thesis
      proof (cases "lineNumber l' \<in> set ?Pr")
        case True
        from pos [OF pl] pos [OF True] lt
        have "pos (lineNumber l) < pos (lineNumber l')"
          using sorted_index_less [OF sPr, of "pos (lineNumber l)" "pos (lineNumber l')"] by simp
        with pl True show ?thesis by (simp add: \<rho>_def)
      next
        case False
        with k1 l' have "\<rho>' l' \<in> set (flatAt body [])" by blast
        from numbered_mem [OF nb this] have "Suc ?k \<le> flNum (\<rho>' l')" by simp
        with pos [OF pl] pl False show ?thesis by (simp add: \<rho>_def)
      qed
    next
      case pl: False
      show ?thesis
      proof (cases "lineNumber l' \<in> set ?Pr")
        case True
        from k1 l pl have "\<rho>' l \<in> set (flatAt body [])" by blast
        with bnp have "flRule (\<rho>' l) \<noteq> FPremise" by blast
        with c pl True show ?thesis by (simp add: \<rho>_def)
      next
        case False
        with k2 l l' pl lt show ?thesis by (simp add: \<rho>_def)
      qed
    qed
    show ?thesis unfolding keepsLines_def using mem ord by blast
  qed
  show "length (flatten ?F) \<le> 17 * (length P + 1)\<^sup>2"
  proof -
    have "length (flatten ?F) \<le> cnt"
    proof -
      have "length (flatten ?F) = length (map flNum (flatten ?F))" by simp
      also have "\<dots> \<le> cnt" unfolding nums by simp
      finally show ?thesis .
    qed
    also have "cnt \<le> Suc ?k + length P * (17 * length P + 14)"
      using cfSteps_count [OF run, of "length P"] length_cfDeps [OF cor] length_cfE by blast
    also have "\<dots> \<le> 17 * (length P + 1)\<^sup>2"
      using length_cfPrem [OF cor] by (simp add: power2_eq_square algebra_simps)
    finally show ?thesis .
  qed
qed

end
