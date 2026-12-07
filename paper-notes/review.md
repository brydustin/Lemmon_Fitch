# Referee report

**Manuscript:** "Dependency and Scope: On the Translation Between Lemmon and Fitch Proofs" (D. Bryant and H. Halvorson)
**Journal:** Studia Logica
**Recommendation:** Major revision

Statement numbers, sections, and pages below refer to the submitted PDF (20 pp.).

---

## 1. Summary

The paper compares two linear presentations of first-order natural deduction. In Lemmon proofs each line carries an explicit, exact dependency set. In Fitch proofs scope is shown by nested subproofs, and scope bounds dependency from above. The main results are these.

- **Fitch to Lemmon.** The erasure δ is total and preserves correctness (Thm 4). The dependency set of a line is contained in its scope, and the containment can be proper (Prop 5). δ is not injective (Cor 6). The dependency column of a correct Lemmon proof can be recomputed from the justifications (Prop 7). Soundness for both notations follows (Thm 9).
- **Lemmon to Fitch, keeping positions.** A line-for-line ("positional") translation does not always exist (Thm 11). There are three examples: crossing discharges (Ex 12, generalised in Lemma 15), a "trapped" line (Ex 13), and a "shared discharge", where two conditional proofs discharge different assumptions from the same line (Thm 14). The third survives every permutation of lines and, in the compact calculus, the addition of auxiliary lines. This refutes two conjectures of an earlier draft.
- **Sharing (Sec 5).** Both notations present a derivation tree as a DAG. Lemmon allows any line to be shared with any later line, while Fitch allows sharing only along its scope tree.
- **Lemmon to Fitch by unfolding (Sec 6).** The translation T tries the positional ("direct") translation and otherwise unfolds the proof into a derivation tree and emits it. Universal introduction and existential elimination need a renaming repair (Thm 20, Lemma 21). With that repair T is total (Thm 22). The tree it emits is the unfolding of a "derivation graph" (Thm 25). The cost can be exponential (Prop 26).
- **The two maps together (Sec 7).** δ and T are mutually inverse between correct fully discharged Fitch proofs and "direct sources" (Thm 28). On all correct proofs, TδT = T holds and δTδ = δ fails (Thm 29). A choice-based T⁺ satisfies both laws (Thm 30).
- **Discussion (Sec 8).** The two notations are "differently lossy" rather than notational variants.
- **Mechanisation (Sec 9).** Each statement is checked in Isabelle/HOL and Lean 4, in a compact reconstruction and in an "exact" layer that reproduces the rules of the *How Logic Works* checker. The section also reports testing, defects found in the checker, a certificate exporter, and the irrationality of √2 obtained through the soundness theorem (Prop 31).

The question is good and well suited to this journal: what, exactly, is preserved when one moves between the two most widely taught linear formats of natural deduction? Several results are genuinely new and pleasantly sharp, notably Lemma 15, Thm 14, the totality theorem with the scope-relative renaming repair, and the generalised-inverse picture of Sec 7. The prose is clear and economical.

## 2. Overall assessment and recommendation

**Recommendation: major revision.** I expect to be able to recommend acceptance once the points below are addressed. The repairs fit within the page limit if Sec 9 is cut back. My reasons are:

1. **The central explanatory thesis is not supported as stated.** The paper says all three obstructions "come from a difference in sharing". For two of them (Ex 12 and 13) this is not so, and the graph orientation that supports the thesis is inconsistent (major comment 1). The picture of obstructions is also incomplete (major comment 2).
2. **The central philosophical claim about eigenvariable conditions needs qualifying.** The claim is that "Fitch must state its eigenvariable condition against scope, because scope is the only thing it has." It is contradicted by the paper's own Prop 7 and δ, and by Fitch's own general-subproof formulation of ∀I (major comments 3 and 4).
3. **The calculi are not specified.** Fitch correctness is never defined in the paper. In the formalisation it is defined through δ, which makes Thm 4 and Prop 7 close to definitional without the reader being able to see this (major comment 5).
4. **The proofs given are too thin for a logic journal**, especially for the main positive theorem (Totality) and for Thm 28. One printed proof has a gap (Lemma 15) (major comment 6).
5. **Several statements do not match their formal counterparts.** In one case, the exact-layer Soundness clause for Fitch proofs, the printed statement is false by the paper's own account in Sec 9 (major comment 7 and Section 5 of this report).
6. **The formal-methods material is out of proportion** for Studia Logica readers. Related work also leaves out standard proof-theoretic and historical references (major comments 9 and 10).

None of these undermines the core mathematics, which is machine-checked and, as far as I could verify, correct. They concern what the paper claims the mathematics shows, and whether a logician can follow it without opening the repository.

## 3. Major comments

### 1. The sharing thesis, and the orientation of the graphs (abstract; Sec 5, pp. 8–10; Sec 8)

**(a) The orientation is inconsistent.** Definition 16 makes m a *parent* of n when m → n, and calls a node *shared* when it has several parents. The formal development uses the same notion (`shared G n ⟷ 2 ≤ parentCount G n`, LF_Graph.thy). Definition 17, however, puts an edge m → n when line n *cites* line m. So in the citation graph, a line cited by several later lines has several *children*, not several parents. The nodes with several parents are the lines that themselves cite several lines. The narrative of Sec 5 ("a node may have several parents … we say the node is shared … Both write it as a DAG, because both write each line once and then refer back to it, which is precisely what sharing is") is therefore stated in the wrong graph. The notion that fits the narrative lives only in the derivation graph of Def 24, where edges run from the citing line to the cited one. Fig. 5 shows the reversal ("followed backwards from line 6").

*Fix:* introduce the derivation graph (Def 24) in Sec 5 and state the sharing discussion for it. Alternatively, reverse the edges of Def 17. Sec 6.4 can then shrink to Thm 25 and the two remarks on multiplicity and binders.

**(b) The thesis "All three come from a difference in sharing" (abstract) is not supported for Ex 12 and Ex 13.**

- In Ex 12 the derivation graph *is a tree*: no node has two parents (Fig. 4, left).
- In Ex 13 the trapped line 3 is cited exactly once.
- In both cases the tree route succeeds by *re-linearising*, not by unsharing. Fig. 4 emits Q before P, and line 3 of Ex 13 is emitted before the subproof. Its outputs have exactly as many lines as the sources (5 and 6). The earlier draft recorded this observation and drew attention to it; the present version drops it.
- The paper itself shows that both obstructions vanish under permutation (p. 7), and it describes Ex 13 as "a fact about the page, not about the derivation". These are positional obstructions.
- Even on Thm 14 the tree route does not duplicate the shared line 3. It *drops* line 4, because the conclusion uses only one of the two discharges (p. 13).

*Fix:* separate positional obstructions, which permutation removes, from structural ones, which survive permutation. Then state the sharing thesis for the structural ones, where it is apt: in each such case one line is made to serve two discharges, or to serve one discharge and an open use (see comment 2). To make the unsharing visible, extend the example of Thm 14 with a final line (6) (P→(P∧Q)) ∧ (Q→(P∧Q)) by 4,5 ∧I. Then the tree route must emit line 3 twice. Revise the abstract, the last paragraph of Sec 5, and Sec 8 to match.

### 2. The obstructions: the picture is incomplete, and Thm 14's notion of image is very strict (Sec 4, pp. 6–8; Sec 11)

The paper presents three obstructions. The formalisation itself contains more witnesses with no positional image: `checks_reject_only_imageless_sources` in LF_Theorem10.thy lists six, namely ex11, ex12, c27, premLate, backCP, and reused. At least two of the unmentioned ones bear on the claims of Thm 14 and of the abstract.

- **`reused`** (LF_Positional.thy:1906; `reused_no_positional_image`, LF_Theorem10.thy:218). One assumption is discharged from two different lines: assume Q, derive P∧Q and P∨R, and conclude Q→(P∧Q) and Q→(P∨R). A Fitch subproof is determined by its assumption line, so this "shared head" obstruction also survives every permutation and every addition of lines. It is the dual of Thm 14's shared last line. It is also a very common pattern in actual Lemmon practice, which bears on the claim in Sec 9 that obstructions "appear to be rare".
- **`backCP`** (LF_Positional.thy:1847). This is the vacuous discharge 1 P A; 2 Q A; 3 Q→P by 2,1 CP, which is correct in the formalisation. A subproof headed by Q would have to end at the line P. That line cannot lie inside the subproof as a premise, and it cannot end the subproof as the head of a nested one. So no citation-respecting permutation of it has a positional image, and auxiliary lines do not help under the endpoint-preserving notion of Thm 14(2). This is the very example of Sec 6.5 ("deriving Q → P from the premise P"). The property that the abstract singles out, surviving "every permutation of the lines and every addition of new ones", therefore already holds for a three-line proof whose only defect is that Fitch wants a reiteration.
- **Crossing without shared endpoints.** Here is a correct Lemmon proof with a permutation-invariant obstruction in which no line is shared by two discharges:

  ```
  1    (1) P                           A
  2    (2) Q                           A
  1,2  (3) P∧Q                         1,2 ∧I
  1,2  (4) Q∧P                         2,1 ∧I
  2    (5) P→(P∧Q)                     1,3 CP
  1    (6) Q→(Q∧P)                     2,4 CP
  1,2  (7) (P→(P∧Q)) ∧ (Q→(Q∧P))       5,6 ∧I
  ```

  Lines 3 and 4 each cite both assumptions, so both must lie inside both subproofs. In any citation-respecting order the two subproofs either cross, which Lemma 15 rules out, or nest. If they nest, the line that closes the outer subproof cites the inner assumption after the inner subproof has closed. The same argument works with auxiliary lines in the sense of Thm 14(2). Here the tree route really does unshare: P and Q each appear twice in its output, once as a premise and once as a subproof head. That is because each assumption is discharged in one branch and open in the other. This example illustrates the sharing thesis better than Ex 12 and 13 do.

*Fix:*

1. Report all the witnesses the formalisation already has.
2. Either weaken the abstract's claim about Thm 14 or strengthen the notion of image. For instance, allow a discharge to cite a *reiterated copy* of its endpoint, and check that Thm 14 still holds. I expect it does, and backCP would then no longer count, which would show what is distinctive about the shared last line.
3. Ideally, give a characterisation. When does a correct Lemmon proof have a positional image? When does some citation-respecting permutation of it have one? The direct translation's seven checks are proved sufficient but not necessary (`direct_checks_not_necessary`). A necessary-and-sufficient condition would turn Sec 4 from a list of examples into a theorem, and it is the natural question for this audience. If it cannot be settled, it should replace or sharpen open question 1 in Sec 11.

### 3. "Scope is the only thing it has": what a notation *displays* versus what it *determines* (Sec 6.2, pp. 10–12; Sec 8, p. 17)

Sec 6.2 argues that the eigenvariable defect "is not an artefact of the Fitch system we chose", because "a Fitch line does not record what it depends on … Fitch must state its eigenvariable condition against scope, because scope is the only thing it has". Sec 8 says that a Fitch proof "carries its dependency structure only up to an upper bound". Both claims sit badly with the paper's own results.

- **Dependencies are computable from a Fitch proof.** Def 3 and Prop 7 show that dependency sets are a function of the justifications. The same recursion δ computes them from any Fitch proof. A Fitch calculus whose ∀I and ∃E conditions are read against δ's dependency sets is therefore definable. It is also sound, by exactly the argument of Thm 9: the formal `theorem_4_backward_fails` shows that δ of the "bad" proof in Fig. 3 is a correct Lemmon proof. In that calculus Thm 20 disappears. So the defect comes from a design choice, namely stating the side condition against scope. It is not forced by what the notation determines.
- **Fitch's own formulation is different.** In Fitch (1952), as Hazen and Pelletier describe it [pp. 1118–1119, cited in Sec 10], ∀I closes a subproof that is general with respect to a name, and the restriction is on what may be *reiterated* into it. On Fig. 3 the general subproof would receive ∀xG(x) and nothing containing a. So the direct translation, with a general subproof inserted, appears to be correct. The paper says it does "not examine whether [Thm 20] survives that change" (p. 19). Since the claim at issue is about "Fitch", and the defence offered is that the defect is not an artefact of the chosen system, this check is necessary, and it is quick on the paper's own example.

*Fix:* restate the thesis as one about *local, displayed* bookkeeping. In the side-condition formulation of Fitch, the condition must be checkable from the geometry at the line. Dependency is computable, but it is not displayed, and computing it means doing Lemmon's arithmetic. Then:

- discuss the general-subproof formulation explicitly; my guess is that the defect disappears there, which *sharpens* the diagnosis rather than weakening it;
- revise "differently lossy" in Sec 8 accordingly. On the information level, a Fitch proof determines its exact dependencies. What it lacks is a *display* of them, and what Lemmon lacks is any scope structure.

The distinction between what a notation shows and what it determines is philosophically interesting. Remark 8 already gestures at it, and it would make Sec 8 considerably stronger.

### 4. The eigenvariable failure and the unfolding (Thm 20 vs Def 19; intro p. 2)

The introduction says that "the naive construction fails at the two eigenvariable rules". Def 19 is followed by the sentence "the renaming … is needed". But Thm 20 is about the *direct* (positional) translation, which fails for many other reasons as well. Nothing stated or linked shows that the *unfolding* translation without renaming fails. I could find no formal statement about an unrenamed unfolding.

On the source of Fig. 3, the unrenamed unfolding happens to emit exactly the proof on the left of Fig. 3. The tree-route output in the repository differs from it only in the fresh name at line 3. This is precisely the earlier draft's main point: the eigenvariable failure is *independent* of the positional and sharing obstructions, because it survives unfolding. In the present version that point has been weakened.

*Fix:*

- State Thm 20 for both the direct translation and the unrenamed unfolding, and add the formal check, which is a one-line evaluation.
- Say explicitly that this is a third kind of failure, orthogonal to those of Sec 4.
- Use the new results to strengthen the old two-repairs discussion. The draft compared two repairs: moving lines to the depth of their dependencies, and renaming. Ex 13 and Thm 14 now show that the first is impossible in general within positional images (the vestigial paragraph at the end of Sec 4 hints at this). So renaming is not merely the preferable local repair, it is the only one available.

### 5. The calculi and the notion of correctness are not specified (Sec 2, pp. 3–4; Thm 4; Prop 7)

The paper never gives the rules. There is no list of schemata, no list of what each justification cites, no dependency arithmetic per rule beyond "pool" and "remove", and no explicit side conditions except for ∀I. It is not said whether ¬ is primitive, what reductio cites, or what the semantics is. Def 10 relies on "the corresponding rule" without defining the correspondence. For a paper whose thesis is that "both formalisms are small, completely specified, and mechanically checkable" (Sec 8), this is a real gap.

More importantly, a correct Fitch proof is never defined in the text. In the formalisation, `fitchCorrect F ≡ fitchWF F ∧ checkFrom_gen (scopeSrc F) [] (δ F)` (LF_Delta.thy:44). That is, Fitch correctness *is* well-formedness plus the Lemmon rule check run on δ(F), with side conditions read against scope. The repository README says as much: "the Fitch checker is literally the Lemmon checker with scope in place of dependency". With this definition:

- **Thm 4** is immediate from Prop 5 and the monotonicity of the side conditions. That is exactly how `theorem_4_forward` is proved. The printed proof sketch describes a different argument, and it says "the discharging rules are the only ones where anything happens", whereas ∀I and ∃E are precisely where Prop 5 is needed. Prop 5 also comes *after* Thm 4 although Thm 4's proof uses it.
- **Prop 7** holds by definition. `lemmonCorrect` requires each dependency set to equal the computed one, and "strictly correct" at the exact types is defined the same way (`hlCanonicalDependencies`).
- **The compact Lemmon calculus includes a reiteration justification**, "not one of the twenty-one", admitted "so that δ is defined on Fitch proofs that use reiteration" (LF_Lemmon.thy, ll. 32–36 and 333–346). The paper says the compact calculus has twenty inference rules and that "Lemmon has no such rule and needs none" (Sec 6.5). Yet δ(F), and hence the δT outputs in Sec 7, can contain Reit lines. Sec 8's mention of "reiterations" in direct sources presupposes this.

*Fix:*

- Add a one-page table of the twenty compact rules, showing for each the Lemmon form, the Fitch form, the citations, the dependency computation, and any side condition.
- Define correctness for both notations in the text, and say plainly that Fitch correctness is defined through δ.
- Rewrite the proof of Thm 4 as "Prop 5 plus antitonicity of the side conditions in the assumption set", and move Prop 5 before it.
- Disclose the Reit justification, or redefine δ to drop reiteration lines and redirect their citations.
- For Prop 7, say that its content is the design property of Lemmon's arithmetic, namely that it has no thinning. Exactness is not a feature of sequent natural deduction as such: Gentzen's 1936 sequent formulation, which Sec 1 cites as the origin of the style, has structural rules including, as I recall, thinning. Qualify "has not been stated" ("we have not found it stated").

### 6. Proofs and proof sketches are too thin for a logic journal (Secs 4, 6.3, 6.4, 7)

The machine-checking is welcome, but Studia Logica readers need to be able to follow the argument for the main results on the page.

- **Lemma 15 (p. 8): the printed proof has a gap.** "The second contains line c, so it contains the first" does not follow. Laminarity only gives that the two subproofs are comparable, and we already know S₂ ⊆ S₁. A correct argument: S₂ ⊆ S₁ and c ∈ S₂ force d ≤ c, hence d = c. Two distinct nested subproofs cannot end at the same line, since the outer would then end with a subproof, which well-formedness forbids. So S₁ = S₂ and a = b.
- **Thm 14 (p. 8)** rests on "two distinct subproofs never share a last line" without justification. It is the same fact, from the requirement that a subproof end with a line, and it should be stated once as a lemma and used in both places.
- **Thm 22 (Totality), the main positive theorem.** Def 19 is an informal paragraph, and (L1)–(L4) are assertions. Missing are:
  - the classification of a leaf as premise or discharged assumption *relative to its ancestors* in the derivation, which matters: Sec 9 reports a checker bug exactly here;
  - how ∨E with its two subproofs is emitted, and when reiteration is inserted;
  - which subderivation is renamed at ∃E, and whether "nowhere in the proof" refers to the source or the output;
  - the invariant that makes the eigenvariable conditions hold *against scope* in the emitted proof.

  For the exact calculus the paper offers only "every name in scope is shorter than the next fresh name", which is an implementation detail.

  *Fix:* give the emitter as inductive clauses, one per rule shape, and a one-to-two-page proof of (L3) and of the ∀I/∃E case of (L4) for the compact calculus.
- **Thm 28.** The backward direction is called "the substance", and it gets one sentence. Please give the key lemma about where the direct translation places a line of δF.
- **Thm 25** has no proof sketch. Two sentences would do: induction on the depth, and the fuel bound by the line number.

### 7. Statements that do not match their formal counterparts, and overstated scope

Section 5 of this report tabulates the spot checks. The substantive mismatches are these.

**(a) Thm 9, exact clause, is false as stated for Fitch proofs.** "At the exact types the same holds for every proof the checker accepts." For Lemmon proofs the linked `hlCorrect_sound` does assume only checker acceptance (`hlCorrect`). For Fitch proofs the linked `hlFitchCorrect_sound` assumes `hlFitchCorrect`. Via `hlFitchVerified`, that includes the repaired nesting test, `hlConcludesAtTop`, and the premise-closure invariant. Sec 9 itself says the checker's Fitch test accepted a one-subproof proof that "proved" an arbitrary formula (cf. `hlOpenAssumptionFitch_fails_only_root_scope`). *Fix:* "every Lemmon proof the checker accepts, and every Fitch proof that passes the repaired test".

**(b) "Correct" at the exact types is used in at least three senses.** Sec 2 defines "correct" as "accepted by the checker". But:

- the exact hypotheses or conclusions of Thms 4, 11, and 14 use `hlVerifiedCorrect` (accepted, dependency-closed, and positively and increasingly numbered), a notion the paper never names;
- "correct Fitch proof" at the exact types means the *repaired* test (`hlFitchScopeCorrect`, `hlFitchCorrect`), which is disclosed only in Sec 9 ("states its theorems for the repaired versions").

*Fix:* in Sec 2, name the notions (accepted, verified, strictly correct, and the repaired Fitch test), and use them in every "both calculi" statement.

**(c) Intro, p. 2: "Every theorem, lemma, proposition, and corollary below is machine-checked twice … and in two layers."** This is contradicted by Sec 7 ("Its results are proved for the compact calculus") and by Sec 11. Lemma 15, Prop 18, Lemma 21, Cor 23, Thm 25, Prop 26, and Thms 28–30 link only compact-layer theorems. For Prop 5 only the properness example is linked at the exact types. *Fix:* drop "and in two layers", or mark each statement with its layer.

**(d) Thm 14(2)** says "no well-formed Fitch proof". The linked `conjecture_28_false` and `hl_conjecture_28_false` quantify over `fitchCorrect` and `hlFitchCorrect` proofs, which is a weaker statement. The well-formed version is proved (`sharedDischarge_no_image`, `c27_no_auxiliary_image`) but not linked. All linked forms of Thm 14 are negated universals ("¬∀P …"), not statements about the displayed proof. The c27-specific lemmas would be the better link targets.

**(e) Thm 20** links only `theorem_22: ¬ fitchCorrect thm22_fitch_bad`. That the source is correct, and that this is its direct translation, are separate lemmas (`theorem_22_construction`, and the correctness lemma at LF_Examples.thy:132). Link a conjunction.

**(f) Cor 6.** The second sentence is a general claim. The formal statement is one pair, and in that pair line 2 is a Premise in one proof and the head of an undischarged subproof in the other. So the pair does not "differ only in the placement of a line". State it as an example and describe the witness accurately.

**(g) Abstract.** "One of them survives every permutation of the lines and every addition of new ones" holds only for the compact calculus, only for endpoint-preserving images, and not uniquely (see comment 2). Cor 23 is compact-only, and the paper does not say so.

### 8. Algorithm-relative notions and the cost result (Sec 6.5, Sec 7, Sec 11)

**Direct sources.** "Direct sources" (Def 27) are defined by the behaviour of a particular algorithm, whose tests are sufficient but not necessary for a positional image (Fig. 7). Calling them a "natural class" (abstract) needs support. Thm 28 in fact gives an intrinsic description: since δF = P with F correct means that F is a positional image of P, a correct P is a direct source if and only if P has a correct, fully discharged positional image. *Fix:* state this as a corollary, and use it in the abstract and Sec 8.

**T⁺ and open question 3.** "As defined T⁺ is not an algorithm" (p. 16), and open question 3 asks for "an algorithm computing T⁺". But T⁺ is computable by exhaustive search. A Fitch proof F with δF = P has P's lines in P's order, so only the subproof structure varies, and there are finitely many choices; correctness is decidable. The meaningful question is whether a polynomial-time or canonical choice exists. *Fix:* rephrase the open question.

**The cost.** Prop 26 shows the cost of T, not of the translation problem. The family is Ex 12 with a chain, and a single swap of lines 1 and 2 gives a positional image of linear size.

Polynomial translations of Lemmon *sequents* into Fitch proofs also seem easy once structure preservation is given up. For instance, derive at the outermost level, for each source line n, the formula ⋀Γ(n) → φₙ. Each rule application then costs O(|Γ(n)|) steps, provided eigenvariables are renamed apart wherever a premise of the final sequent would block ∀I or ∃E (by copying the ancestors of that line once). I have not checked every detail.

*Fix:* say explicitly that the exponential bound concerns T's full unfolding, and recast open question 1 accordingly ("while staying close to the source" needs a definition).

### 9. Proportion and presentation of the machine-checked material (intro; Sec 9; the icons)

Sec 9 (about 1.5 pages) is written for formal-methods readers, and parts of it are out of place here:

- line and theorem counts; `decide +kernel`; generated Haskell and SML; 9,874 line verdicts; 1,728 mutants;
- fourteen defects in a teaching tool;
- a companion exporter, and Prop 31 (√2).

Prop 31 does not belong to this paper's subject. Its mathematical content lies in premise 5, a descent principle, which `Sqrt2.thy` proves in Isabelle by `less_induct`, so the proposition illustrates the certificate pipeline rather than anything about Lemmon and Fitch.

The exact layer doubles many statements and forces the vocabulary of accepted, verified, and strictly correct proofs, which is of little interest to logicians. *Fix:*

- State the results for the compact calculus.
- Add one paragraph saying they are also proved for the *How Logic Works* rule set, with the two deviations (excluded-middle dependencies and line ordering) in a footnote.
- Cut Sec 9 to roughly half a page: what is formalised, the trust base, where to find it.
- Drop Prop 31 and the testing statistics.
- Keep the methodological moral about round-trip testing, which is good.

Use the space for comments 5 and 6.

On the links and the trust statement:

- **Pin the links.** The icons link to `blob/master#Lnn`, and line anchors on a moving branch will drift. Pin them to a commit or tag, and archive the release (Zenodo or Software Heritage).
- **Add a correspondence table.** In print the icons carry no information, so an appendix table giving, for each numbered statement, the Isabelle and Lean names and files is needed.
- **Thin out the icons.** Thm 14 carries ten of them, and icons after unnumbered sentences interrupt the reading.
- **State the evaluation oracle.** The Isabelle theories contain 143 proofs `by eval`, which Isabelle accepts through the code generator's evaluation oracle rather than the kernel. "No sorry and no axioms" is accurate, but the trust statement should mention this. The Lean counterparts by `decide +kernel` are kernel-checked, so the double formalisation covers it, and that is worth saying.
- **Cite the checker.** The *How Logic Works* checker is the object of the exact layer and of the defect report, but it has no citation (URL and version or commit).

### 10. Related work is too thin for Studia Logica readers (Sec 10, pp. 18–19)

The section covers Jaśkowski, Gentzen, Hazen–Pelletier, von Plato, and the proof-complexity results well. It omits references that this audience will expect:

- **Prawitz (1965), *Natural Deduction*:** tree natural deduction, discharge, and eigenvariable conditions.
- **Troelstra and Schwichtenberg (2000), *Basic Proof Theory*:** substitution and renaming of eigenvariables in derivations. This would be a better reference for Lemma 21 than the second author's textbook, whose theorem is, as the paper itself says, for a different system. "Is an instance of" (p. 11) should become "is the analogue of".
- **The history of quantifier side conditions in linear systems:** Quine's flagging (*Methods of Logic*, 1950, and "On natural deduction", JSL 1950); Copi's (1954) defective restrictions and the ensuing corrections; Anellis (1991), "Forty years of 'unnatural' natural deduction and quantification". Thm 20 belongs squarely to this story.
- **Pelletier (2000) and Pelletier and Hazen (2012, *Handbook of the History of Logic*, vol. 11), and the SEP entry "Natural Deduction Systems in Logic":** these classify textbook systems into the Lemmon/Suppes and Fitch styles.
- **Fitch-style textbooks that use the side-condition form of ∀I** (e.g., Bergmann, Moor, and Nelson, *The Logic Book*) **and those that use boxed or flagged constants** (Barwise and Etchemendy, *Language, Proof and Logic*; Kalish and Montague). These bear directly on comment 3.

The closing moral of Sec 8, about theories, would also benefit from one or two citations to the theoretical-equivalence literature (e.g., Barrett and Halvorson 2016), or else it should be trimmed.

## 4. Minor comments

1. **Title page.** The first author has no affiliation, and there is no corresponding author or e-mail, which the Springer template and the journal require. The Declarations lack Funding and Author contributions. The student proofs used in Sec 9 may also need a data-provenance or consent statement.
2. **Abstract (224 words).** Shorten it. It uses "the unfolding" before defining it, and it needs the qualifications of comments 1, 2, 7(g), and 8.
3. **Def 2 (p. 3).** "the cited line lies within its scope" conflates scope (a set of assumptions) with visibility (a relation between lines, Def 17). Use "visible", or define "in scope" for lines.
4. **Well-formedness (p. 3).** The paragraph after Def 2 is used throughout (Def 10, Thm 14, Lemma 15, Prop 18) and should be a numbered definition.
5. **"Two conventions" (p. 3).** "The first agrees with the condition imposed in the Lemmon system, and choosing it lets universal introduction translate one line to one line": the antecedent is wrong. It is the *side-condition* convention (the second) that does this.
6. **Undischarged assumptions (p. 3).** The paper states as a convention that an undischarged assumption is written as a premise. But well-formedness allows undischarged subproofs: Cor 6's witness, the middle proof of Fig. 7, and Def 27 all depend on that. Say that the convention governs the translations' output, not the Fitch calculus.
7. **Rule citations (p. 3).** "disjunction and existential elimination each cite one or two such pairs": ∨E cites two pairs and ∃E one.
8. **"Its checker" (p. 4).** "A proof is correct when its checker accepts it": the compact calculus has no external checker. Remove the formal identifiers from the prose (`hlPaperCorrect`, `decide +kernel`), or confine them to the appendix table.
9. **Prop 5 (p. 5).** The formal hypothesis is only well-formedness. State it that way, since Thm 4's proof uses it in that form.
10. **After Prop 7 (p. 5).** "two accepted proofs have the same lines and different dependency sets": should read "the same numbers, formulas, and justifications".
11. **Thm 9 (p. 5).** The semantics is never stated: domain, names, valuations, and "=" as identity. For Fitch proofs, "the premises it depends on" should be "its premises". "The checker's own model evaluator" is unexplained.
12. **End of Sec 4 (p. 8).** "Dependency regions" is undefined.
13. **Formal names.** The formal names reflect the draft's numbering, not this paper's. Thm 11 links to `theorem_10`, Thm 20 to `theorem_22`, Prop 18 to `proposition_20_graph`, Thm 22 to `conjecture_26`, and Thm 14 to `conjecture_27_false` and `conjecture_28_false`. A reader following the icons will be confused. Rename, or add aliases.
14. **Sec 5, p. 9.** "a shared node reachable from r by two parents" should read "a shared node both of whose parents are reachable from r". "a tree … whose children are the premises" has a dangling "whose". The slogan "Lemmon is a graph, Fitch is a tree" is unattributed.
15. **Sec 5, last paragraph.** "a tree imposes no constraint that could be violated, since nothing is shared". The emitted Fitch proof still shares premises and subproof heads. Say why that sharing is harmless (premises are visible everywhere, and heads are visible inside their subproofs).
16. **Sec 6.1.** Say where the direct translation closes each subproof, and list its checks. Sec 7 and Fig. 7 refer to "the direct translation's tests", which are never listed.
17. **After Lemma 21 (p. 12).** "The second case is the one that freshness protects" is inaccurate. Freshness is used in both cases, since the first needs b ≠ c. The illustration given, a ∀I on b that is licensed before the substitution and not after, is an instance of the *first* case (c = b ≠ a).
18. **The repair, p. 12.** "Its conclusion is untouched, since abstraction removes every occurrence of a". The subderivation's conclusion ψ(a) does change, to ψ(b). The claim is about the ∀I line's conclusion, so say so.
19. **Thm 22.** "whose premises are among the premises of the source's conclusion" should read "among the assumptions on which the source's conclusion depends".
20. **Cor 23.** Say "in the compact calculus", and define Γ ⊢ ψ. Formally, the set of open premises equals Γ. Consider also stating the converse at the sequent level, from Thm 4, so that the reader sees the two turnstiles compared.
21. **(L1), p. 12.** "correct derivation" is undefined in the text.
22. **Sec 6.5.** "A line used k times is derived k times": premises are emitted once. "the subproof would contain nothing at all" should read "nothing but its assumption".
23. **Fig. 6 caption.** It cites Thm 22 for "fully discharged". That fact is the unnumbered `checked_output` claim on p. 15, not Thm 22.
24. **Thm 29.** TδT = T is an identity of *partial* maps. Say on which domain, and likewise for Thm 30 and the matrix terminology.
25. **Thm 25.** "read as a tree of formulas": say explicitly that rule labels and discharge information are forgotten.
26. **Sec 8.** "neither permutation nor the addition of lines makes it so" needs the same qualifications as the abstract.
27. **Sec 9.** "Neither obstruction occurred in any student proof": there are three, so "none of the obstructions". Fourteen proofs is too small a sample for "rare in practice", especially given the `reused` pattern (comment 2).
28. **Sec 11.** Open question 2 ("proved for the compact calculus only") is unfinished work, not an open question.
29. **Fig. 2.** The three proofs are not left-aligned. In the bottom panel the labels (4) and (5) crowd together over line 3, so separate them vertically.
30. **Fig. 3.** The right-hand proof uses b, while T's actual output uses another fresh name (the repository's tree-route display has "cc"). Say that the figure illustrates the renaming rather than reproducing T's output.
31. **Gentzen (1935).** The citation should include part II (Math. Z. 39, 405–431), or specify which part is meant.
32. **Corollary 6** is an example rather than a corollary of anything. Consider "Example" or "Remark".

## 5. Spot-check of numbered statements against the linked formal statements

I read the Isabelle statements at the linked names (and the Lean counterparts for Thm 4, 9, 14, 20, 22, and Cor 6, which match the Isabelle ones). No builds were run.

| Paper | Linked formal statement(s) | Verdict |
|---|---|---|
| Thm 4 | `theorem_4_forward` (LF_Delta.thy:392), `conclusion_delta`, `hl_theorem_4_forward` (LF_HLW_Theorem4.thy:254), `hlFitchConclusion_delta` | Compact: exact match. Exact: the hypothesis is `hlFitchScopeCorrect` (repaired nesting test plus scope check) and the conclusion is `hlVerifiedCorrect`. "Correct" here is not "accepted by the checker" (7b). |
| Prop 5 | `proposition_5` (LF_Delta.thy:351), `hl_proposition_5_proper` | The formal hypothesis is only `fitchWF`, which is stronger than the paper's statement. At the exact types only an instance of properness is linked. |
| Cor 6 | `corollary_6` (LF_Examples.thy:172) | One pair only. The general sentence is not formalised, and the pair differs also in Premise vs. Assume (7f). |
| Prop 7 | `proposition_7` (LF_Delta.thy:445), `hl_proposition_7` (LF_HLW_Canonical.thy:102) | Matches, but true by the definitions of `lemmonCorrect` and `hlPaperCorrect` (comment 5). |
| Thm 9 | `lemmon_semantic_soundness`, `fitch_semantic_soundness`, `hlCorrect_sound` (LF_HLW_Checker_Sound.thy:352), `hlFitchCorrect_sound` (LF_HLW_Fitch_Semantics.thy:33) | Compact and exact Lemmon: match (`hlStandardInterpretation` also requires a nonempty domain). **Exact Fitch: mismatch.** The hypothesis is the repaired test, not checker acceptance, so the printed clause is false (7a). |
| Thm 11 | `theorem_10` (LF_Theorem10.thy:168), `hl_theorem_10` | Matches. The exact version is stronger: it uses `hlVerifiedCorrect` and an unordered image. |
| Thm 14 | `conjecture_27_false` (LF_Conjecture27.thy:455), `conjecture_28_false` (:560), `conjecture_28_with_auxiliaries_false` (:698), `hl_conjecture_27_false`, `hl_conjecture_28_false` | "Permutation" is correctly formalised as injective renumbering plus re-sorting. **Part (2): mismatch.** The paper says "well-formed", the links say correct. All linked forms are negated universals, not claims about the displayed proof (7d). |
| Lemma 15 | `crossing_no_image` (LF_Unfolding_Cost.thy:54) | Matches. The formal version is slightly stronger: the image may repeat lines, and no correctness is assumed. |
| Prop 18 | `citationGraph_dag`, `lemmon_line_available`, `proposition_20_graph` | Matches. "Available to every later line" is rendered as "may be cited by a new final ∨I line". |
| Thm 20 | `theorem_22` (LF_Examples.thy:203) | **Incomplete link.** It states only `¬ fitchCorrect thm22_fitch_bad`. The source's correctness and the direct-translation equation are separate, unlinked lemmas. There is no formal statement about the unrenamed unfolding (comment 4). |
| Lemma 21 | `renaming` (LF_Derivation.thy:540), `renaming_open` (:570) | Compact only. `renaming` states preservation of derivation-correctness. The sequent form is `renaming_sequent`, which is not linked. |
| Thm 22 | `conjecture_26` (LF_Conjecture.thy:78), `translation_total` (:98), `hlPaperCorrect_toFitch` (LF_HLW_Construct.thy:3359) | Matches, including nonemptiness. At the exact types, "correct Fitch proof" means `hlFitchCorrect` (repaired). |
| Cor 23 | `conjecture_26_sequent` (LF_Conjecture.thy:204) | Compact only, which the paper does not say. Γ is the exact set of open premises. |
| Thm 25 | `toDerivation_unfolds` (LF_Citation_Graph.thy:211) | Matches (depth-bounded unfolding with fuel rootLine+1). Compact only. |
| Prop 26 | `doubling_translation_size` (LF_Unfolding_Cost.thy:439) | Matches. |
| Thm 28 | `checked_direct_iff` (LF_Round_Trip.thy:1024) | Matches. Compact only, as disclosed. |
| Thm 29 | `checked_delta_checked` (:1071), `delta_checked_delta_fails` (:1310) | Matches. |
| Thm 30 | `preimageTranslation_total`, `preimage_delta_preimage`, `delta_preimage_delta` | Matches. T⁺ is defined with Hilbert choice (`SOME`). |
| Prop 31 | `sqrt_two_irrational` (proof-export/examples/Sqrt2.thy:64) | Matches. The content is in premise 5, proved separately by `less_induct` (comment 9). |

## 6. Relation to the unpublished draft (requested check)

All six main ideas of the draft survive, mostly in the draft's own words:

- exact dependency vs. upper-bound scope (Sec 1, Prop 5);
- position is semantic only in Fitch (Sec 1, the discussion of Ex 13);
- the eigenvariable condition stated against dependency vs. scope (Sec 6.2, now extended correctly to ∃E);
- sharing and the two kinds of graph (Sec 5);
- the renaming repair (Lemma 21, now with totality proved);
- "what kind of equivalence" (Sec 8).

The draft's errors have been corrected:

- the "if and only if" in its version of Thm 4;
- the "retract" claim;
- "exactly one" eigenvariable rule;
- citation graph vs. derivation graph.

What has been weakened:

1. **The orthogonality of the eigenvariable failure.** The draft refuted the *unfolding* construction at ∀I, which showed that the eigenvariable failure is independent of position and sharing. The present Thm 20 refutes only the direct translation, and the independence is no longer shown (comment 4).
2. **The draft's two-repairs discussion** (move lines to the depth of their dependencies, or rename) survives only as a vestigial paragraph at the end of Sec 4. Yet the new results now settle it in favour of renaming (comment 4).
3. **The draft's observation that Ex 12 and Ex 13 translate with no duplication** (five and six lines) has been dropped. It is relevant to, and in fact tells against, the sharing thesis as now stated (comment 1).
4. **The philosophical core is preserved but now proportionally small.** Secs 6.2 and 8 are nearly verbatim, while the technical and formal-methods material has grown around them.

## 7. What the paper does well

- It asks a precise question about a familiar but unexamined relation, and answers much of it exactly.
- The counterexamples are well chosen and minimal. Lemma 15 and Thm 14 are clean, and the latter refutes two natural conjectures.
- The totality theorem with the scope-relative renaming repair is a real positive result. The observation that the eigenvariable conditions must hold against scope in the *output*, not merely against dependency, is the right subtlety.
- The generalised-inverse analysis (Thms 28–30) is an elegant and honest replacement for vague talk of "intertranslatability".
- The writing is clear, direct, and free of padding. The figures are generated from the checked definitions, so the displayed proofs are exactly the formalised ones.
- The scope of several claims is stated with care: the restriction to endpoint-preserving images after Thm 14, and the open questions.
- The historical framing through Jaśkowski's paper in the first volume of this journal and Hazen–Pelletier (2014) suits the venue.
- Independent formalisation in two proof assistants, with no shared proof text, gives a high degree of confidence in the mathematics.

## 8. Journal requirements

- **Length:** 20 pages (≤ 25) and about 9,300 words including references (within 8,000–10,000). OK.
- **Abstract:** 224 words. Shorten (minor 2).
- **Keywords:** present.
- **Affiliations:** incomplete (minor 1).
- **Template:** Springer Nature `sn-jnl` with `sn-mathphys-num`. OK, subject to the journal's reference style.
- **Declarations:** code availability and competing interests are present. Funding and author contributions are missing.

---

## Changes made in response (2026-12-05)

Numbers below refer to the revised PDF (23 pp.).

1. **Sharing thesis.** Sharing is now defined in the derivation graph
   (Def 18), moved into Sec 5; the citation graph is kept only for acyclicity
   and visibility. Sec 4 says that Ex 12 and 13 are artefacts of the order,
   with the tree-route outputs (5 and 6 lines, nothing duplicated) linked. The
   thesis is restated as "Lemmon lets any later line cite a line; Fitch only
   along its nesting", in the abstract, intro, and Sec 5.
2. **Obstructions.** New Lemma 14 (no two subproofs share a last line), used
   in Thm 15 and Lemma 16, whose proof gap is closed. Thm 15 part (2) now says
   the image keeps the cited endpoints, and that redirected citations are not
   covered. premLate, backCP, and reused are mentioned with links. Open
   question 2 now asks about images with redirected citations.
3. **Displays vs determines.** "Scope is the only thing it has" is replaced by
   the distinction between what a Fitch proof determines (via δ) and what it
   displays (scope). Fitch's general-subproof formulation and the LPL variant
   are cited as unexamined.
4. **Thm 21 (was 20).** Says the direct translation passes all its tests, links
   `correct_sources`, `theorem_22_construction`, `theorem_22`, and
   `thm22_tree_route`; Fig 4 now shows T's actual output (fresh name cc). The
   move-lines repair is dismissed by Ex 13 and Thm 15.
5. **Calculi and correctness.** New Table 1 of the compact rules; Fitch
   correctness is defined through δ; well-formedness is Def 3; accepted,
   verified, strictly correct, and repaired Fitch test are named once in
   Sec 2.1, which lists every result also proved for the exact rule set.
   Prop 5 (scope bound) now precedes Thm 6, whose proof uses it. Prop 7 is
   framed as "no thinning". The compact Reit is disclosed in Sec 6.5.
6. **Proof sketches.** Lemma 14, Thm 15, Lemma 16, and Prop 7 have proofs;
   totality has L1–L4 with the scope invariant; Thm 25 and Thm 28 have
   sketches (the latter through `boxPath_delta`).
7. **Statements vs formal counterparts.** Thm 9 (soundness) exact clause
   fixed; Cor 6 became a sentence with the accurate witness; Cor 24 defines
   its sequent; Thm 23 is stated for nonempty proofs.
8. **Algorithm-relative notions.** Prop 26 says it measures T, not the
   problem; T⁺ "chooses its preimage, and we give no canonical choice".
9. **Mechanisation.** Sec 9 cut to three paragraphs; √2 is one sentence with
   links; code-generator trust in Isabelle vs kernel reduction in Lean is
   stated; links pinned to commit 12fad6e; Appendix A maps results to names.
10. **Related work.** Added Prawitz 1965, Troelstra and Schwichtenberg 2000,
    Quine 1950, Anellis 1991, and Barrett and Halvorson 2016. Pelletier and
    Hazen 2012 was not added (bibliographic details not verified).

Minor comments: the abstract is shorter; identifiers are out of the prose;
"dependency regions" is gone; the semantics are defined before Thm 9; Fig 2
labels no longer collide; the Sec 8 summary carries the qualifications. Left
for the authors: Bryant's affiliation, the corresponding author and email,
funding, author contributions, and consent for the student proofs.

Title page (2026-12-05): Bryant's affiliation is Independent, USA; neither author
is marked corresponding; both ORCID iDs are on the title page (Bryant
0000-0001-9876-3804, Halvorson 0000-0003-3022-2344). Still open: funding,
author contributions, and consent for the student proofs.
