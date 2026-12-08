# Outline: "Dependency and Scope" for Studia Logica

## Target

*Studia Logica* (Springer, Polish Academy of Sciences). It is the right home:
Jaśkowski's "On the rules of suppositions" opened its first volume (1934), and
Hazen and Pelletier's comparison of Gentzen and Jaśkowski natural deduction
appeared there (2014). Our paper is a sequel to that comparison, for the
Lemmon (sequent natural deduction) and Fitch styles.

Requirements (studialogica.org/authorsinfo, July 2025; Springer guidelines):

- at most 25 pages in print; Springer's guide says the usual length is
  8,000–10,000 words, counting references, footnotes, tables, and figures;
- English, a short abstract, keywords, and each author's affiliation;
- LaTeX, with the Springer Nature template recommended (`sn-jnl.cls`); we use
  `sn-mathphys-num` (numbered references, as Studia Logica prints them);
- single-anonymised review, so author names stay on the manuscript;
- Springer journals ask for a Declarations section (code availability,
  competing interests, funding).

Budget: about 9,500 words, 25 pages or fewer in `sn-jnl`.

## The story in one paragraph

A Lemmon line records exactly what it rests on; a Fitch line records only an
upper bound, the scope it sits in, and in exchange makes position meaningful.
Fitch to Lemmon is easy, and it shows the dependency column is redundant.
Lemmon to Fitch line by line is impossible in general, for three reasons, and
one of them survives every permutation and every addition of lines. All three
come from one difference: both notations present a derivation tree as a DAG,
but Fitch lets a line be shared only along its nesting of subproofs. Unfolding
removes the sharing, and the unfolding translation is total once the
eigenvariable rules are repaired by renaming, which is needed because those
rules are the only ones whose side conditions mention what a line rests on.
The two maps are then mutually inverse on a natural pair of classes, and
satisfy one of the two generalised-inverse laws everywhere. So the two notations
are differently lossy, not notational variants. Every result is checked in
Isabelle/HOL and Lean 4.

## Headlines (numbered results)

| # | Result | Formal name | From Halvorson? |
|---|--------|-------------|-----------------|
| 1 | Erasure δ sends correct Fitch proofs to correct Lemmon proofs, same conclusion | theorem_4_forward | his Thm 1 |
| 2 | Γ(n) ⊆ scope(n), proper in general; δ not injective | proposition_5, corollary_6 | his Prop 2, Cor 3 |
| 3 | Dependency column is recoverable | proposition_7 | his Prop 4 |
| 4 | No positional image: discharge order, trapping | theorem_10 | his Thm 5, Exs 6, 7 |
| 5 | Permutation does not suffice; images with each line once (even with auxiliary lines) need not exist | conjecture_27_false, conjecture_28_false | answers his Conjs 13, 14 |
| 6 | Crossing lemma (general form of the discharge-order obstruction) | crossing_no_image | new |
| 7 | Lemmon citation graph is a DAG with every line available; Fitch citations follow the scope tree | citationGraph_dag, lemmon_line_available, proposition_20_graph | his Props 8, 9 |
| 8 | The direct translation can break ∀I (and ∃E) | theorem_22 | his Thm 10 |
| 9 | Renaming lemma and its corollary, with the ∀I case proved | renaming, renaming_open | his Lemma 11, Cor 12 |
| 10 | Totality of the unfolding translation, compact and exact layers; sequent equivalence | conjecture_26, translation_total, hlPaperCorrect_toFitch, conjecture_26_sequent | proves his Conj (total) |
| 11 | The derivation is the unfolding of the derivation graph (multiplicity, no binder edges) | toDerivation_unfolds | new |
| 12 | Exponential cost attained: 2n+5 lines to 2^{n+1}+3 | doubling_translation_size | quantifies his remark |
| 13 | Inverse theorem; bijection between fully discharged proofs and direct sources | checked_direct_iff | sharpens his "retract" claim |
| 14 | TδT = T; δTδ = δ fails; T⁺ satisfies both | checked_delta_checked, delta_checked_delta_fails, preimage_* | new |
| 15 | Soundness of both calculi and of the checker | lemmon/fitch_semantic_soundness, hlCorrect_sound | new |

## Honorable mentions (a sentence or two, with a link icon)

- The converse of Theorem 1 fails (the Fitch proof of Theorem 8 erases to a
  correct proof).
- For the checker's own acceptance condition, no dependency reconstructor
  exists; exact dependency arithmetic is what Proposition 3 needs.
- Laminarity of dependency regions is not sufficient for a fixed-order image
  (Example 7 is laminar).
- The direct translation's checks are sufficient but not necessary (premMid);
  it reappears as the witness that δTδ = δ fails.
- ∃E behaves like ∀I (exE example), no figure.
- Exact layer proof: a second induction for the scope check, the repair set,
  one hypothesis (labels functional) discharged automatically.
- Requiring a Fitch proof to end at the outermost level is needed for
  soundness; the checker omitted it, so one bare subproof "proved" anything.
- Other checker defects: structure check compares numbers, not order;
  tree route classified assumptions globally (dead branches).
- Generated Haskell/SML kernels; 10,074 differential comparisons, no
  disagreement.
- Regression corpus and sixteen student proofs: neither obstruction occurred
  in student work (Halvorson's empirical finding).
- A round trip is a weak test: malformed Fitch proofs can round-trip exactly
  (Halvorson's methodological point).
- Certificates: export-proofs writes a Lean file and an Isabelle theory per
  checked proof, 90 proofs agree; √2 as a theorem about ℕ from an 87-line
  Lemmon proof.
- Hazen–Pelletier general subproofs for ∀I: not examined.
- Krajíček/Jeřábek: tree-like simulates dag-like for Frege systems via
  balancing; we do not study such translations.

## Cut (stays in the repository, README, and git history at 12fad6e)

- Haskell listings (data types, depsOf, lemmonToFitch).
- Theory map and claim-to-theorem appendix (the icons link every statement).
- Detailed exact-layer proof paragraphs (layout, fuel, erasure lemmas).
- Lean port details (names, representation, sizes beyond one sentence).
- Export listings, √2 listings, the side-by-side crossing listing.
- Figures: layer overview, exE, witness trees, doubling, export listings.

## Sections and budgets

1. Introduction (900). The two notations; Halvorson's three observations
   (exact vs upper bound; position; eigenvariable conditions); the history in
   two sentences (Jaśkowski, Gentzen 1936, Suppes/Lemmon; Hazen–Pelletier);
   the main results in prose; the formalisation in one paragraph; roadmap.
2. The two systems (1,100). Lemmon proofs, Fitch proofs, well-formedness,
   conventions (premises, ∀I by side condition), the two layers of rules
   (compact, and the 21 rules of *How Logic Works*), correctness, soundness
   (Theorem 15 here, briefly). Figure: one proof in both notations.
3. From Fitch to Lemmon (900). δ; Theorems 1–3; the pedagogical remark.
4. Positional translation (1,300). Definition; Theorem 4 with Examples;
   permutation repairs both; Theorem 5 (shared last line); crossing lemma.
   Figure: the three obstructions as span diagrams.
5. Sharing, and two kinds of graph (1,000). Graphs, DAGs, trees, unfolding;
   derivations; citation graph; scope tree; Proposition 7; the obstructions
   restated.
6. Translation by unfolding (1,900). Construction; Theorem 8 (Figure);
   why ∀I and ∃E and no other rule; renaming lemma with proof; totality with
   L1–L4 and the exact layer in one paragraph; Theorem 11 (Figure: citation
   graph and derivation of Example 7); Example 6 through the construction
   (Figure); cost, Proposition 12.
7. The two maps together (900). Inverse theorem (Figure: the two maps), one
   law, the failure of the other (Figure: premMid), retractions, T⁺.
8. What kind of equivalence is this? (500). Halvorson's discussion, made
   exact: not a retract in his sense but an outer inverse; differently lossy;
   the clean case.
9. Mechanisation (800). Two layers, two systems, sizes and trust; what the
   formalisation found in the checker; testing; certificates and √2.
10. Related work (600). Jaśkowski/Fitch/Gentzen/sequent ND; Hazen–Pelletier;
    von Plato's algorithms; Krajíček/Jeřábek; checkers (Carnap, NaDeA); Došen.
11. Open questions (200).
Declarations; references (about 25).

## Figures (all proof displays printed from the Lean definitions)

1. sec2 in both notations (§2).
2. Span diagrams of ex11, ex12, c27 (§4).
3. thm22: source, direct translation, renamed (§6).
4. ex12: citation graph and derivation (§6).
5. ex11 through the construction (§6).
6. The two maps (§7).
7. premMid: source, positional image, tree route (§7).
