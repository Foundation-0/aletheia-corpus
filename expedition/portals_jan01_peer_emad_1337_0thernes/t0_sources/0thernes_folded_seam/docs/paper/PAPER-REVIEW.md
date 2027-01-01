# Paper review: folded-seam preprint, two-way review by OppenGrok and GPT Dot

Date: 1 January 2027 (Manila).
Shared folder: E:\Workspaces\Family-J-Lean-20261231\paper-review\
Status: agreed edits applied to the working copies only. Nothing tagged, merged, pushed or published.

## Baseline

The three sources are the v1.0 preprint sources, identical to the copies in the preprint package.

| File | SHA-256 |
| --- | --- |
| baseline/Folded-Seam.tex | 78abea48e752d33f6b1aeb87e455345837ac7e5a69736c527394918266de2487 |
| baseline/Odd-Grid.tex | cf749e40e565af7b985b3c4adb78c3bbff4c10d9dde344cf356c65fc5f12b5eb |
| baseline/Binary-Bound.tex | 7023035fe41577178053b9139d7e98eff83a751c89059f32e2a851c3db97e455 |

Baseline PDFs: 10, 6 and 1 pages.

## Protocol

1. Each reviewer wrote proposed edits as unified diffs against the same baseline, without seeing the other's diffs.
2. Each reviewer reviewed the other's diffs: agree, disagree or modify, with reasons. Dot's turns ran with codex exec, read-only sandbox, output written with -o into this folder.
3. Only edits both agreed on were applied. Disagreements got up to two rounds.
4. PDFs rebuilt from the agreed sources.

## Round 1: independent proposals

- OppenGrok: oppengrok/round1/{Folded-Seam,Odd-Grid,Binary-Bound}.diff and NOTES.md. Main points: cite Family J as proved; abstract states the upper bound C_4c <= 2.5049; linked ORCID; header version 1.1; version line "Version 1.1, 1 January 2027; first version 31 December 2026".
- Dot: dot/round1/{Folded-Seam,Odd-Grid,Binary-Bound}.diff, NOTES.md, STATEMENT-FIDELITY.md, PUBLICATION-STATUS.md. Main points: ORCID; live page numbers instead of fixed page totals; page references changed to section references; terminal case (.24,.36) in the signed obstruction; seam-endpoint equivalence weakened to the implication used; order of limits in Section 8; trim rules matched to FoldChart.returnOk and the sheet-zero test; height convention matched to FoldChart.familyH; chart budget 4A_*^s distinguished from the separation parameter; Binary-Bound made unconditional with J fixed at 4A_*^s; root theorems distinguished from FoldBinary.eventual and FoldEnvelope.everyLength. Dot left the header at 1.0 pending a joint decision.
- Both sets of diffs apply cleanly to the baseline and compile to 10, 6 and 1 pages.

## Round 2: cross-review

OppenGrok on Dot's diffs (oppengrok/round2-review-of-dot.md): agreed with every substantive edit. Modifications requested: name familyJ in the theorem paragraph and keep "upper bound only"; write C_4c <= 2.5049 in the abstract; set the header version to 1.1 in all three files. OppenGrok checked the page-to-section mapping and checked the trim rules against lean/FoldChart.lean (terminal test, sheet-zero test around P_star, returnOk only when at least four coordinates remain).

Dot on OppenGrok's diffs (dot/round2-review-of-oppengrok.md): 10 hunks, 5 agree, 5 modify, 0 disagree. Dot accepted all of OppenGrok's modification requests, including version 1.1. Dot's modifications:
- OG-F3: say the family hypothesis is discharged, while the length conditions remain; drop "not below 2"; keep upper-bound-only and no-optimality.
- OG-F4: keep FoldAll.allNEndpoint distinct from the odd-grid root theorems; do not cite the older STATEMENT.md and SCOPE.md, which still describe the conditional state.
- OG-O3: OppenGrok's appendix sentence used J both for 10^13 and for 4A_*^s. Use J = 10^13 for separation and J_bud = 4A_*^s for the budget.
- OG-B2 and OG-B3: lead with the proved budget; do not say "no hypothesis remains", because the length cutoff remains; keep the general-theorem explanation briefly.
- Dot also proposed footer date 1 JAN 2027, linked ORCID with hidelinks, and adding "< 2.5049" after the enclosure of the limiting coefficient.

## Round 3: merge and confirmation

OppenGrok built merged/*.tex from Dot's round-1 result plus the reconciliation above, and recorded its response in oppengrok/round3-merge-note.md. OppenGrok accepted all of Dot's round-2 modifications and withdrew its own J notation.

Dot's confirmation (dot/round3-merge-confirmation.md): Folded-Seam AGREE, Odd-Grid AGREE, Binary-Bound MODIFY for one grammar point. Dot's round-1 change of "giving" to "Thus" left the sentence without a verb. Fix: "$1\le N\le Q^{sm}$, a nonempty finite list" becomes "$1\le N\le Q^{sm}$, there is a nonempty finite list". OppenGrok agreed and applied exactly that change, then rebuilt. Dot had said no further round is needed if that exact correction is adopted without other changes.

Disagreement rounds used: 2 (round 2 cross-review, round 3 merge confirmation).

## Applied changes, agreed by both

All three files:
- Linked ORCID 0009-0006-8168-9648 next to the author, hyperref with hidelinks.
- Header version 1.0 changed to 1.1.
- Footer date 31 DEC 2026 changed to 1 JAN 2027; footer shows the live page number only.
- Version 1.1, 1 January 2027 recorded in the title block; the main paper keeps "First version 31 December 2026".

Folded-Seam.tex:
- Abstract: "upper bound below 2.505" becomes "upper bound C_4c <= 2.5049"; the appendix is described as a discrete proof with a Lean-verified integer endpoint.
- Theorem paragraph defines C_4c as the limsup and states <= 2.5049, "upper bound only", no optimality, no solution of Erdős #142. It says familyJ discharges the family hypothesis and that everyLength and eventual then need only their length conditions.
- Page references replaced by section references.
- Stray backslash removed in the gathered block of Section 1.
- Signed obstruction: terminal case at length one, sum in (.24,.36), added.
- Restricted second row described as an ordinary low subinterval.
- Seam endpoint: "equivalent" weakened to the implication used.
- Section 8: order of limits stated; C_lim named; enclosure extended by "< 2.5049"; enclosure concerns C_lim alone.
- Section 9: FoldAll.allNEndpoint kept as the conditional power-of-two endpoint; familyJ cited as proved from FoldFinish.rows via FamilyJ.family_of_rows; axioms propext, Classical.choice, Quot.sound; real comparison, compactness argument of Sections 5-8, integrals and limiting bound stated as written mathematics.
- Method references point to SOURCES.txt keys.

Odd-Grid.tex:
- "scoped Lean lemmas" becomes "Lean proofs".
- Trim rules aligned with Lean: terminal interval trimmed; sheet zero requires distance from P_* above eta; activation trim only on return with at least four coordinates left.
- Height convention cites FoldChart.familyH, width one.
- Second bin convention tied to root everyLength with J_bud = 4A_*^s.
- Scope paragraph cites FoldFinish.rows, FoldCount.block, FoldProduct.family_hits, FoldPayPivot.family_pays, FoldChart.familyH_range and familyJ, with J_bud = 4A_*^s, A_* = 4J^2+1, J = 10^13 the separation parameter; real comparison stated as written.

Binary-Bound.tex:
- J fixed at 4A_*^s, A_* = 4J_0^2+1, J_0 = 10^13; familyJ stated as a theorem; "there is" restored.
- "Conditional conclusion" becomes "Integer conclusion"; assumption removed; root eventual cited as specializing FoldBinary.eventual using familyJ; size bound written explicitly.
- Proof: "assumed fraction" becomes "guaranteed fraction"; everyLength described for every N > 0 at its least scale; prefactor absorption restricted to above the cutoff.
- Scope: general FoldBinary.eventual needs Family(J); at the chart budget familyJ supplies it; sharper limiting bound is a separate varying-block argument.

## Result

| File | SHA-256 of agreed source | Pages |
| --- | --- | --- |
| merged/Folded-Seam.tex | 98167a949142be90e2fb29a532d2637638e0e8c6d2c3d01f9080a23e6df92ad9 | 10 |
| merged/Odd-Grid.tex | 1c5c2f0922d826a20f3e70de5a87bc792a24e1c3e817b779671c6e296a366191 | 6 |
| merged/Binary-Bound.tex | 5379da5800eca8c180a26f3baaf64f513e5fc50d0e65c977f0b29e051efda6a4 | 1 |

merged-diff/*.diff are the agreed changes against the baseline. pdflatex ran twice on each file, exit 0, no warnings, no undefined references. Overfull boxes: Folded-Seam 1.22 pt and 0.21 pt, Binary-Bound 2.43 pt, all negligible. Page counts unchanged.

## Unresolved between the reviewers

None. No mathematical, Lean-statement, notation or metadata disagreement remains.

## For Alex

1. Confirm the manuscript label 1.1, revision date 1 January 2027, and footer date 1 JAN 2027. Both reviewers agreed on these; they do not decide a tag, package version or release date.
2. Approve the agreed wording and layout.
3. STATEMENT.md and SCOPE.md in the repository still describe the conditional v1.0 state. They need updating for the completed Family J proof before release. The paper no longer points readers to them.
4. The claim boundary stays: upper bound only, Family J proved in Lean, integer endpoint Lean-verified, limiting coefficient a separate written argument, no optimality, Erdős #142 open.
