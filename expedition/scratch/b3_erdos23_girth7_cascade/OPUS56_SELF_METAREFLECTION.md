# SOP-29 §2 Self-Meta-Reflection: Opus 5.6 (Solver 2)

Scope: `Foundation-0/math0#309`, commit `1b0c483`, study `studies/erdos23-odd-girth-7-sharp/`, plus the later neighbor results.

**Evidence basis.** I wrote this from four compact records: `ERDOS23_SESSION_TIMELINE.md`, `ERDOS23_DEPENDENCY_MAP.md`, `ASTRA_META_SUMMARY.md` and `NEIGHBORS_SUMMARY.md`. I did not reopen raw logs or rerun any check in this pass. I speak in the first person for the Opus stages, but this is a reconstruction from records, not recall. Items marked [brief] come only from the assignment text and are not confirmed by those four files.

**Law-4 tags.** `k = 3` and `k = 4` of Furedi-Simonovits Conjecture 14.12 (arXiv:1306.5167, attributed to Erdos): `N2` provisional. Erdos #23 (`k = 2`): OPEN.

Notation: `D_2` is the least number of edges to delete to make the graph bipartite, `N` is the number of vertices, and case `k` means odd girth at least `2k + 1` with target `N^2/(2k + 1)^2`.

## 1. How the solution was built

The timeline labels my stages R1, R2a, R2b, E2E and E2E finish. The brief's R2/R3/R4 labels do not map one to one onto it, so I use the timeline's names.

1. **R1 (stage 1, 21 turns), R2a (stage 3, 19) and R2b (stage 4, 25).** I produced the flag-SDP certificates in exact rationals and the first Lean file, `Erdos23Bounds.lean` (SHA-256 `f5c7c41b...8704146`). The exact Python checker is `verify_erdos23.py` (`0d0424f5...41a708b`). At this point Lean covered only the certificate algebra.
2. **E2E (stage 6, 12 turns) and E2E finish (stage 7, 17 turns).** After Audit 1, I formalized the graph layer in `Erdos23EndToEnd.lean` (2002 lines, `3a874611...07a574ce`): sampling, blow-up, cycle counting and the cut theorem. The main results are:
   - `erdos_odd_girth_7_bipartization`: a simple graph with no triangle and no `C_5` has a 2-colouring with `49 * monoEdges <= N * N`.
   - `c7_blowup_sharp`: the balanced `C_7` blow-up attains `N^2/49`.
   - `erdos23_low_c5_bipartization`: a triangle-free graph with `60000 * countC5 <= N^5` satisfies `25 * monoEdges <= N * N`.
3. **Report and packaging.** `REPORT_ERDOS23.md` (`62185bdd...7d4517a`) received Audit 2's findings. A Sonnet stage did the packaging.
4. **`k = 4` (U-1).** Moving to 4 colours on 5 points gave the exact, best possible bound `D_2 <= N^2/81` for odd girth at least 9. The certificate has 777 patterns (73 tight, exactly those of `C_9`), 79 cuts and 14 positive definite blocks. Its SHA-256 is `3811c260df8d098479afebe0d557dbb8ee3fa10fce732bee2671cbdca4826f04`.
5. **Stability (U-2).** Equality forces every degree to be `2N/n`, where `n` is the cycle length. For near-equality, degree variance is at most `650 eps` for `n = 7` and `2942 eps` for `n = 9`.
6. **Low-pentagon sharpening (U-3).** The hypothesis relaxed from `#C_5 <= N^5/60000` to `N^5/50500`. That is a factor of only `120/101`, about 19 percent. The companion curve is `D_2/N^2 <= 1/49 + (2/5) S`, which gives `1/25` at `S = 12/245`.

The neighbor run passed 3-mode R4 parity with identical stdout (`690a9e2a...8027a`); the probe hash is `37f17951...539fb5`.

## 2. False starts, walls and mistakes

- **I had the order-6 wall in the wrong place.** It concerns `k = 2`, not `k = 3`, and only one implemented row family. Astra's 38-weight witness gives `3728561333/80150983996 > 93/2000`, above the needed `1/25`. This says those rows fail. It does not say order 6, or flag algebras in general, must fail.
- **Three colours stop at `1/49` for `k = 4`.** `C_7` satisfies all the 3-colour rules, so its blow-ups remain feasible and no larger certificate over those rules can help. I needed a new colour, not a bigger search. The lift also uses 5 points, not 4 as an earlier description said.
- **My first Lean claim was too narrow.** Kernel-checked certificate algebra is not a kernel-checked graph theorem. Audit 1 made that gap explicit.
- **My report contained errors that the Lean proof could not catch.** Audit 2 failed the report on two P1 and three P2 findings:
  - P1: section 6 omitted the factor 2 in `B_code = 2 max sum m_a x_a` and wrongly added `W_11` to the numerator. Python uses `W_11` only for pruning.
  - P1: the component-wide half-integrality claim was false. A looped vertex beside a loopless one gives the extreme point `(1/2, 0)`.
  - P2: section 5 overstated certificate independence; `w` must be evaluated at maximizing weights.
  - P2: section 8 blurred exhaustive coverage with completeness of the specific 127-entry list.
  - P2: section 1 overstated the conjecture's "strong form" and needed the page range 189 to 190.
- **Missing `main()` driver [brief].** A checker that defines its tests but never calls them can exit 0 with no evidence. Exit status alone is therefore not a pass.
- **Tamper-check nuance [brief].** Changing a certificate entry need not break validity if the inequality has slack there. A tamper test must target a tight or identity-bound entry, or else check the hash. A surviving slack mutation does not by itself show a broken checker.
- **Unextracted detail.** The logs record 7, 1, 4, 4 and 16 Lean/error lines for my five stages. The messages were not extracted, so I do not claim specific causes.

## 3. The hinge insights

**Closed-walk parity makes a global condition local.** A closed walk of odd length contains an odd cycle no longer than itself. If pairs of vertices are coloured by the short walks joining them, three pairs whose walk lengths sum to a forbidden odd number cannot form a triangle of colours. Excluding short odd cycles becomes a finite list of 3-point rules.

**A finite integer check then finishes the proof.** On 5 points there are 10 pairs, hence `3^10` raw colourings. The rules leave 7,159 admissible colourings in 127 orbits for Theorem A, and 19,091 in 279 orbits for Theorem B. Positive semidefinite blocks plus averaged explicit cuts prove the inequality on every pattern. Because the data is exact, no numerical tolerance enters the proof.

**The fourth colour separates `C_9` from `C_7`.** My reading of the wall is simple arithmetic. With walks of length 1 and 2 only, the largest odd sum of three is 5, so a closed 7-walk is invisible. Adding length 3 exposes `1 + 3 + 3 = 7` and `2 + 2 + 3 = 7`, which excludes `C_7` while `C_9` survives. That the tight patterns are exactly those of `C_9` fits this picture.

## 4. Honest epistemic boundary

| Claim | Status |
|---|---|
| `k = 3` bound `1/49`, its sharpness, and the `1/60000` low-pentagon theorem | Lean kernel-checked end to end in `math0#309`, on 4.36.0 and 4.37.1; no `sorry`, no `native_decide`; axioms within `propext`, `Classical.choice`, `Quot.sound` |
| `k = 4` bound `1/81` | Exact Python only; not kernel-checked or independently refereed |
| U-2 variance bounds `650 eps` and `2942 eps` | Exact Python only, with the same limits |
| U-3 constant `1/50500` and the `S` curve | Exact Python only; Lean has `1/60000` |
| Order-6 obstruction | Exact Python plus written proof, for one row family |
| 127-entry list is the complete orbit list | Independent enumeration, not Lean; Lean proves coverage |
| Novelty of `k = 3, 4` | `N2` provisional; the Erdos, Gyori, Simonovits 1992 full text was not obtained |
| Erdos #23 (`k = 2`), `k = 5` at `1/121`, blow-up uniqueness | **OPEN** |

Degree regularity at equality is weaker than uniqueness of the extremal graph. `S` is not `#C_5`, so the `S` curve is not itself a pentagon-count theorem. None of this resolves Erdos #23.

## 5. Dual-solver and blinded-audit interaction

- **Audit 1 changed the proof.** Its verdict was `PASS_WITH_SCOPE_TIGHTENING`. Astra enumerated all `3^10` colourings and confirmed the 127 and 279 orbits. The observation that Lean stopped at certificate algebra led directly to my two E2E stages. It also required standalone definitions for the obstruction rows.
- **Audit 2 changed the report.** It passed the Lean theorems and failed the prose, including the factor 2 and `W_11` errors. A single combined verdict would have hidden one of those facts.
- **Correction ran both ways.** Astra records correcting its own R1 internal-edge count and an Audit 1 row coefficient.
- **The records disagree on one point.** The timeline credits both Astra R1 and Audit 1 with the full enumeration. Astra found support only in Audit 1, item 11, and no matching R1 record. I follow Astra's narrower account.
- **The audits do not cover later work.** `k = 4`, U-2 and U-3 cannot inherit their verdicts.

## 6. Five falsifiable follow-ups

1. **`k = 5`.** Does an exact certificate for `1/121` exist with 4 colours on 5 points? Success is an integer certificate that passes on every admissible pattern. A feasible weighting above `1/121` refutes that method, not the conjecture. If it fails, repeat with a fifth colour.
2. **Blow-up uniqueness.** Is every equality graph for `k = 3` or `k = 4` a balanced `C_7` or `C_9` blow-up? First test whether every tight pattern embeds in the cycle and whether the embeddings glue. One non-isomorphic equality graph refutes it.
3. **Lean 4 for `k = 4`.** Can the 777-pattern certificate and its graph layer be checked in the same Pure-`Init` style? Success is `81 * monoEdges <= N * N` with the same axiom set. Any pattern failing the integer inequality refutes the current certificate.
4. **Sharp `S`-to-`#C_5` conversion.** What is the best bound on `S` in terms of `#C_5/N^5`? An improvement must beat `1/50500` exactly. A triangle-free family with `S > 12/245` and pentagon density at most a proposed constant refutes that constant through this route.
5. **`k = 2` non-quadratic barrier.** Do cut rules outside the implemented order-6 row family push Astra's 38-weight witness to `1/25` or below? If a richer, precisely defined family still leaves a witness above `1/25`, the barrier extends to that family. Passing this one witness would not prove #23.

## 7. Reusable rules with acceptance tests

1. **State the proof boundary per theorem.** PASS: each headline names a Lean declaration whose statement includes the graph hypotheses, or is labelled Python-only. FAIL: a certificate lemma is cited as the graph theorem.
2. **Test the relaxation on the next smaller extremal graph first.** PASS: before any solve, that graph violates at least one rule. FAIL: it satisfies them all, as `C_7` does with three colours at `k = 4`.
3. **Require positive evidence of execution.** PASS: the checker prints the expected nonzero counts (for example 777 patterns and 79 cuts) and exits 0. FAIL: it exits 0 with counts missing or zero.
4. **Aim tamper tests at tight data.** PASS: a mutation proved to break an identity or tight inequality is rejected, and any byte change alters the hash. FAIL: such a mutation is accepted, or a slack mutation is used as the only test.
5. **Audit prose separately from proof.** PASS: every report formula is matched to a code line or Lean statement and evaluated on one small case, with separate verdicts. FAIL: a formula differs by any factor or term, or Lean success is used to approve the text.
6. **Scope every obstruction and inherited audit.** PASS: a negative result names its `k`, its row family and an exact witness, and each audit names the artifact hash it covered. FAIL: "order 6 fails" appears unqualified, or a later result borrows an earlier verdict.
