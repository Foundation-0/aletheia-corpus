# Repair report: J₃(𝕆), 13 unbiased frames, G₉ and coordinate-free Q₈

This report answers `BLINDED_AUDIT_J3O_G9_MUBS_VERDICT.md` (verdict PASS_WITH_FIXES). All four blockers and all five warnings are repaired. No headline result changed.

File names: `REPORT` = `OPUS64_J3O_G9_MUBS_REPORT.md`, with `MANUSCRIPT.md` byte-identical; `verify` = `verify_j3o_g9_mubs.py`; `mutate` = `mutate_j3o_g9_mubs.py`. Line numbers refer to the sealed versions.

## 1. Finding by finding

| Finding | Repair in the text | Named checks (`verify` line) | Assigned mutants (`mutate` line) |
|---|---|---|---|
| **B1** Unrestricted uniqueness is false | `REPORT:158–198`. Theorem 4 is stated only for degrees (3,3,3), (4,3,3), (3,4,3), (3,3,4), with an 8-step proof that includes the missing divisibility argument. The audit's counterexample is given as a remark (`REPORT:169`). A second, independent proof by exact ranks was added (`REPORT:192`) | `U.counterexample…` (1473, 1482); `U.step1`–`U.step7` (1496–1544); `U.trace_polynomials_span…` (1638); `U.restriction_to_H3(H)_loses_exactly_one_dimension…` (1641); `F.table_of_invariant_dimensions…` (1823) | `unique.*` (161–183, 254), `f4.weyl_signs_dropped_in_table`, `guard.multidegree_(4,3,3)_skipped` (322) |
| **B2** Stabiliser depends on labelling | `REPORT:95–121`. Theorem 2 gives the full stabiliser for each convention: **1, 27, 108, 648**. The 12-manifold statement is tied to a labelled base, and the ℤ₃³ isotropy for unlabelled frames is described. Step 1 of the rigidity proof is written out (`REPORT:127–134`) | `S.*` (1074–1141); `V.solution_space…` (1159); `T.colour_part…` (1005) | `stab.*` (122–132, 232, 234), `moduli.*` (134–138, 236, 238), `rigidity.*` |
| **B3** Coverage not fail-closed | `REPORT:273`. Literal table `EXPECTED_CHECKS` of 111 (check, item count) pairs. A missing, extra, repeated, reordered, shortened or failed check gives a non-zero exit code | `H.registry_of_parts…` (563); `H.completeness_gate…` (576); `T.index_set…` (977); five domain checks (1216, 1234, 1246, 1679, 1689); `V.all_grading_frames…` (1152); `N.reduced_polynomial…` (1402) | `guard.*` (264–322) and three sweeps, see §2 |
| **B4** Parity digest | See §3. `run_r4.py` writes the reports, then the parity file with the digest of every sealed file on disk, then `SHA256SUMS.txt` | — | — |
| **W1** Phase convention | `REPORT:75–89`. The order of construction is fixed. The phases are given in closed form: −2u_g∘u_h = ω^k u_(g+h), k = (g₁h₂−g₂h₁)(h₃−g₃). The audit's two examples and the counts 336/144/144 are reproduced | `M.Z3^3_grading_with_explicit_phases` (939), all 729 products | `grading.phase_rule_symmetrised` (104), `grading.phase_rule_dropped` (106) |
| **W2** Parent-study dependency | Removed. `REPORT:29–69` proves the reduction, the factorisation, the bound 4/27, the equality case and the single-orbit statement | `R.*` (762–820, 1218–1222), `S.canonical_triple_generates…` (1074) | `reduction.*` (47–63, 213–218) |
| **W3** Labels stronger than the checks | Checks extended to match the labels, see §4 | §4 | `guard.gradient_oracle_on_four_coordinates` (313), `guard.wedge_on_diagonal_directions_only` (320), `f4.reducible_module`, `free.*` |
| **W4** Weak constant-only mutants | Removed or replaced. The suite has 160 mutants: 128 edit an algebraic rule, construction or hypothesis, and 32 are guard or hygiene edits. `REPORT:275` states what the number of checks does and does not mean | every check has at least one assigned mutant (enforced by `mutate`) | all |
| **W5** Quaternionic prior art | `REPORT:255–256`. Problem 6.3 is stated as in the paper. MacGregor's 2026 preprint is cited as an unreviewed, AI-generated claim that was not checked here. The question is no longer called open without qualification | — | — |

**On B1.** The rank proof does not use the written argument. In all 80 multidegrees up to (4,3,3), trace polynomials reach the dimension given by F₄ characters. Restriction to quaternionic triples then loses exactly one dimension at (3,3,3) and none elsewhere.

**On B2.** The audit exhibited a subgroup of order 27 that preserves the frames. For the three base frames taken as unlabelled sets the full group is larger, of order 108. It permutes the four extensions transitively, and each has isotropy of order 27. The audit's tangent weights and codimensions (6, 8, 10 for 8, 6, 12 characters) are confirmed (`S.tangent_characters…`, 1141).

## 2. The audit's seven surviving edits

| Edit that survived the audit | Now killed first by |
|---|---|
| Omit noncollinear triple 2 | `T.index_set_is_all_286_triples`; in the evaluation loop: `T.54_Phi8…` |
| Set the diagonal of B to zero | `G.pairings_domain…`, `G.gradient_domain…`, `G.structure_domain…` |
| Omit a maximal moduli point | `V.all_grading_frames…`; in the loop: `V.solution_space…` |
| Remove an off-diagonal coordinate of B | `C.Jordan_formula_domain…`, `C.Freudenthal_formula_domain…` |
| Conjugate the explicit frame | `V.explicit_non_grading_4th_frame_signed_values_(0,1,-1)` |
| Add a spurious polynomial | `N.reduced_polynomial_is_the_full_formal_substitution`; inserted after that check, as in the audit: `N.critical_equations_vanish…` |
| Replace the character section | `MANIFEST missing F.Weyl_group_order_1152`; also `H.registry_of_parts…` |

The seven edits were also replayed as recorded in the audit log, outside the mutation suite. Only the replaced strings were adapted to the new source. All seven now give exit code 1.

**Sweeps.** The same kind of edit was applied to every item of three domains: each of the 286 triples, each of the 39 slice coordinates, each of the 10 grading frames outside the base. **335 of 335 are killed** by the assigned check.

**Self-test of the gate.** `H.completeness_gate…` applies six kinds of tampering (omit, repeat, rename, shorten, fail, swap) to each table entry, and requires each to be rejected for the right reason.

**Defects found while repairing.**
- The new table caught an error in the new driver, where worker processes inherited earlier results. It was fixed.
- One guard mutant survived the first run, because the self-test did not ask *why* a record was rejected. The self-test was strengthened.
- The replay of the audit edits showed that the spurious polynomial still survived when inserted after the substitution check. The polynomial is now compared again at the point of use, and this edit was added to the suite.
- Three draft mutants survived because they were mathematically equivalent to the original (for example ⟨G₈,A²⟩ = 0 is true). They were replaced.
- Two draft mutants were caught by an earlier check than the one assigned. They were reassigned, and new mutants were written for the checks concerned.

## 3. B4: cause and final state

**Cause.** The digest in the old `R4_PARITY.json` was correct for the original files. The audited snapshot had been anonymised by replacing the string `OPUS64` with `J3O-G9`, also inside `verify_report.json`. Applying that substitution to the original JSON gives exactly the auditor's digest `9eaf9a4a…`. The snapshot also left out `SHA256SUMS.txt`, which did exist in the original directory. So the mismatch came from preparing the snapshot, not from a stale report.

**Repair.** The JSON no longer contains a study tag, so such a renaming cannot change it. `run_r4.py` (which replaces `run_r4_parity.py`) pins the number of checks, mutants and sweep items and a digest of the table. It compares the digest of each report on disk with the digests of all three runs, and seals only if everything passes.

| Gate | Requirement for sealing |
|---|---|
| `verify`, modes `-I -B`, `-I -O -B`, `-I -B -W error` | 111/111, table matched exactly, exit code 0, stderr empty, stdout and JSON byte-identical |
| `mutate`, same three modes | 160/160 killed by the assigned check, 335/335 sweeps, 0 survived, 0 misattributed, 0 crashed, 0 invalid, byte-identical |
| Source hygiene | 0 bare asserts in all scripts; 0 floating-point literals and 0 true divisions in `verify`, `mutate`, `run_r4.py` |
| `verify_report.json` | SHA-256 `a29fc91845f295327cc82764e21bb655e122c125403192a24dd0a851a2a1f974`, equal to all three digests in `R4_PARITY.json` |
| `sha256sum -c SHA256SUMS.txt` | 11 files, all `OK` |

`run_r4.py` writes `SHA256SUMS.txt` only if the first four rows hold.

## 4. W3 in detail

| Audit remark | Now |
|---|---|
| Coordinate-free test used traceless inputs | Both formulas hold as polynomial identities in all 39 slice coordinates, with arbitrary traces (1682, 1692) |
| Generic integer tests removed the traces | Dense integer and rational triples with nonzero traces (1705) |
| Off-slice G₉ test omitted the B-pairing | All four pairings, the G₉ formula and the gradient formula, off the slice (1280) |
| Gradient oracle used four coordinates | All 27 coordinates (1272) |
| Wedge check used diagonal Y only | All 27 basis elements Y (1715) |
| 52 ⊕ 273: irreducibility not shown | dim End = 1 for 26, 52 and 273 (1812) |
| Critical-value formula checked at one point | Complete formal substitution (1402), and direct evaluation of G₉ at the explicit Hermitian witness (1426) |

Also new: Q₈ is shown to be alternating symbolically on the slice (1220). Before, this was only a spot check.

## 5. What remains limited

- Lemma 1 and Theorems 1–4 are written proofs supported by exact checks. They are not formalised in a proof assistant.
- sup‖G₉‖² = v remains a numerical conjecture; only the lower bound is proved.
- The literature search was limited. MacGregor's proof and Lean code were not checked.
- The floating-point exploration was not repeated in full. `EXPLORE_SUMMARY.json` is the original file. Only the header text of the exploration script changed. Its Hessian section was run again with the new verifier module and reproduced the stored values.
