# OPUS63B: repair of all audit findings for the Glennie G₈ bound on J₃(𝕆)

## 1. Outcome

Every finding in `BLINDED_AUDIT_GLENNIE_G8_VERDICT.md` (G1–G5, Corollary 3, and the details in its Sections 3–5) has been addressed. No sharp constant, identity, inequality or Hessian value changed. These are my own repairs and checks; the bundle has **not** been re-audited independently.

| Gate | Result |
|---|---|
| Verifier | **102/102** named checks against a fixed manifest (previously 61, with no manifest) |
| Mutation gate | **96/96 killed** by the assigned check: 73 mathematical, 23 completeness guards; 0 survived, misattributed, crashed or invalid |
| `run_r4.py`, three modes | RC 0, 0 stderr bytes, byte-identical stdout and JSON |
| `sha256sum -c SHA256SUMS.txt` | RC 0, 10 files |

**Theorem on maximisers, stated correctly.** The maximisers of |Q| form **two** connected components, not one. F₄ acts simply transitively on {Q = +4/27} and on {Q = −4/27}. No automorphism joins them; B ↦ −B exchanges them. Every stabiliser is the trivial group (order 1).

## 2. Two things to know first

- **`MANUSCRIPT.md` did not exist in this directory.** Every line number the audit cites for it matches `OPUS63_GLENNIE_G8_J3O_REPORT.md`, so the auditor evidently saw a copy of the report under that name. I wrote `MANUSCRIPT.md` as a new, complete paper-style document and updated the report to match.
- **`SHA256SUMS.txt` did exist here**, but was not in the auditor's directory (G4). It has been regenerated for the new file set.

## 3. Finding-by-finding map

Numbers in parentheses after a check ID are line numbers in `verify_glennie_global_j3o.py`.

### G1: Step 2, simultaneous reduction

| Audit point | Fix | Where | Checks |
|---|---|---|---|
| u = x̄₁/\|x₁\| and v³ = x̄₂/\|x₂\| undefined for zero slots | Each sub-step is the identity when its slot vanishes; Prop. 6 proves all cases | `MANUSCRIPT.md`:93–107; `OPUS63_GLENNIE_G8_J3O_REPORT.md`:39–44 | `S3.step2_vanishing_slots_are_skipped` (1474)<br>`S3.step2_normal_form_reached` (1470) |
| Cube-root step | Replaced by two imaginary units b ⟂ w, a = −(bw). There is no cube root and no special case for real x₂ | `MANUSCRIPT.md`:100–103 | `S3.step2b_real_x1_is_fixed` (1363)<br>`S3.step2b_x2_becomes_real` (1367) |
| Which stabiliser is used when entries vanish | The fixer of the two *unit slot vectors*. Lemma 4 proves it is exactly Aut(𝕆) | `MANUSCRIPT.md`:83–86, 108 | `S3.fixer_of_both_unit_slot_vectors_has_dim_14` (1374)<br>`S3.fixer_acts_on_Im_x3_with_orbit_dim_6` (1376) |
| Last move on S⁶ | Explicit basic triples (Lemma 3, self-contained proof) replace the open-orbit argument | `MANUSCRIPT.md`:65–82 | `S1.linearised_norm_laws_symbolic` (1171)<br>`S3.step2c_every_imaginary_unit_moves_to_e1_by_Aut(O)` (1436) |
| Constructive verification | The proof's algorithm is executed on 21 integer elements: all 8 zero-slot masks, 4 more dense elements, 9 boundary cases | `verify_glennie_global_j3o.py`:946–982, 1401–1478 | `S3.step2_composite_is_automorphism` (1472)<br>`S3.step2_composite_fixes_the_diagonal_frame_and_C` (1473)<br>`S3.step2_Q_invariant_and_equal_to_master_formula` (1475) |
| Step 1 (had passed) | Also executed, including equal diagonal entries | `MANUSCRIPT.md`:89–92 | `S3.step1_jacobi_executed_all_slots_incl_equal_diagonal` (1423)<br>`S1.trace_of_multiplication_operator_is_9_tr` (1185) |

### G2: Corollary 4, equality and orbits (now Theorem D)

| Audit point | Fix | Where | Checks |
|---|---|---|---|
| Equality conditions and gauge choice | Two explicit equality chains; A is forced to equal A₀ with no remaining sign | `MANUSCRIPT.md`:190–203 | `S8.hadamard_\|z1\|^2\|z2\|^2\|z3\|^2-\|det\|^2=sum_of_squares` (1867)<br>`S5.AMGM_certificate` (1575) |
| Orbit dimension does not give transitivity | Lemma 10: the fixer of (C,A₀) is exactly SU(3). N⁻¹N_ε is the required element | `MANUSCRIPT.md`:176–187, 204–205 | `S8.left_multiplication_by_C_is_complex_scalar_multiplication` (1874)<br>`S8.C-part_of_xy_is_hermitian` (1877)<br>`S8.C-part_of_x(yz)_is_-det` (1880)<br>`S8.SU(3)_moves_any_optimal_B_to_any_other_of_equal_sign` (1895) |
| Determinant component | det N = iε is preserved, giving two orbits; U(3) elements of determinant i do not extend | `MANUSCRIPT.md`:214–215 | `S8.U(3)_elements_of_determinant_i_do_not_extend` (1898)<br>`S8.argument_permutations_change_Q_by_the_sign_character` (1908)<br>`S6.canonical_slice_maximisers_signed_values` (1679) |
| Permutations, sign flips, orientation | Remark covering the signed permutations and e₁ ↦ −e₁ | `MANUSCRIPT.md`:216–221 | `S8.signed_permutations_are_automorphisms_and_preserve_Q` (1904)<br>`S8.scrambled_maximisers_reduce_to_the_canonical_triple` (1951) |
| Zero Lie algebra does not exclude a finite stabiliser | Group-level proof: the stabiliser comes from θ fixing e₁, e₂, e₄. Also, the triple generates J | `MANUSCRIPT.md`:206–213 | `S8.canonical_triples_generate_J3O` (1973)<br>`S8.witness_(A*,B*,C*)_generates_J3O` (1976)<br>`S8.e1_e2_e4_generate_O` (1977)<br>`S8.finite_subgroup_enumeration_stabiliser_order_1` (1993)<br>`S8.Lie_stabiliser_of_(A,B,C)_is_0` (1957) |

The generation check settles the discrete question completely: an automorphism fixing a generating set is the identity. The finite enumeration (1344 × 4 automorphisms, of which 96 fix (C,A₀) and one fixes the triple) is an independent illustration, not the proof.

### G3 and audit Section 4: verifier

| Audit point | Fix | Where | Checks |
|---|---|---|---|
| Reused worker returned old results (149/149) | Multiprocessing removed; there is one process and one result list | `verify_glennie_global_j3o.py`:2016–2029 | `S0.completeness_guard_rejects_tampering` (1149) |
| Omitted section or empty suite passed | Ordered manifest of IDs, pinned count, per-section and final comparison; first problem raises `SystemExit(1)` | `verify_glennie_global_j3o.py`:23–172, 178–194 | `S0.completeness_guard_rejects_tampering` (1149)<br>`S0.check_gate_refuses_non_True_and_unlisted_IDs` (1154) |
| Test points could be removed | `every(cases, n)` requires exactly n cases | `verify_glennie_global_j3o.py`:195–204 | `S0.counted_loops_reject_vacuity` (1156) |
| Projected G₈ survived | All 27 coordinates compared on dense off-slice triples | `verify_glennie_global_j3o.py`:672–682 | `S1.G8_all_27_coordinates_agree_with_independent_oracle_off_slice` (1202)<br>`S1.<G8,C>=3Q_off_slice` (1204)<br>`S1.G8_vanishes_on_dense_H3(H)_triples` (1208) |
| Matrix oracle shared the octonion table | Oracle now uses its own table from oriented Fano lines | `verify_glennie_global_j3o.py`:607–635 | `S1.octonion_table_equals_independent_Fano_table` (1163)<br>`S1.Jordan_table_equals_octonion_matrix_product` (1178)<br>`S1.Q_agrees_with_independent_oracle_off_slice` (1201) |
| S5 final check was constant arithmetic only | Every link of the bound is tested on 40 dense slice points; norm remainders are symbolic | `verify_glennie_global_j3o.py`:1569–1636 | `S5.bound_chain_Q^2<=(4/27)^2_link_by_link` (1614)<br>`S5.slot_product_A_\|x1\|^2\|x2\|^2\|x3\|^2-Im^2=Re^2` (1590)<br>`S5.slot_product_B_\|z1\|^2\|z2\|^2\|z3\|^2-h^2=sum_of_squares` (1594) |
| S7 gradient test was at a stationary point | 81 partial derivatives at a dense non-stationary point; Hessian form compared with second-order Taylor coefficients | `verify_glennie_global_j3o.py`:1752–1847 | `S7.gradient_formula_at_a_non_stationary_point` (1762)<br>`S7.hessian_form_equals_second_order_Taylor_coefficient` (1811) |
| S8 gave infinitesimal ranks only | See G2 | | |

`run_r4.py` separately pins the number of checks and a digest of the ID list, so a check cannot be removed together with its manifest entry unnoticed.

**Two further weaknesses found while rebuilding the mutation gate, both fixed:**
- `S2.dim_Der_J3O_at_most_52` stopped counting at rank 677, so a wrong equation system also passed. The full rank is now computed, and `S2.derivation_equations_hold_for_all_52_D_k` (1281) confirms that all 52 derivations satisfy the system.
- A corrupted number field made exact elimination loop forever. It now fails with `GUARD.elimination_stalled`.

### G3 and audit Section 4: mutation gate

| Audit point | Fix |
|---|---|
| Mutants that edit expected answers are weak evidence | Edits to expected constants, ranks, inertias, eigenvalues and tolerances were removed. Mutants now change formulas, inputs, algorithms or guards |
| The audit's survivors | Included and killed: omitted section, empty suite, projected G₈, results counted twice. Also a section removed *with* its manifest entry, and a single lost G₈ coordinate |
| Kill criterion | RC 1, empty stderr, exactly one FAIL line in last position, and the failing ID must be the one assigned to that mutant |
| Degenerate cases | Mutants that break only zero-slot or negative-real inputs, for example `step2b.skipped_when_x1_vanishes`, are killed |

The assigned IDs were recorded from a first run and then reviewed for plausibility; they were not predicted in advance. Definitions: `mutate_glennie_global_j3o.py`:26–221.

### G4: reproduction manifest

- `run_r4.py` replaces the previous runner. It writes `R4_PARITY.json`, `verify_report.json` and `mutation_report.json`.
- `SHA256SUMS.txt` covers ten files: manuscript, report, verifier, mutation gate, runner, exploration script, and four JSON files. The audit verdict, logs, briefs and this changelog are not hashed.

### G5: conceptual explanation

| Audit point | Fix | Where | Checks |
|---|---|---|---|
| Noncommutativity overstated | "Necessary, not sufficient", with an explicit example | `MANUSCRIPT.md`:236–248; `OPUS63_GLENNIE_G8_J3O_REPORT.md`:114–118 | `S4.nonzero_commutator_with_Q=0` (1547) |
| Transverse volume overstated | Only the *imaginary part* of det M_B enters; the audit's example is included | same | `S4.independent_transverse_rows_with_Q=0` (1549) |
| Invariant-theoretic discussion was not a proof | Removed | `OPUS63_GLENNIE_G8_J3O_REPORT.md`:114 | |

### Corollary 3 (now Theorem C)

The calculation is written out: in fixed frames Q = Φ·V(a)V(b)V(c). At a = b = c = (1,0,−1) each V = 2, so 8|Φ| ≤ 4/27 and |Φ| ≤ 1/54. Where: `MANUSCRIPT.md`:152–165; `OPUS63_GLENNIE_G8_J3O_REPORT.md`:65–69.

Checks: `S5.frame_constant_V(1,0,-1)=2_and_(4/27)/2^3=1/54` (1618)<br>`S5.frame_factorisation_Q=Phi*V(a)V(b)V(c)_symbolic` (1633)<br>`S9.frame_bound_on_dense_J3O_triples` (1703)<br>`S9.frame_bound_is_attained_for_non_spin1_spectra` (1717)

### Floating-point exploration

| Audit caveat | Fix (`explore_f4_global.py`) |
|---|---|
| L-BFGS-B success flags ignored | Flag, status and message recorded for all 2400 calls (line 268): 2203 succeeded, **197 ended ABNORMAL** |
| 20 Riemannian runs above the gradient tolerance | Final gradient norm recomputed at the returned point and stop reason recorded (lines 207–233): **20 of 96 hit the iteration limit**; largest norm 4.0·10⁻⁹ |
| Convergence claims need qualification | Text now speaks of values reached, not convergence: `MANUSCRIPT.md`:275; `OPUS63_GLENNIE_G8_J3O_REPORT.md`:101–111 |

The search was rerun. It reproduces the audit's figures: first-basin error 1.6931·10⁻¹⁴, best-value error 1.6182·10⁻¹⁴, 400/400 within 10⁻⁹, excess 5.4956·10⁻¹⁵.

## 4. Limits

- The verifier certifies identities, ranks and finite computations. The logic joining them is a written proof, not formalised in a proof assistant.
- Reductions are *executed* only on inputs whose norms are rational, selected by search. General real inputs rest on the proof and the symbolic identities.
- That F₄ is connected and compact is cited, and is used only to say that each orbit is connected and diffeomorphic to F₄.
- No literature search on novelty was done.
- The scripts import a few standard-library modules beyond your list: `sys` in all three, and `os`, `subprocess`, `tempfile` and `concurrent.futures` in the mutation gate and runner, which must launch processes.
- The old `run_r4_parity.py` is still in the directory, unhashed. It is superseded and **should not be run**: it would overwrite `R4_PARITY.json` in the old format and break the checksums. I left its removal to you.

## 5. Reproduce

    python3 -I -B verify_glennie_global_j3o.py
    python3 -I -B mutate_glennie_global_j3o.py
    python3 -I -B run_r4.py
    sha256sum -c SHA256SUMS.txt
