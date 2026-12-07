# Track S203 (`EXP-Q101b`) — Pure-`Init` Lean `4.36.0` & Zero-Shared-Code Pure-$\mathbb{Q}$ Verification Report

- **Track / Experiment:** `S203` / `EXP-Q101b` (CPU-only, zero GPU / PyTorch / Claude)
- **Workspace:** `$HOME/Projects/expedition/track-s203-petersen-lean/`
- **Oracle Class:** `exact` (kernel-checked pure-`Init` Lean `4.36.0` proofs + independent pure-$\mathbb{Z}/\mathbb{Q}$ Python exact arithmetic via `fractions.Fraction`)
- **Lean Toolchain:** `leanprover/lean4:v4.36.0` (`Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`, `0` external Lake packages)

---

## Executive Verdict

Track S203 establishes an end-to-end exact formalization and zero-shared-code pure-$\mathbb{Q}$ verification bundle (with all `4` HIGH + `9` MEDIUM + `6` LOW R1 audit findings closed) unifying:

1. **Petersen Snark ($P_{10} = KG(5,2)$) & Blanuša 1st Snark ($18v, 27e$):**
   - Exact chromatic polynomial $P(P_{10}, t) = t^{10} - 15 t^9 + 105 t^8 - 455 t^7 + 1353 t^6 - 2861 t^5 + 4275 t^4 - 4305 t^3 + 2606 t^2 - 704 t$ directly linked in Lean (`dcPolyOpt_sound`, `p10_colorings_exact`, `p10_chrom_poly_algebraic_match`) to brute-force coloring enumeration `countColoringsList k (List.range 10) edgesFromAdj10` over `P_10`'s adjacency `edgesFromAdj10 = (List.range 15).map p10Edge`, matched for all $t \in \mathbb{Z}$ against `petersenFactoredEval t`, and independently re-derived via Whitney rank-nullity sum over all $2^{15} = 32{,}768$ edge subsets in Python (with explicit monicity check `p_whitney[-1] == 1`).
   - Unconditional divisibility $120 \mid P(P_{10}, t)$ for all $t \in \mathbb{Z}$ (`p10_chrom_div_120`), proving `p10_target_n_mod120_and_impossible`: $n = 7349018265530947712856 \equiv 96 \pmod{120}$, so $P(P_{10}, t) = n$ has **no integer solution** ($n = 2^3 \cdot 3 \cdot 83 \cdot 211 \cdot 55871 \cdot 312947216303$), alongside monic Rational Root Theorem (RRT) denominator exclusion and an exact real root bracket `[170621726235105/1099511627776, 85310863117553/549755813888]` (width $2^{-40}$).
   - Exact primal+dual fractional vs integer chromatic index gap $\chi'_f(P_{10}) = 3 < 4 = \chi'(P_{10})$ (`p10_four_coloring_valid_and_gap`: `6` PMs achieving cover `2` with weight `6`, universal dual lower bound `3 * B <= sum w` across all valid matching families via `p10_matching_size_le_five`, exhaustive `p10_no_three_edge_coloring`, and `p10Witness4`), plus Lean `p10_cochain_peeling_cycle_invariant` (graph-cycle 1-cochain potential invariance and `C_5` matching bound `<= 2`) and Python graph-verified `C_5` peeling + Edmonds odd-set blossom-cut separation (`x = 1/2` degree vector hits `5/2 > 2` violation, while `x = 1/3` gives `5/3 <= 2`) on both $P_{10}$ and Blanuša 1st snark (`18v`, `27e`, cubic symmetric girth `5`, $\chi'_f = 3 < 4 = \chi'$).
2. **Aquarius (`P243b`) & `unit-dials` (`P243d` / `bayt-al-hikma` CRT):**
   - Full ring isomorphism $\mathbb{Z}/12\mathbb{Z} \cong \mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$, Mordell identity weight sum `1/12`, `Prop 5.1` carry unifier and reversible 3-trit lift, `Thm A10` NAND/NOR junction (`bilateral_margin_q = 1/6`), and `Taa` coboundary telescope.
   - `unit_dials_sunzi_105_and_qin_20` proving bidirectional CRT bijection + additive/multiplicative ring homomorphisms on $\mathbb{Z}/105\mathbb{Z} \cong \mathbb{Z}/3 \times \mathbb{Z}/5 \times \mathbb{Z}/7$ and $\mathbb{Z}/20\mathbb{Z} \cong \mathbb{Z}/4 \times \mathbb{Z}/5$, plus non-coprime `(4, 6)` CRT (`12` feasible residue classes iff `a % 2 = b % 2`, zero solutions on the `12` incompatible pairs).
3. **Winding Geometry (`P243c`):**
   - `W10` degree-3 signed monopole parity spectrum `{-3: 1, -1: 3, 1: 3, 3: 1}` (`1:3:3:1`), odd-degree non-neutrality, global charge conservation `0`, `W8` $D_{12}$ symmetry (`24` distinct maps), and `W9` `p = 97` group-orbit theorem `w9_sign_mirror_p97_counts` (`orbit97` membership equivalence `canonMirror97 a b = canonMirror97 a2 b2 <-> memPair (a2, b2) (orbit97 a b)`, exact size `4` vs `2`, `2304` + `48` = `2352` orbits partitioning `9312` elements).
4. **Sloane `Had.16.3 -3/7` & `kenwu-lab` `PR #27`:**
   - Exact `16 x 16` `SLOANE_HAD_16_3_INT` and Sylvester $H_{16}$ orthogonality, primal+dual simplex bounds with explicit nonnegativity and all-15-row quantification for `Had.16.3` (`-3/7`, `had16_3_s0_dual_simplex_lower_bound`) AND Sylvester (`-1/3`, `sylvester_s0_dual_certificate_exact`, `sylvester_s0_dual_simplex_lower_bound`, dual `{5: 1/3, 10: 1/3, 15: -1/3}`).
   - `PR #27` Roller Coaster $n = 17$ witness `[8,14,3,15,6,10,2,17,7,12,1,16,5,11,4,13,9]`: Lean theorem `tFast_eq_sumAltRunsGe3` proving $O(n^3)$ `tFast` equals the $2^n$ subsequence alternating-run sum `sumAltRunsGe3 (allSubseqs xs)`, paired with `kenwu_pr27_roller_coaster_n17_witness` certifying `sumAltRunsGe3 = 798783`, mirror sums `26` at `i in {3, 5}` (1-based `j=4, 6`), oddness of all 6 remaining mirror sums, and midpoint `7`.

---

## Part A: Pure-`Init` Lean `4.36.0` Formalization (`35/35` Zero-Axiom Theorems)

- **Files:**
  - `$HOME/Projects/expedition/track-s203-petersen-lean/lean-toolchain` (`leanprover/lean4:v4.36.0`)
  - `$HOME/Projects/expedition/track-s203-petersen-lean/lakefile.toml` (`name = "PetersenAndDials"`)
  - `$HOME/Projects/expedition/track-s203-petersen-lean/lake-manifest.json` (`"packages": []`)
  - `$HOME/Projects/expedition/track-s203-petersen-lean/PetersenAndDials.lean` (SHA-256: `790258ca355d1a846f56c5d9295d3f1d8566fca92da0fbe695b8e8b460482698`)
  - `$HOME/Projects/expedition/track-s203-petersen-lean/VerifyAxioms.lean` (SHA-256: `54104d7898036009386962d460c40908e77cf9f83671d50585bad5bf54c6bb62`)
  - `$HOME/Projects/expedition/track-s203-petersen-lean/axiom_audit.log` (SHA-256: `8d97bae75fcb1cd9d3d6beed05a114064ee2f05a408ba5be4d7f5ae59b55a0b8`)
- **External Dependencies:** `0` (`Mathlib` = `0`, `Std` = `0`, pure `Init` only).
- **Kernel & Axiom Audit Receipt:**
  - `lake build` (isolated temp workspace): `RC=0` (`20.36s`, `0` warnings).
  - `lake env leanchecker --fresh PetersenAndDials`: `RC=0` (`57.60s`).
  - `lake env lean VerifyAxioms.lean`: `RC=0` (`0.16s`); all **35/35** public theorems print `does not depend on any axioms` (`0` `Classical.choice`, `0` `propext`, `0` `Quot.sound`, `0` `sorryAx`).

### Theorem Inventory (35 Public Theorems)

1. **Petersen Snark, Deletion-Contraction Chromatic Link, & LP Duality (13):**
   `p10_kg52_edges_and_regular`, `p10_girth_five`, `dcPolyOpt_sound`, `p10_colorings_exact`, `p10_chrom_poly_algebraic_match`, `p10_chrom_eval_witnesses`, `p10_chrom_div_120`, `p10_target_n_mod120_and_impossible`, `p10_six_perfect_matchings_valid_and_cover_twice`, `p10_matching_size_le_five`, `p10_no_three_edge_coloring`, `p10_cochain_peeling_cycle_invariant`, `p10_four_coloring_valid_and_gap`.
2. **Aquarius & Heritage CRT (`unit-dials`, `Sunzi`, `Qin Jiushao`) (7):**
   `aquarius_crt_bijection_12`, `aquarius_crt_ring_hom_12`, `aquarius_psi12_ring_hom`, `aquarius_unify_and_reversible_lift`, `aquarius_junction_nand_nor`, `aquarius_coboundary_telescope`, `unit_dials_sunzi_105_and_qin_20`.
3. **Winding Geometry (`W10`, `W8`, `W9`) (6):**
   `w10_charge_parity_identity`, `w10_odd_degree_never_neutral`, `w10_global_charge_conservation`, `w10_degree3_monopole_spectrum`, `w8_dihedral_d12_relations`, `w9_sign_mirror_p97_counts`.
4. **Sloane `Had.16.3` Minimax, Sylvester Dual, & `kenwu-lab` `PR #27` (9):**
   `had16_3_and_sylvester_orthogonal`, `had16_3_s0_primal_minus_3_7`, `had16_3_s0_dual_certificate_exact`, `had16_3_s0_dual_simplex_lower_bound`, `sylvester_s0_dual_certificate_exact`, `sylvester_s0_dual_simplex_lower_bound`, `had16_3_beats_sylvester_t6`, `tFast_eq_sumAltRunsGe3`, `kenwu_pr27_roller_coaster_n17_witness`.

---

## Part B: Zero-Shared-Code Pure-$\mathbb{Q}$ Verifier & `R5` Controls

- **Script:** `$HOME/Projects/expedition/track-s203-petersen-lean/verify_s203_exact.py` (`1,629` lines, SHA-256: `e850767ed9846704d10471d973b5d106f5a5bae3d1c2b3f697774f3c8f843d7a`)
- **AST Hygiene:** `0` floating-point/complex/banned-dynamic AST nodes (`float_nodes = 0`), `0` `ast.Div` nodes (`div_nodes = 0`), `0` `ast.Pow` nodes (`pow_nodes = 0`), `0` bare `assert` statements (`assert_nodes = 0`), plus strict bool-vs-int (`is_strict_int`, `strict_json_equal`), strict JSON float rejection, comment+string-stripped Lean keyword scan, Lean-Python constant cross-binding, and `STAGE1_REPORT.md` hash/count parity.
- **Verdict File:** `$HOME/Projects/expedition/track-s203-petersen-lean/STAGE1_VERDICT.json` (SHA-256: `eb6ef655ac8e6d721176cec46f9c3af0f3f16ffd96f1b44b264d7856c7109166`, `payload_sha256 = 1c9fa9d6486ef2d1ac390498c9f25ca8f9d31ba030a5d218601abc9bb0018351`).
- **`R5` Adversarial Must-Fail Controls:** `25/25` synthetic corruptions rejected with exact expected error codes (`overall_pass = true` dynamically computed from all 5 `kill_gates`):
  - Graph coloring/matching/dual bounds, `C_5` blossom cut violation & broken cochain cycle, CRT bijection, wrong prime product & composite prime claim, `Had.16.3` L1 & Sylvester column margin dual errors, W10 zero charge & PR27 permutation perturbation, Lean `[propext]` / `[Classical.choice]` / `35x 'dummy'` / duplicate / short axiom logs, AST `2**-1` / `operator.truediv` / `getattr` / `Fraction('0.1')` bypasses, `bool`-as-`int` traps, Lean-Python cross-binding mismatch, and stale `STAGE1_REPORT.md` check.

---

## R1 Audit Closure Ledger (`4/4` HIGH + `9/9` MEDIUM + `6/6` LOW)

- **`S203-H1..H4`:** Closed via Lean deletion-contraction chromatic polynomial soundness over `edgesFromAdj10` (`dcPolyOpt_sound`, `p10_colorings_exact`, `∀ t : Int`), `w9_sign_mirror_p97_counts` `Z/2 x Z/2` orbit formalization (`orbit97_size_and_mem`), strict 1-to-1 ordered `validate_lean_axiom_lines` rejecting `'dummy'`/duplicates + explicit `static_log_pinned` vs `live_lean_kernel_and_pinned_log` stdout modes, and genuine graph-checked 1-cochain cycle peeling + Edmonds `C_5` blossom-cut separation on $P_{10}$ & Blanuša + Lean `p10_cochain_peeling_cycle_invariant`.
- **`S203-M1..M9` & `S203-L1..L6`:** Closed via Sylvester dual `y_sylv` (`-1/3`) in Lean & Python, real matching-cover LP duality in `p10_four_coloring_valid_and_gap`, full nonnegativity & 15-row quantification in `had16_3_s0_dual_simplex_lower_bound`, `unit_dials_sunzi_105_and_qin_20` right-inverse/ring homs/`(4,6)` 12-class CRT, PR #27 all-8-mirror parity + `tFast_eq_sumAltRunsGe3`, dynamic `kill_gates` + `verifier_script_sha256` + `STAGE1_REPORT.md` parity, hardened AST gate, exact-code & valid-primal `25/25` R5 controls, `is_strict_int`/`strict_json_equal`, comment+string-stripped Lean keyword scan + cross-binding, monic `p_whitney[-1] == 1` RRT check, symmetric cubic girth check, `collections.abc`, accurate `S_3`-canonical docstring, and unconditional `axiom_audit.log` check.

---

## Falsification & Scope Boundaries (`N0` / `N1` / `N2` & Law 5)

| Level | Exact Outcome / Criterion | Observed Value / Status |
| :--- | :--- | :--- |
| **`N0` (Null / Baseline)** | Naive chromatic search; Sylvester $H_{16}$ minimax on $S_0$; unseparated matching relaxation | $P(P_{10}, t) = n$ unguided without mod-$120$; Sylvester $H_{16}$ yields `-1/3`; $\chi'_f = 3$ |
| **`N1` (Domain Obstruction / Impossibility)** | Structural impossibility over $\mathbb{Z}$ / integer matchings / sign configurations | $120 \mid P(P_{10}, t)$ vs $n \equiv 96 \pmod{120}$ (**0 integer roots**); $\chi'(P_{10}) = 4 > \chi'_f = 3$ (`129` bt3 nodes); $\chi'(\text{Blanu\v{s}a}) = 4$ (`896` bt3 nodes); `C_5` degree-half vector `5/2 > 2` violated blossom cut vs `1/3` (`5/3 <= 2`); odd-degree charge $\ne 0$ |
| **`N2` (Exact Constructive Dual & Improvement)** | Kernel-verified zero-axiom constructive duality + tighter minimax certificate | **35/35** pure-`Init` Lean `4.36.0` proofs (`0` axioms); primal/dual LP matchings prove $\chi'_f(P_{10}) = 3 < 4 = \chi'$; `Had.16.3` `-3/7 < -1/3` Sylvester (both with exact primal+dual certificates); `PR #27` $n=17$ witness (`tFast = sumAltRunsGe3 = 798783`) |

- **Law 5 Honest Negative Scope Boundaries:**
  1. $P(P_{10}, t) = n$ **impossibility holds over $\mathbb{Z}$ and $\mathbb{Q}$**; by the Intermediate Value Theorem over $\mathbb{R}$, there *is* an irrational real crossing inside `[170621726235105/1099511627776, 85310863117553/549755813888]`.
  2. $\chi'_f(G) = 3$ vs $\chi'(G) = 4$ is a $4/3$ gap specific to Type-2 cubic snarks ($P_{10}$ and Blanuša 1st snark); it does not claim every cubic graph is a snark or fail Vizing's upper bound $\Delta + 1 = 4$.
  3. Non-coprime CRT `(4, 6)` in `Qin Jiushao` yields `12` feasible residue pairs (`a ≡ b (mod 2)`), **not** all `24`.
  4. `Had.16.3` `-3/7` vs Sylvester `-1/3` minimax bounds apply strictly to $S_0 = \{0,1,2,4,8,15\}$ of `16`-row Hadamard matrices.

---

## `Foundation-0` Promotion Map

| Destination Repo | Promotable S203 Artifact / Theorem Group | Rationale |
| :--- | :--- | :--- |
| **`Foundation-0/math0`** | Pure-`Init` `Nat`-pair ring arithmetic, `dcPolyOpt_sound` / `p10_colorings_exact`, `evalHorner_shift_120`, `nat_pigeonhole_noDup`, `W8`/`W9` (`orbit97`)/`W10`, `tFast_eq_sumAltRunsGe3` & `PR #27` witness | Zero-axiom (`[]`) pure-`Init` finite combinatorics & polynomial arithmetic directly reusable without Mathlib |
| **`Foundation-0/quotient-lp-bounds`** | Fractional matching primal/dual `p10_four_coloring_valid_and_gap` ($\chi'_f(P_{10}) = 3 < 4 = \chi'$), `p10_cochain_peeling_cycle_invariant` + `C_5` blossom separation, `Had.16.3` (`-3/7`) vs Sylvester (`-1/3`) primal+dual LP bounds | Exact Farkas primal-dual LP rational certificates over $\mathbb{Q}$ fitting `quotient-lp-bounds` exact LP dual audit |
| **`Foundation-0/bayt-al-hikma`** | `aquarius_crt_bijection_12`, `aquarius_crt_ring_hom_12`, `unit_dials_sunzi_105_and_qin_20` (with `(4,6)` non-coprime case), `Taa` coboundary telescope, and pure-`Init` `Had.16.3` / Sylvester exact certificates | Directly bridges classical heritage CRT (`Sunzi`, `Qin Jiushao`) and exact discrete harmonic/Hadamard operators (`SOP-16`) |
