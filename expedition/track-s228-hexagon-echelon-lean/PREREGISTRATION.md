# Track S228 Preregistration (`EXP-Q113a/b/c/d` + `EXP-Q109b`): `hexagonmath` Exact Rational/$\mathbb{Q}(\sqrt{3})$ Certificates & `Echelon` Pure-`Init` Zero-Axiom Lean `4.36.0`

- **Track:** `S228`
- **Experiment IDs:** `EXP-Q113a/b/c/d` (`hexagonmath` `2611.00174v1/175v1`, `Smith = 18/5, 7/2, 16/5, 3/1, 27/10`) + `EXP-Q109b` (`evolving-machines-lab/echelon-lean` pure-`Init`, `Smith = 693/100`)
- **Status:** `LOCKED_BEFORE_EXECUTION`
- **Execution Regime:** Strictly **CPU-only** (`0` GPU/CUDA, `0` PyTorch/weights, `0` Claude, `0` floats in verifier AST)
- **Workspace:** `$HOME/Projects/expedition/track-s228-hexagon-echelon-lean/`
- **Methodology Laws:** Laws 1–5 (`⧅` constructive steelman vs `⧇` structural obstructions), Pure-`Init` Lean `4.36.0` (`0` Mathlib, `0` Std, `0` `Classical.choice`, `0` `propext`, `0` `Quot.sound`, `0` `sorryAx`), Pure-$\mathbb{Z}/\mathbb{Q}$ `int`/`fractions.Fraction` exact arithmetic, `24` R5 must-fail negative controls, `aletheia mutate` `100%` kill rate, `3x -I` bit-identical parity, `audit-check --lean-audit --allow-project-import HexagonEchelonPureInit --safety-scan PASS`.

## 1. Scientific Scope & Explicit Obstructions (`⧅` vs `⧇`)

1. **`hexagonmath.org/2611.00174v1` & `2611.00175v1` Exact Rational & $\mathbb{Q}(\sqrt{3})$ Certificates (`EXP-Q113a/b/c/d`):**
   - **Eighth-Turn $R$ Symmetry (`174v1` Sec. 8) & $\mathbb{Z}[\sqrt{3}]$ Exact Ring Arithmetic (`175v1`, `continuum` `PT-13`):**
     - Exact orthogonal cyclotomic eighth-turn matrix $R_8 \in \mathbb{Z}^{4\times 4}$ (`R_8^4 = -I_4`, `R_8^8 = I_4`, `R_8^T R_8 = I_4`, universal inner-product and norm preservation for all $u, v \in \mathbb{Z}^4$) and scaled $\mathbb{Z}[\sqrt{2}]$ 2D rotation $(2 R_{\pi/4})^4 = -16 I_2$, $(2 R_{\pi/4})^8 = 256 I_2$.
     - Exact $\mathbb{Z}[\sqrt{3}]$ quadratic ring with universal norm multiplicativity $N(u \cdot v) = N(u) N(v)$, certifying the exact `2611.00175v1` Hagedorn root $y_H = 2 - \sqrt{3}$, $x_H = y_H^2 = 7 - 4\sqrt{3}$, $N(y_H) = 1$, $x_H (7 + 4\sqrt{3}) = 1$, and cleared-denominator single-letter partition identity $2 y_H^2 (3 - y_H) = (1 - y_H)^3$ (`z(x_H) = z_B(x_H) + z_F(x_H) = 1`).
     - Exact `continuum` `PT-13` / `175v1` Schur-complement quadratic completion $m_2^2(m_2^2 u_2^2 + 2\kappa u_1^2 u_2 + \tilde{b} u_1^4) = (m_2^2 u_2 + \kappa u_1^2)^2 + (m_2^2 \tilde{b} - \kappa^2) u_1^4$ and universal operator-ordering scheme invariance of $A_2 Q_4 + 4 c_3^2$.
     - Exact pure-$\mathbb{Q}$ certified enclosure of `174v1` Appendix G Table 4 Row 8 $I(0) = 4 - 3\ln 3 + 4\ln 2 > 3476/1000$ via exact hyperbolic-series lower/upper geometric-tail bounds ($L_2 = 53056/76545$, $U_3 = 25337363/23063040$, $I_0 \ge 19484529637/5604318720 > 3476/1000$) plus universal hexagonal $A_2$ Eisenstein lattice norm identity $4(m^2 + mn + n^2) = (2m+n)^2 + 3n^2 \ge 0$ and shell counts (`6, 6, 6, 12`).
   - **Cutoff Counterterm Exact Cancellation (`175v1` Sec. 9 `U-4`):**
     - Universal cleared-denominator cancellation of the $-\frac{4}{3} h_2^{\mathrm{Coul}}$ mode-cutoff counterterm and multiplicative kernel identity $(1 + \frac{4}{3}g^2)(1 - \frac{4}{3}g^2) = 1 - \frac{16}{9}g^4$.
     - Universal discrete UV shell telescoping sum $3(J+1) S(J) = 4 J$ (`J >= 1`): adding $-\frac{4}{3}$ reduces the error to exact $O(1/J)$ residual $-4/(3(J+1))$, whereas omitting $-\frac{4}{3}$ leaves a strictly positive persistent $O(1)$ residual $\ge 2/3$ for every $J \ge 1$ (`Aletheia` R5 gate; explicit Law-5 boundary rejecting Al-Farisi $n=4/3$ numerology and restricting `Had16` comparison strictly to abstract `[P_J, Sym] != 0` truncation symmetry defect).
   - **Delsarte / Mellin LP Positivity Certificates (`U-2`, `quotient-lp-bounds` & `Moissanite-Labs` `V120`/`V720`):**
     - End-to-end zero-axiom degree-2 Delsarte LP theorem from scratch: universal Lagrange-sum-of-squares PSD proof of $P_1^{(d)}$ and $P_2^{(d)}$ in arbitrary dimension `d : Nat`, proving sharp cross-polytope ceiling $N \le 2 d$.
     - Exact pure-$\mathbb{Z}[t]$ Odlyzko-Sloane / Delsarte degree-6 certificate for $E_8$ ($d=8, s=\frac{1}{2}$): strictly positive Gegenbauer weights `[462, 3696, 1650, 3432, 1463, 1320, 55]` certifying exact sharp kissing bound $110880 / 462 = 240$.
     - Exact pure-$\mathbb{Z}[t]$ degree-12 Chebyshev-2 ($U_k(t) = (k+1) P_k^{(4)}(t)$) Delsarte certificate on $S^3$ ($d=4$) for $s = \frac{17}{21} > \frac{1+\sqrt{5}}{4}$ ($47^2 = 2209 > 2205 = 5 \cdot 21^2$): all 13 weights `[217, 430, 583, 694, 724, 700, 602, 478, 339, 214, 116, 50, 21] > 0`, certifying $N \le \lfloor 28800/217 \rfloor = 132 < 720$ (exact separation obstruction proving `V720` cannot fit inside the `V120` 600-cell inner-product cap $\frac{17}{21}$!).
   - **Gauss-Sum / Quadratic-Residue Norm & Paley-Conference Orthogonality (`U-5` `Cor. D.2`, `ramanujan`, `LAMQ PR#16`):**
     - Exact finite-prime Legendre character balance, multiplicativity, skew-symmetry, and Jacobsthal autocorrelation $\sum_{x=0}^{p-1} \chi_p(x)\chi_p(x+h) = (p-1)\delta_{h,0} - (1-\delta_{h,0})$ (integer cyclotomic norm $|\tau(\chi_p)|^2 = p$) for BOTH $p = 7$ and $p = 11$.
     - Exact skew-symmetric Paley conference orthogonality $C_7^\top C_7 = 7 I_8$, $H_8^\top H_8 = 8 I_8$, $C_{11}^\top C_{11} = 11 I_{12}$, $H_{12}^\top H_{12} = 12 I_{12}$, plus universal Kronecker-product orthogonality (`(A \otimes B)^T (A \otimes B) = (c * d) I_{mn}` enabling `12 x 16 = 192` width in `LAMQ PR#16`).
2. **`evolving-machines-lab/echelon-lean` Pure-`Init` Zero-Axiom Reconstruction (`EXP-Q109b`, Smith `693/100`):**
   - Universal entrywise pure-`Init` port of `FastMuon.HeadTail` (`tail_perp`, `gram_split`, `frob_tail`, `frob_self_nonneg`, `align`) over $\mathbb{Z}$ for arbitrary `s, r, l : Nat` with zero Mathlib and zero `funext`/`Quot.sound`.
   - Universal pure-`Init` port of `FastMuon.Cost` (`htCost s l r <= 48 * s * l * r`, `20 * s^2 * l <= nsCost s l 5`, `5 * s * htCost <= 12 * r * nsCost_5`, unbounded speedup `3 * K * r <= s -> K * htCost <= nsCost_5`, plus `4096x4096 r=16` and `4096x16384 r=32`).
   - Exact zero-axiom fraction-free Bareiss & row-echelon elimination over $\mathbb{Z}$: universal solution-set equivalence (`Ax = b <-> (E A) x = E b`) for row-swap, nonzero row-scale, elementary row addition, and Bareiss pivot elimination; exact `3x3` determinant laws and Bareiss-Dodgson exact division identity `a00 * det3 A = B11 * B22 - B12 * B21`; constructive `Nat` step-count upper bound `bareissOpsSum m n r <= 3 * m * n * r`; universal `3x3` adjugate singularity theorem `(exists v != 0, A v = 0) -> det3 A = 0` plus explicit rank-2 singular witness (`det = 0`, `v = (1, -2, 1) != 0`, `A v = 0`).
3. **Historical-Corpus Interposition (`SOP-16`, `OWN_TERMS_FIRST`, `S90` Bridge):**
   - Exact Al-Samaw'al (*al-Bāhir*) coefficient-table polynomial homomorphism & universal Ruffini synthetic tabular division `polyEval p x = (x - r) * polyEval (ruffiniQuot p r) x + polyEval p r` plus pyramidal sum-of-squares `6 * sumSq n = n * (n + 1) * (2 * n + 1)` and upper-triangular `3x3` back-substitution uniqueness.
   - Exact Al-Kāshī Horner-table evaluation equivalence & cubic Banach/Newton-Schulz polish factorization `2 d^3 - (3 d^2 u - u^3) = (d - u)^2 (2 d + u)` proving `p(x) <= 1` on `[0, 2]` and exact 1-step contraction $\beta = \sqrt{2} \to 1/\sqrt{2} \le 1$ (`S90` $\leftrightarrow$ `Echelon` `Polish.lean`).

## 2. Verification Scope (`gate_verification_scope`) & Execution Modes

- **In-Script Gates (`verify_s228_exact.py --check` / `--write` / `--test`):**
  1. `PREREGISTRATION.md` SHA-256 lock verification & strict JSON schema check (`loads_strict_json`, strict `type(a) is type(b)`).
  2. Python AST & host hygiene check (`0` float constants, `0` `/` Div nodes, `0` `**` Pow nodes, `0` bare `assert`, `0` banned imports/calls/reflection, `0` `AnnAssign`/`NamedExpr`, `0` CRLF, `0` `unix_home_path` leaks).
  3. Static Lean `4.36.0` audit: stateful comment/string/char lexer, zero `import` in main module, zero banned tokens, `tomllib` `lakefile.toml` & `lake-manifest.json` (`packages = []`) validation, cross-bound constants check, `24/24` theorem list & `VerifyAxioms.lean` match, pinned `axiom_audit.log` zero-axiom verification.
  4. Live Lean `4.36.0` kernel execution (`--live-lean`, default on `--write` and `--check`; `--static-lean` for unit/mutation tests): copies sources into an isolated tempdir, runs `lake build`, `lake env leanchecker --fresh HexagonEchelonPureInit`, and `lake env lean VerifyAxioms.lean` (`RC=0`, exact stdout parity with `axiom_audit.log`), leaving zero `.lake` in workspace.
  5. Independent zero-shared-code pure-$\mathbb{Z}/\mathbb{Q}$ Python oracle across Family 1, Family 2, Family 3, and `24/24` R5 must-fail negative controls.
  6. Mode-conditional `STAGE1_VERDICT.json` and `STAGE1_REPORT.md` exact deterministic parity (`--check` fails closed on any drift).
- **External CLI Gates (executed outside `--write`/`--check`):**
  1. `3x` isolated `python3 -I -B verify_s228_exact.py --check` bit-identical `STAGE1_VERDICT.json` & stdout SHA-256 parity.
  2. `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate verify_s228_exact.py --test-cmd "python3 -I -B {target} --test" --max-mutants 0` achieving `100.0%` kill rate (`0` survived, `0` skipped).
  3. `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s228-hexagon-echelon-lean --lean-audit --allow-project-import HexagonEchelonPureInit --safety-scan --include-host-hygiene` returning `PASS` (`0` findings).

## 3. Kill Gates (`KG-1..KG-4`)

- **`KG-1 (Pure-Init Lean 4.36.0 Zero-Axiom Kernel 24/24):`** All `24/24` public theorems in `HexagonEchelonPureInit.lean` compile under `leanprover/lean4:v4.36.0` with `packages = []`, zero `import`, zero banned tokens, `leanchecker --fresh` `RC=0`, `VerifyAxioms.lean` `RC=0`, and `#print axioms` strictly `[]`.
- **`KG-2 (HexagonMath 2611.00174v1/175v1 Exact Rational & Q(sqrt(3)) Oracle):`** Eighth-turn $R_8^4=-I, R_8^8=I$, $\mathbb{Z}[\sqrt{3}]$ Hagedorn $z(x_H)=1$, `PT-13` Schur scheme invariance, App. G Row 8 $I(0) > 3476/1000$, $-\frac{4}{3}$ cutoff counterterm exact cancellation vs $O(1)$ omission residual, Delsarte LP bounds (`2d`, $E_8 \le 240$, $S^3$ $s=17/21 \implies N \le 132 < 720$), and $p \in \{7, 11\}$ Gauss-sum/Paley orthogonality + Kronecker `192` width verified.
- **`KG-3 (Echelon Pure-Init HeadTail, Cost, & Bareiss Row-Echelon Oracle):`** Universal `HeadTail` `tail_perp`, `gram_split`, `frob_tail`, `align`, exact `FastMuon.Cost` `O(slr)` & `NS-5` speedup (`1000x`, `400x`), row-swap/scale/elim/Bareiss solution-set & determinant invariants, constructive `<= 3mnr` op bound, and rank-2 singular nullspace obstruction verified.
- **`KG-4 (SOP-16 Heritage, Pure-Q AST, R5 24/24 & External CLI Discipline):`** Al-Samaw'al polynomial table & Ruffini division, pyramidal sum + upper-triangular back-substitution, Al-Kāshī Horner table & cubic polish contraction, `0` AST float/div/pow/assert/banned imports/leaks, `24/24` R5 killed, `100%` `aletheia mutate` kill, `3x -I` bit-identical parity, and `audit-check` `PASS`.

## 4. Machine-Readable Locked Configuration

```json
{
  "echelon_spec": {
    "cost_4096_16_factor": 1000,
    "cost_4096_16384_32_factor": 400,
    "cost_ht_const": 48,
    "cost_ns5_const": 20,
    "bareiss_op_const": 3,
    "singular_matrix_rows": [
      [2, 4, 6],
      [1, 3, 5],
      [3, 7, 11]
    ],
    "singular_nullspace_vec": [1, -2, 1]
  },
  "execution_mode": "cpu_only_pure_q_and_pure_init_lean436",
  "expected_r5_controls": 24,
  "experiment": "EXP-Q113a/b/c/d+EXP-Q109b",
  "heritage_spec": {
    "kashi_polish_scale": 2,
    "samawal_pyramidal_n": 10,
    "samawal_pyramidal_sum_sq": 385
  },
  "hexagon_spec": {
    "app_g_row8_target_den": 1000,
    "app_g_row8_target_num": 3476,
    "app_g_row8_l2_den": 76545,
    "app_g_row8_l2_num": 53056,
    "app_g_row8_u3_den": 23063040,
    "app_g_row8_u3_num": 25337363,
    "cutoff_counterterm_den": 3,
    "cutoff_counterterm_num": -4,
    "delsarte_e8_bound": 240,
    "delsarte_e8_c0": 462,
    "delsarte_e8_f1": 110880,
    "delsarte_s3_v120_c0": 217,
    "delsarte_s3_v120_f1": 28800,
    "delsarte_s3_v120_floor": 132,
    "delsarte_s3_v120_s_den": 21,
    "delsarte_s3_v120_s_num": 17,
    "delsarte_s3_v720_card": 720,
    "hagedorn_x_a": 7,
    "hagedorn_x_b": -4,
    "hagedorn_y_a": 2,
    "hagedorn_y_b": -1,
    "paley_p11": 11,
    "paley_p7": 7,
    "paley_kronecker_width": 192
  },
  "kill_gates": {
    "kg1_lean_zero_axioms_24_of_24": "All 24 public theorems compile under leanprover/lean4:v4.36.0 with packages=[], pass leanchecker --fresh RC=0, and print 0 axioms in VerifyAxioms.lean",
    "kg2_hexagon_rational_qsqrt3_delsarte_paley": "Eighth-turn R^4=-I/R^8=I, Z[sqrt(3)] Hagedorn z(x_H)=1, PT-13 Schur invariance, App. G Row 8 > 3476/1000, -4/3 cutoff counterterm cancellation vs O(1) omission residual, Delsarte 2d/E8=240/S3<=132<720, and p=7,11 Gauss-sum/Paley orthogonality verified",
    "kg3_echelon_headtail_cost_bareiss_exact": "Universal HeadTail tail_perp/gram_split/frob_tail/align, FastMuon.Cost O(slr) & speedup, row-swap/scale/elim/Bareiss solution & det invariants, <=3mnr op bound, and rank-2 singular nullspace obstruction verified",
    "kg4_heritage_ast_r5_24_mutate_parity_audit": "Al-Samawal poly table/Ruffini/pyramidal sum, Al-Kashi Horner/cubic polish contraction, 0 AST float/div/pow/assert/leaks, 24/24 R5 killed, 100% mutate, 3x -I parity, and audit-check PASS"
  },
  "lean_spec": {
    "allow_packages": [],
    "cross_bound_constants": {
      "appGRow8TargetDen": 1000,
      "appGRow8TargetNum": 3476,
      "bareissOpConst": 3,
      "costHtConst": 48,
      "costNs5Const": 20,
      "cutoffCountertermDen": 3,
      "cutoffCountertermNum": -4,
      "delsarteE8Bound": 240,
      "delsarteS3V120Floor": 132,
      "delsarteS3V120SDen": 21,
      "delsarteS3V120SNum": 17,
      "delsarteS3V720Card": 720,
      "expectedTheoremCount": 24,
      "hagedornXA": 7,
      "hagedornXB": -4,
      "hagedornYA": 2,
      "hagedornYB": -1,
      "paleyP11": 11,
      "paleyP7": 7
    },
    "expected_theorem_count": 24,
    "forbidden_axioms": [
      "Classical.choice",
      "propext",
      "Quot.sound",
      "sorryAx",
      "Lean.ofReduceBool",
      "Lean.ofReduceNat",
      "Lean.trustCompiler"
    ],
    "module": "HexagonEchelonPureInit",
    "theorem_names": [
      "eighth_turn_r4_neg_id_and_r8_id",
      "eighth_turn_preserves_inner_product_and_norm",
      "zsqrt3_ring_norm_multiplicative_and_hagedorn_unit",
      "hawking_page_hagedorn_single_letter_exact",
      "pt13_schur_elimination_and_scheme_invariance",
      "app_g_table4_row8_and_hex_shell_bounds",
      "cutoff_counterterm_four_thirds_exact_cancellation",
      "cutoff_discrete_uv_sum_telescoping_and_omission_obstruction",
      "delsarte_zonal_p2_psd_and_cross_polytope_bound",
      "delsarte_e8_and_s3_v120_rational_certificates",
      "gauss_sum_legendre_orthogonality_p7_and_p11",
      "paley_conference_orthogonality_p7_p11_and_kronecker",
      "echelon_headtail_tail_perp_universal",
      "echelon_headtail_gram_split_universal",
      "echelon_headtail_frob_tail_and_align_universal",
      "echelon_cost_ht_le_and_ns5_speedup_universal",
      "echelon_row_swap_preserves_solutions_and_det",
      "echelon_row_scale_preserves_solutions_and_det",
      "echelon_row_elim_and_bareiss_condensation_exact",
      "echelon_bareiss_op_count_mnr_bound",
      "echelon_rank_deficiency_and_adjugate_singularity",
      "samawal_poly_table_algebra_and_ruffini_division",
      "kashi_horner_table_and_cubic_polish_contraction",
      "samawal_pyramidal_sum_and_triangular_backsub_unique"
    ],
    "toolchain": "leanprover/lean4:v4.36.0",
    "verify_module": "VerifyAxioms"
  },
  "r5_control_names": [
    "r5_eighth_turn_wrong_r4_sign",
    "r5_eighth_turn_non_orthogonal_perturbation",
    "r5_zsqrt3_wrong_hagedorn_root",
    "r5_pt13_schur_scheme_tamper",
    "r5_app_g_row8_overclaimed_bound",
    "r5_hex_lattice_wrong_norm_sign",
    "r5_cutoff_omit_four_thirds_counterterm",
    "r5_cutoff_wrong_counterterm_coeff",
    "r5_delsarte_negative_gegenbauer_coeff",
    "r5_delsarte_e8_exceed_240_claim",
    "r5_delsarte_v720_claimed_at_v120_angle",
    "r5_gauss_sum_corrupted_legendre_symbol",
    "r5_paley_p11_broken_orthogonality",
    "r5_echelon_non_orthonormal_u_gram_split",
    "r5_echelon_cost_invalid_rank_exceeds_s",
    "r5_echelon_row_scale_zero_multiplier",
    "r5_echelon_bareiss_wrong_pivot_divisor",
    "r5_echelon_singular_matrix_claimed_invertible",
    "r5_samawal_bad_ruffini_quotient",
    "r5_kashi_cubic_polish_overshoot_domain",
    "r5_lean_forbidden_axiom_classical_choice",
    "r5_lean_forbidden_sorry_token",
    "r5_lean_theorem_count_tamper",
    "r5_law5_al_farisi_numerology_smuggle"
  ],
  "schema": "aletheia.prereg.w27.s228_hexagon_echelon_lean.v1",
  "smith_priority_q": {
    "exp_q109b_echelon": "693/100",
    "exp_q113a_app_g": "18/5",
    "exp_q113b_delsarte": "7/2",
    "exp_q113c_hawking_qsqrt3": "16/5",
    "exp_q113d_cutoff_counterterm": "3/1",
    "exp_q113e_gauss_paley": "27/10"
  },
  "track": "S228"
}
```
