# Clean-Room Pure-`Init` Lean `4.36.0` Proof Sprint Receipt (`astra-lean-sprint`)

- **Date (UTC):** `2026-12-06 02:21Z`
- **Worker / Assignment:** `astra-lean-sprint` (`#6922`, `BRIEF_astra_lean_openmath_sprint.md`)
- **Package Directory:** `$HOME/Projects/expedition/studies/astra_lean_sprint_dec05/`
- **Toolchain & Lake Purity:** `leanprover/lean4:v4.36.0`, `lake-manifest.json` `"packages": []` (`0` Mathlib, `0` external deps, `0` `import` lines in proof modules, `0` `Float`, `0` `.lake/` residue in package dir)
- **Spend & Guardrails (`H4` / `K-06`):** **`$0.00`** live Meta/Mistral/Modal/WC API spend (`0` Claude models, `0` `gpt-*-luna`, `0` external pushes/PRs, `0` copyrighted code copied, `PYTHONDONTWRITEBYTECODE=1`, `PYCACHE=0`, `0` `/home/<user>` literals)

---

## 1. Executive Verification Summary

| Metric | Verified Result | Oracle / Command |
|---|---|---|
| **Total Proved Theorems** | **`703`** (`259` L1 + `277` L2 + `167` L3) | `check_sprint_strict.py` + `VerifyAxioms.lean` (`703` `#print axioms` lines) |
| **AST-Locked Target Theorems (`daVinci-Prover`)** | **`78 / 78`** (`25` L1 + `40` L2 + `13` L3), **`0` signature drift** | `LOCKED_SIGNATURES.json` (`sha256:c14edbbc...`) verified verbatim |
| **Axiom Footprint (`#print axioms`)** | **`[]` (literal empty)** across **`703 / 703`** theorems (`0` `Classical.choice`, `0` `propext`, `0` `Quot.sound`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`) | `lake env lean VerifyAxioms.lean` (`RC=0`, `0 B` stderr, `703/703` `does not depend on any axioms`) |
| **`lake build` (isolated temp copy, sequential `LEAN_NUM_THREADS=1`)** | **`RC=0`**, **`0` errors**, **`0` warnings** | `lake build ProbFormerShift`, `OpenMathLifts`, `WeightSpaceHolonomy`, `VerifyAxioms` |
| **`leanchecker --fresh` (independent kernel replay)** | **`RC=0` on all `4 / 4` modules** (`ProbFormerShift: 0`, `OpenMathLifts: 0`, `WeightSpaceHolonomy: 0`, `VerifyAxioms: 0`) | `lake env leanchecker --fresh <Module>` inside isolated temp build |
| **Anti-Vacuity Sanity Audits (`swe-2-flash-medium` RO)** | **`3 / 3` `PASS`** (`0` vacuous, `0` forbidden tokens across `25` L1 + `40` L2 + `13` L3 locked theorems) | `flash_check_L{1,2,3}.log` |
| **Aletheia Safety & Host Hygiene Scan** | **`10 / 10` `PASS`** (`0` secrets, `0` `/home/<user>` leaks, `0` CRLF, `0` symlinks, `0` bare `assert`s, `PYCACHE=0`) | `aletheia audit-check <FILE> --safety-scan --include-host-hygiene --strict-ancestors` |
| **`3x -I` Verifier Script Parity** | **`PASS`** (`-I -B`, `-I -O -B`, `-I -B -W error`) | `check_sprint_strict.py --help` + full `check_sprint_strict.py --json` (`RC=0`) |

> **Honest Static `--lean-audit` Scope Disclosure:** Both `local macro` declarations (`constructor` shadow and `finproof`) were removed from `WeightSpaceHolonomy.lean` prior to final `lake build` and `leanchecker --fresh` verification. Under `aletheia audit-check --lean-audit`, `OpenMathLifts.lean`, `VerifyAxioms.lean`, `lakefile.toml`, `lake-manifest.json`, and `lean-toolchain` pass with **`0` findings**, while `ProbFormerShift.lean` (`1` finding: `local infix:50 " ≐ " => RatEq`, locked verbatim in `LOCKED_SIGNATURES.json`) and `WeightSpaceHolonomy.lean` (`7` findings: `local infix` matrix/rational operator notations `⬝`, `⬝ᶻ`, `+ₘ`, `-ₘ`, `≈ₘ`, `≈ᵣ`, `≈ᶻ`) trigger `LEAN4_META_SYNTAX_ESCAPE` strictly for local infix sugar (`0` `macro`, `0` `syntax`, `0` `elab`, `0` `sorry`, `0` `axiom`, `0` `native_decide`, `0` `unsafe`).

---

## 2. Complete Locked Theorem Catalog (`78 / 78` Targets + `703 / 703` Full Kernel Manifest)

All `703` theorems (every locked target + every supporting lemma) are enumerated 1-to-1 in order in `$HOME/Projects/expedition/studies/astra_lean_sprint_dec05/VerifyAxioms.lean` (`719` lines, `703` `#print axioms` lines), and every single one printed `does not depend on any axioms` (`[]`).

### Target L1 — `ProbFormerShift.lean` (`3,142` L · `259` total theorems · `25` locked · `[]` axioms)
- **Law-4 Tag & Attribution:** `N1` candidate clean-room formalization of the shift-invariance obstruction & exact centered + `Q/K`-factorized repair for `ProbFormer` (`arXiv:2612.05810v1`, `Eq.(33)`) identified in `NANOCAST_PROBFORMER_REPORT.md` §3.2 (`N0` constructive `ZPair`/`RatQ`/`finSum` arithmetic kernel).
- **25 Locked Theorems (`ProbFormerShift.*` — all `[]` axioms, `0` drift):**
  1. `ProbFormerShift.int_roundtrip` — Grothendieck `ZPair` <-> `Int` roundtrip
  2. `ProbFormerShift.pair_roundtrip` — `ZEq (ZPair.ofInt x.toInt) x`
  3. `ProbFormerShift.pair_exact` — `ZEq x y ↔ x.toInt = y.toInt`
  4. `ProbFormerShift.unnorm_scale` — unnormalized second moment scales by `sq s` under `e_j -> s * e_j`
  5. `ProbFormerShift.unnorm_double_counterexample` — explicit `s = 2` distortion (`1 -> 4`, `4 ≠ 1`)
  6. `ProbFormerShift.softmax_scale` — normalized softmax exact invariance under uniform positive logit scaling `s > 0`
  7. `ProbFormerShift.softmax_partition` — exact partition of unity `total (softmax e) ≐ 1` for all `Pos e` on `Fin (n+1)`
  8. `ProbFormerShift.uA_mass_identity` — exact algebraic decomposition `total (uA a uS) ≐ Σ_j a_j^2 ((1 - a_j)^2 + Σ_{k ≠ j} a_k^2) uS_j`
  9. `ProbFormerShift.uA_mass_nonneg` — `0 ≤ total (uA a uS)` for `NN uS`
  10. `ProbFormerShift.uA_mass_pos` — strict positivity `0 < total (uA a uS)` whenever `∃ j, 0 < a_j < 1 ∧ 0 < uS_j`
  11. `ProbFormerShift.eq33_shift` — exact quadratic value-shift distortion `eq33Var(v + c) ≐ eq33Var(v) + 2c Σ uA_j v_j + c^2 Σ uA_j`
  12. `ProbFormerShift.eq33_second_diff` — exact second-difference curvature `eq33Var(v+c) + eq33Var(v-c) - 2 eq33Var(v) ≐ 2 c^2 Σ uA_j`
  13. `ProbFormerShift.eq33_obstruction` — general shift-invariance impossibility for all `c ≠ 0` when `0 < total (uA a uS)`
  14. `ProbFormerShift.constant_ten_counterexample` — concrete `n=2` constant-value witness: `eq33Var = 25 > 0` vs `repairedVar = 0`
  15. `ProbFormerShift.nonconstant_ratio_counterexample` — concrete non-constant shifted witness (`(0,2) -> (2,4)`): fixed denominator `R = 1/2`, ratio distortion `E/R : 1 -> 5`
  16. `ProbFormerShift.covariance_recovery` — exact off-diagonal softmax covariance recovery `repairedVar = eq33Var + Σ_{j ≠ m} covA_{jm} v_j v_m`
  17. `ProbFormerShift.covariance_row_zero` — exact row-sum cancellation `Σ_m covA_{jm} ≐ 0` under `UnitMass a`
  18. `ProbFormerShift.centered_three_sums` — exact `O(1)`-accumulator expansion `Σ w_j (v_j - m)^2 = Σ w_j v_j^2 - 2m Σ w_j v_j + m^2 Σ w_j`
  19. `ProbFormerShift.repaired_value_shift` — exact uniform value-shift invariance of `repairedVar` for all `UnitMass a`, `v`, `c`
  20. `ProbFormerShift.repaired_both_shifts` — joint invariance under simultaneous uniform logit-scale shift `s > 0` and value shift `c`
  21. `ProbFormerShift.repaired_nonneg` — `0 ≤ repairedVar` for `NN uS`, `NN uV`
  22. `ProbFormerShift.repaired_zero_iff` — exact zero-variance iff constant values `repairedVar(uV=0) ≐ 0 ↔ Constant v` on strictly positive support
  23. `ProbFormerShift.varQ_both_shifts` — `Q/K`-factorized shared-query variance invariance under BOTH value shifts `c` and per-feature key shifts `b`
  24. `ProbFormerShift.varQ_nonneg` — `0 ≤ varQ` for `NN uQ`
  25. `ProbFormerShift.varQ_constant_zero` — `varQ ≐ 0` on constant values

### Target L2 — `OpenMathLifts.lean` (`4,404` L · `277` total theorems · `40` locked · `[]` axioms)
- **Law-4 Tag & Attribution:** `N0` clean-room Pure-`Init` Lean `4.36.0` independent formalizations (`0` lines copied from `license: null` `open-math-results`) of four published mathematical targets:
  - **Family A (`12` locked — Forbes–Shpilka–Tzameret–Wigderson, `arXiv:1606.05050` §7 Item 4):**
    `OpenMathLifts.A.ncC_zero`, `ncC_one`, `incompatible`, `ncD_zero`, `ncD_collapse`, `trace_cycle`, `trace_discrepancy`, `shifts_linear`, `shift_left_inverse`, `shift_failure`, `weave_split`, `split_weave`.
    *(Universal degree-3 determinant-free `ncIPS_LIN` refutation of `{XY - I, YX - 2I}` over every unital ring `R`, generalized `M^2 - M` collapse, commutative `n x n` trace discrepancy `n * 1_R`, and infinite-dimensional `V ≅ V ⊕ V` shift-operator separation from Soltys–Cook inversion.)*
  - **Family B (`6` locked — Friesen–Hamed–Lee–Theis, `arXiv:1208.2920` §5 Q2):**
    `OpenMathLifts.B.consecutive`, `entry_range`, `diagonal`, `fooling`, `factorization`, `quadratic`.
    *(Universal `∀ m ≥ 1` `{-1, 0, 1}` circulant fooling-set matrix of size `n = 2m(2m+1)` with explicit `n × 4m` by `4m × n` integer factorization `L * R = M`, proving `4n = (4m)^2 + 2(4m)` constructively over `Int` with `[]` axioms.)*
  - **Family C (`10` locked — Zabolotskii 2020 conjecture on OEIS `A061313` / `A007305` / `A007306`):**
    `OpenMathLifts.C.a_one`, `a_even`, `a_odd`, `sb_root`, `sb_children`, `unimodular`, `canonical`, `eval_exact`, `zabolotskii`, `boundary`.
    *(Universal `∀ n ≥ 2` `SL_2(Z)` Stern–Brocot unimodularity, canonical Hirzebruch negative continued fraction literal numerator/denominator evaluation equality, exact sum identity `hirzSum (hirzCF n) = a061313 n + 2`, plus explicit `n = 1` boundary exception `1 ≠ 2`.)*
  - **Family D (`12` locked — Sloan–Szörényi–Turán, `ECCC TR05-023` / *SIDMA* 2008):**
    `OpenMathLifts.D.min_even`, `min_odd`, `chord`, `chord_eq`, `star_lower`, `star_eq`, `circ_loopless`, `circ_asymm`, `circ_total`, `circ_degrees`, `circ_admissible`, `circ_attains`.
    *(Universal `∀ r ≥ 2` discrete-convexity chord inequality & iff contact characterization, star-tournament minimal-volume lower bound & balanced-degree iff characterization, and explicit almost-regular circulant tournament attaining `scaledVmin r`.)*

### Target L3 — `WeightSpaceHolonomy.lean` (`2,309` L · `167` total theorems · `13` locked · `[]` axioms)
- **Law-4 Tag & Attribution:** `N1` candidate clean-room Pure-`Init` weight-space compilation, rank-`r` orthogonal LoRA surgery, low-bit quantized intertwiner commutation, and quantized bottleneck holonomy extensions building conceptually on `hbri-platos-key` (`HBRIIntertwiner.lean`, `Apache-2.0`).
- **13 Locked Theorems (`WeightSpaceHolonomy.*` — all `[]` axioms, `0` drift):**
  1. `WeightSpaceHolonomy.affine_eval` — affine intertwiner forward soundness `T(Wx + b) ≈ W'(Sx) + b'`
  2. `WeightSpaceHolonomy.affine_comp` — two-layer affine intertwiner composition closure
  3. `WeightSpaceHolonomy.affine_chain` — arbitrary-depth dimension-changing `Chain` compiled square + `run` commutation induction
  4. `WeightSpaceHolonomy.edit_iff` — edited affine layer intertwines iff the weight/bias patch `(e.W, e.b)` intertwines
  5. `WeightSpaceHolonomy.lora_span` — `A U ≈ 0` implies `(B A) U ≈ 0` and exact zero interference `(W + B A) x ≈ W x` for all `x ≈ U c`
  6. `WeightSpaceHolonomy.lora_left_inverse` — left-invertible `B` (`L B ≈ I_r`) gives necessity & sufficiency `(B A) U ≈ 0 ↔ A U ≈ 0`
  7. `WeightSpaceHolonomy.projector_compile` — projector compiler `A (I - P)` (`P U ≈ U`) unconditionally annihilates `U` and preserves restricted intertwiners on `U`
  8. `WeightSpaceHolonomy.multitask` — multi-task mutually orthogonal variable-width/variable-rank LoRA non-interference `(Σ_j B_j A_j U_jᵀ) U_i ≈ B_i A_i`
  9. `WeightSpaceHolonomy.residual_iff` — cohomological quantized commutation iff theorem: `defect ≈ E' S - T E` and `T D ≈ D' S ↔ T E ≈ E' S`
  10. `WeightSpaceHolonomy.integer_scale` — integer-equivariant matched-scale zero-defect commutation + scale-invariant quantized LoRA non-interference
  11. `WeightSpaceHolonomy.frobenius_bound` — isometric squared-Frobenius quantized commutation defect bound `frobSq (defect) ≤ 2 frobSq E + 2 frobSq E'` (via `2x^2+2y^2-(x-y)^2=(x+y)^2` & trace invariance, `0` square roots)
  12. `WeightSpaceHolonomy.bottleneck` — scale-invariant quantized bottleneck holonomy `normSq ((D (s q) - I) v) ≈ normSq v > 0` for all `v ≠ 0` with `q v ≈ 0`
  13. `WeightSpaceHolonomy.witness4` — concrete signed 4-bit (`[-8, 7]`) witness certifying `14` `Grid4` matrices, `UᵀV = 0`, `UᵀU = VᵀV = 2I₂`, `dequant(delta) U = 0`, `frobSq(dequant(delta) V) = 25/4 > 0`, exact edited quantized commutation, rank-2 hub product `I₂`, and bottleneck holonomy `10 > 0`

---

## 3. Devin CLI Usage Breakdown (`$0.00` Live API Spend, `0` Claude `H4`)

All Devin runs executed strictly via `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli devin --scope pure-lean ...` per `DEVIN_MISTRAL_WIRING_RECEIPT.md`:

| Model Tier | Calls | Role / Logs (`$HOME/Projects/expedition/scratch/astra_lean_devin/`) | Outcome Summary |
|---|---:|---|---|
| **`fusion-gpt-6-2-astra-high-sidekick-swe-2-1-medium`** | **`7`** | `fusion_arch_L1.log` (`162.4s`, `RC=0`), `fusion_arch_L2.log` (`263.8s`, `RC=0`), `fusion_arch_L3.log` (`278.9s`, `RC=0`), `fusion_prove_L3.log` (`2460s`, `RC=124`, `67/67 []` scalar kernel), `fusion_finish_L3.log` (interrupted by `18:49` server restart), `fusion_finish_L3_r2.log` (`1428.2s`, `RC=0`, `6/13` locked `127/127 []` + exact `sameIx`/`consI` `[propext]` diagnosis), `fusion_final7_L3.log` (`1086.4s`, `RC=0`, `13/13` locked `167/167 []`) | Architected all `78` locked signatures across L1/L2/L3 + proved entire `WeightSpaceHolonomy.lean` (`167/167 []` theorems) |
| **`swe-2-1-xhigh`** *(unlimited)* | **`8`** | `swe21_prove_L1.log` (`RC=124`), `swe21_finish_L1.log` (restart), `swe21_finish_L1_r2.log` (`RC=124`, `19/25` locked + reflective `RatQ` solver), `swe21_final6_L1.log` (`1139.1s`, `RC=0`, **`25/25` locked `259/259 []`**); `swe21_prove_L2.log` (`RC=124`, `21/40` locked), `swe21_finish_L2.log` (restart), `swe21_finish_L2_r2.log` (`RC=124`, `38/40` locked), `swe21_final2_L2.log` (`RC=124`, cleared all `72` `[propext]` -> `258/258 []`) | Completed `ProbFormerShift.lean` (`25/25` locked `259/259 []`) and `38/40` locked + full `[]`-axiom cleanup of `OpenMathLifts.lean` (host closed final `2` theorems `B.fooling`, `B.factorization` -> `40/40` locked `277/277 []`) |
| **`swe-2-flash-medium`** *(free tier)* | **`4`** | Post-restart RO JSON smoke (`1.7s`, `RC=0`), `flash_check_L1.log` (`20.9s`, `RC=0`, `PASS` `25/25`), `flash_check_L2.log` (`17.0s`, `RC=0`, `PASS` `40/40`), `flash_check_L3.log` (`27.9s`, `RC=0`, `PASS` `13/13`) | Independent read-only anti-vacuity & signature-fidelity sanity checks across all 3 modules |

---

## 4. Artifact Inventory, SHA-256 Checksums & Reproduction

| File (`$HOME/Projects/expedition/studies/astra_lean_sprint_dec05/...`) | Lines | Theorems (`[]` / Total) | SHA-256 |
|---|---:|---:|---|
| `ProbFormerShift.lean` | `3,142` | `259 / 259` (`25` locked) | `d69d4572e2522318b819c42777526f889b474581be156e97c00253f428f41a53` |
| `OpenMathLifts.lean` | `4,404` | `277 / 277` (`40` locked) | `24e882acdd11335e93cee5fa81464b8ced58bc7c9518d006daf5bef3c0581c5a` |
| `WeightSpaceHolonomy.lean` | `2,309` | `167 / 167` (`13` locked) | `e803cec3ee84ffb2d2307d9d1c17889329ce4c7daa3a4887d9f2486b7431c493` |
| `VerifyAxioms.lean` | `719` | `703 / 703` manifest | `3022ded5948b22f084012dfeeea482eb039b61a0c801082c1e92ed96e5f98530` |
| `LOCKED_SIGNATURES.json` | `91` | `78` AST locks | `c14edbbc3dc5fd815f4869afdb221858e3e793b8ab7e3aec8e1f59c010330771` |
| `check_sprint_strict.py` | `453` | verifier harness (`3x -I`) | `0f7aade14266ddb7e936e451996340679a206db442dda11a265ca46a8bf18e0d` |
| `lakefile.toml` | `15` | `4` `lean_lib` targets | `78283380c260d7e588afb907eecc471f98c2fd183298c674ec0f35d5c53828f7` |
| `lake-manifest.json` | `6` | `"packages": []` | `1ca77943115c46e3b33fc7e3be3d6a427f7570a0e85249a508e5bfde965a0362` |
| `lean-toolchain` | `1` | `v4.36.0` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |

### Exact One-Line Reproduction
```bash
PYTHONDONTWRITEBYTECODE=1 python3 -I -B \
  "$HOME/Projects/expedition/studies/astra_lean_sprint_dec05/check_sprint_strict.py" \
  "$HOME/Projects/expedition/studies/astra_lean_sprint_dec05"
```
Expected stdout:
`PASS: 703 theorems, 703/703 literal [] axioms, lake build RC=0 (0 warnings), leanchecker --fresh RC=0 across ['ProbFormerShift', 'OpenMathLifts', 'WeightSpaceHolonomy', 'VerifyAxioms']`
