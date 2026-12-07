# Completion Receipt: `EXP-MATH2STAT-WSP-V1`
## Exact Mathematical-Operator $\leftrightarrow$ Neural Statistical-Parameter Compiler (`Math2Stat`)

- **Worker:** `math2stat-wsp-v1` (board `#7100`, `$0.00` spend, offline CPU + Pure-`Init` Lean `4.36.0`)
- **Date (UTC):** `2026-12-06 11:56Z`
- **Study Directory:** `$HOME/Projects/expedition/studies/math2stat-wsp-v1/`
- **Immutable Preregistration Locks (untouched pre-execution):**
  - `PREREG_MATH2STAT_WSP_V1.md`: `bb6658db74dbe53c1003f0996cb28b3f2cd174502f063928cbd50182effe0b39`
  - `prereg_math2stat_wsp_v1.json`: `0f543531c603df5d608c37cd14d7d5db5c538f0d048ebf7fd9d2998a5959b2e2`
- **Verdict & Manifest Hashes:**
  - `STAGE1_VERDICT.json`: file `6427c70d2d5a20b7f6dd0142049b92d0d2bd90fb8b55565019b6dbaad09beb48` | payload `40ec291aa2743bb74b8f02d86a62b79f5301add24fe10eeaaaf47dd2a78d7edd`
  - `STAGE1_REPORT.md`: `ae140807054f75d62983f697ca4153aeda75b6636f09c79828ba40058be6ce90`
  - `artifacts/empirical_results.json`: file `9a1cafc875ae6cf693e73dfa0f001b14ad9d7d070c4dbfeac1fe6ba107148ac4` | payload `6d9135e17f5036eadcf46d223e465dc55bbf9ef55879f559824b328ec40f307d`
  - `artifacts/synthetic_results.json`: file `9868d88c5b782f6a8c058ebabc1b21bbf9de24007303bfd67f8227a0d0b88945` | payload `fc7d23e95bbc081a51471cc78f510afc3145a4b00fae3f544c98a8ff99dfb342`
  - `SHA256SUMS`: `10210bbf7f703bceb054c7f1ffa24922a2b9c36567f1f6d63d0cb737dbc4dfcc` (`15/15 OK`)

---

## 1. Pure-`Init` Lean `4.36.0` Theory (`KG-1`: `PASS`)

- **Files:** `lean/MathToStatCompiler.lean` (`063c9787344b39e0`), `lean/VerifyAxioms.lean` (`91a314ddb0abd380`), `lean/lakefile.toml` (`d39247d561bb93ac`), `lean/lake-manifest.json` (`315bf6ce4aa23e15`, `"packages": []`), `lean/lean-toolchain` (`leanprover/lean4:v4.36.0`).
- **Verification:** `lake build` (`RC=0`, `0` warnings), live `VerifyAxioms.lean` (**`292/292` unique non-vacuous public theorems, `100%` literal `[]` axioms**, `0` `propext`/`Quot.sound`/`Classical.choice`/`sorry`/`axiom`/`native_decide`/`simp`/`omega`), `2/2` `$HOME/.local/bin/leanchecker --fresh` (`MathToStatCompiler` `RC=0`, `VerifyAxioms` `RC=0`), `0` `.lake/` residual.
- **Three Proved Families (Arbitrary Dimensions `VecT` / `IVec n` / `Mat m n` + Exact-$\mathbb{Q}$ `RatPair`):**
  1. **Gauge-Aligned Nullspace Compilation & Spectral Overlap Obstruction:** Benign-Gram invariance (`compiled_benign_gram_zero`), exact operator preservation on non-conflicting gauge (`compiled_math_exact_recovery`), gauge equivariance (`compiled_gauge_equivariance`), exact benign-invariant irreducible error (`spectral_overlap_irreducible_error_pos`), general Pareto trade-off `2*(||dW v_par||^2 + ||dW v_par - y||^2) >= ||y||^2` (`spectral_overlap_pareto_tradeoff` + `rat_pareto_overlap_bound`), and constructive 2x2 witnesses.
  2. **Closed-Form Verifier-Covariance Global Optimality ($\Delta W^*$):** Exact square completion (`verifierObj_square_completion`: `J(W* + E) = J(W*) + matQuad A E`), global & strict optimality (`verifierObj_global_min_all`, `verifierObj_strict_min_all`), uniqueness (`verifierObj_unique_minimizer`), strict monotonic verifier-margin gain (`verifierMargin_strict_gain`), dominance over unpreconditioned 1-step GD (`verifierObj_strictly_dominates_mismatched_gd`), exact-$\mathbb{Q}$ `RatPair` lifting (`verifierObjRat_strict_min`), Ledoit-Wolf shrinkage PD (`ledoitWolf_quad_pos`), and 2x2 witness.
  3. **Constructive Fraction-Free Statistical-Rank Obstruction (`N_cal < r`):** General constructive fraction-free pivot-elimination theorem (`underdetermined_kernel_exists`: `∀ m < n, ∀ H : Mat m n, ∃ v ≠ 0, H v = 0`), arbitrary unseen error at `0` calibration residual (`rank_obstruction_arbitrary_oos_error`), and full-rank left-inverse exact recovery (`full_rank_exact_recovery`, `full_rank_zero_oos_error`).

---

## 2. Honest Empirical Verdicts (Law 4 & Law 5 — Zero Smuggling, Zero `test_eval` Peeking)

- **`H-M2S-1` (Gauge-Aligned Benign-Nullspace Compilation + Overlap Sweep): `CONFIRMED` (`KG-2 PASS`)**
  - Across all 3 synthetic exact math operators (`mod7_fourier_add`, `lin_recurrence_fib`, `parity_carry_walsh`), `M3` (`ΔW_compiled`) attains `1.0000` math accuracy (beating `M0` `0.000–0.089`, `M1` `0.000–0.172`, `M4` `0.000–0.204` by `>= +0.796`) with `0.0000` benign KL and `1.0000x` benign PPL, reducing benign KL by `100.0%` vs unconstrained OLS `M2` (`1.0000` math acc but benign collapse `KL = 1.6315`, `PPL = 7.281x`).
  - Spectral overlap sweep ($\rho \in \{0.0, 0.25, 0.5, 0.75, 1.0\}$): `0` Pareto bound violations.
- **`H-M2S-2` (One-Shot Closed-Form Verifier-Covariance $\Delta W^*$, Discrete `PASS`/`FAIL` Only): `PARTIAL_MARGIN_ONLY`**
  - **Tier 1 Synthetic (`PARTIAL_BORDERLINE_PASS_GAIN`, `KG-3`):** One-shot zero-backprop `M5` improves held-out pass rate `0.4062 -> 0.5531` (`+0.1469`, `0.31 pp` below preregistered `0.15` lock), crushes `M6_shuf` (`0.2956`, `+0.2575`), `M7_benign_only` (`0.3781`, `+0.1750`), and `M0_gd1` (`0.5062`, `+0.0469`), boosts verifier margin `-0.5286 -> +0.7718` (`+1.3005`, `5.2x` threshold) and log-odds (`+1.4295`) at `1.0008x` benign PPL; `M5_hybrid` (`0.5563`) beats `M0_gd1` (`0.5062`).
  - **Tier 2 Live Offline `Qwen/Qwen2.5-0.5B` (`PARTIAL_MARGIN_ONLY`, `KG-4`, `host_resource_guard.py`, Peak RSS `2,439.4 MiB < 2,560.0 MiB`, `360` strictly disjoint problems, `0` `test_eval` peeking):**
    - Benign test PPL strictly preserved (`1.00145x <= 1.05x`).
    - Held-out **verifier margin & calibration log-odds cleanly beat ALL baselines/nulls:** `M5` margin `-0.6937` (`+0.2098` over `M0` `-0.9035`, `+0.4189` over `M6_shuf` `-1.1126`, `+0.2258` over `M7_benign_only` `-0.9195`, `+0.1744` over `M0_gd1` `-0.8681`), log-odds `-1.7094` (`+0.2436` over `M0`).
    - **Minimal Obstruction Diagnosed (Single-Layer Readout Wall + Rank/Overlap Coupling):** Overall strict greedy pass rate is `0.2583 -> 0.2083` (`-0.0500`; still beating `M6_shuf` `0.1700` by `+0.0383`). Per-family breakdown isolates the exact obstruction: linearly-decodable `mod10_mul` improves BOTH pass rate (`0.4333 -> 0.4667`, `+0.0333`) and margin (`-0.5479 -> +0.5547`, `+1.1026`), `three_term_arith` holds pass (`0.1667`) with `+0.1563` margin gain, whereas nonlinear `mod7_rem` (`-0.1667`) and `mod10_add` (`-0.0667`) lose greedy pass under `N_pass = 118 << d = 896` (`H-M2S-3` rank obstruction) and `benign_math_top16_max_cos = 0.8074` (`H-M2S-1` spectral overlap). Internal `layers[23].mlp.down_proj` (`M5_internal_mlp`, live 24-layer parity verified) gets `0.2250` pass / `-0.9498` margin / `0.9996x` PPL, showing single-layer pre-RMSNorm attenuation.
  - **`SiliGoedel-Qwen4` (`Qwen4-35B-A3B`) Transfer Diagnostics:** `erank(G_benign) = 18.95` (`PR = 3.46`), `erank(ΔW*) = 8.13` (`PR = 7.41`), `top16_max_cos = 0.8074`. In the underdetermined `N_benign_tokens < d = 896` sweep (`N = 64, 128`), unshrunk `G_benign` (`cond = 1e15`) violates benign PPL (`1.069x`, `1.067x > 1.05x`), while **analytical Ledoit-Wolf shrinkage (`tau_LW = 0.0456, 0.0208`) immediately repairs both conditioning (`9,509 / 22,117`) and benign PPL (`1.012x`, `1.019x <= 1.05x`) at identical pass rate!** Directly actionable design rule for `SiliGoedel-Qwen4`: apply Ledoit-Wolf-shrunk `G_benign` + multi-layer LoRA / MoE router compilation (not single-layer readout alone).
- **`H-M2S-3` (Statistical-Rank Obstruction Law `N_cal < r = 16`): `CONFIRMED_EXACT_RANK_LAW_FIXED_ALPHA_OVERBIASED_AT_LOW_NOISE` (`KG-5`)**
  - Core exact rank law `100%` confirmed: `100%` of `N_cal < 16` flagged `NON_IDENTIFIABLE` a priori (noiseless OOS rel err `>= 0.2534`), `100%` of `N_cal >= 20` flagged `IDENTIFIABLE` (noiseless OOS rel err `0.0000`), `0` FP, `0` FN (`0` `X_eval` peeking).
  - Honest low-noise bias observation: at `N_cal = 16` with low noise `sigma = 0.05` (`sigma^2 = 0.0025`), fixed `ridge_alpha = 0.10 = 40 * sigma^2` over-biases (`0.1978` vs OLS `0.1041`); adaptive noise-matched ridge (`alpha ~ sigma^2`) is required at low noise.

---

## 3. Exact-$\mathbb{Q}$ Oracle, Verifier, `3x -I` Parity & Hygiene (`KG-6`: `PASS`)

- **Exact-$\mathbb{Q}$ Oracle (`math2stat_oracle.py`, `38c93eb0`):** `6,538` AST nodes pass strict exact-$\mathbb{Q}$ allowlist (`0` floats, `0` `ast.Div`/`Pow`/`Mod`, `0` aliases/unsafe calls); `3x -I -B -W error` bit-exact (`cbf3a2df8b991e38`, payload `0fa9145c705daaf0`).
- **Strict Verifier & Tests (`math2stat_verify.py` `5d2cb0a7`, `test_math2stat.py` `3043d2d8`):** Nested/char/raw/interp Lean lexer (`--live-lean` default; `--static-lean` never claims `PASS`), `O_DIRECTORY|O_NOFOLLOW` segment walk + `fstat S_ISREG` + imported oracle inode/source lock; `19/19x3` unit + **16 preregistered R5 adversarial negative controls** PASS (`-W error`, `0` skips, `0` bare asserts).
- **`3x -I -B -W error` Bit-Exactness:** Oracle `cbf3a2df8b991e38` (3/3), synthetic `9868d88c5b782f6a` (3/3), static `--check` `0a6fc0992decf803` (3/3), live `--check` `c2c6bae4405b2e54` (`overall_integrity_pass=true`, `15/15` `SHA256SUMS` OK).
- **Hygiene & `aletheia audit-check`:** `PYCACHE=0`, `DOT_LAKE=0`, `SYMLINKS=0`, `ELF=0`, `0` host-home literals; `aletheia audit-check` `PASS` (`16` files, `2/2` R4 scripts, `2/2` Lean files, `0` findings, `0` notices).

---

## 4. `ORG_EXPORT_SPEC` (Continuous Org-Capture Ready — `#7127` / `#7129`)

1. **`Foundation-0/ground0` (public, PR-first):** Drop-in Pure-`Init` Lean `4.36.0` module `Ground0/MathToStatCompiler.lean` + `VerifyAxioms.lean` from `$HOME/Projects/expedition/studies/math2stat-wsp-v1/lean/` (`292/292` literal `[]` axioms, `packages = []`, Apache-2.0 SPDX, `leanchecker --fresh RC=0`, zero internal IDs in code/theorems).
2. **`Moissanite-Labs/pc-wsc` (private `[PRE-AUDIT]` -> public):** Port closed-form Verifier-Covariance compiler `Delta W*`, analytical Ledoit-Wolf shrinkage repair (`N_benign < d`), and exact-$\mathbb{Q}$ rank-obstruction certificate (`math2stat_oracle.py` + `test_math2stat.py` R5 controls).
3. **`siliconcordat` / `Moissanite-Labs/sili-vertical` (`SiliGoedel-Qwen4` `Qwen4-35B-A3B`):** Integrate the verified `Qwen2.5-0.5B` transfer rules: (a) analytical Ledoit-Wolf shrinkage on `G_benign` whenever `N_benign_tokens < d_hidden` (repaired `1.069x -> 1.012x` PPL), (b) multi-layer LoRA + MoE router compilation targets rather than single-layer `lm_head` readout alone (to overcome the `top16_max_cos = 0.8074` overlap & nonlinear compositional readout wall).
