## Audit Scope & Method

Read-only, single-agent. All 13 tracked files read in full (5 batches, ≤450-line slices; `GaugeGroup.lean` 3588 lines covered end-to-end). Cross-checked with targeted `grep_search` inventories.

**Not verifiable in this mode (no shell/execution):** `lake build` / `leanchecker --fresh` RC=0, `live_verified=true`, the axiom histogram, SHA-256 digests, `3x -I -B` determinism, mutation kill-rate, and KG-5 CLI receipts. Those are taken as *asserted*, not confirmed. Everything below is static/mathematical verification I could actually perform.

---

## Per-Theorem / Per-Component Audit Notes (1 line per group)

**Lean config & axiom audit**
- `lean/lake-manifest.json:1` `packages=[]` ✓; `lean/lean-toolchain:1` `v4.36.0` ✓; `lean/lakefile.toml` declares only `GaugeGroup`+`VerifyAxioms` ✓; `GaugeGroup.lean` has **zero import lines** (Pure-`Init`) ✓.
- `lean/VerifyAxioms.lean:3-128` = exactly **126** `#print axioms`, name-set identical to the **126** `^theorem` declarations in `GaugeGroup.lean` ✓ (2 `private theorem` helpers at :28,:34 correctly excluded).
- Banned-token sweep over `lean/`: **0** `sorry`/`admit`/`axiom`/`opaque`/`native_decide`/`implemented_by`/`unsafe`/`grind`/`ofReduceBool`/`ofReduceNat`/`trustCompiler`/`Classical.choice`/`set_option`/`elab`/`syntax`/`run_cmd`. Only `decide` (kernel-checked, 11 sites) and `omega` — both sound ✓.

**Family 1** — `gqa_head_gl_invariance:795`, `gqa_vo_gl_invariance:830`, `gqa_vo_gl_ud_factorization_invariance:873`, `gqa_broadcast_rigidity:896`, `gqa_broadcast_obstruction_witness:919`, `gqa_vo_gl_non_orthogonal_witness:1016`: all universally quantified over `Nat` dims with satisfiable hypotheses (left-inverse `M_inv·M=I` suffices and is used correctly); non-vacuous at `d_h≥1`; degenerate `d_model=0`/`seq=0`/`n_q=0` instances are trivially-true, not hypothesis-unsatisfiable ✓. Broadcast witness is a diagonal 2×2 (weak but valid); the *output-error* witness lives in the oracle ✓.

**Family 2** — `rope_centralizer_iff:1070` (needs `s≠0`, correctly stated), `cstar_comm_rot2:1130`, `cstar_transpose_inv_cancel:1160`, `cstar_group_mul:1190`, `rope_sylvester_cross_plane_obstruction:1213` (**no unit-circle hypothesis needed** — proof only uses `dc≠0 ⇒ dc²+ds²>0`; strictly stronger than prose ✓), `rope_qk_single_plane_invariance:1677` / `multiplane:1712` (arbitrary `cm,sm,cn,sn`, `P=0` trivial ✓), `rope_non_cstar_same_pos_vs_rel_pos_obstruction:1726`, `qknorm_non_orthogonal_cstar_obstruction:1755`, `qknorm_nonuniform_gamma_so2_iff:1766` (complete `g0=g1 ∨ s=0` characterization ✓), `qknorm_eps_zero_scalar_invariance:1841` (`hden` side-condition present ✓), `qknorm_eps_pos_scalar_obstruction:1917`, `qknorm_pair_uniform_so2_residual_symmetry:1944`, `qknorm_sign_flip_always_exact:2015`: all non-vacuous, side-conditions complete, and faithful to the oracle/benchmark ordering (weight-rotation → gain → RoPE) ✓.

**Family 3** — `swiglu_up_down_diag_invariance:2094` (arbitrary `phi` ✓), `swiglu_hadamard_maximality_iff:2133` (genuine universal `↔`, proved with `a=e_i, u=e_j` ✓), `swiglu_nondiag_obstruction_witness:2200`, `silu_gate_homogeneity_obstruction:2228` (**universal over strictly-increasing `g`**, correctly requires `λ≠0` ∧ `λ≠1` ∧ `z≠0` ✓), `ratSigmoid_strict_mono:2278`, `ratSilu_no_nontrivial_scale_gauge:2415`, `pre_rmsnorm_shared_diag_invariance:2422`, `pre_rmsnorm_branch_rigidity:2465` (`gamma_j≠0`, `W_ij≠0` present ✓), `pre_rmsnorm_multibranch_pareto_conflict:2516` (universal `≥68 ∧ >50`, AM-GM via exact square ✓ — stronger than the oracle's 5-point grid).

**Family 4** — `TransformerBlock:2655`, `FreeGaugeElem:2669`, `applyFreeGauge:2727`, `blockRopeScore:2747`, `blockFullForward:2758`, `full_block_free_gauge_invariance:2778`: sound; `hnorm_congr`/`hphi_congr` are **real** side-conditions (`qEq` is cross-product equality, not definitional), so the abstraction is legitimate ✓ — but see P1-3 / P2-2. `vo_distortion_lagrange_identity:3253`, `vo_distortion_ge_min:3400`, `vo_distortion_attained_at_dstar:3424`, `vo_gl_strictly_dominates_orthogonal_r2:3513`, `vo_gl_dominance_exact_witness:3556`, `qk_rope_cstar_strictly_dominates_so2:3575`: Lagrange identity algebraically correct; `D*=(σ/w)^{1/4}` matches `_safe_dstar`; strictness needs `j0,k0:Fin n` + non-proportionality (non-vacuous iff `n≥2`) ✓.

**Exact-Q oracle** — AST-pure by inspection: only `__future__/fractions/math/sys/typing`, `math.gcd`/`math.isqrt` only, **0** float literals, **0** `/`, **0** `**`, **0** numpy, no `import bench_gauge` ✓. Hand-recomputed and confirmed: Sylvester det `784/4225 = 4(c₁−c₂)²` (identity holds for unit-circle rotations), `non_orthogonal_gap_kv0=15`, `eps_pos=3200/2728001`, `silu_gap=1/24`, `Φ₂(d*)=64=(Σab)²`, `Φ₂(1)=289`, `Φ₄(d*)=297²=88209`, `Φ₄(1)=10707·354=3790278`, overshoot `4·26817=107268`, Pareto `50`/`68` ✓. `U_64^T U_64=I` exact ✓.

**Benchmark numerics** — `_cvp_d16:106` is the correct exact D₁₆ CVP (argmax |u−rint u|, step toward u) ✓; `BW₁₆^int = 2D₁₆ + RM(1,4)` is a genuine lattice (pairwise AND weights even), index `2¹⁷/32 = 2¹²`, covolume factor `2^{-3/4}` ✓; `_verify_bw16_membership_batch:142` (integer ∧ sum≡0 mod 4 ∧ parity-mask ∈ RM(1,4)) is an **exact iff** membership test ✓; `build_rm14_codewords:59` = 32 distinct RM(1,4) words ✓; E2M1 grid/absmax-6 and INT4 absmax-7 ✓; RoPE interleaving matches Lean `Vec2` planes ✓; cal/eval streams disjoint (`seed*100+1` vs `+2`) ✓; all four zero-op arms strictly pre-folded, `forward_block`'s only arm-conditional op is `online_u64_mlp` (`:446`), correctly flagged `1` and segregated ✓.

**Report↔verdict consistency** — every dB figure, win count, probe value and oracle fraction in `STAGE1_REPORT.md` matches `STAGE1_VERDICT.json` ✓; the `3/5` NVFP4 QK-Norm tie and the `6.78 vs 16.08 dB` logit degradation are disclosed honestly ✓; prior-art table (SmoothQuant/AWQ/QuaRot/SpinQuant/FlatQuant/OSTQuant/DuQuant) is accurate, `N1` is conservative ✓.

---

## Findings

### P1-1 — Arm-dependent `σ_eff` calibration rigs the `Diag_only` baseline
`bench_gauge.py:553`
```python
sigma_eff_h = sigma_ctx_h + (kappa_alpha * st1["v_var"][h] if arm != "Diag_only" else 0.0)
```
**Impact.** `Diag_only` and `Full_Free_GL` are calibrated with **different distortion objectives**, so they do not use the same `D*`. `PREREGISTRATION.md:66-67` defines both arms with the *same* closed-form `D*`, differing only by `U_64`. The headline KG-4a result ("`Full_Free_GL` beats `Diag_only` 5/5 on INT4/BW16", `+0.70…+0.80 dB`) therefore cannot be attributed to non-orthogonality — part or all of it may come from the extra `κ_α·Var(v)` term (which also double-counts energy already present in `ctx_var`). No comment, prereg clause, or report disclosure justifies the asymmetry. This is the study's central empirical claim.
**Minimal fix.** Use one identical `sigma_eff_h` for all arms (drop the `if arm != "Diag_only"`), or add a matched `Diag_only_star` arm; re-run KG-4a and re-issue the verdict/report.

### P1-2 — KG-4b "5/5 residual-SO(2) wins" is a difference-in-differences, not the preregistered comparison
`bench_gauge.py:803-819`, `verify_gauge.py:605-607`, `PREREGISTRATION.md` KG-4b, `STAGE1_REPORT.md` QK-Norm table
**Impact.** The metric computed is `(pu_Full − pu_Id) − (nu_Full − nu_Id)` across two *different* random blocks/γ regimes. KG-4b preregisters "strictly improves W4+KV4 `Q↔K` logit SQNR on 5/5 seeds **vs** `qk_norm_nonuniform`'s obstructed `Q↔K`", i.e. `pu_Full` vs `nu_Full`. From the verdict's own per-seed arrays, the direct `INT4_g64` comparison is **3/5** (seed 4: `6.8544 < 7.0818`; seed 5: `7.1475 < 7.3420`), and the direct mean gap is **+0.0529 dB**, not the reported **+0.6084 dB**. NVFP4/BW16 are 5/5 either way. The gate is passed on a metric that was not preregistered and is not labelled as normalized.
**Minimal fix.** Emit both `residual_so2_did_advantage_db` and `residual_so2_direct_advantage_db` + direct per-seed wins; gate KG-4b on the preregistered direct comparison (or amend the prereg wording and re-disclose the `INT4_g64` 3/5 result).

### P1-3 — Group-law theorems are component-partial vs the claimed full `G_free` closure
`lean/GaugeGroup.lean:2973` (`id`), `:2998` (`inv`), `:3223` (`comp`)
**Impact.** `free_gauge_id_preserves_vo_and_swiglu` and `free_gauge_inv_recovers_vo_and_swiglu` conclude only on `W_V, W_O, W_up, W_down`; `free_gauge_comp_action_vo_and_swiglu` concludes only on `W_O, W_down` (not even `W_V`/`W_up`, despite its name). **Nothing** is machine-checked for `W_Q`/`W_K` (the `(C*)^{d_h/2}` factor), `gamma1`/`gamma2` (pre-LN factors), or `W_gate`. `PREREGISTRATION.md` Family 4 promises "group homomorphism closure (identity, composition, inverse) for `G_free`", and `README.md` advertises the full product group. The oracle *does* check all 9 fields (`oracle.py:838-852`), so the formal arm is strictly weaker than the numerical arm and than the prose.
**Minimal fix.** Extend the three conjunctions to all nine `TransformerBlock` fields (the needed lemmas — `matMul_diag_inv`, `cstar_group_mul`, `cstarNormSq_mul`, `mat2ApplyRows` congruence — already exist), or restate the claim as "closure on the `V→O` and `up→down` projections".

### P1-4 — `--static-lean` certifies a disk verdict it never checks
`verify_gauge.py:901-911` (static branch of `verify_disk_artifacts:874`)
**Impact.** In static mode only `exact_q_oracle` and `cpu_benchmark` are compared. `lean_verification`, `kill_gates`, `source_sha256`, `preregistration_sha256`, `gate_verification_scope` and the **report text** are never compared against the re-derived values. A `STAGE1_VERDICT.json` asserting `live_verified=true`, `axiom_verification_mode="live_lean_4.36.0"`, `KG-1_pure_init_lean=true`, `overall_in_script_pass=true` — plus a `STAGE1_REPORT.md` rendering `PASS` — passes `--static-lean` with exit 0 and `"integrity_pass": true`. That defeats the fail-closed purpose of the static path and the mode-conditional renderer that `test_gauge.py:369-374` exercises only on *synthetic* inputs.
**Minimal fix.** In the `else` branch also require `disk_verdict["lean_verification"]["axiom_verification_mode"] == "static_only"`, `live_verified is False`, `strict_json_eq(rederived["kill_gates"], disk_verdict["kill_gates"])`, `strict_json_eq(rederived["source_sha256"], …)`, and `report_path.read_text() == render_stage1_report(rederived)`.

---

### P2 findings (non-blocking hardening / disclosure)

| # | Citation | Issue → minimal fix |
|---|---|---|
| P2-1 | `oracle.py:207-219`; `PREREGISTRATION.md:65` | `build_had163_int` docstring claims "Hall Class-III `Had.16.3`" and two comments describe a sign-block twist / column permutation that are **never executed**; it returns Sylvester `H₁₆`. `bench_gauge.py:89-102` builds the *same* Sylvester `H₆₄/8`, so oracle↔bench agree and orthogonality is exact — only the named construction is false. → Rename to `build_sylvester_h16_int`, delete dead comments, correct the prereg/report label. |
| P2-2 | `lean/GaugeGroup.lean:2655-2776` (docstring `:2774-2777`); `oracle.py:855-857`, `:880-905` | "Full block" omits **softmax** (`alpha` is a free parameter, never derived from `blockRopeScore`), **QK-Norm** (`TransformerBlock` has no `qk_gamma` fields), and the **pre-attention RMSNorm** (`X_norm1` is supplied). Oracle substitutes `v/(1+‖v‖²)` for RMSNorm. The theorem is true *and more general* (`normFn`/`phi` need only `qEq`-congruence), but the docstring/report wording overstates. → Disclose the abstraction; optionally add a softmax-congruence corollary linking score invariance to `alpha` invariance. |
| P2-3 | `lean/GaugeGroup.lean:3513-3520`, `:3575-3587`; `README.md` title | No end-to-end maximality theorem ("every zero-op intra-block gauge lies in `G_free`"); maximality is component-wise only (RoPE centralizer `↔`, Hadamard `↔`, broadcast rigidity). Pre-LN has absorption + rigidity but no maximality `↔`. `Φ_{V+O}` silently assumes the orthogonal factor `U_h` is distortion-neutral, and strict dominance is non-vacuous only for `n≥2`. In `qk_rope_cstar_strictly_dominates_so2` the let-bound `eK := sK²` is called "plane energy" while the modelled energy is `eK²` — the `(E_K/E_Q)^{1/4}` docstring only reads correctly under that convention (it *does* match `bench_gauge.py:583`). → Soften "maximal" to "component-wise maximal", state the `U`-neutrality assumption and `n≥2`, rename `eK/eQ` to `sqrtEK/sqrtEQ`. |
| P2-4 | `verify_gauge.py:245-290` | Lexer handles nested `/- -/`, `--`, and escaped strings, but not Lean **char literals** (`'"'`, `'\''`), **interpolated** strings (`s!"…{…"…"…}"`), or raw strings; a desync can swallow real code and hide a banned token from the static scan. → Add char-literal and interpolation-depth handling (live kernel check remains the backstop). |
| P2-5 | `verify_gauge.py:76-91` | `LEAN_BANNED_TOKENS` omits `implemented_by`, `extern`, `partial`, `sorryAx`, `Lean.ofReduceNat`; `\bsorry\b` does **not** match `sorryAx`. Live whitelist catches the axiom forms, static-only mode does not. → Extend the tuple. |
| P2-6 | `verify_gauge.py:498-503` | `ImportFrom` validates only the module root, so `from math import sqrt` passes (`ORACLE_FORBIDDEN_MATH_ATTRS` fires only on `math.X` attribute access). Current `oracle.py` is clean. → Whitelist imported *names* for `math` (`gcd`, `isqrt`). |
| P2-7 | `verify_gauge.py:841`, `:851` | `write_sha256sums` silently skips missing tracked files (`if p.is_file()`), and `verify_sha256sums` defaults `min_entries=12` while **13** files are tracked → one missing file passes; duplicate entries are not rejected. → Require the exact tracked set, `min_entries=13`, reject duplicate paths. |
| P2-8 | `verify_gauge.py:914-927`, `main:930-953` | `run_check` returns `"integrity_pass": True` and exit **0** even when `overall_in_script_pass` is `False`. → Derive `integrity_pass` from the gates and return non-zero on gate failure. |
| P2-9 | `verify_gauge.py:565`, `:570`; `bench_gauge.py:508,517,605,608` | `eops.get(arm) != 0` accepts float `0.0`; probe *names* are not validated (any 5 keys pass); `extra_runtime_ops` is a self-declared flag, not a counted quantity (the structural zero-op argument does hold — `forward_block:446` is the only arm-conditional op). → `is_strict_int` + exact probe-name set; derive the op count from the forward graph. |
| P2-10 | `test_gauge.py:396`; whole file | `"r5_controls_passed": 18` is a hardcoded literal, not a counted result. All 18 R5 groups are real (no bare `assert`, no self-throws, `_expect_err` fails on success, **no** `STAGE1_VERDICT.json` coupling ✓), but **none** exercise `bench_gauge.py` (CVP optimality, lattice membership, `_safe_dstar`, arm pre-folding, `σ_eff` symmetry). → Count controls; add bench-side falsification tests (incl. a matched-calibration invariant that would have caught P1-1). |
| P2-11 | `PREREGISTRATION.md:40`; `STAGE1_REPORT.md` KG-5 row | Prose "φ(λz) ≠ λφ(z) for all z≠0, λ≠1" omits the necessary `λ≠0` (theorem `:2228` has it). KG-5 status reads "Verified via CLI receipts" but **no receipts exist in the snapshot**, and the mutation scope (`verify_gauge.py` only, per `test_gauge.py:4`) is narrower than the prereg's unqualified claim. → Add `λ≠0`, attach receipts or label `NOT_VERIFIED_IN_SNAPSHOT`, state the mutation scope. |

---

## Clean / Confirmed (no finding)

Zero runtime-op breach in all four zero-op arms; `Online_U64_Ref` correctly segregated with `extra_runtime_ops=1`. Oracle AST purity and zero shared code with the benchmark. All 126 theorems non-vacuous with complete side-conditions; no forbidden axioms/tokens; `VerifyAxioms` coverage 126/126. Exact-Q residuals and every hand-recomputable oracle fraction match the verdict. BW16 lattice construction, covolume matching, and membership test are mathematically correct. Strict-JSON parser (dup keys, `-0.0`, NaN/Inf, overflow/underflow, CRLF, `bool≠int`, `int≠float`) is genuinely fail-closed. Report↔verdict numerical consistency and the `3/5` NVFP4 tie disclosure are honest. Prior-art comparison and `N1` claim are accurate and conservative.

## Conclusion

The formal core is sound and the exact-Q oracle is faithful and pure. The study is blocked by **one confounded baseline calibration (P1-1)** that undermines the headline GL-vs-Diagonal dominance claim, **one gate metric that does not match its preregistration (P1-2, `INT4_g64` direct wins 3/5 not 5/5)**, **partial group-law theorems vs the claimed full closure (P1-3)**, and **a static-mode verifier path that certifies unchecked live-PASS artifacts (P1-4)**. All four are fixable without touching the sound proofs.

```
VERDICT: NEEDS-FIX
COUNTS: P0=0 | P1=4 | P2=11
```
