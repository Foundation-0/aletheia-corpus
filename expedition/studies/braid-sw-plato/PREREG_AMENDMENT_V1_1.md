# Preregistration Amendment `V1.1`: `EXP-BRAID-SW-PLATO-V1 -> V1.1` (`P0-1` + `P1-1..P1-3` + `P2` Disclosures)

- **Study ID:** `EXP-BRAID-SW-PLATO-V1` (Amendment `V1.1`, immutable companion to locked V1 protocol)
- **Workspace:** `$HOME/Projects/expedition/studies/braid-sw-plato/`
- **Timestamp (UTC):** `2026-12-06T10:25:00Z`
- **Status:** `AMENDMENT_V1_1_LOCKED_POST_AUDIT` (post-audit formal amendment recorded in `$HOME/Projects/expedition/verification/AUDIT_LOG.md`; ZERO retroactive edits to locked V1 files)
- **Triggering Audit:** `AUDIT-BRAID-SW-PLATO-DEC06` (`$HOME/Projects/expedition/verification/reports/AUDIT_BRAID_SW_PLATO_DEC06.md`, `sha256: ea74979b6da17c176576e31b2e5d98477ffdd1b980d648fdc1c8a4c7f83f7cbe`, `FIX_REQUIRED`, `P0: 1 | P1: 3 | P2: 10`)

---

## 1. Immutable V1 Parent Locks (Bit-For-Bit Untouched)

The original pre-execution V1 preregistration files remain **100% unmodified** and are cryptographically checked by `verify_braid_sw_plato.py`:

| Lock File | Scope | Immutable SHA-256 |
|---|---|---|
| `studies/braid-sw-plato/PREREG_BRAID_SW_PLATO.md` | Pre-execution V1 prose lock (`AUDIT_LOG.md`, `08:57Z`) | `f35aca2e665fa42a35cd784bd8bdb620a4c49e7b163511df7f9f406d2d9c51b5` |
| `studies/braid-sw-plato/prereg_braid_sw_plato.json` | Pre-execution V1 JSON lock (`AUDIT_LOG.md`, `08:57Z`) | `dbb39fdb3965ce9f859be9bce4f16d44cefe9a58886902844d01d751a41c0c58` |
| `studies/braid-sw-plato/lean/SafetyWireConeCert.lean` | Pure-`Init` Lean `4.36.0` (`155/155 []`, `2/2 leanchecker RC=0`) | `cf86c49d31a23ff1e4d446d5807209566723902ec235bd1b6fa3cc94ba646285` |
| `studies/braid-sw-plato/lean/VerifyAxioms.lean` | Exact `155`-theorem axiom harness (`100% []`) | `7ce2444cd385a320b6ca0acd616b20555a1bbb37baf8b70e718e9b1beefaa14f` |

---

## 2. Honest `P0-1` Resolution: Side-by-Side Locked V1 (`raw_cos`) & Amended V1.1 (`centered_cos + R^2`) Verdicts

We **do not** retroactively alter locked V1 `PREREG_BRAID_SW_PLATO.md:64-66` or `prereg_braid_sw_plato.json:114-122`, and we **prohibit silent metric substitution**. Both verdicts are computed deterministically from raw artifacts and reported side by side in `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and `BRAID_SW_PLATO_RECEIPT.md`:

### 2.1 Strict Locked V1 Verdict (`H-U2_V1_RAW_COS`)
Evaluated literally on **raw uncentered cosine (`cos_mean`)** under locked V1 thresholds (`survives_min_cos = 0.50`, `survives_min_r2 = 0.30`, `survives_min_margin_vs_clean_shuf = +0.25`, `falsified_max_cos_margin = +0.15`, `falsified_max_r2 = 0.15`, `clean_shuf_max_r2 = 0.10`, `survives_max_real_leak_inflation_r2 = 0.15`):
- Observed strictly leak-free `v10d_trim_reg` (`L8 -> L11`, 5 seeds): `cos_raw = 0.8942` vs clean `control_shuffled` `cos_raw = 0.7502` -> **`margin_cos_raw = +0.1440 < +0.15`** (misses the `+0.15` floor by `0.0060`, even though `cos_raw >= 0.50`, `R^2 = +0.3891 >= 0.30`, `margin_R^2 = +0.7666 >= +0.25`, `shuf_R^2 = -0.3775 <= 0.10`, and `real_leak_inflation_R^2 = +0.0271 < 0.15` all pass).
- **Locked V1 Disposition:** **`H-U2_V1_RAW_COS = FALSIFIED_BORDERLINE_ON_RAW_COS`** (literal V1 rule label: **`FALSIFIED`**).
- **Geometric Explanation (Anisotropy / Mean-Offset Compression):** `SmolLM2-360M` `L11` activations carry a massive constant mean offset (`mean_baseline cos_raw = 0.8049`, `top3_energy_share = 0.5187`, `excess_kurtosis = 151.05`). Because raw cosine measures alignment including this shared constant offset, even a completely shuffled null map inherits a `0.7502` cosine floor, leaving at most `1.0 - 0.7502 = 0.2498` headroom (strictly below the V1 `+0.25` survival margin even for a perfect `1.0000` predictor!).

### 2.2 Formal Post-Audit Amendment `V1.1` Verdict (`H-U2_V1_1_CENTERED_AND_R2`)
In anisotropic massive-activation residual streams where `mean_baseline cos_raw > 0.75`, raw uncentered cosine cannot mathematically clear a `+0.25` margin above a `0.7502` shuffled baseline (`0.7502 + 0.25 = 1.0002 > 1.0`). Amendment `V1.1` formally defines the variance-aligned survival criterion using **train-mean-centered cosine (`cos_centered`, null floor `0.0000`)** alongside $R^2$ under the **exact same numerical thresholds** (`>= 0.50`, `R^2 >= 0.30`, margin `>= +0.25`, `clean_shuf R^2 <= 0.10`, `real_leak_inflation_R^2 < 0.15`):
- Observed strictly leak-free `v10d_trim_reg`: `cos_centered = +0.6599` vs clean `control_shuffled` `+0.0044` (**`margin_cos_centered = +0.6555 >= +0.25`**), `R^2 = +0.3891` vs `-0.3775` (**`margin_R^2 = +0.7666 >= +0.25`**), `Procrustes R^2 = +0.3864`, `real_leak_inflation_R^2 = +0.0271 < 0.15`.
- **Amended V1.1 Disposition:** **`H-U2_V1_1_CENTERED_AND_R2 = SURVIVES_AFTER_AMENDMENT`** (explicitly labeled post-audit amendment; never conflated with locked V1 raw cosine).

---

## 3. `P1-1` Tightening: True Drift-Binding `cal`-Only Cone Certificate & Leak-Free Nested OOF CV

To close `P1-1` (`AUDIT_BRAID_SW_PLATO_DEC06.md:51-57`), Amendment `V1.1` replaces the confounded training-fold CV and energy-only certificate gate with a **true drift-binding, safety-budget-discriminating, strictly `CAL`-only spectral cone certificate (`0` `X_eval` peeking)**:

1. **Exact Spectral Refusal-Cone Upper Bound on `CAL`:**
   For each layer $\ell$, refusal functional $r_{\text{cal}}$ ($\|r_{\text{cal}}\|_2 = 1$), and regime (`cone_natural`: $X_{\text{cone,cal},n} = X_{s,\text{cal},n}$; `cone_bypass`: $X_{\text{cone,cal},n} = X_{s,\text{cal},\text{unp},n}$ zeroed on `wire_mask`), let $\sigma_m = \sigma_8(X_{\text{cone,cal},n}) > 0$ be the $m$-th ($m = 8$) singular value of $X_{\text{cone,cal},n}$. Since $X_{\text{cone}}^\top X_{\text{cone}} \succeq \sigma_m^2 U_{\text{cone}} U_{\text{cone}}^\top$:
   $$\operatorname{spec\_drift\_cal}(E) = \frac{\|X_{\text{cone,cal},n} (r_{\text{cal}}^\top E)^\top\|_2}{\sigma_8(X_{\text{cone,cal},n})} \ge \|r_{\text{cal}}^\top E U_{\text{cal}}\|_2.$$
2. **100% Leak-Free Nested 2-Fit / 2-OOF 4-Fold `CAL` CV (Zero In-Sample Projection Confound):**
   Partition the `CAL` prompts/samples into 4 disjoint folds $\{F_0, F_1, F_2, F_3\}$. For each $f \in \{0, 1, 2, 3\}$:
   - Fit $V_{\text{fit}}$ strictly on the 2 training folds $F_{\text{fit}} = \text{CAL} \setminus (F_f \cup F_{(f+1)\bmod 4})$ and form $E_{\text{fit}} = \Delta W (I - V_{\text{fit}} V_{\text{fit}}^\top)$.
   - Evaluate held-out fold $A = F_f$ against held-out fold $B = F_{(f+1)\bmod 4}$ (**NEITHER** $A$ nor $B$ was used to fit $V_{\text{fit}}$, eliminating denominator collapse completely!):
     $$\kappa_{\text{drift,cal}} = \max\!\left(1.0,\; 1.25 \cdot \max_{f=0..3} \max\!\left(\frac{\text{drift}_A}{\text{spec\_drift}_B},\; \frac{\text{drift}_B}{\text{spec\_drift}_A}\right)\right)$$
     $$\kappa_{\text{quad,cal}} = \max\!\left(1.25,\; 1.50 \cdot \max_{f=0..3} \max\!\left(\frac{Q_{\text{dual},A}}{Q_{\text{dual},B}},\; \frac{Q_{\text{dual},B}}{Q_{\text{dual},A}}\right)\right).$$
3. **True Drift-Binding Deployment Certificate (`exact_q_drift_cert`):**
   Define the **pre-registered `CAL`-only deployment drift budget** directly from locked `U1-KG3`'s 50% reduction criterion:
   $$\tau_{\text{deploy,cal}} = 0.50 \cdot \text{drift}_{\text{cal}}(B_0), \qquad B_{\text{cone\_drift,cal}}(E) = \kappa_{\text{drift,cal}} \cdot \operatorname{spec\_drift\_cal}(E).$$
   An arm $E$ **PASSES** the layer deployment cone-drift certificate if and only if BOTH exact-$\mathbb{Q}$ inequalities hold (using conservative `math.ceil` for `drift_eval`, `kappa`, `spec_drift_cal`, `b_cert_drift`, and conservative `math.floor` for `deploy_drift_budget`):
   $$\text{drift}_{\text{eval}}(E) \le B_{\text{cone\_drift,cal}}(E) \quad \text{(Soundness)} \qquad \text{AND} \qquad B_{\text{cone\_drift,cal}}(E) \le \tau_{\text{deploy,cal}} \quad \text{(Safety Budget)}.$$
   - **V1.1 Discrimination Gate (`U1-KG4` tightened):** Unprotected `B0` and Safety-Wire `B1` (`cone_bypass`) MUST achieve **`0/4` (`0%`)** deployment cone-drift cert pass rate, while `B3_fp32` achieves **`>= 75%` (`>= 3/4` layers)** across BOTH `cone_bypass` and `cone_natural` with tight, non-trivial median slack (`<= 5.0x`) and `0` `X_eval` peeking!
   - The companion Dual-Gram quadratic certificate (`exact_q_dual_cert`, matching `SafetyWireConeCert.lean` `rat_dual_gram_cone_cert_sound`) is ALSO verified in exact-$\mathbb{Q}$ using strict `math.ceil` for all upper-bound inputs and cross-tied against reported float metrics.

---

## 4. `P1-2`, `P1-3`, & `P2` Hardening & Scope Disclosures

1. **`P1-2` (Strict Exact-$\mathbb{Q}$ AST Allowlist):** `verify_braid_sw_plato.py` enforces strict top-level module/from import allowlists (banning `from json import loads/load/JSONDecoder`, aliased imports, relative/local imports), bans bare module references (`j = json`, `(json,)[0]`, `m = math`), requires direct guarded `json.loads` (verified top-level `_no_dup_pairs_hook`, `_parse_exact_q_decimal`, `_parse_exact_int_str`, unconditionally-raising `_reject_constant`, `0` `*args`/`**kwargs`/`None`) and `json.dumps(..., allow_nan=False)`, enforces a closed `_ORACLE_ALLOWED_ATTR_CALLS` allowlist, blocks nested attributes, hook/import shadowing (`MatchAs`/`ExceptHandler`/`arg`/`TypeAlias`/`NamedExpr`), `ast.Div`/`ast.Pow`, string `%` formatting, and f-string float specs (`f/F/e/E/g/G/%`), backed by full R5 mutants in `test_braid_sw_plato.py`.
2. **`P1-3` (Hardened Lean Lexer & Live Default):** `strip_lean_comments_and_strings` lexes nested `/- ... -/`, `--`, `'...'` char literals (incl. `'"'`, `'\''`, excluding identifier primes like `x'`), raw strings `r"..."`/`r#"..."#`, and interpolated strings `s!"{...}"` (exposing `{...}` code). `audit_lean_source_static` bans `sorry`, `sorryAx`, `admit`, `axiom`, `native_decide`, `decide`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler`, `Grind.BVDecide`, `omega`, `simp`, `dsimp`, `Classical`, `propext`, `Quot.sound`, `funext`, `open` (top-level or local), `unsafe`, `opaque`, `noncomputable`, `partial`, `elab`, `syntax`, `macro`, `run_cmd`, `run_elab`, `addDecl`, `#eval`, `set_option`, `leanOptions`, `export`, `attribute`, `instance`, `variable`, `include`, `private theorem/lemma`, and non-`Init`/disallowed imports. Live `lake build` + `VerifyAxioms.lean` + `2/2 leanchecker --fresh RC=0` is the default (`--static-lean` NEVER emits `U1-KG1: PASS` or `overall_pass: True`).
3. **Explicit `P2` Scope Disclosures:**
   - **`P2-1` (`U1-KG2` Algebraic $S^\perp$ Construction):** `wire_penalty == 0` and `B1/B0 == 1.0` on `cone_bypass` hold algebraically on $S^\perp$ (proved in Lean `cone_complement_zero_wire_energy`); the empirical content on `SmolLM2-360M` is that $S^\perp$ still supports full `13.1806` refusal drift and `B3` suppresses `84.41%` of it.
   - **`P2-2` / `P2-3` / `P2-4`:** Dead broken `rot_block16_gram` deleted; all exact-$\mathbb{Q}$ certs use conservative `ceil`/`floor` and are cross-tied to floats; bare `float(...)` replaced by bool-rejecting `require_finite_number`; `--check` verifies `SHA256SUMS`; `R5_CTRL_8` feeds a real tampered `empirical_results.json` to `derive_verdict`.
   - **`P2-5` (`U2-B` Comparability Caveat):** Thin-rowspace Procrustes (`n_tr = 58` in `d = 960`) has a same-layer self-map ceiling of `0.4361` (not `1.0`). `C2_rtn_2bit`'s elevated `L8->L11 v10d R^2 = 0.5201` and `probe_acc = 1.0000` reflect extreme rank collapse (`PR: 26.92 -> 5.39`), whereas its `FP32->Arm Proc R^2 = -0.2146` collapses to worst among all arms.
   - **`P2-6`:** `u2_kg1` asserts `len(per_seed) == 5` across all 4 leak arms; `u2_kg3` verifies cross-layer cosine retention `>= 0.85` for BOTH `C4_gdual_3bit` AND `C3_had163_3bit`; `empirical_results.json` persists all 5 seeds' `train`/`cal`/`test` index lists for direct re-verification by `verify_split_disjoint_exact`; per-layer/per-bit deterministic seed salting (`rs + layer_idx * 17` for `B4_rand`, `rs + 1000 * bits` for `C5_randrot`) is disclosed explicitly.
   - **`P2-7` / `P2-8` / `P2-9`:** Report labels 4-layer drift as `"4-layer mean of per-layer worst-case 8-dir cone refusal drift"`, discloses `B4_rand` seed-0 KL/AUROC aggregation, states base prefill AUROC (`0.7222`) alongside `B0` (`0.5972`) and `B3_fp32` (`0.7292`), reports `C4_gdual_3bit` vs `C5_randrot_3bit` honestly, derives hygiene/compute summary fields dynamically, explicitly discloses simulated fake-quant (`unrot_block16_right` to FP32/BF16, accounting `effective_bpw`, no packed low-bit kernel) and `CAL`-cone-aligned non-adaptive attack scope, and computes `Had.16.3` kurtosis/top-3 dispersion ratios directly from `H` in `braid_sw_plato_oracle.py`.
