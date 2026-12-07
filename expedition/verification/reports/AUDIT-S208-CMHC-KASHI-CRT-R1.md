# SOP-11 / SOP-20 R1 External 2-CLI Adversarial Audit Report — Track S208 (`EXP-Q105c`: `cmHC` Birkhoff, KM `eta=3/8`, Al-Kāshī `1/625`, & `OS2-Xe` INT8 CRT)

- **Audit Target:** `$HOME/Projects/expedition/track-s208-cmhc-kashi-crt/` (`10` files, `4,822` lines, `260,867` B) — pre-PR audit for `Foundation-0/math0`, `Foundation-0/bayt-al-hikma`, and `Moissanite-Labs/silikernels`.
- **Upstream Claimed Verdict:** `STAGE1_VERDICT.json` (`0a16dbdb50e27d8e50ee09c0a6197be23afb9674134b2a66e2ace64422376638`): `overall_pass = true`, `5/5` `kill_gates = true`, `20/20` pure-`Init` Lean `4.36.0` theorems (`0` axioms), `32,768/32,768` INT8 CRT matches (`0` mismatches), `1200/1200` random + `200/200` ULP-masked CRT+Freivalds vs `557/1200` + `0/200` calibrated BF16 ABFT, `24/24` R5 controls killed, `payload_sha256 = df65a2aa93f2140d5de92ab756df46685592c544fd812053f8299ff9c15c5ec4`.
- **CPU-Only & Anti-Monoculture Compliance:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `0` GPU/PyTorch/Claude/Muse invocations, `0` `__pycache__`/`.lake`/symlinks retained in target dir), blind prompts (`BLIND_PROMPT_OK=1`, zero model/vendor/tier/CLI/SOP/council/home-path strings), isolated read-only snapshot `$HOME/.cache/aletheia-snaps/s208_r1_audit/` (`PYTHONDONTWRITEBYTECODE=1`, `0444`/`0555`, `TARGET_PARITY_OK=1`, `SNAP_MANIFEST_OK=10/10`, shared SHA-256 `857e96f60e059a7f64ac79455e49d098a413f9fba3a59a614881963983ae4230`, `POST_AUDIT_SNAP_PARITY=1`), deleted cleanly post-verdict (**`SNAP_DELETED=1`**, **`SNAP_PARENT_REMOVED_EMPTY=1`**).
- **Joint Adjudicated R1 Disposition:** **`NEEDS-FIX (HOLD UPSTREAM PRS PENDING R2 REMEDIATION; CORE MATH & 20/20 ZERO-AXIOM LEAN 4.36.0 BUILD VERIFIED)`** — **`HIGH=1, MED=8, LOW=8`**
  - **Raw External Verdicts:**
    - `vibe` (`3.1.4`, `mistral-large-4-0`): **`NEEDS-FIX | HIGH=0 | MED=3 | LOW=4`**
    - `qwen` (`0.29.0`, `qwen4-max`): **`NEEDS-FIX | HIGH=1 | MED=7 | LOW=7`**
  - **Adjudication Summary:** Live deterministic verification confirms that **the core `20/20` pure-`Init` Lean `4.36.0` build and underlying mathematical results are sound**: isolated `lake build`, `lake env leanchecker --fresh ContractiveBirkhoffAndCRT`, `lake env lean VerifyAxioms.lean`, and `verify_s208_exact.py --check --live-lean` all pass `RC=0` (`LIVE_LEAN_STANDALONE_EXACT_MATCH=1`, `20/20` `'ContractiveBirkhoffAndCRT.<thm>' does not depend on any axioms`, `packages=[]`, `0` external imports, `0` `Classical.choice`/`propext`/`Quot.sound`/`sorryAx`); `3x -I` `--check` parity passes (`343 B`, `88485f4a...`); `--test` passes (`2/2`, `10.429s`); `aletheia 2.1.0 mutate` kills `163/163` (`100.0%`); `aletheia 2.1.0 audit-check` passes (`10/10` files, `2/2` Lean files, `1/1` R4 script); and independent Python checks confirm all `5/5` CRT and `3/3` RRNS Bézout witnesses, `math.sin(1 deg)` inside `[0.01745240643711, 0.01745240643745]`, and sexagesimal `[1, 2, 49, 43, 11, 14]`. However, **`1` `HIGH` gate/report integrity gap** and **`8` `MED` formalization, parity, BF16 framing, R5, and parser/AST defects** require R2 closure before opening upstream PRs.

---

## 1. CLI Provenance & Snapshot Isolation Log

| Verifier CLI | Model ID | Exact Invocation Flags | Snapshot Manifest SHA-256 (`10` files) | Usage / Exit | Raw External Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`vibe` (`3.1.4`)** | `mistral-large-4-0` | `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 timeout 380 $HOME/.local/bin/vibe --workdir <RO_SNAP_DIR> --model mistral-large-4-0 --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text --output-dir <OUT_DIR> --prompt-file <BLIND_PROMPT_VIBE>` | `857e96f60e059a7f64ac79455e49d098a413f9fba3a59a614881963983ae4230` (`10` files, `0444`) | `RC=0` (`4` steps, `read_file`-only, bash/write/delegation disabled; `265,926` in / `162,304` cached / `7,712` out / `273,638` total tok; text `76 L`, `9,326 B`, `0eea8814...`) | **`NEEDS-FIX \| HIGH=0 \| MED=3 \| LOW=4`** |
| **`qwen` (`0.29.0`)** | `qwen4-max` | `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 timeout 630 qwen -m qwen4-max --approval-mode plan --chat-recording=false --safe-mode --advisor off --allowed-tools read_file grep_search glob --exclude-tools edit write_file run_shell_command enter_worktree exit_worktree agent save_memory manage_memory --max-session-turns 48 --max-wall-time 600s --output-format stream-json "$(cat <BLIND_PROMPT_QWEN>)"` | `857e96f60e059a7f64ac79455e49d098a413f9fba3a59a614881963983ae4230` (`10` files, `0444`) | `RC=0`, `subtype=success, is_error=false` (`10` turns, `23` `read_file` + `7` `grep_search` = `30` read-only tools; `954,601` in / `797,956` cache read / `53,023` out / `1,007,624` total tok; `509,918 ms`; JSONL `61 L`, `224,302 B`, `1528591f...` / result `134 L`, `20,053 B`, `53c86c40...`; initial 28-turn attempt exited `RC=53` before final report) | **`NEEDS-FIX \| HIGH=1 \| MED=7 \| LOW=7`** |

### Audited `Track S208` File Manifest (`TARGET_PARITY_OK=1`, `SNAP_DELETED=1`)
- `ContractiveBirkhoffAndCRT.lean` (`6285140e398a9b5fbeadb3c4735e8b73e93b2dc16354a8530f78de69328b2d37`, `117,278 B`, `2,394 L`)
- `VerifyAxioms.lean` (`967f457ae3ec9e990f20ce363955e5fdde34d74fcac000258cd1790febb4cd8e`, `1,850 B`, `27 L`)
- `verify_s208_exact.py` (`5845402306b72815a6becc7cf81e447366b97f17af151f62e2f108e2eba5d680`, `103,818 B`, `2,037 L`)
- `PREREG_S208.json` (`f99dda6bdad3a75e273968e61c672837135979282674c1ef8a2bdb2a33d29da8`, `2,761 B`, `72 L`)
- `STAGE1_VERDICT.json` (`0a16dbdb50e27d8e50ee09c0a6197be23afb9674134b2a66e2ace64422376638`, `7,517 B`, `195 L`)
- `STAGE1_REPORT.md` (`72ad7bf6acd46a4d6f96bbd32d2948ac6138feee05ad4de11a395897f478166e`, `7,630 B`, `65 L`)
- `axiom_audit.log` (`cc2796736eb5863cba2c5cc33b3f881b7a5b5fec8e14dc9eb490e54de5756762`, `1,892 B`, `20 L`)
- `lakefile.toml` (`8f3a5196cd56769a3dc40d5e9b2ca0f57ea74ec67b76f3b7c7e088cd6d5c02f1`, `149 B`, `6 L`)
- `lake-manifest.json` (`1f835b70d56f6cf3e3e6470ec3854c6b12b5b11e5ae05b525cb5d1d1ad17ecfe2`, `131 B`, `5 L`)
- `lean-toolchain` (`582a63f8f9c5128067b88778c1051cf1464c3ca9d57b9325025c051c29b774a`, `25 B`, `1 L`)

---

## 2. Adjudicated `HIGH` Findings (`1` — Hold Upstream PRs Pending R2)

1. **`S208-H1` [`Qwen HIGH-1` + `Vibe LOW-2`] — PREREG kill gate `pure_q_ast_and_r5_and_audit_pass` is silently renamed and weakened to `pure_q_ast_and_r5_pass`, while `STAGE1_REPORT.md` unconditionally claims `lake build` + `leanchecker --fresh RC=0` on the static-only default path.**
   - **Location:** `PREREG_S208.json:49`; `verify_s208_exact.py:1372-1404, 1446, 1688-1695, 2008-2022`; `STAGE1_VERDICT.json:14`; `STAGE1_REPORT.md:17`.
   - **Evidence:**
     - `PREREG_S208.json:49` specifies the 5th kill gate key `pure_q_ast_and_r5_and_audit_pass` requiring `0` AST violations, `24/24` R5 controls, `3x -I` bit-identical `--check`, `aletheia mutate 100%`, and `aletheia audit-check PASS`. However, `verify_s208_exact.py:1688-1694` emits a different key `pure_q_ast_and_r5_pass` checking only `ast_check` (`4` zeros) and `controls_killed == 24`, without ever reading or validating `prereg["kill_gates"]` or verifying `3x -I` / `mutate` / `audit-check`.
     - In default `--write` and `--check` (`run_live_lean=False`), `verify_lean_artifacts` (`:1372-1404`) only pattern-matches `ContractiveBirkhoffAndCRT.lean` and string-compares `axiom_audit.log`, never compiling or running `leanchecker` or `VerifyAxioms.lean`. Yet `render_stage1_report` (`:1446`) unconditionally writes `` `lake build` + `leanchecker --fresh` `RC=0` `` into `STAGE1_REPORT.md:17`, and `STAGE1_VERDICT.json` omits any `axiom_verification_mode` field (unlike stdout `:2022`).
   - **Impact:** Persisted `overall_pass = true` ("5/5 kill gates PASS") and `STAGE1_REPORT.md:17` over-claim what `--write`/`--check` actually executed and drop the PREREG's audit/mutate/`3x -I` gate binding. *(Externally, our live R1 run independently confirmed `live-lean`, `3x -I`, `163/163 mutate`, and `audit-check` all pass.)*
   - **Fix Required:** Bind verdict `kill_gates` keys dynamically against `prereg["kill_gates"]` (or pass/record external receipts for `3x -I`, `mutate`, and `audit-check`, or align PREREG key/scope cleanly), persist `axiom_verification_mode` inside `STAGE1_VERDICT.json`, and condition the `` `lake build` + `leanchecker --fresh` `RC=0` `` prose in `render_stage1_report` on `run_live_lean=True` (or require `--live-lean` during `--write`).

---

## 3. Adjudicated `MED` (`8`) & `LOW` (`8`) Findings

### `MED` Findings (`8`)
1. **`S208-M1` [`Vibe MED-1` + `Qwen MED-4`] — Theorems 16 (`os2_crt4_251_253_255_256_bijection_and_hom`, `ContractiveBirkhoffAndCRT.lean:1951-2012`) and 17 (`os2_alt_127_128_255_bijection_and_hom`, `:2023-2063`) omit the `+`/`*` ring homomorphism despite `_and_hom` in their names.** Both prove only `psi ∘ phi = id` and `phi ∘ psi = id`, unlike Theorems 14 (`:1770`) and 15 (`:1859`) which include the explicit `∀ a b` `+` and `*` homomorphism conjuncts. Add the `hhom` conjuncts using `eucMod_mod_mul_left`/`right` + `eucMod_add`/`mul` (or drop `_and_hom` from the names).
2. **`S208-M2` [`Vibe MED-2` + `Qwen MED-3`] — Theorem 12 (`kashi_cmhc_km_unified_isomorphism`, `ContractiveBirkhoffAndCRT.lean:1485-1511`; `STAGE1_REPORT.md:50`) contains no `cmHC` / Birkhoff matrix bridge and bounds the scaled `kmStep 3 8 1 g` (`= 8 * KM_{3/8}(g)`).** Conjunct 1 bounds `625 * |kmStep 3 8 1 g x - kmStep 3 8 1 g y| ≤ 3128 * |x - y|` (Lipschitz `3128/625 > 1` prior to unstated division by `8`), conjunct 2 isolates `5*625 + 3 = 8*391 ∧ 391 < 625` via `decide`, and no `cmhcEntry` or doubly-stochastic operator appears anywhere. Either formalize the `cmHC <-> KM` link on `cmhcEntry` and state the `8 * 625` bound on `KM_{3/8}`, or rename to reflect `km38_kashi_391_625_contraction` and soften the `N2` claim.
3. **`S208-M3` [`Vibe MED-3` + `Qwen MED-5`] — Theorem 20 (`os2_freivalds_gf2p61_clean_sound`, `ContractiveBirkhoffAndCRT.lean:2362-2392`) proves an `Int` grand-sum completeness identity, omitting `mod (2^61 - 1)` and `1/p` soundness.** The statement proves `C = A*B -> sum_i (C r)_i = sum_i (A (B r))_i` (collapsing row-vector equality `(C r)_i = (A (B r))_i` into a grand sum `sumN m` despite proving it per-row inside `:2370-2391`), never calls `eucMod freivaldsPrime`, and does not formalize the probabilistic false-pass bound when `C ≠ A*B`. Rename to `_clean_complete`, expose row-wise `∀ i < m`, and add `eucMod freivaldsPrime`.
4. **`S208-M4` [`Qwen MED-1`, Live-Verified] — Reported BF16 `_gpd` counts (`1200/1200` random, `200/200` ULP-masked) are 100% clean-noise false positives, and `check_clean_abft_baselines` omits BF16 clean-FP checks.** Live evaluation of clean uncorrupted `C16_bf16` against `tau_gpd = 786133889/250000000000000` (`≈ 3.1445e-6`) confirmed **`15/16` clean rows exceed `tau_gpd`** (`max_rel = 13/123 ≈ 0.105691`), while `check_clean_abft_baselines` (`verify_s208_exact.py:874-877`) checks only `rrns_ok` and `freiv_ok`. Thus `bf16_abft_random_caught_gpd = 1200` and `ulp_masked_bf16_caught_gpd = 200` (`STAGE1_VERDICT.json:139,153`) measure clean-matrix false alarms rather than fault detection. Add a clean-FP assertion and annotate or drop `_gpd` detection counters.
5. **`S208-M5` [`Qwen MED-2`, Live-Verified] — Law-5 claim (`STAGE1_REPORT.md:55`, `verify_s208_exact.py:1484`: `"0/200 on exact BF16 checksum collisions regardless of tau >= 0"`) is falsified by `ulp_masked_bf16_caught_gpd = 200`.** For `0 <= tau < 13/123` (`max_clean_rel`), the clean residual alone exceeds `tau` on `15/16` rows and flags all `200/200` ULP-masked cases. Qualify Law 5 item 3 to `"regardless of any zero-false-positive threshold tau >= bf16_clean_max_rel_q (13/123)"`.
6. **`S208-M6` [`Qwen MED-6`] — Two R5 controls (`r5_km_eta_divergent`, `r5_kashi_lipschitz_breach`, `verify_s208_exact.py:1555-1556`) fail early on `PREREG_*_MISMATCH` (`:534,537`) instead of exercising mathematical guards.** Both call `verify_km_s206_and_kashi`, tripping the hardcoded PREREG constant pins before reaching `check_km_spectral_damping` (`KM_NONEXPANSIVE_FAIL`) or `check_kashi_step_contract_and_map` (`KASHI_CONTRACTION_FAIL`). Route these controls through the domain math guards directly and retain PREREG tamper tests separately.
7. **`S208-M7` [`Qwen MED-7`, Live-Reproduced] — RRNS domain/predicate mismatch between Lean Theorem 19 (`[0, 16193265)` unsigned) and Python `rrns_check_matrix` (`[-8096632, 8096632]` signed decode).** Lean Theorem 19 (`ContractiveBirkhoffAndCRT.lean:2217-2226`) checks unsigned `eucMod 256 (psi3_os2 ...) = r4'` for `y < 16193265`, whereas `rrns_check_matrix` (`verify_s208_exact.py:834-835`) applies `crt_signed_decode(val_u, 16193265)` before `% 256`. Because `16193265 % 256 = 241 != 0`, live test on clean unsigned `y = 10,000,000 ∈ [0, 16193265)` returned `False` (`RRNS_UNSIGNED_10M_FALSE_ALARM=True`), contradicting `STAGE1_REPORT.md:54`'s `[0, 16193265)` claim. Sound inside `|C| <= 8,096,632` (covering `64x64` INT8 GEMM `|C| <= 1,048,576`); enforce `|val| <= m3_prod // 2` explicitly or align both sides on unsigned/signed range.
8. **`S208-M8` [`Vibe LOW-4` + `Qwen LOW-1` + Live Repros] — Bypassable AST purity gate, unstripped Lean regex parsing, `lake-manifest.json` non-dict crash, and residual `bool==int` helper gaps.** Live reproduction confirmed:
   - `check_ast_zero_float_zero_div_zero_assert` (`verify_s208_exact.py:228-276`) passes `(1).__truediv__(2)`, `pow(2, -1)`, `from fractions import Fraction as F; F("0.375")`, and `s = "0.375"; Fraction(s)` with `0` flags (`verify_s208_exact.py` itself uses 3-arg integer `pow` at `:765`);
   - `verify_lean_artifacts` runs `pub_thms` (`:1333`) and `parse_lean_constants` (`:1369`) on raw unstripped `src_text` instead of `cleaned_src` (live repro: prepending `-- def cmhcGammaNum : Nat := 97` shadows `def cmhcGammaNum : Nat := 999`), while `strip_lean_comments_and_strings` (`:1150-1202`) misparses Lean char literal `'"'` and swallows subsequent `sorry`;
   - `manifest.get("packages")` (`:1329`) raises `AttributeError` if `lake-manifest.json` is a JSON list; and helper guards such as `check_crt_gemm_and_vpmaddubsw(False, False, False, ...)` (`:869`) and `check_kashi_sexagesimal_and_iso([True, 2, 49, 43, 11], ...)` (`:527`) accept `bool` via `== 0` / `==` (core primitives and `strict_json_equal` properly reject `bool`).

### `LOW` Findings (`8`)
1. **`S208-L1` [`Vibe LOW-1` + `Qwen LOW-2`]:** Several `PREREG_S208.json` fields (`expected_r5_controls`, `expected_theorem_count`, `allow_packages`, `forbidden_axioms`, `freivalds_mersenne_exp`, `smith_priority_q`, `execution_mode`, `lean_spec.module/verify_module`, `kashi_num_iters` bounds) are not dynamically cross-checked against script constants (covered indirectly only by `PINNED_PREREG_SHA256`).
2. **`S208-L2` [`Vibe LOW-3`]:** `cross_bind_lean_constants` (`verify_s208_exact.py:1255-1257`) compares `m3Product`/`m4Product`/`altProduct` against hardcoded integer literals rather than products computed from PREREG moduli lists.
3. **`S208-L3` [`Qwen LOW-3`]:** Theorems 5 (`ContractiveBirkhoffAndCRT.lean:1135`) and 8 (`:1306`) pair universal abstract recurrences with standalone `by decide` numeric sanity conjuncts (`97^4`, `3/640`, `237/20480`, `165/20480`) without instantiating the universal recurrence hypotheses inside Lean.
4. **`S208-L4` [`Qwen LOW-4`]:** `kashi_chord_wall` (`verify_s208_exact.py:619`) emits hardcoded `2*k + 2` instead of computing bit-loss from Theorem 13's `D, c, s, B` model, and `check_kashi_sexagesimal_and_iso` (`:527`) pins only `digits[:5]` while emitting 6 digits (`[1, 2, 49, 43, 11, 14]`).
5. **`S208-L5` [`Qwen LOW-5`]:** `check_cmhc_perp_step` (`verify_s208_exact.py:335-348`) returns `||P_gamma x||_inf / ||P x||_inf` after checking `y_g == gamma * y_p`, circularly measuring `gamma` rather than checking `||P_gamma x||_inf / ||x||_inf`.
6. **`S208-L6` [`Qwen LOW-6`]:** `STAGE1_REPORT.md:48` / `verify_s208_exact.py:1477,1708` describe the external baseline as `"76% KT-1 FAIL"` alongside `assay_gpu_pinned_ref_catch_q = "304/400"` (`= 76%` *catch*, `24%` *miss*), which is hardcoded at `:1142` without PREREG pinning.
7. **`S208-L7` [`Qwen LOW-7`]:** ULP CRT lane (`verify_s208_exact.py:1099-1101`) applies truncated `delta_int = floor(v_new - v_old)` (`1` if `0`), odd-`idx` faults (`:1053`) omit `rrns_check_matrix`, and single-entry faults with `r_j ∈ [1, p)` make 2-round Freivalds deterministic on round 1 without testing multi-entry cancellation.
8. **`S208-L8` [`Vibe LOW-4` + Lean Hygiene]:** `strip_lean_comments_and_strings` lacks `"""` triple-string handling; `lakefile.toml` options (`moreLeanArgs` etc.) are uninspected in static mode; and `STAGE1_REPORT.md:32` prints reduced `"33/4096"` while Theorem 8 (`:1315`) & `r5_stale_report_rejected` (`:1625`) use unreduced `165/20480` (equal rationals).

---

## 4. All `20/20` Lean `4.36.0` Theorems Soundness & Axiom Matrix

| # | Theorem (`ContractiveBirkhoffAndCRT.lean:line`) | 0-Axiom | Non-Vacuous & Sound | Scope / Adjudication Note |
|---|---|---|---|---|
| 1 | `birkhoff_linf_nonexpansive` (`970`) | `0` | Yes | Universal row-stochastic $\ell_\infty$ bound |
| 2 | `birkhoff_l1_conservation_and_nonexpansive` (`995`) | `0` | Yes | Universal column-stochastic mass conservation & $\ell_1$ bound |
| 3 | `cmhc_barycenter_mixture_doubly_stochastic` (`1041`) | `0` | Yes | Cleared `D*S*n` mixture preserves nonnegativity, row/col sums |
| 4 | `cmhc_zero_mean_subspace_exact_contraction` (`1084`) | `0` | Yes | Exact `1^perp` annihilation, $\alpha$-contraction, constant invariance |
| 5 | `cmhc_multi_step_geometric_decay` (`1135`) | `0` | Yes | Universal induction + standalone `97^4 < 100^4` `decide` (`S208-L3`) |
| 6 | `km_contractive_step_bound` (`1174`) | `0` | Yes | Universal KM bound + strict contraction for $0 < a, L_n < L_d$ |
| 7 | `s206_km_eta_3_8_contraction_spectrum` (`1235`) | `0` | Yes | Exact `[-1,1]`, `[-1,0] <= 5/8`, and `-1 -> 1/4` KM bounds |
| 8 | `s206_quantized_loop_error_amplification` (`1306`) | `0` | Yes | Universal 1-step + affine `geomSum` + `decide` ratios (`S208-L3`) |
| 9 | `kashi_cubic_banach_contraction_pure` (`1380`) | `0` | Yes | Universal $y^3 - x^3 < p(y - x)$ from $3B^2 < p$ |
| 10 | `kashi_sin1_contraction_factor_625_pure` (`1409`) | `0` | Yes | Exact cleared `1/625` Al-Kāshī contraction on `[0, M]` |
| 11 | `kashi_sin1_iterated_625_decay` (`1454`) | `0` | Yes | Global `1/625` contraction decay + `625^4` `decide` |
| 12 | `kashi_cmhc_km_unified_isomorphism` (`1485`) | `0` | Partial | No `cmHC` bridge; bounds `8*KM_{3/8}` + `decide` `391/625` (`S208-M2`) |
| 13 | `kashi_cancellation_chord_wall_pure` (`1515`) | `0` | Yes | Exact rationalized chord identity + $0 < 2D-s$ + bit-loss wall |
| 14 | `crt2_general_bijection_and_hom` (`1770`) | `0` | Yes | Universal Bézout bijection + `+`/`*` ring homomorphism |
| 15 | `os2_crt3_251_253_255_bijection_and_hom` (`1859`) | `0` | Yes | Full bijection + `+`/`*` ring homomorphism (`M3 = 16,193,265`) |
| 16 | `os2_crt4_251_253_255_256_bijection_and_hom` (`1951`) | `0` | Partial | Full bijection (`M4 = 4,145,475,840`); `+`/`*` hom omitted (`S208-M1`) |
| 17 | `os2_alt_127_128_255_bijection_and_hom` (`2023`) | `0` | Partial | Full bijection (`M_alt = 4,145,280`); `+`/`*` hom omitted (`S208-M1`) |
| 18 | `os2_crt_int8_dot_exact_and_no_vpmaddubsw_sat` (`2068`) | `0` | Yes | Universal $K \le 64$ dot bound in `M3`/`M_alt` + `-65280 < -32768` |
| 19 | `os2_rrns_251_253_255_256_fault_detection` (`2217`) | `0` | Yes | Universal iff single-channel detection on `y < M3` (`S208-M7`) |
| 20 | `os2_freivalds_gf2p61_clean_sound` (`2362`) | `0` | Partial | `Int` grand-sum completeness only; no `mod p` / `1/p` bound (`S208-M3`) |

---

## 5. Deterministic CPU-Only & Independent Verification Ledger

1. **Live Lean `4.36.0` Kernel & Axiom Audit (Isolated Temp Build + `--check --live-lean`):**
   - **`PASS`** — Standalone isolated `lake build` (`Build completed successfully (4 jobs)`), `lake env leanchecker --fresh ContractiveBirkhoffAndCRT` (`RC=0`), and `lake env lean VerifyAxioms.lean` (`RC=0`) all succeeded with `LIVE_LEAN_STANDALONE_EXACT_MATCH=1` against `axiom_audit.log` (`20/20` zero-axiom theorems, `0` `Classical.choice`, `0` `propext`, `0` `Quot.sound`, `0` `sorryAx`, `packages=[]`). `verify_s208_exact.py --check --live-lean` passed `RC=0` (`axiom_verification_mode = "live_lean_kernel_and_pinned_log"`, `payload_sha256 = df65a2aa93f2140d5de92ab756df46685592c544fd812053f8299ff9c15c5ec4`).
2. **`3x -I` Parity & `--test` (`verify_s208_exact.py` under `-I -B`, `-I -O -B`, `-I -B -W error`):**
   - **`PASS`** — `RC=0`, bit-identical stdout (`343 B`, `sha256 = 88485f4a1db15f12a2d3a785bbf6f6a7e96c8acc59ab7dce8654c1c3bd739f3b`): `overall_pass = true`, `lean_theorems_zero_axioms = 20`, `bf16_random_catch_q = "557/1200"`, `crt_random_catch_q = "1"`, `ulp_bf16_caught = 0`, `ulp_crt_caught = 200`, `r5_controls_killed = 24`; `--test` `Ran 2 tests in 10.429s, OK`.
3. **`aletheia 2.1.0 mutate` (`verify_s208_exact.py --work-root . --add-cwd --guards require_ok --test-cmd "python3 -I -B verify_s208_exact.py --test" --max-mutants 0 --workers 4 --json`):**
   - **`PASS`** — `163/163` mutants killed (`100.0%`, `0` survivors, `truncated = false`, `null_mutant = passed`).
4. **`aletheia 2.1.0 audit-check` (`--lean-audit --allow-project-import ContractiveBirkhoffAndCRT --scripts verify_s208_exact.py --safety-scan --include-host-hygiene --strict-ancestors --json`):**
   - **`PASS`** — `RC=0`, `10/10` files scanned, `2/2` Lean files clean, `1/1` R4 script `PASS`, `0` CRLF, `0` `__pycache__`, `0` leaks, `0` bare asserts, `0` safety findings, `0` ancestor permission findings, `0` symlinks.
5. **Independent Pure-Python Verification & Live Reproductions:**
   - Verified `5/5` CRT Bézout identities, `3/3` RRNS `mod 256` Bézout identities, `math.sin(math.radians(1.0)) = 0.01745240643728` inside `k4 = [0.01745240643711, 0.01745240643745]`, and sexagesimal `[1, 2, 49, 43, 11, 14]`.
   - Live-verified `clean_rows_gt_tau_gpd = 15/16` (`max_rel = 13/123` vs `tau_gpd = 3.1445e-6`; unmodified `B16` `max_rel = 7/36`); live-reproduced `RRNS_UNSIGNED_10M_FALSE_ALARM=True` (`S208-M7`), AST bypasses (`(1).__truediv__(2)`, `pow(2, -1)`, aliased/variable `Fraction`), `bool==int` helpers, `-- def cmhcGammaNum : Nat := 97` comment shadow, and char-literal `'"'` `sorry` swallow (`S208-M8`). Snapshot parity verified post-audit and deleted cleanly (`SNAP_DELETED=1`).
