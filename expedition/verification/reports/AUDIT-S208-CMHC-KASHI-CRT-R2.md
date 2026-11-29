# SOP-11 / SOP-20 R2 External 2-CLI Adversarial Re-Audit Report — Track S208 (`EXP-Q105c`: `cmHC` Birkhoff, KM `eta=3/8`, Al-Kāshī `1/625`, & `OS2-Xe` INT8 CRT)

- **Audit Target:** `$HOME/Projects/expedition/track-s208-cmhc-kashi-crt/` (`10` files, `6,042` lines, `310,021` B) — pre-PR closure audit for `Foundation-0/math0`, `Foundation-0/bayt-al-hikma`, and `Moissanite-Labs/silikernels`.
- **Prior Baseline:** `AUDIT-S208-CMHC-KASHI-CRT-R1.md` (`7ff7efcbf3d0aafa481b28fab5b73cb18cec817223fe41890f69465babfa10dd`, `1H + 8M + 8L = 17` findings).
- **Upstream Claimed Verdict:** `STAGE1_VERDICT.json` (`b16f2a9706a91d4439b3673d5d1f2f50f730bf9bbb29e8261d6182619edd85a3`): `overall_pass = true`, `5/5` `kill_gates = true`, `lean_verification_mode = "live_lean_verified"`, `20/20` pure-`Init` Lean `4.36.0` theorems (`0` axioms), `32,768/32,768` INT8 CRT matches (`0` mismatches), `1200/1200` random + `200/200` ULP-masked CRT+Freivalds vs calibrated `557/1200` + `0/200` BF16 ABFT (`0/16` clean FP), `24/24` `R5` controls killed, `payload_sha256 = 57c8c14a224a1ae44876503375172a0fc02d6c51733441b6ce0c2e94a0f5cd29`.
- **CPU-Only & Anti-Monoculture Compliance:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `0` GPU/PyTorch/Claude/Muse invocations, `0` `__pycache__`/`.lake`/symlinks retained in target dir), blind prompts (`BLIND_PROMPT_OK=1`, zero model/vendor/tier/CLI/SOP/council/home-path strings), isolated read-only snapshot `$HOME/.cache/aletheia-snaps/s208_r2_audit/snap/` (`PYTHONDONTWRITEBYTECODE=1`, `0444`/`0555`, `TARGET_PARITY_OK=1`, `SNAP_MANIFEST_OK=10/10`, shared SHA-256 `b128a80fede70e92cc936106f35c307c8bc422450275e9c3d44694e88ee7ddaa`, `POST_AUDIT_SNAP_PARITY=1`), deleted cleanly post-verdict (**`SNAP_DELETED=1`**, **`SNAP_PARENT_REMOVED_EMPTY=1`**).
- **Joint Adjudicated R2 Disposition:** **`PASS (CLEARED FOR FOUNDATION-0/{MATH0, BAYT-AL-HIKMA} & MOISSANITE-LABS/SILIKERNELS PRS; S208-H1 & 7/8 R1 MED CLOSED; 0 HIGH; 2 NON-BLOCKING VERIFIER-HARDENING MED + 7 LOW)`** — **`HIGH=0, MED=2, LOW=7`**
  - **R1 Closure Scorecard:** **`15/17 CLOSED` (`1/1 HIGH`, `7/8 MED`, `7/8 LOW`)**, **`2/17 PARTIAL`** (`S208-M8`, `S208-L5`), **`0 OPEN`**.
  - **Raw External Verdicts:**
    - `vibe` (`3.1.4`, `mistral-large-4-0`): **`PASS | HIGH=0 | MED=0 | LOW=2`**
    - `qwen` (`0.29.0`, `qwen4-max`): **`NEEDS-FIX | HIGH=0 | MED=2 | LOW=6`**
  - **Adjudication Summary:** Live deterministic verification confirms that **`S208-H1` and `7/8` R1 `MED` blockers (`S208-M1..M7`) are closed, `0` `HIGH` findings remain, and all `20/20` pure-`Init` Lean `4.36.0` theorems are non-vacuous and zero-axiom**: isolated `lake build` (`939ms`), `lake env leanchecker --fresh ContractiveBirkhoffAndCRT` (`RC=0`), `lake env lean VerifyAxioms.lean` (`RC=0`, `EXACT_LOG_MATCH=1`, `20/20` `'ContractiveBirkhoffAndCRT.<thm>' does not depend on any axioms`, `packages=[]`), and default `--check` (`--live-lean`, `RC=0`) all pass; `3x -I` `--check` parity passes (`440 B`, `eca3809750ef473be1ee553657e16c7d665cae2e0e30b0fc2b7fd0dad2ee9c38`); `--test` passes (`2/2`, `5.807s`, `24/24` R5 controls killed); `aletheia 2.1.0 mutate` kills `194/194` (`100.0%`); and `aletheia 2.1.0 audit-check` passes (`10/10` files, `2/2` Lean files, `1/1` R4 script, `0` leaks/safety/CRLF/pycache). Remaining `2` `MED` and `7` `LOW` items are strictly non-blocking verifier-hardening or minor presentation/formalization scope notes (`R2-M1` `builtins`/`__globals__` AST gate hardening; `R2-M2` static-mode `set_option`/`leanOptions` hygiene).

---

## 1. CLI Provenance & Snapshot Isolation Log

| Verifier CLI | Model ID | Exact Invocation Flags | Snapshot Manifest SHA-256 (`10` files) | Usage / Exit | Raw External Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`vibe` (`3.1.4`)** | `mistral-large-4-0` | `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 timeout 380 $HOME/.local/bin/vibe --workdir <RO_SNAP_DIR> --model mistral-large-4-0 --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text --output-dir <OUT_DIR> --prompt-file <BLIND_PROMPT_VIBE>` | `b128a80fede70e92cc936106f35c307c8bc422450275e9c3d44694e88ee7ddaa` (`10` files, `0444`) | `RC=0` (`12` steps, `read_file`-only, bash/write/delegation disabled; `805,300` in / `676,864` cached / `5,732` out / `811,032` total tok; text `27 L`, `3,738 B`, `76648fc0...`) | **`PASS \| HIGH=0 \| MED=0 \| LOW=2`** |
| **`qwen` (`0.29.0`)** | `qwen4-max` | `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 timeout 930 qwen -m qwen4-max --approval-mode plan --chat-recording=false --safe-mode --advisor off --allowed-tools read_file grep_search glob --exclude-tools edit write_file run_shell_command enter_worktree exit_worktree agent save_memory manage_memory --max-session-turns 48 --max-wall-time 900s --output-format stream-json "$(cat <BLIND_PROMPT_QWEN>)"` *(initial `600s` run with `1000L` slice prompts truncated at `~605L` and aborted `RC=55`; `450L` batched-slice run succeeded)* | `b128a80fede70e92cc936106f35c307c8bc422450275e9c3d44694e88ee7ddaa` (`10` files, `0444`) | `RC=0`, `subtype=success, is_error=false` (`5` turns, `22` `read_file` + `7` `grep_search` = `29` read-only tools, `permission_denials=[]`; `613,685` in / `431,092` cache read / `52,538` out / `666,223` total tok; `533,648 ms`; JSONL `45 L`, `206,353 B`, `b904e9ca...` / result `73 L`, `11,169 B`, `9afadee2...`) | **`NEEDS-FIX \| HIGH=0 \| MED=2 \| LOW=6`** |

### Audited `Track S208` File Manifest (`TARGET_PARITY_OK=1`, `POST_AUDIT_SNAP_PARITY=1`, `SNAP_DELETED=1`)
- `ContractiveBirkhoffAndCRT.lean` (`6c8c3fb456bc0628a8c693a7210a92a05ae11f832b6be314c2a64c29a7bed406`, `153,096 B`, `3,072 L`)
- `VerifyAxioms.lean` (`4015b520e3089ad7ca5d82e77986f55f7d263120420de84be0b36947c24d79b6`, `1,853 B`, `27 L`)
- `verify_s208_exact.py` (`f4936a4b28020205186b73021f15b2d766ac3b7969c4d0e40315111af76c0c65`, `133,409 B`, `2,561 L`)
- `PREREG_S208.json` (`f99dda6bdad3a75e273968e61c672837135979282674c1ef8a2bdb2a33d29da8`, `2,761 B`, `72 L`)
- `STAGE1_VERDICT.json` (`b16f2a9706a91d4439b3673d5d1f2f50f730bf9bbb29e8261d6182619edd85a3`, `8,146 B`, `211 L`)
- `STAGE1_REPORT.md` (`462504b86bdee147c46ad931305f2dd4815fe4ff093fe6b9b2a4227c7a2f376b`, `8,556 B`, `67 L`)
- `axiom_audit.log` (`9d436fa0414a6bd979faac8a594eacffb1ccc290d10e779631ae208ed9378605`, `1,895 B`, `20 L`)
- `lakefile.toml` (`8f3a5196cd56769a3dc40d5e9b2ca0f57ea74ec67b76f3b7c7e088cd6d5c02f1`, `149 B`, `6 L`)
- `lake-manifest.json` (`1f835b70d5f6cf3e3e6470ec3854c6b12b5b11e5ae05b525cb5d1d1ad17ecfe2`, `131 B`, `5 L`)
- `lean-toolchain` (`582a63f8f9c5128067b88778c1051cf1464c3ca9d57b9325025c051c29b774a`, `25 B`, `1 L`)

---

## 2. R1 -> R2 Closure Verification Matrix (`15/17 CLOSED`, `2/17 PARTIAL`, `0 OPEN`)

| R1 ID | R1 Sev | R2 Closure Adjudication & Verified `file:line` Evidence | R2 Status |
| :--- | :--- | :--- | :--- |
| **`S208-H1`** | `HIGH` | `build_kill_gates` (`verify_s208_exact.py:1983-1985`) preserves PREREG key `pure_q_ast_and_r5_and_audit_pass` verbatim and binds `gate_verification_scope` (`in_script` vs `external_cli_gates_required`, `:2049-2061`); `lean_verification_mode` is persisted top-level (`STAGE1_VERDICT.json:29`) and under `part_a_lean_436` (`:56`), `render_stage1_report` (`:1737-1748`) conditions `lake build` + `leanchecker --fresh` prose strictly on `lean_mode == "live_lean_verified"`, and `--live-lean` is now default (`run_live_lean = not args.static_lean`, `:2529`) via isolated `tempfile.TemporaryDirectory()` (`:1678-1709`). | **CLOSED** |
| **`S208-M1`** | `MED` | Theorems 16 (`os2_crt4_251_253_255_256_bijection_and_hom`, `ContractiveBirkhoffAndCRT.lean:2155-2278`) and 17 (`os2_alt_127_128_255_bijection_and_hom`, `:2289-2373`) both prove full `∀ a b : Nat` `+` and `*` ring homomorphisms (`hhom`) alongside bidirectional bijection (`hleft`, `hright`). | **CLOSED** |
| **`S208-M2`** | `MED` | `cmhcKmStep` (`ContractiveBirkhoffAndCRT.lean:1605-1606`) + Theorem 12 (`kashi_cmhc_km_unified_isomorphism`, `:1614-1714`) formally bridge `cmhcEntry` doubly-stochastic `1^perp` contraction (via Theorem 4), `kmStep` (`KM_{3/8}`), `791/800 < 1`, `8`-scaled `391/625 < 1`, and `KM_1` `1/625` contraction (`R2-L2` notes framing is a contraction-bound bridge). | **CLOSED** |
| **`S208-M3`** | `MED` | Theorem 20 renamed `os2_freivalds_gf2p61_clean_complete` (`ContractiveBirkhoffAndCRT.lean:2966-3070`) and proves row-wise `∀ i < m` completeness over BOTH `Int` (`hrow_int`) AND `Z/(2^61-1)Z` (`eucMod freivaldsPrime`, `hrow_mod`), plus invertible-discrepancy (`d * inv = freivaldsPrime * q + 1`) collision uniqueness (`huniq`) and `2^61 - 1 = freivaldsPrime`; `STAGE1_REPORT.md:56` aligns scope (`R2-L5` notes numeric `1/(p-1)` & primality corollary). | **CLOSED** |
| **`S208-M4`** | `MED` | `check_clean_abft_baselines` (`verify_s208_exact.py:1054-1064, 1209-1214`) enforces `bf16_clean_fp_cal == 0`; `STAGE1_VERDICT.json:153-159` and `STAGE1_REPORT.md:37-39` drop uncalibrated `_gpd` detection counts and explicitly exclude `tau_gpd` (`15/16` clean FPs), reporting calibrated `557/1200` random (`155` exact-checksum masked) and `0/200` ULP-masked vs `1200/1200` + `200/200` CRT+Freivalds. | **CLOSED** |
| **`S208-M5`** | `MED` | `STAGE1_REPORT.md:57` (`verify_s208_exact.py:1807`) qualifies Law 5 item 3 strictly to `"regardless of any zero-false-positive threshold tau >= bf16_clean_max_rel_q (13/123)"`. | **CLOSED** |
| **`S208-M6`** | `MED` | `r5_km_eta_divergent` (`verify_s208_exact.py:1874`) routes directly to `check_km_spectral_damping` (`KM_NONEXPANSIVE_FAIL`) and `r5_kashi_lipschitz_breach` (`:1875-1883`) routes directly to `check_kashi_step_contract_and_map` (`KASHI_CONTRACTION_FAIL`), while `r5_prereg_tamper_rejected` (`:1920`) covers PREREG tampering. | **CLOSED** |
| **`S208-M7`** | `MED` | Lean Theorem 19 (`os2_rrns_251_253_255_256_fault_detection`, `ContractiveBirkhoffAndCRT.lean:2929-2961`) proves BOTH (a) unsigned `[0, 16193265)` (`eucMod 256 (psi3_os2 ...) = r4'`) and (b) centered-signed `[-8096632, 8096632]` (`rrnsSignedParity256` with `+15` offset matching `-M3 ≡ 15 mod 256`); Python `check_clean_abft_baselines` tests both `signed=True` and `signed=False` (`10,000,000` sample `:1207-1211`, live-verified `True` in both modes). | **CLOSED** |
| **`S208-M8`** | `MED` | R1 mechanisms closed: `check_ast_zero_float_zero_div_zero_assert` (`:291-368`) catches `pow()`, `__truediv__`, `importlib`, `globals`, aliased `Fraction as F`, variable `Fraction(s)`; `verify_lean_artifacts` scans `cleaned_src`/`cleaned_audit` (`:1634-1671`); `strip_lean_comments_and_strings` handles Char `'"'` (`:1376-1387`) & raw `r"..."`/`r#"..."#` (`:1390-1402`); `isinstance(manifest, dict)` checks non-dict `lake-manifest.json` (`:1628`); helpers reject `bool` via `is_strict_int`/`type(...) is bool` (live-confirmed). **However**, `import builtins; builtins.pow(2, -1)` & `(lambda: 0).__globals__` still bypass (`R2-M1`) and static-mode Lean regexes omit `set_option` (`R2-M2`). | **PARTIAL** |
| **`S208-L1`** | `LOW` | `validate_prereg_schema` (`:236-271`), `verify_km_s206_and_kashi` (`:653-659`), and `validate_crt_prereg_spec` (`:983-1019`) validate all PREREG schema/spec fields (`expected_r5_controls`, `expected_theorem_count`, `allow_packages`, `forbidden_axioms`, `freivalds_mersenne_exp`, `smith_priority_q`, `execution_mode`, `lean_spec`, `kashi_num_iters`). | **CLOSED** |
| **`S208-L2`** | `LOW` | `cross_bind_lean_constants` (`:1524-1543`) computes `int_list_product(crt["os2_moduli_3"])`, `int_list_product(crt["os2_moduli_4"])`, `int_list_product(crt["alt_moduli_3"])`, and `crt["gemm_dim"] * 128 * 128` dynamically. | **CLOSED** |
| **`S208-L3`** | `LOW` | Theorems 5 (`:1229-1230, 1254-1262`) and 8 (`:1416-1418, 1465-1484`) instantiate universal recurrences (`hdec 4`, `hmult 2`) inside Lean (`R2-L1` notes `K=1` & `e=20*E` scaling in Thm 8 remain implicit). | **CLOSED** |
| **`S208-L4`** | `LOW` | `verify_km_s206_and_kashi` (`:742-747`) computes `s_floor = int_isqrt(4 * d_rad^2 - c_chord^2)` and `(4 * b_scale^2).bit_length() - 1`; `check_kashi_sexagesimal_and_iso` (`:629`) checks all `6` digits `[1, 2, 49, 43, 11, 14]` (`R2-L4` notes floor-rounded `s_floor` corollary). | **CLOSED** |
| **`S208-L5`** | `LOW` | `check_cmhc_perp_step` (`:440-441`) enforces `norm_g <= gamma * norm_in`, **but** still returns `q_div(norm_g, norm_p)` (`= gamma`) rather than `norm_g / norm_in` (carried into `R2-L7`). | **PARTIAL** |
| **`S208-L6`** | `LOW` | `STAGE1_REPORT.md:38, 50` and `STAGE1_VERDICT.json:32, 151` clarify `"76% catch / 24% KT-1 miss 304/400"` (`assay_gpu_pinned_ref_catch_q = "304/400"`). | **CLOSED** |
| **`S208-L7`** | `LOW` | `verify_os2_crt_and_bf16_abft` (`:1273-1275`) now runs `rrns_check_matrix` on odd-`idx` word faults too, and `ulp_masked` uses rounded-nearest-integer `delta_int` (`:1316-1321`; `R2-L5` notes `randrange(1, prime_p)`). | **CLOSED** |
| **`S208-L8`** | `LOW` | `STAGE1_REPORT.md:33` clarifies `165/20480 = 33/4096`; `validate_lakefile_toml` (`:1596-1610`) bans `moreLeanArgs`/`weakLeanArgs`/`moreGlobalServerArgs`/`moreLeancArgs`/`moreLinkArgs` (`R2-M2` notes `leanOptions`). | **CLOSED** |

---

## 3. Adjudicated R2 Findings (`HIGH=0, MED=2, LOW=7` — Non-Blocking for Upstream PRs)

### `MED` Severity (Non-Blocking Verifier-Hardening Notes)

1. **`R2-M1` [Qwen `MED-1` + Live-Reproduced] (`S208-M8` PARTIAL) — AST purity gate omits `builtins` module/attr checks and `__globals__`.**
   - **Location:** `verify_s208_exact.py:301-313`.
   - **Evidence:** `banned_modules` omits `"builtins"`, and `banned_attrs` omits `pow`, `eval`, `exec`, `compile`, `round`, `getattr`, `setattr`, `delattr`, `globals`, `locals`, `vars`, `__import__`, `__globals__`. Live reproduction confirmed `import builtins; x = builtins.pow(2, -1)` and `x = (lambda: 0).__globals__` both pass `check_ast_zero_float_zero_div_zero_assert` (`AST_PROBE_*=BYPASSED`), whereas `pow(2, -1)`, `(1).__truediv__(2)`, `importlib`, `globals()`, `Fraction as F`, and `Fraction(s)` are all caught.
   - **Impact & Fix:** Non-blocking (`verify_s208_exact.py` contains `0` occurrences of `builtins`/`__globals__`/`pow`/`float`/`div`/`assert`). Add `"builtins"` to `banned_modules`/`banned_names` and `pow`/`eval`/`exec`/`compile`/`round`/`getattr`/`setattr`/`delattr`/`globals`/`locals`/`vars`/`__import__`/`__globals__` to `banned_attrs`.

2. **`R2-M2` [Qwen `MED-2`] (`S208-M8` PARTIAL) — Static-mode Lean hygiene omits `set_option` (`debug.skipKernelTC`) and `lakefile.toml` `leanOptions`.**
   - **Location:** `verify_s208_exact.py:1600, 1643-1660`.
   - **Evidence:** `forbidden_opts` (`:1600`) omits `"leanOptions"` and `forbidden_patterns` (`:1643-1660`) omits `r"\bset_option\b"` / `debug.skipKernelTC`, which under `--static-lean` would not be flagged by regexes (and `axiom_audit.log` only checks `#print axioms`).
   - **Impact & Fix:** Non-blocking (`ContractiveBirkhoffAndCRT.lean` and `lakefile.toml` contain `0` occurrences of `set_option`/`leanOptions`, and default `--live-lean` runs `leanchecker --fresh`, which passed `RC=0`). Add `"leanOptions"` to `forbidden_opts` and `r"\bset_option\b"` (or `debug.skipKernelTC`/`debug.skipFunTypeCheck`) to `forbidden_patterns`.

### `LOW` Severity (`7` Polish / Scope Notes)

1. **`R2-L1` [Qwen `LOW-1`]:** Theorem 8 (`ContractiveBirkhoffAndCRT.lean:1407-1485`) leaves `e = 20 * E` scaling implicit in `hinst` (`D=32, c=3`) and keeps `K=1` (`3*100 < 640`, `:1419`) in `decide` rather than instantiating `h1step`.
2. **`R2-L2` [Qwen `LOW-2`]:** Theorem 12 (`ContractiveBirkhoffAndCRT.lean:1605-1714`) is a shared-bound contraction unification rather than an algebraic isomorphism, and `791/800` refers to the implicit `8*D*S*n*B` scale.
3. **`R2-L3` [Qwen `LOW-3`]:** Concrete Al-Kashi map `g(x) = (sin3 + 4x^3)/3` and Lipschitz derivation from Theorem 10 live in Python (`verify_s208_exact.py:686-720`), while Theorems 10–11 stay abstract over `g`.
4. **`R2-L4` [Qwen `LOW-4`]:** Python `verify_km_s206_and_kashi` (`verify_s208_exact.py:746`) uses `s_floor = int_isqrt(4*d_rad^2 - c_chord^2)` (where `s^2 + c^2 < 4*D^2`), checking Theorem 13's conclusion on a floor-rounded corollary.
5. **`R2-L5` [Qwen `LOW-5`]:** `freivalds_2round_check` (`verify_s208_exact.py:945`) draws `randrange(1, prime_p)` (`1/(p-1)` per round rather than `1/p`), and Theorem 20 proves deterministic row-wise completeness + Bézout-conditional injectivity without formalizing probability counting or primality of `2^61-1`.
6. **`R2-L6` [Qwen `LOW-6`, Live-Verified]:** `r5_rrns_single_channel_caught` (`verify_s208_exact.py:1891`) passes non-canonical weights `[15096115, 793662, 304960]` (`% [251,253,255] = [222,1,235]`) rather than `crt_build_params([251, 253, 255])[1] = [10128855, 4032315, 2032096]` (control still fails closed `RRNS_DETECTED`; live verification uses `crt_build_params`).
7. **`R2-L7` [`S208-L5` + Vibe `LOW-2` + Lexer Note]:** `check_cmhc_perp_step` (`verify_s208_exact.py:441`) returns `norm_g / norm_p` (`= gamma`) rather than `norm_g / norm_in` (line `440` still asserts `norm_g <= gamma * norm_in`); `render_stage1_report` (`:1754`) hardcodes `$HOME/Projects/expedition/track-s208-cmhc-kashi-crt/`; and `strip_lean_comments_and_strings` (`:1442`) has no `s!"..."` `interp_stack` (zero `s!"` in Lean files). *(Refuted `Vibe LOW-1`: `--check` default runs `--live-lean`, which we independently executed with `RC=0`.)*

---

## 4. All `20/20` Lean `4.36.0` Theorems Soundness & Axiom Matrix

| # | Theorem (`ContractiveBirkhoffAndCRT.lean:line`) | 0-Axiom | Non-Vacuous & Sound | R2 Adjudication Note |
|---|---|---|---|---|
| 1 | `birkhoff_linf_nonexpansive` (`1060`) | `0` | Yes | Universal row-stochastic $\ell_\infty$ bound |
| 2 | `birkhoff_l1_conservation_and_nonexpansive` (`1085`) | `0` | Yes | Universal column-stochastic conservation & $\ell_1$ bound |
| 3 | `cmhc_barycenter_mixture_doubly_stochastic` (`1131`) | `0` | Yes | Cleared `D*S*n` mixture nonnegativity, row/col sums |
| 4 | `cmhc_zero_mean_subspace_exact_contraction` (`1174`) | `0` | Yes | Exact `1^perp` annihilation, $\alpha$-contraction, const invariance |
| 5 | `cmhc_multi_step_geometric_decay` (`1225`) | `0` | Yes | `S208-L3` closed: `hinst` instantiates `hdec 4` (`97^4 < 100^4`) |
| 6 | `km_contractive_step_bound` (`1275`) | `0` | Yes | Universal KM bound + strict contraction for $0 < a, L_n < L_d$ |
| 7 | `s206_km_eta_3_8_contraction_spectrum` (`1336`) | `0` | Yes | Exact `[-1,1]`, `[-1,0] <= 5/8`, and `-1 -> 1/4` KM bounds |
| 8 | `s206_quantized_loop_error_amplification` (`1407`) | `0` | Yes | `S208-L3` closed: `hinst` instantiates `hmult 2` (`237`, `165`; `R2-L1`) |
| 9 | `kashi_cubic_banach_contraction_pure` (`1504`) | `0` | Yes | Universal $y^3 - x^3 < p(y - x)$ from $3B^2 < p$ |
| 10 | `kashi_sin1_contraction_factor_625_pure` (`1533`) | `0` | Yes | Exact cleared `1/625` Al-Kāshī contraction on `[0, M]` (`R2-L3`) |
| 11 | `kashi_sin1_iterated_625_decay` (`1578`) | `0` | Yes | Global `1/625` decay + `625^4` `decide` (`R2-L3`) |
| 12 | `kashi_cmhc_km_unified_isomorphism` (`1614`) | `0` | Yes | `S208-M2` closed: `cmhcKmStep` + Thm 4 + KM `791/800` & `391/625` (`R2-L2`) |
| 13 | `kashi_cancellation_chord_wall_pure` (`1718`) | `0` | Yes | Exact rationalized chord identity + $0 < 2D-s$ + bit-loss wall (`R2-L4`) |
| 14 | `crt2_general_bijection_and_hom` (`1974`) | `0` | Yes | Universal Bézout bijection + `+`/`*` ring homomorphism |
| 15 | `os2_crt3_251_253_255_bijection_and_hom` (`2063`) | `0` | Yes | Full bijection + `+`/`*` ring homomorphism (`M3 = 16,193,265`) |
| 16 | `os2_crt4_251_253_255_256_bijection_and_hom` (`2155`) | `0` | Yes | `S208-M1` closed: full bijection + `∀ a b` `+`/`*` hom (`M4 = 4,145,475,840`) |
| 17 | `os2_alt_127_128_255_bijection_and_hom` (`2289`) | `0` | Yes | `S208-M1` closed: full bijection + `∀ a b` `+`/`*` hom (`M_alt = 4,145,280`) |
| 18 | `os2_crt_int8_dot_exact_and_no_vpmaddubsw_sat` (`2378`) | `0` | Yes | Universal $K \le 64$ dot bound in `M3`/`M_alt` + `-65280 < -32768` |
| 19 | `os2_rrns_251_253_255_256_fault_detection` (`2929`) | `0` | Yes | `S208-M7` closed: both unsigned `[0, M3)` and signed `[-8096632, 8096632]` iff |
| 20 | `os2_freivalds_gf2p61_clean_complete` (`2966`) | `0` | Yes | `S208-M3` closed: row-wise `Int` + `mod p` completeness & Bézout injectivity (`R2-L5`) |

---

## 5. Deterministic CPU-Only & Independent Verification Ledger

1. **Live Lean `4.36.0` Kernel & Axiom Audit (Isolated Temp Build + `--check`):**
   - **`PASS`** — Standalone isolated `lake build` (`Build completed successfully (4 jobs)`, `939ms`, `RC=0`), `lake env leanchecker --fresh ContractiveBirkhoffAndCRT` (`RC=0`), and `lake env lean VerifyAxioms.lean` (`RC=0`, `EXACT_LOG_MATCH=1`, `20/20` lines) all passed with `0` axioms (`packages=[]`, `0` external imports, `0` `set_option`). Default `verify_s208_exact.py --check` (`--live-lean`) passed `RC=0` (`lean_verification_mode = "live_lean_verified"`, `axiom_verification_mode = "live_lean_kernel_and_pinned_log"`, `payload_sha256 = 57c8c14a224a1ae44876503375172a0fc02d6c51733441b6ce0c2e94a0f5cd29`).
2. **`3x -I` Parity & `--test` (`verify_s208_exact.py` under `-I -B`, `-I -O -B`, `-I -B -W error`):**
   - **`PASS`** — `RC=0`, bit-identical stdout (`440 B`, `sha256 = eca3809750ef473be1ee553657e16c7d665cae2e0e30b0fc2b7fd0dad2ee9c38`): `overall_pass = true`, `lean_theorems_zero_axioms = 20`, `bf16_clean_fp_calibrated = 0`, `bf16_random_catch_q = "557/1200"`, `crt_random_catch_q = "1"`, `ulp_bf16_caught = 0`, `ulp_crt_caught = 200`, `r5_controls_killed = 24`; `--test` `Ran 2 tests in 5.807s, OK`.
3. **`aletheia 2.1.0 mutate` (`verify_s208_exact.py --work-root . --add-cwd --guards require_ok --test-cmd "python3 -I -B verify_s208_exact.py --test" --max-mutants 0 --workers 4 --json`):**
   - **`PASS`** — `194/194` mutants killed (`100.0%`, `0` survivors, `truncated = false`, `null_mutant = passed`).
4. **`aletheia 2.1.0 audit-check` (`--lean-audit --allow-project-import ContractiveBirkhoffAndCRT --scripts verify_s208_exact.py --safety-scan --include-host-hygiene --strict-ancestors --json`):**
   - **`PASS`** — `RC=0`, `10/10` files scanned, `2/2` Lean files clean, `1/1` R4 script `PASS`, `0` CRLF, `0` `__pycache__`, `0` leaks, `0` bare asserts, `0` safety findings, `0` ancestor permission findings, `0` symlinks.
5. **Independent Pure-Python Verification & Live Probes:**
   - Verified `5/5` CRT Bézout identities (`(u*m2)%m1==1` & `(v0*m1)%m2==1`), `3/3` RRNS `mod 256` Bézout witnesses (`inv*M_sub - q*256 == 1`), `(-16193265) % 256 == 15`, `math.sin(math.radians(1.0))` inside `[0.01745240643711, 0.01745240643745]`, and sexagesimal `[1, 2, 49, 43, 11, 14]`.
   - Live-confirmed `RRNS_UNSIGNED_10M = True` and `RRNS_SIGNED_10M = True` (`S208-M7` closed), `bool==int` helper rejections, `pow()`/`__truediv__`/`importlib`/`globals`/`Fraction as F`/`Fraction(s)` rejections, Char `'"'` / raw `r"..."` / `-- comment` Lean stripper handling, duplicate JSON key rejection, and reproduced `import builtins; builtins.pow(2, -1)` + `(lambda: 0).__globals__` (`R2-M1`) plus `crt_build_params([251,253,255])[1] = [10128855, 4032315, 2032096]` vs `:1891` (`R2-L6`). Snapshot parity verified post-audit (`POST_AUDIT_SNAP_PARITY=1`) and deleted cleanly (`SNAP_DELETED=1`, `SNAP_PARENT_REMOVED_EMPTY=1`).
