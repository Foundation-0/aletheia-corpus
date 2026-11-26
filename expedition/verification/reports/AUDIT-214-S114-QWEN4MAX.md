# External Verifier 1 Audit (`AUDIT-214-S114-QWEN4MAX`) — `track-s114-silisphere-fused-kernel-transformer/`

- **Harness & Role:** External Verifier 1 (`qwen 0.28.4 -m qwen4-max --approval-mode yolo`, session `2980e8a4-289a-4fd8-b772-a028c0100b91`), SOP-11 zero-model-pollution prompt (`PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, strictly read-only, `18/18` pre/post SHA-256 `OK`, `0` new files/`__pycache__`, `0` GPU runs).
- **Target:** `track-s114-silisphere-fused-kernel-transformer/` (`18` files; cross-checked against `notes/holosphere_kernel_transformer_2026_11_25/PREREG_S114_SILISPHERE_FUSED_ENTITY.md` & `PREREG_S114_AMENDMENT1_S107_S108_CONVERGENCE.md`).
- **Verifier 1 Scope Result:** **`PASS` on all reproducible script/mutation/statistical gates (`115/115` `aletheia mutate`, `51/51` R7 `0` diffs, `15/15 OK ×3 -I`, `audit-check PASS`), while logging `10` substantive findings (`F1–F10`: fail-open PREREG check, `2.129e-3` V1 BF16 mismatch, `T=512` `RoPE-2D-Std` vs `CayleySU2` overclaim, `1.0937` rounding, `allow_nan`, `"SFU-free"` vs SASS `MUFU`, `h14a` `cu_sha256` `8c9c40ff` != V2 `15f9b3a2`, `grade_h14a` PARTIAL rule, `H14b` arm expansion)** — see consolidated `NEEDS_FIX` blockers with Verifier 2 (`AUDIT-214-S114-EXT2.md`).

---

## Verdict

**PASS on execution/certificate/mutation gates; 10 substantive findings logged (`F1–F10`, 2 medium, 5 low, 3 informational)**

| Gate | Result |
| :--- | :--- |
| Manifest & integrity (`18` files) | `18/18` pre SHA-256 == `18/18` post SHA-256; `WEIGHTS=0, ELF=0, PYC=0, CRLF=0`; `0` user-home byte-leaks; `0` `ast.Assert` nodes in all `8` `.py` files |
| Pure-stdlib / dynamic verdicts | audit + R5 imports = stdlib only (zero `torch`/`numpy`); zero verdict-literal assignments outside `grade_*`; `H14a`/`H14b`/`H14c` derived from raw arrays + thresholds |
| Cross-bindings | `ptxas` `27/27` `0 B` spills (regs `20–61`), `cu_sha256` == `.cu` file (`15f9b3a2...`, V2/`h14bc`; `h14a` is `8c9c40ff...`); `3/3` inner `result_sha256`; `3/3` Zone-B `receipt_sha256` + telemetry + UTC windows; PREREG SHA pinned & verified when present |
| Independent `R7` recomputation | `51/51` runs (`21` H14b + `30` H14c) recomputed from raw; **`0` diffs** vs `s114_holosphere_certificate.json` |
| `3`-mode `-I` parity | R5 `15/15 OK` x3; `--check` `PASS` x3; `--standalone --json` byte-identical to stored cert x3 |
| `aletheia mutate` | **`115` total / `115` killed / `0` survived / `kill_rate 100.0%`**, verdict `PASS`, `null-mutant` passed, not truncated (`--guards require_ok --max-mutants 0 --add-cwd`) |
| `aletheia audit-check` | `PASS` (`bare_assert=0, leak=0, CRLF=0, PYC=0, safety=0, R4 scripts 2/2, unseeded RNG=0`) |

Locked verdicts reproduced cleanly: **`H14a CONFIRMED`, `H14b CONFIRMED` (`3/3` unlooped arms), `H14c FALSIFIED` (`0/2` group gates)**. Stock interpreter: Python `3.14.8`. Strictly read-only: no repo file created/modified/deleted; mutation/R5 sandboxes lived only in system temp; post-audit directory still `18` files, no `__pycache__`.

## Independent R7 Recomputation & Certificate Parity

Recomputed with an independent pure-`math` implementation (paired `t(df=2)`; exact two-sided `p = 1 - |t|/sqrt(t^2+2)`). Certificate self-hash valid: `cert_sha256 = 356c297970a2663808a25b314876c8bad848ec9f524eaa2489ec03acc4e94faf`; cert file SHA-256 `e2cd0960d3b44c6c8675066cda6b2ca653f988490e3beb86a1c49933b81bd38c`; `9/9` `pinned_file_sha256` match disk.

- **`H14b` (`21` runs, `7` arms x seeds `{42,137,2026}`; max param delta `0.001792 <= 0.005`):**

| Arm | Eq-WC T2048 vs nGPT | vs Std | Eq-WC T512 vs nGPT | Eq-Step T2048 | mJ/tok 512/2048 | C1/C2/C3 |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `CayleySU2-Unlooped` | `-11.3135%, t=-15.4256, p=0.004176` | `-20.1568%, t=-15.5471, p=0.004112` | `-4.8034%, p=0.002277` | `-7.1357%, p=0.002139` | `0.7986 / 0.8427` | `PASS/PASS/PASS` |
| `Stage1a-Cayley2x2` | `-10.8133%, t=-25.3807, p=0.001549` | `-19.7065%, p=0.002952` | `-3.7414%, p=0.009401` | `-7.4000%, p=0.000079` | `0.7960 / 0.8561` | `PASS/PASS/PASS` |
| `SU2-Unlooped` | `-10.0031%, t=-36.2244, p=0.000761` | `-18.9771%, p=0.000903` | `-3.5603%, p=0.008229` | `-6.3469%, p=0.000275` | `0.7632 / 0.8318` | `PASS/PASS/PASS` |
| `Full-Entity` | `-8.3758%, p=0.003689` | `-17.5120%, p=0.001303` | `-0.8826%, p=0.031020` | `-10.5562%, p=0.001816` | `1.3073 / 1.3576` | `PASS/PASS/FAIL` |

- **`H14c` (`30` runs, `5` arms x `S3/A5` x `3` seeds; max param delta `0.002639`):** `S_3` covariant OOD `35.299%` (`< 50.0` floor); vs `RoPE` `+15.814 pp` (`t=10.2225, p=0.009434`) yet vs `QK-Only` `+4.235 pp` (`t=1.4233, p=0.290638`) `< +15.0 pp` margin. `A_5` OOD `2.583%` (`< 15.0` floor; `+0.165/+0.038 pp`) — chance-level `1.67%` obstruction. **`FALSIFIED` `0/2`.**
- **`H14a`/`V2`:** worst FP32 `7.82e-6` / BF16 `1.95324e-3` / norm `1.8e-7` (V1), `5.87e-6` / `1.95289e-3` / `1.8e-7` (V2); Beltrami `1.192e-7`; `A_16` syndrome exact; `12L` step `0.6765x` (V1) / `0.6313x` (V2) of `RoPE`, `5.8308x` / `6.3500x` vs eager; micro `37.861x` / `46.047x`; fiber-major `348.37 GB/s = 97.6921%` Triad. All match certificate and report.
- **Cross-bindings:** `h14a.cu_sha256 = 8c9c40ff9ef7...` does **NOT** match `ptxas` `15f9b3a2cd55...` (historical V1 `9`-kernel source; see F7); `v2`/`h14bc` bind cleanly (`27/27`). `3/3` receipts: `compute_vram_mib=0`, `thermal_throttled=false`, `slowdown_active=false`, `anomalies=[]`, `started <= completed <= ended`, distinct hashes; prefixes/windows/durations/temps match report table. Corpus SHA-disjoint (train `2,570,357 B` `505a4b67...`, eval `522a66e9...`).
- **Report figure sweep:** `160` table cells auto-checked + targeted inline claims; discrepancies at `REPORT_S114_HOLOSPHERE_GPU_EVAL.md:49` (`:18`), `:119`, `:102` — see F2–F4.

## 3-Mode `-I`, Mutation & Audit-Check Gates

| Mode (`/usr/bin/python3`) | R5 suite | `--check` | `--standalone --json` |
| :--- | :---: | :---: | :---: |
| `-I -B` | `15/15 OK, rc=0` | `PASS, rc=0` | `rc=0`, bytes == cert file |
| `-I -O -B` | `15/15 OK, rc=0` | `PASS, rc=0` | `rc=0`, bytes == cert file |
| `-I -B -W error` | `15/15 OK, rc=0` | `PASS, rc=0` | `rc=0`, bytes == cert file |

Cross-mode parity: R5 stdout SHA `e3b0c442...b855` (empty) + time-normalized stderr SHA `c76b3b50...44f8` identical x3; `--check` stdout SHA `5bd2bf51...13a6` identical x3; standalone stdout SHA `e2cd0960...d38c` == stored cert file SHA x3, inner `cert_sha256 = 356c2979...4faf` x3.

- **Mutation (`publish/aletheia-fix-lean-gates-v2`):** `115` sites discovered (`70` `guard_require_call`, `40` `boundary_cmp_require`, `4` `guard_except_reject`, `1` `guard_if_reject`); `--max-mutants 0 --guards require_ok --add-cwd`: **`total=115, killed=115, survived=0, kill_rate_pct=100.0, verdict=PASS`**, `null-mutant` passed, `truncated=false` (`48.8 s`). Note: `--test-cmd` flag is required (positional arg rejected).
- **`audit-check`:** `PASS`, `rc=0` — `18` files scanned, `bare_assert_count=0`, `leak_count=0`, `crlf_count=0`, `pycache_count=0`, `safety_findings_count=0`, `r4_scripts_passed=2/2`, `unseeded_rng_warning_count=0`, ancestor-permission findings `0`. `WEIGHTS=0`/`ELF=0` confirmed.
- **Post integrity:** `18/18` SHA-256 unchanged, `0` new files, no `__pycache__`.

## Findings (`F1–F10`)

- **F1 (medium, fail-open):** `s114_holosphere_audit.py::build_certificate` — if neither the local nor `notes/holosphere_kernel_transformer_2026_11_25/PREREG_S114_SILISPHERE_FUSED_ENTITY.md` copy exists, `_resolve_prereg_path` returns `None` and the PREREG SHA check is **skipped** silently (`build_certificate` still builds with all verdicts; tampered local copy fails closed).
- **F2 (medium, report/certificate divergence + scan coverage):** `REPORT_S114_HOLOSPHERE_GPU_EVAL.md:49` claims V1 worst BF16 `2.129e-3` (and `:18` `"BF16 <= 2.13e-3"`), whereas raw audit/certificate recomputation gives `1.95324e-3` (`0.002129` occurs `2x` in `s114_h14a_gpu_results.json` outside the worst-case scan path; companion Verifier 2 identified this as `max_rel`). Both pass `5e-3`.
- **F3 (low, overclaim):** `REPORT_S114_HOLOSPHERE_GPU_EVAL.md:119` `"lowest equal-wall-clock BPB at T=512 / #1 Overall"` is false across all `7` arms: `RoPE-2D-Std` eq-WC T512 = **`2.58461`** `< CayleySU2` **`2.620282`** (shown at `:105`). True at T2048 only.
- **F4 (low, rounding):** `REPORT_S114_HOLOSPHERE_GPU_EVAL.md:102` Full-Entity Inf T2048 gross `1.0937` vs raw `3`-seed mean `1.093647` -> rounds to `1.0936`.
- **F5 (low, canonical NaN):** `_canonical_bytes` uses `json.dumps` default `allow_nan=True` — demonstrated `{"x": NaN} -> b'{"x":NaN}'`. Recommend `allow_nan=False`.
- **F6 (low, `"SFU-free"` wording):** report `:6,:19,:119` and `su2_holonomy_scan_sm86.cu:961` claim `"SFU-free pure-rational cayley_su2"`, yet receipt's SASS mix contains **`179` `MUFU.RCP` + `81` `MUFU.RSQ`** (`1.0f / (1.0f + n2)` lowers to `MUFU.RCP`). Accurate phrasing: `trig-free` (no `sincosf`), not `SFU-free`.
- **F7 (low, historical binding):** `s114_h14a_gpu_results.json` `cu_sha256 = 8c9c40ff...` (`V1`, `9/9`) != `ptxas`/current `.cu` `15f9b3a2...` (`27/27`); audit binds only `v2`/`h14bc` and never checks `h14a`'s `cu_sha256`; V1 `9/9` receipt is unshipped. Declared at report `:152`.
- **F8 (info, PARTIAL broadening):** `grade_h14a` returns `PARTIAL` when `micro < 5x` but `eager >= 2.0x`; PREREG's PARTIAL clause covers only `e2e_ratio > 1.15x`.
- **F9 (info, arm identity):** PREREG H14b arms `SiliSphere-Fused-{Unlooped,Entity}` and H14c `SU2-*-nGPT` renamed/expanded to `HoloSphere-V2-*` (audit hardcodes post-expansion names; `PREREG` arm expansion undisclosed as exploratory).
- **F10 (info, scope limits):** Table `1.3` V2 columns / Table `1.4` Params column + RoPE rows not auto-checked; convex-hull mechanism (`:144`) interpretive/consistent rather than ablated.

## Commands Executed

Executed under `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, stock `/usr/bin/python3` (`3.14.8`), zero repo writes (temp sandboxes only):
1. Batch 1 (`/usr/bin/python3 -B -I -c`): pre-SHA-256 (`18` files), hygiene/AST scans, stdlib purity, `ptxas`/receipt/inner-hash/corpus bindings, independent `R7` paired-t recomputation vs certificate + `160` report cells, `NaN`/PREREG-absence probes, SASS/`.cu` inspection.
2. Batch 2 (`/usr/bin/python3 -B -I -c`): `test_s114_holosphere_audit_r5.py` x3 `-I` (`15/15 OK x3`), `s114_holosphere_audit.py --check` x3 (`PASS`), `--standalone --json` x3 (`== cert`), `PYTHONPATH=../publish/aletheia-fix-lean-gates-v2` `aletheia mutate ... --test-cmd "/usr/bin/python3 -I -B test_s114_holosphere_audit_r5.py" --guards require_ok --max-mutants 0 --add-cwd --json` (`115/115`), `aletheia audit-check . --strict-ancestors --safety-scan --strict-unseeded --scripts s114_holosphere_audit.py test_s114_holosphere_audit_r5.py --json` (`PASS`), post-SHA-256 `18/18` unchanged.
