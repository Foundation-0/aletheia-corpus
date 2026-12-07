# External Verifier 1 Audit (`AUDIT-SILISENSE-QWEN4MAX`) — `Projects/silisense/` (`21783a0e`)

- **Harness & Role:** External Verifier 1 (`qwen 0.28.4 -m qwen4-max --approval-mode yolo`, session `355cdc36-7b07-4085-a1a7-eb3c9f6c40b6`), SOP-11 zero-model-pollution prompt (`PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, strictly read-only, `22/22` pre/post SHA-256 `OK`, `0` `/dev/video*` or `/dev/snd/*` opens verified via syscall spy, `nvidia-smi` never invoked).
- **Target:** `Projects/silisense/` (`HEAD == 21783a0e65782f9253a6af7bd8c4a94e41a63ed1`, `22` tracked files, `1` commit `DCO=1`).
- **Verifier 1 Verdict:** **`NEEDS_FIX`** (`5` mathematical / airlock / anti-Goodhart / parity defects `D1–D5` + `6` nits `N1–N6`; all `-I x3` & black-box hygiene gates green).

---

## Verdict

**NEEDS_FIX**

All mandated execution gates are green: git/DCO/hygiene/dependency-zero, `22/22` pre/post SHA-256 parity, stock-Python `11/11 OK x3` with bit-identical summaries and zero sensor opens, CPU preflight `PASS x3` bit-identical, and black-box `aletheia audit-check` `status=PASS`. However, the independent audit confirms **5 defects** — a fail-open camera-ban bypass in the airlock, a false-negative Sylvester-inertia flag in `OP3_F3`, an anti-Goodhart G4 latch gate that validates format only, a wrong rational in the quotient-fork docstring, and a **failed byte-parity claim** against the sibling `holosphere` telemetry module — plus `6` nits. For a repo whose charter is "fail-closed", `D1`/`D2`/`D3`/`D5` should be fixed before publish.

Read-only compliance: zero repo writes, zero leftover artifacts (`git status --short` empty pre and post; `22/22` hash parity), zero `/dev/video*` / `/dev/snd/*` / `/dev/media*` / `/dev/v4l*` opens in any suite/bench subprocess (independent `builtins.open` + `io.open` + `os.open` spy, count `0` x3), `CUDA_VISIBLE_DEVICES=""` throughout, `nvidia-smi` never invoked. One intentional read-only `RaplSysfsReader.discover()` on `/sys/class/powercap` was performed (returned `[]`; symlinked domain dirs skipped). The suite's own RAPL test uses a self-cleaning system `TemporaryDirectory`, not repo files.

## Repository Gates, `-I x3` Suites & Parity Receipts

### Git, DCO, hygiene, dependency zero (22 files)

| Gate | Result |
| :--- | :--- |
| HEAD pre == post | `21783a0e65782f9253a6af7bd8c4a94e41a63ed1` (match) |
| `git status --short` pre / post | empty / empty (clean) |
| Commits / DCO | `1` commit; `Signed-off-by:` present (`DCO=1`) |
| Tracked files pre / post | `22` / `22` |
| SHA-256 pre/post parity | `22/22`, mismatches `[]` |
| Content scan (all 22) | `ELF=0, WEIGHTS=0, PYC=0, CRLF=0`; user-home path leaks `0`; private slugs (`expedition`\|`aletheia`, case-insensitive) `0`; `AUDIT-*` tags `0`; `ast.Assert` `0` (`16` `.py` files) |
| `pyproject.toml` | `dependencies = []` |
| Stock `/usr/bin/python3` | `3.14.8`; `find_spec("torch")=None`, `find_spec("numpy")=None` |

### `tests/run_all.py` — 3 isolated modes, sensor spy active

| Mode | Elapsed | tests_run | skipped / failures / errors | spy opens | stdout SHA-256 |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `-I -B` | `58.0 s` | `11` | `0 / 0 / 0` | `0` | `d4941255…bafadf0` |
| `-I -O -B` | `60.8 s` | `11` | `0 / 0 / 0` | `0` | identical |
| `-I -B -W error` | `56.3 s` | `11` | `0 / 0 / 0` | `0` | identical |

- Full stdout SHA-256 (x3 bit-identical): `d494125561f979b45511ea37ff147642e5f3d9396772db8870ff073a9bafadf0`
- `summary_sha256` (x3 identical): `d676a0354b817d173baeb490a41e15ad53eb75feebd18196fe7d73fc41b225d6`
- Spy wrapped `builtins.open`, `io.open`, `os.open` beneath the runner's own guard; `sensor_open_attempts=[]` in all `3` modes. **`11/11 OK x3`.**

### `silisense/benchmarks/prereg_s115_suite.py --cpu-preflight --json` — x3

| Mode | Elapsed | rc | Verdicts | PASS |
| :--- | :--- | :--- | :--- | :--- |
| `-I -B` | `28.2 s` | `0` | `CONFIRMED` x3 | yes |
| `-I -O -B` | `27.0 s` | `0` | `CONFIRMED` x3 | yes |
| `-I -B -W error` | `28.8 s` | `0` | `CONFIRMED` x3 | yes |

Exact payload fields (identical x3): `H15a_verdict=H15b_verdict=H15c_verdict="CONFIRMED"`, `ratchet_accepted=true`, `quotient_fork_proven=true`, `delay_bw_rapl_5ms_at_20hz_stable=true`, `delay_bw_psys_80ms_at_5hz_stable=false` (**expected**: `5 Hz x 0.080 s = 0.4 >= 1/6`), `default_mode="telemetry-only"`, `camera_policy="ERR_CAMERA_FORBIDDEN"`, `H15c_selected={SiliSense-Composite-Tuner: cfg_warp_clean_float4, Scalar-TokPerSec-Tuner: cfg_aggressive_mb16_w8, Scalar-MeanWatt-EDP-Tuner: cfg_bursty_low_edp_cal}`.
- `payload_sha256` x3: `bd395ec1735fcca4f4bf3e4fe72cacfc185866333cc5e3242f54630bcb3314c1`
- stdout SHA-256 x3: `7d96c9c16af67cf1f42e02609c3766f7ecaa0b41c14712b9597c61f381e75a3f`
- `default_tuning_profile_sha256`: `18867e0aeafb4c97962d8a5af0483fdb75b622b97a0fff414b1ba1bfa163eaee`

### Black-box `aletheia audit-check` (rc=0, 223.9 s)

`status="PASS"`, `passed=true`, `failures=[]`, `allow_symlinks=false`. Exact summary fields: `ancestor_permission_findings_count=0`, `bare_assert_count=0`, `crlf_count=0`, `files_scanned=22`, `json_error_count=0`, `json_files_scanned=0`, `leak_count=0`, `lean_files_checked=0`, `lean_findings_count=0`, `lean_notices_count=0`, `n2_novelty_not_shown=0`, `non_regular_count=0`, `outside_rulings_checked=false`, `path_findings_count=0`, `pinned_mismatch_stale_count=0`, `pinned_mismatch_unknown_count=0`, `py_files_scanned=16`, `pycache_count=0`, `r4_scripts_checked=2`, `r4_scripts_passed=2`, `safety_findings_count=0`, `symlink_count=0`, `syntax_error_count=0`, `unreadable_count=0`, `unseeded_rng_warning_count=0`, `verified_n2_rows=0`, `verified_n2_without_outside_ruling=0`.
- `ancestor_permissions`: `checked_dirs=5`, `findings=[]`, `passed=true`. `safety_scan`: `clean=true`, `files_scanned=22`, `finding_count=0`.
- `r4_scripts`: `tests/run_all.py` — modes `B`/`O_B`/`B_Werror` all `rc 0`, `stdout_bytes=218`, SHA-256 `d4941255…bafadf0` (matches suite receipt), `stdout_bit_identical=true`, `skip_parity=true`. `prereg_s115_suite.py` — `3` modes `rc 0`, `stdout_bytes=789`, SHA-256 `b047103fc9eba81d1bb797111eff8299e8d645dda001f64866e04b5a8043efa3`, bit-identical x3.

### Bridge parity (`sha256sum`)

| File | SHA-256 |
| :--- | :--- |
| `silisense/holosphere_bridge.py` | `8478cb9f814b05644a95a3a497b5a9dd5881d5dba80875bc4e0733a96c0abf0b` |
| `../holosphere/holosphere/telemetry.py` | `46f3c098ea708a268b37a24eb1d249020d32b05c861f481adbf5d5db5e427001` |

**`byte_identical=false`** (see D5). Functional parity holds for the default float profile: the suite's sibling `profile_sha256()` subprocess check passed in all `3` modes, and the default-profile digest `18867e0a…` matches the preflight receipt. Canonical-hash type probe: `inter_step_cooldown_ms=0` (`int`) -> `09ae233e784ae23679950dbceb2c069129345803ae0f57b974a921f1afddfb71`; `=0.0` (`float`) -> `18867e0aeafb4c97962d8a5af0483fdb75b622b97a0fff414b1ba1bfa163eaee`; **not identical** (`JSON` fields serialize as `0` vs `0.0`; `int` round-trip stays `int`, see N2 — noting sibling `holosphere` @ `bf1bd1e`/`1fab680` already patched this to canonical `float`).

## Mathematical, Security Airlock & Bridge Audit Findings

### Defects

**D1 — Camera ban is bypassable via un-normalized paths and char-major aliases (fail-open).** `silisense/airlock.py:30` (regex), `:44` (`validate_endpoint_path`), `:46` (`str(endpoint).strip()` only). Measured: `validate_endpoint_path("/dev/./video0")` and `("/dev//video0")` both return `None` (accepted), while `os.path.normpath` of each is `/dev/video0`; `("/dev/char/81:0")` (V4L2 major-81 char alias) accepted; `("/dev/snd/../video0", auth_gate=active_gate)` accepted under Mode 2 (in Mode 1 it is misclassified as audio -> `ERR_DMIC_DISABLED_DEFAULT`). Source contains `0` occurrences of `realpath` and `0` of `.resolve(` — symlinks are never resolved by the validator (`discover()` also skips symlinked domains at `:156`, returning `[]` on real Linux `/sys/class/powercap`). The 11-identifier ban list (`/dev/video0`, `/dev/media0`, `v4l2-ctl`, `pipewire://camera`, `libcamera:0`, `ir_led`, `infrared_cam`, `tof_sensor0`, uppercase, etc.) is otherwise enforced. Fix: normalize + realpath before matching; refuse `/dev/char/81:*`.

**D2 — `OP3_F3` Sylvester inertia undercounts negative eigenvalues at zero pivots (false-negative safety flag).** `silisense/lenses.py:860` (operator), `:885` (`if piv == 0:` searches only nonzero *diagonal* entries), `:893` (`if piv < 0:`). Counterexample `T=[[1,1,0],[0,0,0],[0,0,0]]` (exact integers): `M = I - T^T T = [[0,-1,0],[-1,0,0],[0,0,1]]`; repo returns `gram_contractivity_neg_inertia=0`, `transient_overshoot_risk=false`; independent exact characteristic-polynomial + Descartes count gives **1 negative, 2 positive** (`||T||_2 = sqrt(2) > 1`, so transient overshoot is real). The zero-diagonal indefinite 2x2 trailing block needs Bunch-Kaufman-style 2x2 pivoting. Random rational sweep (60 matrices): `0` mismatches; `kappa_f3_exact_q` matched independent commutator computation `60/60`; the suite's non-normal case still flags `true`.

**D3 — G4 `pre_adaptation_latch_pinned` checks hash *format only*; pinning is never exercised.** `silisense/autotuner.py:316` (`g4_latch = bool`), `:319` (`len(set(...)) > 1`). Measured: `"0"*63 + "1"` is **accepted**; `"0"*64` refused. No code derives a digest from `PreAdaptationResidualLatch` (`silisense/governor.py:111`, frozen — mutation raises `FrozenInstanceError`, verified). The preflight pins the placeholder `sha256(b"silisense-latch-preflight")` (`silisense/benchmarks/prereg_s115_suite.py:90`) and the test pins `sha256(b"latch")` (`tests/test_governor_autotuner_bridge_r5.py:107`). The anti-Goodhart ratchet therefore cannot detect a swapped/fabricated pre-adaptation baseline. Fix: canonicalize the frozen latch, hash it, and require equality in G4.

**D4 — Quotient-fork docstring rational contradicts the computed witness.** `silisense/autotuner.py:255` claims EDP inflates "from 95/1 to **269/2**"; the witness (`:269`, `edp_bursty = energy_bursty * (sum(dt)/2)`) computes `edp_bursty_q="1275/8"` (`=159.375`), confirmed by independent exact recomputation `(60*1 + 130*3/2)/2 * (1+3/2)/2 = 1275/8`. `shared_mean_watt_q="95/1"`, `edp_steady_q="95/1"`, `quotient_fork_proven=true`. The fork proof is valid; the cited number `269/2` (`=134.5`) is wrong.

**D5 — Bridge is NOT byte-identical to `../holosphere/holosphere/telemetry.py`, contradicting the "Wire- & SHA256-Exact" / "byte-exact mirror" claim.** Measured SHA-256: `8478cb9f…` vs `46f3c098…` (`byte_identical=false`). Functional `profile_sha256()` parity for the tested profiles holds (suite `test_03` x3), but the file-level exactness advertised in `silisense/holosphere_bridge.py:1-7` and the README architecture diagram is broken (`holosphere/telemetry.py` moved ahead cleanly in commit `bf1bd1e`). Re-sync the files byte-for-byte before publish.

### Nits

- **N1** `silisense/governor.py:15,22` — `floor_to_exact_f32(1e39)` (finite `f64`, above binary32 max) raises untyped `OverflowError` instead of `SiliSenseValueError`. `NaN`/`Inf`/0/negative correctly refused (`ERR_BAD_DYADIC_ALPHA`); subnormal floors correct (`1e-45 -> 0.0`, `5e-324 -> 0.0`); `301`-value sweep: `floor <= alpha` and maximal-dyadic all true.
- **N2** `silisense/holosphere_bridge.py:126,151` (`to_dict` at `:77` performs no coercion) — `profile_sha256()` is type-sensitive: `int 0 -> 09ae233e…`, `float 0.0 -> 18867e0a…` (`D5` sibling re-sync resolves both).
- **N3** `silisense/lenses.py:269` — A3's top-level `"p_holm"` field actually carries the Westfall-Young max-`|z|` p-value (`p_max_t`), while per-lag `p_holm` entries are Holm-adjusted; naming is inconsistent (both conservative).
- **N4** `silisense/lenses.py:781` — runtime Sherman-Morrison self-check verifies only component `0` (`up0 == u0/(1+q)`). Independent exact check confirms both components hold; `max_leverage_exact_q="2250343/3203818"` matched independent recomputation, `h in [0, 1)`.
- **N5** `silisense/governor.py:27,39` — docstring `"iff f*tau < 1/6"` holds only on the principal band; `|1 - exp(-i 2 pi f tau)|` is periodic. Implemented gate `prod < 1/6` is the conservative preregistered lock; boundary `f*tau = 1/6 -> stable=false` verified.
- **N6** `silisense/benchmarks/prereg_s115_suite.py:116` — `--cpu-preflight` is parsed but inert (preflight is default path).

### Verified Clean (Independent Probes & Exact Receipts)

- **`frame64`** (`silisense/frame64.py:26,36,142,147,173,183`): `<8Q>` size `64`; `30` random full-`u64` round-trips exact; `U64_MAX` accepted; `U64_MAX+1`, `-1`, `bool`, `float` ns refused (`ERR_U64_BOUNDS`); `63`/`65`-byte buffers refused (`ERR_FRAME64_LEN`); `zone-canon-v0` refuses floats, `0x7F` DEL, control bytes, non-ASCII; length-prefixed domain leaf digest matched independent `SHA256(prefix || u64_le(len) || path || digest)`.
- **Airlock Mode 2** (`silisense/airlock.py:97,118,124`): window `(0,300]` enforced; token `len >= 8` ASCII enforced; `enable=False` refused; elapsed `25.0 s` active vs `25.001 s -> ERR_AUDIO_WINDOW_EXPIRED`; audio refused in Mode 1.
- **`OP2_SEAM3`** (`silisense/lenses.py:813,837`): monotone-stack HVG matched brute-force visibility across `100` random tie-heavy series (`0` edge/`beta_1` mismatches); `phi_asym_exact_q` matched `7x7` ordinal-curl recomputation `100/100`; monotone warp invariant.
- **`7`-tone Cole-Shunt** (`silisense/lenses.py:943`): `locked_tau_d_sec=None`/`bool -> ERR_FREE_DELAY_FORBIDDEN`; Debye 1-pole `0/35` non-collinear triples vs Cole+shunt `35/35`; determinant formula exact.
- **`5`-gate `Fraction` ratchet** (`silisense/autotuner.py:279,308`): exact boundary `1/50` pass vs `1/51` fail; tail drift `1/10` pass vs `11/100` fail; shock `7/2` pass vs `36/10` fail; float refused (`ERR_RATCHET_NON_EXACT`); tamper refused (`:161`).
- **Governor** (`silisense/governor.py:43,74,111`): `L^{5/3}` excess norm matched independent `(10^{5/3}+15^{5/3})^{3/5}` (`<1e-12`); all `7` `gate_asymmetric_step` truth-table cases matched; `cyclic_switch_dist([0,2,1])=4`; `PreAdaptationResidualLatch` frozen.
- **Statistics kernels**: radix-2 FFT vs naive DFT max error `8.539520561148519e-15`; IAAFT amplitude multiset preserved; WHT L2 energy preserved; A3/A5/A7 null calibration & positive recovery pass in suite x3.
- **RAPL probe**: `RaplSysfsReader().discover()` on `/sys/class/powercap` -> `[]` (real Linux symlinked domain dirs skipped at `:156`; wraparound tested by suite's mocked temp sysfs).

## Exact Commands Executed

Executed strictly read-only (`PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, `OPENBLAS_NUM_THREADS=1`, `OMP_NUM_THREADS=1`) with stock `/usr/bin/python3` (`3.14.8`) and repo-relative redactions (`$REPO` = `silisense`, `$TOOLS` = `publish/aletheia-fix-lean-gates-v2`):
1. Read-only `read_file` across all `22` tracked files (`README.md`, `pyproject.toml`, `Makefile`, `.github/workflows/ci.yml`, `.gitignore`, `LICENSE`, `silisense/*.py`, `silisense/benchmarks/*.py`, `tests/*.py`).
2. Gate 1 batch (`/usr/bin/python3 -B -I -c`): `git rev-parse HEAD`, `git status --short`, `DCO=1`, `22` tracked SHA-256s, byte scans (`ELF`/`WEIGHTS`/`PYC`/`CRLF`/leaks/slugs/`AUDIT-`), `ast.Assert` walk, `tomllib` deps check.
3. Suite & preflight mode 1 (`-I -B`) + modes 2 & 3 (`-I -O -B`, `-I -B -W error`) with `builtins.open`/`io.open`/`os.open` sensor spy (`0` opens across all `3` modes, bit-identical `d4941255...` & `bd395ec1...`).
4. Consolidated math/airlock/ratchet/governor/bridge parity batch + black-box `PYTHONPATH=$TOOLS python -B -m aletheia audit-check . --strict-ancestors --safety-scan --strict-unseeded --scripts tests/run_all.py silisense/benchmarks/prereg_s115_suite.py --json` (`PASS`) + post-SHA-256 `22/22` parity & clean `git status --short`.
