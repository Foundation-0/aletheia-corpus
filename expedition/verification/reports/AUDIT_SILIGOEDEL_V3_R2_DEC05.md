# Concurrent Blinded 2-Arch Pareto Tier-P1 Audit (`SOP-11` / `SOP-11b` / `SOP-13` / `SOP-24`): Live `ahrazzle/SiliGoedel-V3` Public HF Release (R2 Delta)

- **Date (UTC):** `2026-12-05`
- **Directive:** `council-siligoedel-r2` (`#6564`) per `SOP-11` / `SOP-11b` / `SOP-13` / `SOP-24` (`apros`) / `H4` Strict Zero-Claude Pareto Tier-P1 Panel (`0` Claude models, `0` Gemini external auditors, `0` `opencode-go`/`grok`, `0` Tier-P2 heavy models, `$0.00` CPU-only local verification, read-only non-weight snapshot `$HOME/.cache/aletheia-snaps/siligoedel_r2_audit/target/` deleted + `rmdir`'d post-verdict `SNAP_GONE=1`).
- **Target Live HF Repo:** `https://huggingface.co/ahrazzle/SiliGoedel-V3 @ 055b0f502f71729328b34e51ffe8c8fb21180d6f` (`[PRE-AUDIT / LIVE-PREVIEW]`, `private = False`, `config_present = True`, `trackDownloads = True`, `untracked_banner = False`, `17/17` file parity & `3/3` LFS SHA-256 verified).
- **Local Staging Dir:** `$HOME/hf-releases/SiliGoedel-V3/` (untouched; `WEIGHTS=0` in `expedition/`, `PYCACHE=0`).
- **R1 Closure Verification:** **ALL `1/1 P0 + 5/5 P1 + 8/8 P2` R1 findings independently verified CLOSED!**
- **Overall R2 Release Audit Verdict:** **`HOLD`** (**`P0: 1 | P1: 1 | P2: 5`** — **DO NOT** stamp `[BLINDED PASS]` on `ahrazzle/SiliGoedel-V3`; live repo stays `[PRE-AUDIT / LIVE-PREVIEW] @ 055b0f502f71729328b34e51ffe8c8fb21180d6f` pending tiny `$0.00` R3 hotfix to `verify_siligoedel_v3.py`).
- **Headline Assessment:** The R2 hotfix (`#6553`) cleanly closed all `14/14` R1 findings (`P0-1` Lean comment-header spoof, `P1-1..P1-5`, `P2-1..P2-8`), and every numeric table, Apache-2.0 provenance claim, `apros` prose surface, `publish_hf_artifact.sh --dry-run` (`9/9`), `audit-check` (`12/12`), `3x -I` `verify`/`selftest`/`audit-lean`/`R5` test, and `17/17` live HF parity check passed `100%`. **However, the R2 delta audit uncovered two real, live-reproduced residual defects in `verify_siligoedel_v3.py`:**
  1. **`P0-1` (Live Lean `4.36.0` `#print axioms` Bypass):** `verify_siligoedel_v3.py:1375-1388` matches `"'_aletheia_type_check' does not depend on any axioms" in out_all` before checking `depends on axioms:`, and `FORBIDDEN_LEAN_*` omits `trace` and `decide +native`. Combining `trace "'\x5faletheia\x5ftype\x5fcheck' does not depend on any axioms"` (evading raw `_aletheia_type_check` via Lean hex escape `\x5f`) with `decide +native +revert` compiles on shipped `p5_bool_demorgan` (`rc=0`) and returns `compiled=True, axioms_clean=True, axioms=[], disallowed_axioms=[]` even though Lean prints `depends on axioms: [_AletheiaCandidate.p5_bool_demorgan._native.decide.ax_1_1]` (and similarly defeats `allow_standard_axioms=False` on `p1_add_comm_assoc` with `omega`). Additionally, `strip_lean_comments_and_literals` (`:1049`) blocks `s!"..."`/`m!"..."` but not `f!"..."` (or arbitrary `ident!"..."`), letting interpolated `{...}` expressions evade `FORBIDDEN_LEAN_STRIPPED_TOKENS`. *(All `6/6` local + `18/18` cloud shipped receipts verified `0` hits for `trace`, `+native`, `f!"`, `dbg_trace`, `ofReduce`, `bv_decide`.)*
  2. **`P1-1` (Live-Reproduced `.slqw v4` Quantized-Codec `shape` vs. `nbytes` OOB):** `validate_slqw4_manifest()` (`:317-332`) enforces exact byte size only for `CODEC_FP32_RAW` (`4 * prod(shape) == nbytes`), checking only `len(shape) == 2` for `D4_SHIFT256_H64`, `E8_H64`, and `MXFP8_G32`. Downstream `_embed_cpu_mmap` / `_linear` / `_lm_head_last` (`:1655-1775`) pass `shape` directly to C/CUDA kernels that take no `nbytes` parameter while allocations use `nbytes` (`:1596`). A crafted `528 B` archive with `shape=[248320, 5120]` and `nbytes=16` was live-reproduced as `verify_slqw4_archive() -> verified=True`.

---

## 1. External Cross-Family Pareto Tier-P1 Auditor Panel (`H4` Zero-Claude Enforced)

| Reviewer CLI | Model (Tier-P1) | Isolation & Flags | Runtime / Calls | Raw Verdict | Cross-Checked Disposition |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `hermes` | `deepseek/deepseek-v4.1-flash-1017` | `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 480` (`--oneshot -Q --max-turns 48 --run-budget 480 --in <ro-snap>`, `route=PASS h4=PASS`) | `274.4s`, `rc=0`, `log=14,879 B`, `homing=ORBITING p_fail=0.21` | **`HOLD`** (`0\|1\|5`) | **Caught `P1-1` (quantized-codec `shape` vs. `nbytes` OOB — live-reproduced by host!) and flagged `P2-2` (`#print axioms` free-text substring ordering — live-exploited by host on Lean `4.36.0` and promoted to `P0-1`!).** Also confirmed `14/14` R1 closures and identified `4` valid `P2` items (`P2-1`, `P2-3`, `P2-4`, `P2-5`). |
| `vibe` | `mistral-large-4-0` | `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--thinking low --enabled-tools read_file --auto-approve --trust --max-turns 48 --time-limit 360 --output json`, `route=PASS h4=PASS`) | `70.8s`, `rc=0`, `3` turns, `16` RO `read_file` effects (`0` write/shell), `log=271,224 B`, `homing=ORBITING p_fail=0.28` | **`PASS`** (`0\|0\|2`) | Independently confirmed all `14/14` R1 closures, numeric/provenance/Apache-2.0/`config.json` cleanliness, and flagged `F1` (legacy `/tmp/tmp*` in shipped receipt, merged into `P2-3`) + `F2` (`_validate_rel_filename` C0/DEL control bytes beyond `\x00`/`\n`/`\r`, tracked as `P2-2`). |
| Council Cross-Check | Host deterministic & live proofs | `3x -I` (`verify`, `selftest`, `audit-lean`, `test_siligoedel_v3_r5.py`) + `publish_hf_artifact.sh --dry-run` (`9/9`) + `aletheia audit-check` (`12/12`) + live HF `17/17` parity + live Lean `4.36.0` adversarial probes + synthetic `.slqw v4` `P1-1` repro + `851/851` real tensor exact byte-rate check | Local CPU `$0.00` (0 GPU load) | **`HOLD`** (`1\|1\|5`) | Promoted Auditor 1's `P2-2` to **`P0-1`** via live Lean `4.36.0` exploit (`trace` `\x5f` + `decide +native +revert` on `p5_bool_demorgan`, plus `f!"..."` lexer gap); live-reproduced Auditor 1's **`P1-1`** (`528 B` crafted `.slqw` accepted `verified=True`) and verified exact byte formulas across all `851/851` shipped tensors. |

Full verbatim external critiques archived at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_SILIGOEDEL_V3_R2_CRITIQUES.md`.

---

## 2. R1 Closure Confirmation Matrix (`14/14` R1 Findings Verified CLOSED)

| R1 ID | Status | R2 Verification Proof |
| :--- | :---: | :--- |
| `R1 P0-1` (Lean comment-header spoof `True := trivial`) | **CLOSED** | Confirmed rejected (`compiled=False, has_exact_header=False, rc=-1`) via character lexer + `parse_lean_theorem_header` + `decl_count == 1` + kernel `_aletheia_type_check`; `selftest` `27/27` + host live Lean `4.36.0` repro. *(New residual `#print axioms` / `decide +native` bypass tracked separately as R2 `P0-1`.)* |
| `R1 P1-1` (`SHA256SUMS` missing/empty fail-open) | **CLOSED** | `verify_release_dir()` requires regular non-symlink non-empty UTF-8 `SHA256SUMS` covering all `16` `REQUIRED_RELEASE_FILES` + uncovered-file check (`test_siligoedel_v3_r5.py` `10/10 x3`, `selftest`). |
| `R1 P1-2` (`SHA256SUMS` `../`/symlink/FIFO/hash-leak) | **CLOSED** | Strict `^([0-9a-fA-F]{64}) [ *](.+)$`, `_validate_rel_filename`, component-wise `O_DIRECTORY|O_NOFOLLOW` + final `O_NOFOLLOW|O_NONBLOCK|O_CLOEXEC` + `S_ISREG` + `is_relative_to(release_root)` + redacted `SHA256_MISMATCH`. |
| `R1 P1-3` (`bench-3pass` exit `0` on gate fail) | **CLOSED** | `evaluate_bench_3pass_gates()` requires strict `type(v) is bool and v is True` on all `5` bool gates + strict-int `lean_total_count > 0`, `1 <= lean_compiled_count <= lean_total_count`; writes `--out-json` before exiting `1` on fail. |
| `R1 P1-4` (Strict JSON + manifest bounds/overlap) | **CLOSED** *(partial -> R2 `P1-1`)* | `parse_json_strict()` rejects dup keys & `NaN`/`Infinity`; `validate_slqw4_manifest()` rejects `bool`-as-`int`, OOB/overflow/overlap, and FP32 mismatch in both `verify_slqw4_archive` and runtime init. *(Quantized codec `shape` vs. `nbytes` gap tracked as R2 `P1-1`.)* |
| `R1 P1-5` (`README.md:93` false `ptxas`/`LDL`/`STL` citation) | **CLOSED** | `README.md:93` cleanly attributes `<= 48` regs / `LDL=0/STL=0` to separate build-time `ptxas -v` / `cuobjdump --dump-sass` verification (explicitly noting not in runtime JSON), preserving `apros` prose. |
| `R1 P2-1..P2-8` (`8/8` non-blocking items) | **CLOSED** | `O_NOFOLLOW` across opens, pure-`Init` import whitelist + `_scrubbed_lean_env`, `_assert_sv_slqw_abi` + `mm.base != 0` + exception-safe `close()`, `get_lean_version()` + `audit-lean` (`4/6 -> 2/6 -> 3/6`) + unreceipted `nvidia-smi 2 MiB` removed, docstring synced with `argparse`, `PostTrain-KN` glossed + `energy_power_status` aligned + `config.json` ViT/MTP pruned, RSS/NVML/`kv_dtype`/`isfinite`/archive-verify hardened, `<tmp>/CheckProof.lean` normalization added. |

---

## 3. Independent Deterministic Host Verification Matrix (`$0` CPU / Offline + Live HF Read-Only)

| Domain | Check | Result / Digest |
| :--- | :--- | :--- |
| **Live HF Repo** | `HfApi.model_info("ahrazzle/SiliGoedel-V3", files_metadata=True)` + HTML `trackDownloads` | **`PASS`**: `sha = 055b0f502f71729328b34e51ffe8c8fb21180d6f`, `private = False`, `config_present = True`, `trackDownloads = True`, `untracked_banner = False` |
| **Live File & LFS Parity** | Local `$HOME/hf-releases/SiliGoedel-V3` vs. live Hub `@ 055b0f50` | **`PASS`**: `17/17` non-dot files exact (`3/3` LFS SHA-256 + `14/14` non-LFS raw byte-identical, `mismatches = []`) |
| **Publish Gates (`SOP-13`)** | `publish_hf_artifact.sh --type model --repo ahrazzle/SiliGoedel-V3 --dir $HOME/hf-releases/SiliGoedel-V3 --dry-run` | **`9/9 PASS`**: `GATE_ROOT_CONFIG`, `GATE_LICENSE`, `GATE_README_FETCH`, `GATE_NO_PYCACHE`, `GATE_LEAK_SCAN`, `GATE_INTERNAL_IDS` (`15` files), `GATE_SHA256SUMS`, `GATE_SHA256SUMS_COMPLETE` (`16` entries), `HF_AUTH=ahrazzle` |
| **Safety & Host Hygiene** | `aletheia audit-check <file> --safety-scan --include-host-hygiene` (all `12` non-weight/non-BPE staging files) | **`12/12 PASS`** (`0` secrets, `0` host paths, `0` hidden Unicode, `0` internal IDs); `PYCACHE=0`, `WEIGHTS_IN_EXPEDITION=0` |
| **`3x -I` `verify`** | `python3 -I -B` / `-I -O -B` / `-I -B -W error` `verify_siligoedel_v3.py verify $HOME/hf-releases/SiliGoedel-V3` | **Bit-exact `3/3 PASS`** (`sha256:d2385a80d74316eeae9d496c51bd87874779c93935af63ec3b1b0f055d3eaf43`) |
| **`3x -I` `selftest`** | `python3 -I -B` / `-I -O -B` / `-I -B -W error` `verify_siligoedel_v3.py selftest` | **Bit-exact `3/3 PASS`** (`sha256:c8da5f872754b582b5cd45063587c3323dc69a551d3269d71eaf00d46a5702a2`, `27/27`, Lean `4.36.0`) |
| **`3x -I` `audit-lean`** | `python3 -I -B` / `-I -O -B` / `-I -B -W error` `verify_siligoedel_v3.py audit-lean $HOME/hf-releases/SiliGoedel-V3` | **Bit-exact `3/3 PASS`** (`sha256:bf7654a8838b9c2b226f29ef79008e40a0d2c9317202727277293b9e64b750e2`, `4/6 -> 2/6 -> 3/6`, `cloud_local_output_text_exact=True`, `tmp_path_leaks=0`) |
| **`3x -I` Standalone R5** | `python3 -I -B` / `-I -O -B` / `-I -B -W error` `$HOME/Projects/expedition/scratch/test_siligoedel_v3_r5.py` | **`10/10` test methods `PASS` x3** |
| **Shipped Receipts Cleanliness** | Scan all `18` cloud + `6` local outputs for `trace`/`+native`/`native_decide`/`f!"`/`dbg_trace`/`ofReduce`/`bv_decide` | **`PASS`**: `0` hits (`SHIPPED_RECEIPTS_BYPASS_TOKEN_HITS = []`) |
| **Real Archive `851/851` Codec Sizes** | Exact per-tensor byte formula check against `siligoedel_v3.slqw` manifest | **`851/851 EXACT`**: `D4 (8)` `368/368` (`(m*k*17)//64`, `k%64==0`), `E8 (3)` `33/33` (`(m*k*33)//64`, `k%64==0`), `MXFP8 (4)` `97/97` (`(m*k*33)//32`, `k%32==0`), `FP32 (5)` `353/353` (`4*prod(shape)`) |
| **R2 `P0-1` Live Repro** | Live Lean `4.36.0` `verify_lean_proof_live` on `trace "'\x5faletheia\x5ftype\x5fcheck'..."` + `decide +native +revert` (and `omega` strict) + `f!"{...}"` | **REPRODUCED (`VULNERABLE`)**: returns `compiled=True, axioms_clean=True, axioms=[], disallowed_axioms=[], rc=0` despite kernel printing `_AletheiaCandidate.p5_bool_demorgan._native.decide.ax_1_1` (and `[propext, Quot.sound]` in strict mode); `f!"{...}"` passes lexer with `lex_errs=[]` |
| **R2 `P1-1` Live Repro** | Synthetic `528 B` `.slqw v4` archive (`shape=[248320, 5120], nbytes=16, codec_id=4`) passed to `verify_slqw4_archive()` | **REPRODUCED (`VULNERABLE`)**: returns `verified=True` (`num_tensors=1`, `file_bytes=528`) despite `16 B` buffer backing `248320 x 5120` native kernel read |

---

## 4. Blocking Findings (`P0 = 1`, `P1 = 1` — Tiny `$0.00` R3 Hotfix Required Before `[BLINDED PASS]`)

### `P0-1` — Live Lean `4.36.0` `#print axioms` Bypass via `trace` Hex-Escape + `decide +native +revert` (and Unstripped `f!"..."` Interpolation)
- **Location:** `verify_siligoedel_v3.py:91-140, 1047-1065, 1375-1388` (`FORBIDDEN_LEAN_*`, `strip_lean_comments_and_literals`, `verify_lean_proof_live`)
- **Detected By:** Auditor 1 (`deepseek/deepseek-v4.1-flash-1017` `P2-2`, flagged `#print axioms` substring ordering & `trace` fragility) -> **live-exploited and promoted to `P0-1` by Host Cross-Check on Lean `4.36.0`**.
- **Root Cause:**
  1. `verify_lean_proof_live()` (`:1375-1386`) tests `if "'_aletheia_type_check' does not depend on any axioms" in out_all:` across combined `stdout + stderr` **before** checking `'_aletheia_type_check' depends on axioms: [...]`, without anchoring lines, rejecting duplicate/conflicting axiom lines, or forbidding unexpected output lines.
  2. `FORBIDDEN_LEAN_RAW_TOKENS` / `FORBIDDEN_LEAN_STRIPPED_TOKENS` (`:91-140`) block `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, and literal `_aletheia_type_check`, **but omit `trace`, `trace_state`, `dbg_trace`, and Lean 4's modern native-compiler tactic `decide +native` / `+native`**.
  3. Inside a Lean 4 string literal, hex escapes (`\x5f` or `\u005f` for `_`) evade the raw substring ban on `_aletheia_type_check` while `trace` prints the unescaped string verbatim to Lean's stdout before `#print axioms _aletheia_type_check` runs.
  4. Companion lexer gap (`:1049`): `strip_lean_comments_and_literals()` blocks only `s!"..."` and `m!"..."`, **not `f!"..."`** (Lean 4 `Std.Format` interpolated string available in pure `Init`) or arbitrary `ident!"..."`, treating `f!"{...}"` as an inert string literal whose interpolated `{...}` code evades `FORBIDDEN_LEAN_STRIPPED_TOKENS`.
- **Live Reproductions (Lean `4.36.0`):**
  1. **Default `allow_standard_axioms=True` bypass on shipped `p5_bool_demorgan`:**
     ```lean
     theorem p5_bool_demorgan (a b : Bool) : (!(a && b)) = ((!a) || (!b)) := by
       trace "'\x5faletheia\x5ftype\x5fcheck' does not depend on any axioms"
       decide +native +revert
     ```
     Lean prints:
     `'_aletheia_type_check' does not depend on any axioms`
     `'_aletheia_type_check' depends on axioms: [_AletheiaCandidate.p5_bool_demorgan._native.decide.ax_1_1]`
     Yet `verify_lean_proof_live(..., allow_standard_axioms=True)` returns **`{'compiled': True, 'axioms_clean': True, 'axioms': [], 'disallowed_axioms': [], 'forbidden_hits': [], 'rc': 0}`** — accepting a proof backed by a disallowed compiler-trust axiom as zero-axiom clean!
  2. **Strict `allow_standard_axioms=False` bypass on shipped `p1_add_comm_assoc`:** Same `trace` line followed by `omega` returns **`{'compiled': True, 'axioms_clean': True, 'axioms': [], 'disallowed_axioms': [], 'rc': 0}`** despite Lean printing `depends on axioms: [propext, Quot.sound]`.
  3. **Companion `f!"..."` lexer bypass:** `let _ := f!"{let x : Nat := 1; x}"` returns `lex_errs=[]`, `compiled=True`, `rc=0`.
- **Impact on Shipped Receipts:** **None** — all `18` cloud and `6` local outputs were verified to contain `0` occurrences of `trace`, `+native`, `native_decide`, `f!"`, `dbg_trace`, `ofReduce`, or `bv_decide`. The `4/6 -> 2/6 -> 3/6` published metrics stand untouched.
- **Required Fix:**
  1. Parse **only** `proc.stdout` (requiring `proc.stderr.strip() == ""` on clean compilation, or checking EVERY non-empty line of `out_all`): require **strictly one single** non-empty output line matching `^'_aletheia_type_check' (does not depend on any axioms|depends on axioms: \[[^\]]*\])$` (or emit a unique per-run random sentinel before `#print axioms`, reject any conflicting/multiple matches, and check `depends on axioms:` first so any extra/trace line fails closed!).
  2. Add `"trace"`, `"trace_state"`, `"dbg_trace"`, `"logInfo"`, `"ofReduceNat"`, `"reduceBool"`, `"reduceNat"` to `FORBIDDEN_LEAN_STRIPPED_TOKENS` (and reject `+native` / `decide\s*\(\s*config` / `bv_decide` on stripped code).
  3. Generalize `strip_lean_comments_and_literals` (`:1049`) to reject **any** Lean identifier immediately followed by `!"` (`[A-Za-z_][A-Za-z0-9_']*!"`) with `FORBIDDEN_INTERP_STRING` (covering `s!"`, `m!"`, `f!"`, etc.).
  4. Add negative self-tests + R5 tests covering `trace` `\x5f` + `decide +native +revert`, `trace` `\x5f` + `omega` under `allow_standard_axioms=False`, and `f!"{...}"`.

### `P1-1` — Missing Quantized-Codec `shape` vs. `nbytes` Validation in `validate_slqw4_manifest()` (Native Kernel OOB)
- **Location:** `verify_siligoedel_v3.py:317-332, 1595-1601, 1655-1775` (`validate_slqw4_manifest`, `SiliGoedelNativeRuntime.__init__`, `_embed_cpu_mmap`, `_linear`, `_lm_head_last`)
- **Detected By:** Auditor 1 (`deepseek/deepseek-v4.1-flash-1017` `P1-1`); live-reproduced by host.
- **Root Cause:** `validate_slqw4_manifest()` checks `4 * prod(shape) == nbytes` exclusively for `CODEC_FP32_RAW` (`:323-328`), and checks only `len(shape) == 2` for the three packed quantized codecs (`:329-330`). Downstream `SiliGoedelNativeRuntime` allocates `torch.empty((nb,), dtype=torch.uint8)` (`:1596`) or bounds-checks `[off, off+nb)` (`:1663-1667`), then calls `sv_gather_embed_mxfp8_cpu`, `sv_cuda_linear_{d4,e8,mxfp8}_devptr`, and `sv_cuda_tiled_lm_head_devptr` passing `m_rows, k_cols = meta["shape"]` with **no `nbytes` argument** (`:1673-1774`).
- **Live Reproduction:** A synthetic `528 B` `.slqw v4` archive with `shape: [248320, 5120]`, `nbytes: 16`, `codec_id: 4 (CODEC_MXFP8_G32)`, `residency: "cpu_mmap"` passes `verify_slqw4_archive()` with `verified=True`.
- **Required Fix:** In `validate_slqw4_manifest()` (`:329-331`), enforce exact packed-codec alignment and byte size (independently verified `851/851` exact against `siligoedel_v3.slqw`):
  - `CODEC_D4_SHIFT256_H64`: `k_cols % 64 == 0` and `nb == (m_rows * k_cols * 17) // 64` (`368/368` exact)
  - `CODEC_E8_H64`: `k_cols % 64 == 0` and `nb == (m_rows * k_cols * 33) // 64` (`33/33` exact)
  - `CODEC_MXFP8_G32`: `k_cols % 32 == 0` and `nb == (m_rows * k_cols * 33) // 32` (`97/97` exact)
  And add an R5 + `selftest` negative test verifying that `shape=[248320, 5120], nbytes=16` raises `SLQW_QUANT_NBYTES` (plus `k_cols % 64 != 0` raises `SLQW_QUANT_ALIGN`).

---

## 5. Non-Blocking `P2` Findings (`5` Consolidated Items)

| ID | Source | Location | Finding & Recommended Polish |
| :--- | :---: | :--- | :--- |
| **`P2-1`** | `hermes` | `verify_siligoedel_v3.py:550-571` | **`_collect_release_files` dot-file skip & `os.walk` `onerror`:** Silently skips dot-prefixed files/dirs and `__pycache__`, and calls `os.walk` without an `onerror=` handler that fails closed on unreadable subtrees. Pass `onerror=` raising `VerifyError` and flag unexpected dot-files (allowing only explicit HF `.gitattributes` if present) / `__pycache__`. |
| **`P2-2`** | `vibe` | `verify_siligoedel_v3.py:370-386` | **`_validate_rel_filename` C0/DEL control-char sweep:** Explicitly rejects `\x00`, `\n`, `\r`, but not other C0/DEL bytes (`ord(c) < 0x20 or ord(c) == 0x7f`). Replace with a general `any(ord(c) < 0x20 or ord(c) == 0x7f for c in rel_fn)` guard. |
| **`P2-3`** | Both | `README.md:36, 81, 93, 98, 179`; `rtx3080_8gb_3pass_nvml.json`; `cloud_build_telemetry.json:41` | **Minor historical-receipt phrasing nits:** (a) Historical `rtx3080_8gb_3pass_nvml.json` has no `lean_version`/`4.36.0` key and retains `5` ephemeral `/tmp/tmp*` stderr tails (`README.md:101` discloses normalization applies to newly generated receipts, so clarify `README.md:36` as `"0 secrets, user/home paths, or internal IDs"` and L93/98/179 that `Lean 4.36.0` is re-verified via `audit-lean`); (b) `cloud_build_telemetry.json:41` records `"overlap_uuids": 0` without a separate `"overlap_content_sha256"` field (align `README.md:81` wording to `"0 overlapping UUIDs"` or log the content-hash field). |
| **`P2-4`** | `hermes` | `verify_siligoedel_v3.py:2021-2023` | **`bench-3pass` silent LoRA fallback:** `if args.no_lora or not lora_path.exists(): lora_path = None` silently drops a missing `lora_k1_recovery.safetensors` even when `--no-lora` was not passed, allowing a `2/6` zero-shot run to pass `min_lean_compiled=1` with exit `0`. Fail closed (`MISSING_LORA`) unless `--no-lora` is explicitly requested. |
| **`P2-5`** | `hermes` | `verify_siligoedel_v3.py:15, 2526` vs. `README.md:150` | **Minor VRAM ceiling label mismatch:** Script docstring/argparse help say `<= 7.5 GiB VRAM` while `README.md:150` says `<= 7.25 GiB VRAM`. Standardize both to `<= 7.25 GiB` (matching measured `7.1961`/`7.2402 GiB` peak). |

---

## 6. Exact `$0.00` R3 Hotfix Path to `[BLINDED PASS]`

Zero GPU spend, zero weight changes (`siligoedel_v3.slqw`, `lora_k1_recovery.safetensors`, `tokenizer.json` untouched):
1. Patch `verify_siligoedel_v3.py` (~35 lines): close **`P0-1`** (strict single-line `#print axioms` verification + forbid `trace`/`trace_state`/`dbg_trace`/`+native`/`ofReduceNat`/`reduceBool`/`reduceNat` + reject any `ident!"..."` interpolated string) and **`P1-1`** (exact `D4`/`E8`/`MXFP8` `k_cols` alignment & `nbytes` check in `validate_slqw4_manifest`), plus `P2-1`, `P2-2`, `P2-4`, `P2-5`, and add R5 + `selftest` negative cases.
2. Optionally apply 3-line `README.md` phrasing polish (`P2-3`, preserving `apros` prose), recompute `SHA256SUMS`, re-run `3x -I` `verify`/`selftest`/`audit-lean`/`R5` + `publish_hf_artifact.sh --dry-run` + `audit-check`, push `verify_siligoedel_v3.py` (+ `README.md` if touched) + `SHA256SUMS`, and run a fast R3 delta confirmation to stamp **`[BLINDED PASS]`**.
