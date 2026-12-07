# Concurrent Blinded 2-Arch Non-Claude Audit (`SOP-11` / `SOP-11b` / `SOP-13` / `SOP-24`): Live `ahrazzle/SiliGoedel-V3` Public HF Release (R1)

- **Date (UTC):** `2026-12-05`
- **Directive:** `council-siligoedel-r1` (`#6546`) per `SOP-11` / `SOP-11b` / `SOP-13` / `SOP-24` (`apros`) / `H4` (`0` Claude models, `0` Gemini external auditors, `0` `opencode-go`/`grok`, `$0.00` CPU-only local verification, read-only text/code snapshot `$HOME/.cache/aletheia-snaps/siligoedel_r1_audit/` excluding multi-GB weights and deleted + `rmdir`'d post-verdict `SNAP_GONE=1`).
- **Target Live HF Repo:** `https://huggingface.co/ahrazzle/SiliGoedel-V3 @ 6a5cb137fc23332ff6c94de4404e359f45a9c267` (`private = False`, `trackDownloads = True`, `config_present = True`, `17/17` files & `3/3` LFS SHA-256 parity verified).
- **Local Staging Dir:** `$HOME/hf-releases/SiliGoedel-V3/` (untouched; `WEIGHTS=0` in `expedition/`, `PYCACHE=0`).
- **Overall Release Audit Verdict:** **`HOLD`** (**`P0: 1 | P1: 5 | P2: 8`** — **DO NOT** stamp `[BLINDED PASS]` on `ahrazzle/SiliGoedel-V3`; live repo remains `[PRE-AUDIT / LIVE-PREVIEW] @ 6a5cb137fc23332ff6c94de4404e359f45a9c267` pending hotfix + R2 re-audit).
- **Headline Assessment:** The **quantitative, license, prose (`apros`), and Hub-hygiene layers are exceptionally clean** — every parameter count, archive byte offset, SQNR, NLL/PPL/KL delta, RTX 3080 3-pass/NVML cell, and all `15` context-budget cells reconcile exactly, local Lean `4.36.0` compilation independently reproduces `4/6` (BF16 teacher) -> `2/6` (zero-shot) -> `3/6` (final) with `6/6` byte-identical cloud-vs-local outputs, all `12` public URLs return HTTP `200`, and `publish_hf_artifact.sh --dry-run` + `audit-check` pass `100%`. **The `HOLD` is driven strictly by `1` verified `P0` proof-header spoofing bypass and `4` `P1` fail-open/security defects in `verify_siligoedel_v3.py`, plus `1` `P1` false verbatim-receipt attribution in `README.md:93`.**

---

## 1. External Cross-Family Auditor Panel (`H4` Zero-Claude Enforced)

| Reviewer CLI | Model | Isolation & Flags | Runtime / Calls | Raw Verdict | Cross-Checked Disposition |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `qwen` | `qwen4-max` | `ext_worker_run.py --cli qwen --model qwen4-max --read-only --timeout 900` (`--approval-mode plan --safe-mode --allowed-tools read_file grep_search glob --chat-recording=false --max-session-turns 48 --max-wall-time 900s`) | `526.7s`, `rc=0`, `19` turns, `20` RO calls (`14` `read_file`, `6` `grep_search`), `homing=CONVERGING` | **`HOLD`** (`1\|5\|8`) | **All `1` `P0`, `5` `P1`, and `8` `P2` items independently verified against source & live Lean `4.36.0`.** Refined `P2-1` (`SvSlqwHeader` `168 B` unpacked C struct mirrors `libsili_vertical.so` in-memory ABI rather than `256 B` disk header; `mm.base` null check + static ABI assertion remain valid `P2-3`) and `P2-6` (`PostTrain-KN` is the public algorithm name in `Moissanite-Labs/siliqwen`, not an internal track ID; merged into `P2-6` prose/metadata polish). |
| `vibe` | `mistral-large-4-0` | `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--thinking low --enabled-tools read_file --auto-approve --trust --max-turns 48 --time-limit 360 --output json`) | `120.4s`, `rc=0`, `5` turns, `18` RO `read_file` calls, `homing=CONVERGING` | **`HOLD`** (`0\|2\|3`) | **Independently caught `P1-1` (missing `SHA256SUMS` fail-open) and `P1-2` (`SHA256SUMS` path traversal + hash-leak oracle)**, plus `P2` TOCTOU `O_NOFOLLOW` (`P2-1`), manifest tensor bounds (promoted to `P1-4` once `qwen` traced unvalidated runtime H2D offsets), and ephemeral `/tmp/tmpXXXXXX` Lean stderr paths (`P2-8`). Independently verified all numeric tables, Apache-2.0 provenance, `apros` voice, and NVML rules. |
| Council Cross-Check | Host deterministic & live proofs | Targeted `<=120L` source inspection + live Lean `4.36.0` `P0-1` spoof repro + all `18` cloud Lean proofs re-compiled locally + `publish_hf_artifact.sh --dry-run` + `aletheia audit-check` (`12/12`) + `3x -I` verifier + live HF API/LFS/raw-file parity + `12` public URL HTTP `200` checks | Local CPU `$0.00` (0 GPU load) | **`HOLD`** (`1\|5\|8`) | Confirmed `P0-1` live (`compiled=True, axioms_clean=True, rc=0` on spoofed `True := trivial`), confirmed `P1-1..P1-5` directly against source/receipts, confirmed shipped receipts (`6/6` local + `18/18` cloud) are untainted by `P0-1`, and verified `17/17` live Hub parity. |

Full verbatim external critiques archived at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_SILIGOEDEL_V3_R1_CRITIQUES.md`.

---

## 2. Independent Deterministic Host Verification Matrix (`$0` CPU / Offline + Live HF Read-Only)

| Domain | Check | Result / Digest |
| :--- | :--- | :--- |
| **Live HF Repo** | `HfApi.model_info("ahrazzle/SiliGoedel-V3", files_metadata=True)` + HTML `trackDownloads` | **`PASS`**: `sha = 6a5cb137fc23332ff6c94de4404e359f45a9c267`, `private = False`, `config_present = True`, `trackDownloads = True`, `untracked_banner = False` |
| **Live File & LFS Parity** | Local `$HOME/hf-releases/SiliGoedel-V3` vs. live Hub `@ 6a5cb137` | **`PASS`**: `17/17` non-dot files exact match, `size_mismatches = []`, `3/3` LFS SHA-256 match `SHA256SUMS` (`siligoedel_v3.slqw` `a9933660...`, `lora_k1_recovery.safetensors` `e70887e4...`, `tokenizer.json` `0997f410...`), `14/14` non-LFS files byte-identical to live Hub |
| **Publish Gates (`SOP-13`)** | `publish_hf_artifact.sh --type model --repo ahrazzle/SiliGoedel-V3 --dir $HOME/hf-releases/SiliGoedel-V3 --dry-run` | **`PASS`**: `GATE_ROOT_CONFIG`, `GATE_LICENSE`, `GATE_README_FETCH`, `GATE_NO_PYCACHE`, `GATE_LEAK_SCAN`, `GATE_INTERNAL_IDS` (`15` files), `GATE_SHA256SUMS`, `GATE_SHA256SUMS_COMPLETE` (`16` entries), `HF_AUTH=ahrazzle` |
| **Safety & Host Hygiene** | `aletheia audit-check <file> --safety-scan --include-host-hygiene` (all `12` non-weight/non-BPE files; raw `tokenizer.json`/`vocab.json`/`merges.txt` verified via SHA-256 per Rule 11) | **`12/12 PASS`** (`0` leaks, `0` safety findings, `0` host-path findings, `0` CRLF, `0` symlinks, `0` `__pycache__`) |
| **`3x -I` Offline Verifier** | `python3 -I -B` / `-I -O -B` / `-I -B -W error` `verify_siligoedel_v3.py verify $HOME/hf-releases/SiliGoedel-V3` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`) | **Bit-exact `3/3 PASS`** (`sha256:d2385a80d74316eeae9d496c51bd87874779c93935af63ec3b1b0f055d3eaf43`; `851` tensors, `payload_crc32=2034414899`, `iris_step=0xe8352ec3`, `iris_full=0x3d12f40c`, `sha256sums_verified_files=16`) |
| **Live Lean `4.36.0` Replay** | Local CPU `lean` (`4.36.0`, commit `611c117bfaf7...`) on all `18` cloud outputs + exact text diff vs. RTX 3080 receipt | **`PASS`**: teacher **`4/6`** (`p2,p3,p4,p5`), zero-shot **`2/6`** (`p4,p5`), final **`3/6`** (`p2,p3,p4`), `6/6` cloud-final vs. RTX-3080 `output_text` character-identical |
| **Public Links (`isPrivate == false`)** | Unauthenticated HTTP `HEAD`/`GET` across all `12` HF/GitHub URLs in `README.md` & `NOTICE_UPSTREAM_LICENSE.txt` | **`12/12 HTTP 200`** (all `6` GitHub repos verified public: `siliquant`, `siliqwen`, `silikernels`, `tokenpage`, `aletheia`, `Goedel-Prover-V3`, plus `LICENSE`, `Qwen3.8-27B`, `NuminaMath-LEAN`, collection) |
| **`P0-1` Live Repro** | `verify_lean_proof_live` on `/- theorem p1_add_comm_assoc ... := by -/\ntheorem p1_add_comm_assoc : True := trivial` | **REPRODUCED (`VULNERABLE`)**: `{'compiled': True, 'axioms_clean': True, 'has_exact_header': True, 'forbidden_hits': [], 'rc': 0, 'axioms': []}` |
| **Numeric & Context Math** | Full Python recomputation of archive bytes, bpw, NLL/PPL/KL, 3-pass VRAM/NVML, GDN state (`158,859,264 B`), and `15` context-budget cells | **`PASS`**: `0` discrepancies across `README.md`, `STAGE1_VERDICT.json`, `cloud_build_telemetry.json`, `rtx3080_8gb_3pass_nvml.json`, and `config.json` |
| **`apros` (`SOP-24`) Voice & Policy** | Direct audit of `README.md` against `apros/SKILL.md` + `SOP-13` | **`PASS`** (proposition-first opening, dense causal prose, zero hype/signposting, verbatim NVML disclaimer, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`, honest scope & private-kernel disclosure; sole doc defect is `P1-5` receipt attribution on L93) |

---

## 3. Blocking Findings (`P0 = 1`, `P1 = 5` — Hotfix & R2 Re-Audit Required Before `[BLINDED PASS]`)

### `P0-1` — Lean Proof-Header Spoofing Bypass Admits Trivial Proof of `True`
- **Location:** `verify_siligoedel_v3.py:518-520,579` (`verify_lean_proof_live`)
- **Detected By:** `qwen4-max` (`P0-1`); reproduced live by host on `Lean 4.36.0`
- **Root Cause:** `has_exact_header = norm_hdr in norm_code` checks substring presence of the whitespace-normalized target signature anywhere inside the raw Lean source (including block comments `/- ... -/`, line comments `-- ...`, and string literals), and `#print axioms <theorem_name>` only checks axiom usage of whichever declaration defines `<theorem_name>` without verifying its proposition type.
- **Live Reproduction:**
  ```lean
  /- theorem p1_add_comm_assoc (a b c : Nat) : a + (b + c) = c + (a + b) := by -/
  theorem p1_add_comm_assoc : True := trivial
  ```
  Invoking `verify_lean_proof_live(...)` returns `{'compiled': True, 'axioms_clean': True, 'has_exact_header': True, 'forbidden_hits': [], 'rc': 0, 'axioms': []}`.
- **Impact:** Invalid/spoofed proofs pass the shipped public Lean auditor as verified theorems, contradicting `README.md:81` (*"anti-bypass lexical guard, and `#print axioms`"*). *(Note: all `6/6` local RTX 3080 and `18/18` cloud shipped receipts were independently inspected and re-compiled; none exploit this bypass, so the published `4/6 -> 2/6 -> 3/6` metrics stand.)*
- **Required Fix:**
  1. Strip nested Lean block comments (`/- ... -/`), line comments (`-- ...`), and string/char literals with a proper character-by-character Lean lexer before matching `has_exact_header` at declaration level.
  2. Better still (kernel-enforced): append a Lean type-equality check after the proof (e.g. `example <binders> : <target_type> := @<theorem_name> <binder_names>` derived directly from `theorem_stmt`) so Lean's own kernel rejects any theorem whose proved proposition differs from `theorem_stmt`.

### `P1-1` — Missing `SHA256SUMS` Fails Open (`overall_pass: true` with `0` Files Verified)
- **Location:** `verify_siligoedel_v3.py:237-255` (`verify_release_dir`)
- **Detected By:** Consensus (`qwen4-max` `P1-1` + `mistral-large-4-0` `P1 #1`)
- **Root Cause:** `if sums_path.is_file():` skips the entire manifest verification loop when `SHA256SUMS` is absent and still returns `{"overall_pass": true, "sha256sums_verified_files": 0}` with exit code `0`.
- **Required Fix:** Enforce `require(sums_path.is_file() and not sums_path.is_symlink(), "MISSING_SHA256SUMS", ...)` (via `O_NOFOLLOW`), require `sums_checked > 0`, and require every expected release file (or every regular file in `release_dir` except `SHA256SUMS`) to be covered by `SHA256SUMS` with no duplicate entries.

### `P1-2` — `SHA256SUMS` Path Traversal, Symlink Following & Arbitrary-File Hash Oracle
- **Location:** `verify_siligoedel_v3.py:244-248` (`verify_release_dir`)
- **Detected By:** Consensus (`qwen4-max` `P1-2` + `mistral-large-4-0` `P1 #2`)
- **Root Cause:** `rel_fn = parts[1].lstrip("*").lstrip("./")` strips only leading characters. An embedded traversal path such as `x/../../etc/hostname` survives unchanged, resolves outside `release_dir`, follows symlinks via `is_file()`/`open()`, and leaks the computed SHA-256 of arbitrary host files in the `SHA256_MISMATCH` error string (`f"{rel_fn}: {actual} != {expected_hex}"`).
- **Required Fix:** Reject absolute paths, NUL bytes, backslashes, `".."` path components, and any symlink along the path (`O_DIRECTORY | O_NOFOLLOW` ancestor walk or strict component-wise check + `os.open(..., O_RDONLY | O_NOFOLLOW | O_CLOEXEC)` + `fstat` `S_ISREG` + `resolved.is_relative_to(release_root)`), and avoid printing external file digests on failure.

### `P1-3` — `bench-3pass` Exits `0` Unconditionally When Gates Fail
- **Location:** `verify_siligoedel_v3.py:1261-1273,1335-1338` (`run_bench_3pass`, `main`)
- **Detected By:** `qwen4-max` (`P1-3`)
- **Root Cause:** `main()` prints `res["gates"]` and unconditionally executes `return 0`, even when boolean gates fail (for example, the shipped `rtx3080_8gb_3pass_nvml.json` has `"post_teardown_zero_bytes": false`, and broken determinism or VRAM overflow would also return exit code `0`).
- **Required Fix:** Evaluate strict `is True` across all required boolean gates (plus non-vacuous `lean_total_count > 0`), write `--out-json` first, and exit non-zero (`1`) whenever any required gate fails.

### `P1-4` — Missing `.slqw v4` Manifest Schema / Tensor-Bounds Validation & Non-Strict JSON Parse
- **Location:** `verify_siligoedel_v3.py:198-204,700-735` (`verify_slqw4_archive`, `SiliGoedelNativeRuntime.__init__`)
- **Detected By:** `qwen4-max` (`P1-4`) + `mistral-large-4-0` (`P2 #4`)
- **Root Cause:** `verify_slqw4_archive()` parses manifest JSON with plain `json.loads()` (allowing duplicate keys and `NaN`/`Infinity`), defaults `manifest.get("tensors", [])`, and checks only `len(tensors) == num_tensors` + IRIS/CRC/SHA without checking tensor schema (`name`, `offset`, `nbytes`, `codec_id`, `residency`, `shape`), unique tensor names, `0 <= offset`, `0 < nbytes`, `offset + nbytes <= p_len`, or non-overlapping ranges. `SiliGoedelNativeRuntime.__init__` (`:717-734`) then passes unvalidated `off = self.payload_offset + int(meta["offset"])` and `nb = int(meta["nbytes"])` straight into `sv_cuda_memcpy_h2d_from_mmap`.
- **Required Fix:** Use strict JSON parsing (`object_pairs_hook` rejecting duplicate keys + `parse_constant` rejecting `NaN`/`Infinity`), require `"tensors"` strictly, validate exact integer types (rejecting `bool`), unique tensor names, allowed `codec_id`/`residency`, `0 <= offset`, `0 < nbytes`, `offset + nbytes <= p_len`, and non-overlapping payload slices in both `verify_slqw4_archive()` and `SiliGoedelNativeRuntime.__init__`.

### `P1-5` — False Verbatim Receipt Citation for Kernel Register / Spill Metrics
- **Location:** `README.md:93` vs. `rtx3080_8gb_3pass_nvml.json`
- **Detected By:** `qwen4-max` (`P1-5`); confirmed by host regex scan (`0` hits)
- **Root Cause:** `README.md:93` reads: *"backed by zero-spill Ampere `sm_86` CUDA kernels (`<= 48` registers, `LDL=0/STL=0`, recorded verbatim in `rtx3080_8gb_3pass_nvml.json`)"*. Grep of `rtx3080_8gb_3pass_nvml.json` for `register|LDL|STL|sm_86|ptxas|spill` returns **zero matches** — the receipt records VRAM, host RAM, throughput, determinism, Lean 4 results, teardown, and NVML telemetry, not `ptxas` register/spill counters.
- **Required Fix:** Reword `README.md:93` so `"recorded verbatim in rtx3080_8gb_3pass_nvml.json"` clearly refers only to the 3-pass RTX 3080 benchmark telemetry (separating the `sm_86` kernel build property, or recording verified `ptxas` stats in the receipt if regenerated).

---

## 4. Non-Blocking `P2` Findings (`8` Total)

| ID | Source | Location | Finding & Recommended Polish |
| :--- | :---: | :--- | :--- |
| **`P2-1`** | Both | `verify_siligoedel_v3.py:166,170,247` | **TOCTOU symlink check / no `O_NOFOLLOW`:** `verify_slqw4_archive()` checks `not is_symlink()` then calls plain `open()`. Switch archive, `SHA256SUMS`, and checksum target reads to `os.open(..., O_RDONLY | O_NOFOLLOW | O_CLOEXEC)` + `os.fstat(fd)` `S_ISREG`. |
| **`P2-2`** | `qwen` | `verify_siligoedel_v3.py:62-78,537` | **`import Mathlib` / `LEAN_PATH` guard:** `FORBIDDEN_LEAN_TOKENS` blocks `import Lean` but not `import Mathlib`/`import Std`. Forbid non-`Init` `import` lines (after comment/string stripping) and scrub `LEAN_PATH` when invoking `lean`. *(Shipped receipt confirmed no Mathlib present via `p6` `unknown tactic`.)* |
| **`P2-3`** | `qwen` (refined) | `verify_siligoedel_v3.py:262-304,698-700` | **`SvSlqwHeader` C-ABI contract & `mm.base` null guard:** `SvSlqwHeader` (`sizeof=168`, `manifest_offset` @ byte `88`) mirrors the unpacked in-memory C struct of `libsili_vertical.so` rather than the packed `256 B` disk header (`manifest_offset` @ `84`). Document the ABI contract explicitly and check `self.mm.base != 0` and `manifest_offset + manifest_bytes <= file_size` before `ctypes.string_at()`. |
| **`P2-4`** | `qwen` | `README.md:81,101`; JSON receipts | **Unreceipted auxiliary provenance:** Neither JSON receipt captures `lean --version` (`4.36.0` confirmed on host), `cloud_build_telemetry.json` omits `lean_verify` compile blocks for its `18` cloud outputs (independently re-verified `4/6`, `2/6`, `3/6` by host), and `README.md:101` cites post-exit `nvidia-smi 2 MiB / 8192 MiB` absent from receipts. Capture `lean --version` in `bench-3pass` and note external verification scope clearly. |
| **`P2-5`** | `qwen` | `verify_siligoedel_v3.py:9-16` | **Stale module docstring examples:** Lines 9–10 document a non-existent `selftest` subcommand, and lines 13/16 omit required `--sili-vertical-lib` on `generate`/`bench-3pass`. *(Note: `README.md` Quickstart commands match `argparse` 100%.)* |
| **`P2-6`** | `qwen` (refined) | `README.md:117,187`; `config.json:127,153-172` | **Minor metadata/prose polish:** (a) Gloss `PostTrain-KN` inline on `README.md:187` (public algorithm name from `Moissanite-Labs/siliqwen`, not an internal track ID); (b) `README.md:117` writes `provenance_tag` where receipts use `energy_power_status`, and groups the Blackwell Server Edition row under a `"Laptop Telemetry"` header; (c) `config.json` retains upstream `vision_config`/`video_token_id`/`mtp_num_hidden_layers: 1` despite `language_model_only: true` (annotate as retained upstream schema or prune unused MTP field). |
| **`P2-7`** | `qwen` | `verify_siligoedel_v3.py:370-372,422-455,703,1057-1066` | **Monitor & runtime defensive hardening:** Log/surface `/proc/self/status` read errors instead of silent `0.0`; count NVML power/temp read failures and avoid handle leak on thread join timeout; reject unknown `kv_dtype` strings instead of silent `fp16` fallback; add `torch.isfinite(logits).all()` guard before `argmax`; optionally call `verify_slqw4_archive()` before `sv_slqw_open()`. |
| **`P2-8`** | `vibe` | `rtx3080_8gb_3pass_nvml.json` (`stderr_tail`) | **Ephemeral `/tmp/tmpXXXXXX` stderr paths:** Harmless Python `TemporaryDirectory` paths appear in failing Lean `stderr_tail` strings (zero host/user leakage); normalize tempdir prefix to `<tmp>/CheckProof.lean` in future runs. |

---

## 5. Exact Hotfix Path to R2 `[BLINDED PASS]`

No retraining, re-quantization, or GPU spend (`$0.00`) is required to clear R1:
1. Patch `verify_siligoedel_v3.py` to close **`P0-1`** (lexer-stripped Lean header + Lean kernel type-check assertion) and **`P1-1`..`P1-4`** (`SHA256SUMS` required/complete + strict path-traversal/`O_NOFOLLOW` guard + redacted mismatch + `bench-3pass` non-zero gate exit + strict JSON & manifest tensor-bounds validation), plus low-risk `P2` cleanups (`P2-1`, `P2-2`, `P2-3`, `P2-5`, `P2-7`).
2. Patch `README.md:93` to close **`P1-5`** (accurately scope `"recorded verbatim in rtx3080_8gb_3pass_nvml.json"` to the 3-pass telemetry, not unrecorded `ptxas` counters) and optional `P2-6` wording polish, preserving `apros` prose (`SOP-24`).
3. Recompute `SHA256SUMS` atomically, re-run `3x -I` `verify_siligoedel_v3.py verify .` + unit tests for `P0-1`/`P1-1`/`P1-2`/`P1-3`/`P1-4` + `publish_hf_artifact.sh --dry-run` + `aletheia audit-check`, push the updated text/script/checksum files to `ahrazzle/SiliGoedel-V3` (no weight re-upload needed), and run concise R2 blinded re-audit to stamp **`[BLINDED PASS]`**.
