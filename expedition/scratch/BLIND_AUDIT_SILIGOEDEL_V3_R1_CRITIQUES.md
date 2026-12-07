# Blinded External Auditor Critiques — `ahrazzle/SiliGoedel-V3` Public HF Release (R1)

- **Date (UTC):** `2026-12-05`
- **Protocol:** `SOP-11` / `SOP-11b` / `SOP-13` / `SOP-24` (`apros`) / `profiles/council-router.md` / `H4` Strict Zero-Claude (`0` Claude models, `0` Gemini external auditors, `0` `opencode-go`/`grok`, `$0.00` CPU-only local verification)
- **Archive Hygiene Normalization:** Replaced `qwen4-max` illustrative traversal path prefix with `<home-dir>/user/` (`unix_home_path` rule) and stripped `U+FE0F` variation selectors from `⚠` symbols (`CYA-GAP-01`) so raw archive passes `aletheia audit-check --safety-scan --include-host-hygiene` without altering any substantive text.
- **Blinded Prompt Verification:** `BLINDNESS_SCAN_PASS` (`0` model/vendor/tier/CLI/host/user tokens across both prompt files)
- **Target Snapshot:** `12` inspectable text/JSON/Python/Markdown/checksum files copied read-only (`chmod -R a-w`) from `$HOME/hf-releases/SiliGoedel-V3/` (live HF rev `6a5cb137fc23332ff6c94de4404e359f45a9c267`, multi-GB `.slqw`/`.safetensors` weights and large upstream BPE tables excluded from snapshot and verified separately on host; snapshot deleted + `rmdir`'d post-verdict `SNAP_GONE=1`)

---

## Panel A — `qwen` CLI (`qwen4-max`)

- **Invocation:** `ext_worker_run.py --cli qwen --model qwen4-max --read-only --timeout 900` (`--approval-mode plan --safe-mode --allowed-tools read_file grep_search glob --chat-recording=false --max-session-turns 48 --max-wall-time 900s`, `route=PASS h4=PASS`)
- **Telemetry:** `rc=0`, `elapsed=526.7s`, `19` assistant turns, `20` read-only tool calls (`14` `read_file`, `6` `grep_search`, `0` write/shell), `log=286,345 B`, `homing=CONVERGING p_fail=0.14 score=+0.72`
- **Raw Verdict:** **`HOLD`** (`P0: 1 | P1: 5 | P2: 8`)

# Independent Blinded Release Audit — `SiliGoedel-V3` Public Package

## 1. Verdict

**HOLD** — `P0: 1 | P1: 5 | P2: 8`

All 12 files were read in full (script in 3 slices ≤ 450 lines). Every README table/prose number was recomputed against the receipts and `config.json`; the numeric layer is exceptionally clean (parameter counts, payload bytes, LoRA params, gauge DOFs, GDN state, and all 15 context-budget cells reconcile **exactly**). The hold is driven by one proof-checker bypass and five fail-open / receipt-citation defects in the verifier and model card.

## 2. Findings Table

| ID | Sev | Location | Summary |
| :--- | :---: | :--- | :--- |
| P0-1 | P0 | `verify_siligoedel_v3.py:518-520` | Lean theorem-statement spoofing: header check is a substring match on raw source incl. comments → a proof of `True` passes as the target theorem |
| P1-1 | P1 | `verify_siligoedel_v3.py:237,252` | Missing `SHA256SUMS` silently skipped; `verify` returns `overall_pass: true` with 0 files checked (fail-open) |
| P1-2 | P1 | `verify_siligoedel_v3.py:244-248` | `SHA256SUMS` path traversal: `lstrip("./")` strips only leading chars; embedded `../` escapes `release_dir`; symlink targets followed |
| P1-3 | P1 | `verify_siligoedel_v3.py:1336-1338` | `bench-3pass` exits 0 regardless of gate outcomes (silent gate pass; shipped receipt itself has `post_teardown_zero_bytes: false`) |
| P1-4 | P1 | `verify_siligoedel_v3.py:198-204` (+716-735) | Manifest validation lax: no tensor offset/length bounds, no duplicate-key/NaN rejection, `get("tensors", [])` default; runtime H2D copies at unvalidated offsets |
| P1-5 | P1 | `README.md:93` | Claims `<= 48` registers / `LDL=0/STL=0` "recorded verbatim in `rtx3080_8gb_3pass_nvml.json`" — no such fields exist in that receipt |
| P2-1 | P2 | `verify_siligoedel_v3.py:262-296,698-700` | ctypes `SvSlqwHeader` not packed, missing 92 B reserved field (sizeof 168 vs wire 256); no `mm.base` null check |
| P2-2 | P2 | `verify_siligoedel_v3.py:166` | TOCTOU: `is_symlink()` check then plain `open()`; no `O_NOFOLLOW` anywhere |
| P2-3 | P2 | `verify_siligoedel_v3.py:62-76` | Forbidden-token guard blocks `import Lean` but not `import Mathlib`; pure-`Init` guarantee depends on ambient `LEAN_PATH` |
| P2-4 | P2 | `README.md:81,101`; both JSON receipts | Lean `4.36.0` never pinned/recorded; cloud teacher/zero-shot arms ship outputs with no compile receipts; `nvidia-smi 2 MiB/8192 MiB` unreceipted |
| P2-5 | P2 | `verify_siligoedel_v3.py:9-13` | Docstring advertises non-existent `selftest` subcommand; `generate` example omits required `--sili-vertical-lib` |
| P2-6 | P2 | `README.md:187` | `PostTrain-KN` — undefined internal-track-style codename; only leak-pattern hit in all 12 files |
| P2-7 | P2 | `config.json:107,135-152`; `README.md:117` | Residual `vision_config`/vision token IDs/`mtp_num_hidden_layers: 1` despite `language_model_only: true`; Blackwell *Server Edition* row labeled "Laptop" telemetry; `provenance_tag` vs actual key `energy_power_status` |
| P2-8 | P2 | `verify_siligoedel_v3.py:370-372,441-447,703,1057-1063` | Hardening bundle: silent-except RSS zeros, NVML shutdown leak on join timeout, uncounted power-read failures, no NaN/Inf logits guard, silent fp16 KV fallback, bench loads unverified archive |

## 3. Detailed Entries

### P0-1 — Lean proof-header spoofing bypass (invalid proofs can pass)
`verify_siligoedel_v3.py:518-520`:
```python
norm_hdr = re.sub(r"\s+", " ", theorem_stmt.split(":= by")[0].strip())
norm_code = re.sub(r"\s+", " ", code)
has_exact_header = norm_hdr in norm_code
```
The check matches the header **anywhere in raw source, including comments and string literals**. Concrete reproduction — model output:
```lean
/- theorem p1_add_comm_assoc (a b c : Nat) : a + (b + c) = c + (a + b) := by -/
theorem p1_add_comm_assoc : True := trivial
```
- `check_lean_forbidden` (:499-505): no forbidden token present → `[]`.
- `has_exact_header`: normalized header is a substring of the comment → `True`.
- `lean` compiles rc 0; `#print axioms p1_add_comm_assoc` → "does not depend on any axioms" → `axioms_clean = True` → `compiled = True` (:577).

A proof of `True` is counted as a live pass of the target theorem, defeating the README:81 claim that passes are "verified by live `lean 4.36.0` exit code 0, anti-bypass lexical guard, and `#print axioms`". The shipped receipts are unaffected (all six extracted codes genuinely restate the headers), but the auditor as released admits invalid proofs. **Fix:** strip Lean comments (`/- … -/` nested, `-- …`) and string literals before the header match, and anchor the match to an actual declaration (`^theorem <name> … := by` at statement level), or verify the statement via Lean env inspection.

### P1-1 — `SHA256SUMS` missing → fail-open
`verify_siligoedel_v3.py:237`: `if sums_path.is_file():` — when absent, the loop is skipped and :252 returns `"overall_pass": True` with `"sha256sums_verified_files": 0`; `main` exits 0 (:1312). A repo stripped of its manifest passes `verify .` cleanly. **Fix:** `require(sums_path.is_file(), "MISSING_SHA256SUMS", …)` and require a non-zero (ideally complete, 16-entry) coverage set.

### P1-2 — `SHA256SUMS` traversal / symlink following
`verify_siligoedel_v3.py:244-246`:
```python
expected_hex, rel_fn = parts[0].lower(), parts[1].lstrip("*").lstrip("./")
target = release_dir / rel_fn
require(target.is_file(), "MISSING_FILE", rel_fn)
```
`lstrip("./")` removes only *leading* `.`/`/` characters. An entry `x/../../../..<home-dir>/user/.ssh/id_rsa` survives intact and `release_dir / rel_fn` escapes the release root; `is_file()` and `sha256_file_streaming()` follow symlinks, so a malicious repo can also ship symlinked entries. Result: arbitrary-file **hash-comparison oracle** and existence probing (`MISSING_FILE` vs `SHA256_MISMATCH`) on the verifier's host. **Fix:** reject absolute paths and any `..` component, then `target.resolve(strict=True)` and `require(target.is_relative_to(release_dir.resolve()))`, plus `not target.is_symlink()`.

### P1-3 — `bench-3pass` exit code ignores gates
`verify_siligoedel_v3.py:1336-1338`: gates are computed (:1261-1273) and printed, then `return 0` unconditionally. A run with broken determinism, 0/6 Lean passes, or VRAM over budget exits success — a silent gate pass for any CI wrapper. The shipped receipt itself demonstrates the hazard: `rtx3080_8gb_3pass_nvml.json:7` `"post_teardown_zero_bytes": false` while the command exited 0. **Fix:** return non-zero when any boolean gate is false (or add `--strict` enforcing it), keeping the receipt write.

### P1-4 — Manifest schema/bounds validation missing
`verify_siligoedel_v3.py:198-204`: `json.loads` (accepts `NaN`/`Infinity` and duplicate keys, last-wins), `manifest.get("tensors", [])` (missing key defaults to empty), and only `len(tensors) == num_tensors` + IRIS/CRC/SHA checks. There is **no** validation that each entry has required fields, that `offset + nbytes ≤ payload_bytes`, that entries are non-overlapping/unique-named, or that codec/shape/residency are sane. A crafted, checksum-self-consistent archive with out-of-bounds tensor offsets passes `verify`, and the runtime then issues native H2D copies at those offsets (`:716-735`, `off = payload_offset + meta["offset"]`, no bounds check) → out-of-bounds reads in `libsili_vertical.so`. **Fix:** strict JSON parse (`parse_constant` reject, duplicate-key hook), required-field schema, and `0 ≤ offset`, `offset+nbytes ≤ p_len`, overlap/duplicate checks in `verify_slqw4_archive`; re-check bounds in the runtime loader.

### P1-5 — False receipt citation for kernel register/spill stats
`README.md:93`: "zero-spill Ampere `sm_86` CUDA kernels (`<= 48` registers, `LDL=0/STL=0`, **recorded verbatim in `rtx3080_8gb_3pass_nvml.json`**)". Grep of that receipt for `register|LDL|STL|sm_86|ptxas|spill` returns **zero matches** — the JSON contains only VRAM/RSS/NVML/determinism/Lean/teardown data. The claim may be true of the private kernel build, but the cited provenance is false as shipped. **Fix:** either add the ptxas stats block to the receipt or reword to cite the (private) build log without claiming verbatim receipt contents.

### P2-1 — ctypes header ABI inconsistent with wire format
`SvSlqwHeader` (:262-296) has no `_pack_ = 1` and omits the 92-byte reserved field that the same file's wire struct `<21I4Q4I32s92s` (:44) defines. Natural alignment inserts 4 padding bytes before `manifest_offset` (ctypes offset 88 vs wire 84) and sizeof is 168 vs 256. If the C ABI is packed per the format spec, `sv_slqw_open` would overflow the 168-byte field by 88 bytes and every offset read (`:698-700`) is garbage; recorded runs succeeded, so the private lib evidently mirrors the non-packed layout — but the public mirror contradicts the documented format. Also no `mm.base` null check before `ctypes.string_at` (:698-700). **Fix:** add the reserved field + `_pack_ = 1` (or a `sizeof`/offset static assert against the C header) and a null/size guard.

### P2-2 — TOCTOU / no `O_NOFOLLOW`
`:166` checks `not archive_path.is_symlink()` then opens normally; a local race can swap in a symlink between check and open. SHA256SUMS targets, LoRA, tokenizer, and `.so` opens also follow symlinks. Not exploitable remotely under normal use. **Fix:** `os.open(..., O_RDONLY|O_NOFOLLOW|O_CLOEXEC)` + `fstat` regular-file check.

### P2-3 — `import Mathlib` not in forbidden guard
`FORBIDDEN_LEAN_TOKENS` (:62-76) blocks `import Lean`, `sorry`, `axiom`, `native_decide`, `set_option`, etc., but not `import Mathlib`/`import Std`. On a host whose `LEAN_PATH` exposes Mathlib, a Mathlib proof would satisfy the "pure-`Init`, no Mathlib" benchmark claim. The recorded environment demonstrably lacked Mathlib (`p6` failed with "unknown tactic" for `use`/`ring`, receipt :274), so shipped results stand. **Fix:** forbid all `import` lines except `Init` (whitelist), or run `lean` with a scrubbed `LEAN_PATH`.

### P2-4 — Unreceipted provenance details
(a) Lean `4.36.0` is claimed throughout README but neither receipt records a version and the harness never captures `lean --version` (:508-590). (b) `cloud_build_telemetry.json` ships teacher/zero-shot/final **outputs only** — no `compiled`/`axioms` fields for any cloud arm; the README's `4/6` and `2/6` cloud pass rates are inferable from outputs but not evidenced (the final arm's outputs are byte-identical to the locally verified ones, so that inference is sound). (c) `README.md:101` cites `nvidia-smi` post-exit `2 MiB / 8192 MiB`, absent from all receipts. **Fix:** record `lean --version`, ship cloud `lean_verify` blocks, and add the nvidia-smi reading to teardown or drop the citation.

### P2-5 — Broken docstring CLI examples
`:9-10` advertise `verify_siligoedel_v3.py selftest …` — no `selftest` subparser exists (:1290-1308), argparse errors. `:12-13` show `generate` without the required `--sili-vertical-lib`. README commands themselves all match argparse (verified). **Fix:** correct the docstring.

### P2-6 — `PostTrain-KN` codename
`README.md:187` lists "`PostTrain-KN`" as a SiliQwen feature with no public definition anywhere in the package; it matches the shape of an internal post-training track name. It was the **only** hit of the full leak-pattern scan (host paths, `Track S*`/`EXP-*`/`KG-*`/`SOP-*`/`CS-*`/`AUDIT-*`/`Wave-*`/`#4xxx–#6xxx`, token/key patterns) across all 12 files. **Fix:** confirm it is a public repo feature name and document it, or remove it.

### P2-7 — Metadata/prose residue
`config.json` keeps `vision_config` (:135-152), `image_token_id`/`video_token_id`/vision tokens, and `mtp_num_hidden_layers: 1` (:107) although `language_model_only: true` and the 851-tensor archive contains no ViT or MTP weights (tensor census reconstructs exactly 851 without them). A transformers-style loader would instantiate a random-weight ViT from this config. `README.md:117` labels the cloud row "Uncontrolled **Laptop** Telemetry" while the hardware is "RTX PRO 6000 Blackwell **Server Edition**" (cloud JSON `hardware.gpu`), and calls the tag `provenance_tag` where receipts use `energy_power_status`. **Fix:** null/remove `vision_config` + MTP field (or annotate as retained upstream metadata), generalize the section label to "Uncontrolled Device Telemetry", align the key name.

### P2-8 — Monitor/runtime hardening bundle
- `:370-372`: `read_linux_rss_and_faults` swallows all exceptions → silent 0 GiB RSS receipts.
- `:441-447`: if the NVML thread survives `join(timeout=5)`, `nvmlShutdown` is skipped and the lib handle leaks; power-read failures are not counted in `thr_fail_cnt` (only throttle-read failures).
- `:703`: any `kv_dtype` string other than `"bf16"` silently becomes fp16.
- `:1057-1063` (`generate_greedy`): no `isfinite` guard on logits before `argmax` (NaN → silent token 0).
- `run_bench_3pass`/`generate` load the archive without invoking `verify_slqw4_archive` first (README documents manual pre-verification; defense-in-depth gap).

## 4. Verification Checklist

**Dimension 1 — Model card prose, hygiene, policy**
- ✅ Prose voice: opens with real propositions (L38), causal density, honest qualifiers (PRE-AUDIT status, analytical-KV "pending live integration", private-lib disclosure L199); no signpost narration or stock hype.
- ✅/⚠ Hygiene scan: zero secrets, zero `/home|/Users|/root` paths, zero enumerated internal-ID patterns across all 12 files; only hit `PostTrain-KN` (P2-6); `/tmp/tmpXXXX` paths in receipts are ephemeral tempdirs, not host-identifying.
- ✅ License purity: full Apache-2.0 text; frontmatter `license: apache-2.0` + upstream `license_link`; NOTICE pins upstream rev `a3c768ef…` (identical in README/config/cloud JSON), base `Qwen/Qwen3.8-27B` rev `37561816…`, dataset rev `51fa67f1f647…` (README short form is an exact prefix); CC-BY-SA `Goedel-Prover-V3-train` explicitly excluded in README L42/L200 and NOTICE §3.
- ✅ Energy rules: verbatim disclaimer character-identical in README NOTE, both JSONs (all 4 NVML blocks), and script `ENERGY_DISCLAIMER`; `UNCONTROLLED_LAPTOP_NOT_CLAIMED` present everywhere; provisional framing correct; throttle `0x404`/`0x400` with `unknown_bits=1024` accurately disclosed and matches script `mask & ~0x1FF` (:457). ⚠ "Laptop" label on Server-Edition row + `provenance_tag` naming (P2-7).
- ✅ Getting Started: `hf download` full-repo shown; `sha256sum -c`; every CLI subcommand/flag (`verify`, `generate --theorem --max-new-tokens --sili-vertical-lib`, `bench-3pass --out-json`) matches argparse. ⚠ config residue (P2-7); script's own docstring broken (P2-5).

**Dimension 2 — Numeric & cross-receipt parity (all recomputed)**
- ✅ Params: config-derived census = **26,895,998,464 exact** (851 tensors = 48×14 + 16×11 + 3); ViT 460,730,096 / 878.77 MiB; total 27.36B; text BF16 50.098 GiB, full 50.956 GiB.
- ✅ Archive: 8,505,647,488 B = 7.9215 GiB; GPU payload **7,194,269,696 B reconstructed exactly** from codec rates (D4 24,159,191,040 p × 17/64 + E8 1,439,170,560 p × 33/64 + MXFP8 23,592,960 p × 33/32 + FP32 10,582,016 B); CPU 1,311,129,600 B = 1.2211 GiB; bpw 2.5299; 6.32×/6.43×; E8 premium exactly +40 MiB; FP32 small exactly 10.09 MiB; header offsets (256 + 247,907 + 29 pad → 248,192, 64-aligned) consistent.
- ✅ LoRA: 192 adapters; params **50,855,936 exact** (confirms gated `q_proj` out-dim 12288); 101,788,256 B = 97.07 MiB; 278.03 s; gauge DOFs **1,774,592 exact** (5120×64×2 + 17408×64 + 5120); clamp [0.25, 4.0]; Δlogit 0.023541/0.9375.
- ✅ NLL/PPL/KL: exp(1.035798)=2.8174, exp(1.352277)=3.8662, exp(1.05947)=2.8848; deltas 0.316479/0.023672; KL 0.387614/0.154938; +2.39% PPL; STAGE1 ≡ cloud blocks byte-identical.
- ✅ Splits: 32/16/96 chunks @512 = 16,384/8,192/49,152 tokens; rows 19/11/48; overlap 0.
- ✅ Lean: final 3/6 (p2,p3,p4) local receipts rc 0 + clean axioms; cloud final outputs byte-identical to local; teacher 4/6 (p2,p3,p4,p5) and zero-shot 2/6 (p4,p5) consistent with shipped outputs; failure-mode prose (p1 rewrite direction, p5 `Bool.and_eq/or_eq`, p6 `use n*n`+`ring` vs zero-shot `use n`) matches receipts exactly. ⚠ version/cloud compile receipts missing (P2-4).
- ✅ 3-pass: load 2.7805 s; VRAM 7.1961/7.2402, 7.2335/7.3008, 7.1961/7.3008; post-load 6.7950/6.8086; RSS/HWM all cells; +225 majflt; decode 5.348 = 47/(19.8269−11.0377), 5.300 = 47/(19.7026−10.8343); det mean 5.3233→5.32; range 5.109–5.446→5.11–5.45; TTFT 10.464–12.7481; prefill 86/11.0377=7.79, 86/10.8343=7.94; warm tokens 439 = 3×32+343; cloud 343 = Σgen; determinism SHA `d9b0e2fb…` identical across all passes and pass1[:32] ≡ tokens_run0 ≡ pass3[:32]; soak 24,519 bursts / 2,363.4 ms; teardown 512 B honestly disclosed, `inv_freq = None` present at :769.
- ✅ Energy: all 4 rows recomputed (W×s=J, J/tok, tok/J, Wh, samples/Hz↔duration) — every displayed digit matches receipt rounding.
- ✅ Context budgets: GDN state **158,859,264 B exact** (48×(48·128·128·4 + 10240·4·4)); KV 65,536/18,432/8,704 B/tok from 16 layers×4 KV×256×2; base 6.942924 GiB; **all 15 alloc/res cells exact**; fit/headless/OOM labels correct vs 7.7087 GiB. (Displayed addends sum to 6.9430 vs stated 6.9429 — ≤1 ULP rounding, exempt per rubric.)
- ✅ SHA256SUMS: 16 entries + itself = 17 files; README/STAGE1/cloud archive & LoRA hashes match manifest exactly.

**Dimension 3 — Script deep audit**
- ❌ Security/path hygiene: P1-1, P1-2, P2-2 (no `pickle`/`eval`/`exec` anywhere; subprocess uses fixed argv list, tempdir cleanup correct).
- ❌ Archive verifier: header struct/bounds/CRC/SHA/IRIS/3× determinism logic sound, but P1-4 manifest laxity; `compute_iris_v4` offset truncation to 32 bits is spec-consistent on both sides (noted, not a defect).
- ✅/⚠ Runtime math: GDN chunked delta-rule (unitriangular solve, decay masks, padding), conv-state ring buffer, gated GQA attention (per-head chunk, sigmoid gate, partial RoPE rot_dim 64, causal only for prefill), LoRA `B(Ax)·scale`, MLP silu-mul, lm_head 8192 tiles (last tile 2,560 rows) all reviewed and consistent with the exact determinism/NLL-parity receipts; `close()` clears weights/LoRA/scratch/`inv_freq` + `sv_slqw_close` + `empty_cache`. Gated RMSNorm uses raw `w` while native norms use `add_one=1` — divergent conventions, empirically validated by teacher parity; upstream convention not verifiable from this snapshot (no finding). Missing finite guards → P2-8.
- ❌ Lean checker: P0-1 header spoofing; P2-3 import gap; axiom whitelist {propext, Classical.choice, Quot.sound} correct; timeout/missing-binary paths fail-closed; comment/string keyword scans over-block (fail-closed, acceptable).
- ❌ Gates: P1-3 exit-code fail-open; gate predicates themselves non-vacuous and correctly computed; NVML unknown-bit disclosure accurate; monitor hardening → P2-8.

**Bottom line:** the quantitative release claims survive full recomputation, but the package must not be stamped until the Lean header-spoofing bypass (P0-1) and the five P1 fail-open/citation defects are fixed and re-verified.

---

## Panel B — `vibe` CLI (`mistral-large-4-0`)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--thinking low --enabled-tools read_file --auto-approve --trust --max-turns 48 --time-limit 360 --output json`, `route=PASS h4=PASS`)
- **Telemetry:** `rc=0`, `elapsed=120.4s`, `5` assistant turns, `18` read-only `read_file` tool calls (`0` write/shell), `log=238,391 B`, `homing=CONVERGING p_fail=0.15 score=+0.70`
- **Raw Verdict:** **`HOLD`** (`P0: 0 | P1: 2 | P2: 3`)

# Independent Blinded Release Audit — `SiliGoedel-V3`

## 1. Verdict

**HOLD** — `P0: 0 | P1: 2 | P2: 3`

Two blocking fail-closed/path-hygiene defects in `verify_siligoedel_v3.py`'s `SHA256SUMS` handling must be fixed before stamping.

## 2. Findings

| # | Severity | Location | Issue |
|---|----------|----------|-------|
| 1 | **P1** | `verify_siligoedel_v3.py:236-249` | Missing `SHA256SUMS` **fails open**: `if sums_path.is_file():` silently skips the entire manifest check and still returns `overall_pass: True` with `sha256sums_verified_files: 0`. A release dir without `SHA256SUMS` "passes" with zero files checksum-verified. |
| 2 | **P1** | `verify_siligoedel_v3.py:243-247` | Incomplete `rel_fn` traversal guard. `parts[1].lstrip("*").lstrip("./")` strips only *leading* `.`/`/`/`*` chars; an entry like `foo/../../etc/passwd` survives and `release_dir / rel_fn` (L244) resolves outside the release dir. Additionally the `SHA256_MISMATCH` message (L247) prints the computed SHA-256 of whatever file was read, giving an arbitrary-file existence + hash oracle from a malicious `SHA256SUMS`. |
| 3 | **P2** | `verify_siligoedel_v3.py:167-169` | Symlink defense is TOCTOU-prone: `archive_path.is_symlink()` check (L167) is followed by a plain `open()` (L169) with no `O_NOFOLLOW`; a local race can swap in a symlink. Read-only impact (file is only hashed), hence P2. |
| 4 | **P2** | `verify_siligoedel_v3.py:198-203` | Manifest tensor `offset`/`nbytes` entries are not bounds-checked against `payload_bytes` in the Python verifier (IRIS + whole-payload CRC32/SHA-256 still guarantee payload integrity, so no acceptance of corrupt data; hardening only). |
| 5 | **P2** | `rtx3080_8gb_3pass_nvml.json` (pass2 `stderr_tail` fields) | Ephemeral `/tmp/tmpXXXXXX/CheckProof.lean` paths appear in verbatim Lean stderr. Not host paths (`/home`, `/Users`) and not secrets, but could be normalized for hygiene. |

**Minimal fixes:** (1) `require(sums_path.is_file(), "MISSING_SHA256SUMS", ...)` before the loop; (2) reject `rel_fn` unless `os.path.normpath` stays within `release_dir` (e.g. `require(not Path(rel_fn).is_absolute() and ".." not in Path(rel_fn).parts, ...)`) and drop the computed hash from the mismatch message.

## 3. Verification Checklist

**Dimension 1 — Model card prose, hygiene, license, energy, metadata: PASS**
- Prose is proposition-first, honest (limitations section disclaims unrun PutnamBench parity; private-kernel status disclosed). No internal IDs (`Track/EXP/KG/SOP/CS/AUDIT/Wave/Pass #`), no `/home`/`/Users` paths, no secrets in any of the 12 files.
- Pure Apache-2.0 throughout (`LICENSE` is verbatim Apache-2.0; `NOTICE_UPSTREAM_LICENSE.txt` pins `PrincetonPLI/Goedel-Prover-V3@a3c768ef…` and `Qwen/Qwen3.8-27B@37561816…`, both Apache-2.0; NuminaMath-LEAN `rev 51fa67f1f647…` Apache-2.0; CC BY-SA `Goedel-Prover-V3-train` explicitly excluded). Upstream names/revs consistent across `README.md`, `NOTICE`, `config.json`, `cloud_build_telemetry.json`, `STAGE1_VERDICT.json`.
- `### Energy Efficiency & Power Profile` labels all rows `UNCONTROLLED_LAPTOP_NOT_CLAIMED` and contains the verbatim disclaimer sentence (matches `ENERGY_DISCLAIMER` at `verify_siligoedel_v3.py:56-59` and all JSON receipts). Throttle masks `0x404`/`0x400` with `unknown_bits=1024` match the script's `mask & ~0x1FF` math.
- Quickstart commands match the script's CLI exactly (`verify .`, `generate . --sili-vertical-lib … --theorem … --max-new-tokens 128`, `bench-3pass . --sili-vertical-lib … --out-json …`); full-repo download shown; `config.json` valid, self-consistent (64 layers = 48 linear + 16 full, H=5120, I=17408, V=248320, KV heads=4, head_dim=256).

**Dimension 2 — Numeric / cross-receipt parity: PASS**
- Archive math checks: `8,505,647,488 B = 7.9215 GiB`; payload `8,505,399,296 B` at offset `248192` (= 256 + 247,907 manifest, 64-aligned); GPU 6.7002 + CPU 1.2211 GiB; `bpw = 68,043,194,368 bits / 26,895,998,464 params = 2.5299`; 50.098/7.9215 = 6.32x, 50.956/7.9215 = 6.43x; ViT 460,730,096 params × 2 B = 878.77 MiB; tensor counts sum 353+1+96+32+1+32+144+192 = 851.
- NLL/PPL/deltas exact (`e^1.035798=2.8174`, `e^1.352277=3.8662`, `e^1.05947=2.8848`; deltas 0.316479 / 0.023672; +2.39% PPL); Lean 4/6 → 2/6 → 3/6 with theorem IDs (p2,p3,p4,p5 / p4,p5 / p2,p3,p4) consistent across README, cloud telemetry, and local receipt; splits 48/11/19 rows, 0 overlap.
- 3-pass table matches `rtx3080_8gb_3pass_nvml.json` exactly (load 2.7805 s; peaks 7.1961/7.2335/7.1961 alloc; VmHWM 1.7420; decode 5.348 / 5.245–5.401 / 5.300; TTFT 11.04 / 10.46–12.75 / 10.83; 439 = 96+343 warm tokens; determinism SHA `d9b0e2fb…`; teardown 512 B disclosed and `close()` now clears `inv_freq`). All energy rows match to stated precision. KV budgets verified analytically (65,536 / 18,432 / 8,704 B/tok; base 6.9429 GiB; every table cell recomputed correctly). `SHA256SUMS` complete (16 entries) and hashes match README/receipts.

**Dimension 3 — Script deep audit: FAIL (2 P1, 3 P2)**
- No `pickle`/`eval`/`exec`; subprocess uses list argv + `TemporaryDirectory`; Lean guard is fail-closed (raw-source forbidden-token scan with word boundaries, normalized exact-header check, axiom allowlist, rc==0 && axioms_clean, timeout/FileNotFound handled). NVML monitor is thread-safe, fail-closed on missing getters, energy math correct. Gates non-vacuous; teardown check present. Header struct (256 B) field indexing and payload bounds (`p_off + p_len == fsize`, CRC32, SHA-256, IRIS) correct.
- Blocking defects are the two `SHA256SUMS` fail-open/traversal issues (#1, #2) above.
