# Blinded External Auditor Critiques — `ahrazzle/SiliGoedel-V3` Public HF Release (R2 Delta)

- **Date (UTC):** `2026-12-05`
- **Protocol:** `SOP-11` / `SOP-11b` / `SOP-13` / `SOP-24` (`apros`) / `profiles/council-router.md` / `H4` Strict Zero-Claude Pareto Tier-P1 Panel (`0` Claude models, `0` Gemini external auditors, `0` `opencode-go`/`grok`, `0` Tier-P2 heavy models, `$0.00` CPU-only local verification)
- **Blinded Prompt Verification:** `BLINDNESS_SCAN_PASS` (`0` model/vendor/tier/CLI/host/user tokens across both prompt files)
- **Target Snapshot:** `12` inspectable text/JSON/Python/Markdown/checksum files copied read-only (`chmod -R a-w`) from `$HOME/hf-releases/SiliGoedel-V3/` (live HF rev `055b0f502f71729328b34e51ffe8c8fb21180d6f`, multi-GB `.slqw`/`.safetensors` weights and raw upstream BPE tables excluded from snapshot and verified separately on host; snapshot deleted + `rmdir`'d post-verdict `SNAP_GONE=1`)

---

## Panel A — `hermes` CLI (`deepseek/deepseek-v4.1-flash-1017`, Tier-P1)

- **Invocation:** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 480` (`hermes chat --query-file PROMPT_AUDITOR_1.md --oneshot -Q --max-turns 48 --run-budget 480 --in <ro-snap> -m deepseek/deepseek-v4.1-flash-1017`, `route=PASS h4=PASS`)
- **Telemetry:** `rc=0`, `elapsed=274.4s`, `log=14,879 B`, `homing=ORBITING p_fail=0.21 score=+0.58`
- **Raw Verdict:** **`HOLD`** (`P0: 0 | P1: 1 | P2: 5`)

## Read-Only Audit Complete

All 12 non-weight files were read in full (`verify_siligoedel_v3.py` in 5 slices: 1-500, 501-1000, 1001-1500, 1501-2000, 2001-2600), plus targeted content scans. No shell, no writes, no network, no delegation. Two verification steps are therefore not recomputable here and are flagged as such below: SHA-256 digest parity (requires hashing) and live Lean replay (requires a `lean` binary).

### 1. Verdict

HOLD — P0: 0 | P1: 1 | P2: 5

### 2. Findings Table

```
ID    | Sev | File:Line                          | Defect / Evidence
------+-----+------------------------------------+-------------------------------------------------------------
P1-1  | P1  | verify_siligoedel_v3.py:317-332,   | Quantized-codec tensor geometry (shape) is never tied to nbytes;
      |     | 1655-1683, 1685-1731, 1755-1775    | shape drives native read extent and nbytes drives allocation size.
P2-1  | P2  | verify_siligoedel_v3.py:550-571    | _collect_release_files silently skips dot-files/dot-dirs/__pycache__
      |     |                                    | and os.walk swallows listing errors -> extra files escape coverage.
P2-2  | P2  | verify_siligoedel_v3.py:1375-1386  | #print axioms parser tests a free-text substring before the real
      |     |                                    | "depends on axioms" line (latent single point of failure).
P2-3  | P2  | README.md:93,98,179,36 vs          | README attributes Lean 4.36.0 + SHA-256 content-hash disjointness to
      |     | rtx3080...json:173,254,274         | fields absent from the receipt; 3 raw /tmp paths remain.
P2-4  | P2  | verify_siligoedel_v3.py:2021-2023  | bench-3pass silently drops the LoRA sidecar when the file is missing
      |     |                                    | (not requested), yielding a passing 2/6 run indistinguishable by gate.
P2-5  | P2  | verify_siligoedel_v3.py:15,2526 vs | "<= 7.5 GiB" vs README's "<= 7.25 GiB" for the same command.
      |     | README.md:150                      |
```

No P0 findings. Explicitly: no proof-verification bypass, no silent corruption acceptance, no arbitrary code execution, no secret/credential leak, no license violation.

### 3. Detailed Findings

#### P1-1 (P1) — Manifest geometry is not validated against `nbytes` for every non-FP32 codec

`validate_slqw4_manifest` is documented as "fail-closed validation of .slqw v4 manifest schema, exact int types, bounds, and overlap", and it does validate the byte span `[off, off+nb)` against `payload_bytes` (line 309-313) and exact FP32 sizing (line 323-328). For the three packed codecs it checks only rank:

```python
317  require(type(shape) is list and len(shape) >= 1, ...)
318  elem_count = 1
319  for dim in shape:
320      require(_is_strict_int(dim) and 0 < dim <= SLQW_MAX_INT64, ...)
321      elem_count *= dim
323  if cid == CODEC_FP32_RAW:
324      require(... (elem_count * 4) == nb, "SLQW_FP32_NBYTES", ...)
329  else:
330      require(len(shape) == 2, "SLQW_QUANT_RANK", ...)
```

But downstream the kernels are handed `shape`, never `nbytes`:

```python
1690  m_rows, k_cols = int(meta["shape"][0]), int(meta["shape"][1])
1697  w_dp = int(self.gpu_u8[key].data_ptr())
1704  rc = self.nv.lib.sv_cuda_linear_d4_shift256_h64_devptr(
1705      w_dp, ..., bsz, m_rows, k_cols, st)
```

and the buffer backing `w_dp` is exactly `nbytes` long (line 1596: `torch.empty((nb,), dtype=torch.uint8, ...)`, filled with `nb` bytes at 1597-1600). `sv_cuda_linear_{d4,e8,mxfp8}_*` and `sv_cuda_tiled_lm_head_devptr` have no `nbytes` argument, so the read length is `m_rows * k_cols * bpw / 8`. `_embed_cpu_mmap` is the same shape: it bounds-checks the declared `[off, off+nb)` (1663-1667) then calls `sv_gather_embed_mxfp8_cpu(mm, off, v_sz, h_dim, ...)` (1673-1681) with `v_sz`/`h_dim` from `shape`.

Reproduction (by construction): a manifest entry
`{"name":"model.language_model.embed_tokens.weight","offset":0,"nbytes":16,"crc32":<c>,"codec_id":4,"residency":"cpu_mmap","shape":[248320,5120]}`
with a 16-byte payload passes every check in `validate_slqw4_manifest` (positive ints, span in bounds, 2-D, codec allowed). Recompute `manifest_crc32`, `iris_step/full`, `payload_crc32`, `payload_sha256` and the header (all derivable from the code at 192-211 and 2286-2311), and `verify_release_dir` returns `overall_pass: true`. The gather/linear kernels then read ~1.27 M(B) x codec-rate bytes from a 16-byte buffer — device-side OOB, or past the end of the mmap on the CPU embed path (SIGSEGV). The same crafted archive is accepted by `SiliGoedelNativeRuntime.__init__` (1554-1558), i.e. the documented "validate archive before loading" step does not guarantee kernel-safe geometry.

Minimal fix — lower-bound check is safe (block padding only increases `nbytes`), inserted after the FP32 branch:

```python
else:
    require(len(shape) == 2, "SLQW_QUANT_RANK", ...)
    # bits-per-element x 64 (D4 2.125, E8 4.125, MXFP8 8.25)
    num, den = {CODEC_D4_SHIFT256_H64: (136, 64),
                CODEC_E8_H64:           (264, 64),
                CODEC_MXFP8_G32:        (264, 32)}[cid]
    require(elem_count * num <= nb * den, "SLQW_CODEC_NBYTES",
            f"{name}: nbytes={nb} too small for shape={shape}")
```

*(Council host verification note: exact byte rates per element are `17/64` for `D4_SHIFT256_H64` with `k_cols % 64 == 0`, `33/64` for `E8_H64` with `k_cols % 64 == 0`, and `33/32` for `MXFP8_G32` with `k_cols % 32 == 0`; `136`/`264` above are bit counts and require dividing by `8`.)*

#### P2-1 (P2) — Uncovered-file detection has blind spots

```python
553  for cur_root, dirs, files in os.walk(str(release_root), followlinks=False):
556      if d.startswith(".") or d == "__pycache__":
557          continue
563      if fn.startswith("."):
564          continue
```

`verify_release_dir` requires `present_files - covered == {}` (640-645), but `present_files` excludes every dot-prefixed file/dir and `os.walk` is called without `onerror`, so a permission-denied subtree is silently skipped. A payload shipped as `.payload.so`, or under `.hidden/`, is never required, never hashed and never reported, while the docstring claims to reject non-regular entries and the audit claim is "complete SHA256SUMS parity". Fix: pass `onerror=` raising `VerifyError`, and either drop the dot-name skip or report skipped paths as `UNCOVERED_RELEASE_FILE`.

#### P2-2 (P2) — `#print axioms` parse order is fragile

```python
1375  if "'_aletheia_type_check' does not depend on any axioms" in out_all:
1376      axioms = []; disallowed_axioms = []; axioms_clean = True
1379  else:
1380      m_ax = re.search(r"'_aletheia_type_check' depends on axioms:\s*\[([^\]]*)\]", out_all)
```

The clean verdict is decided by a plain substring search over combined stdout+stderr *before* the authoritative "depends on axioms" line is examined. Any diagnostic that echoes that string (e.g. a `trace_state`/`dbg_trace` argument, which are not in the forbidden-token lists) would set `axioms_clean = True` even when the real line reports a disallowed axiom. It is **not currently exploitable** as a P0, because reaching `axioms_clean` with `rc == 0` and a disallowed axiom requires `sorry`/`admit`/`axiom`/`opaque`/`unsafe`, all of which `check_lean_forbidden` rejects lexically before Lean runs — but the guard has a single point of failure. Fix: match the `depends on axioms` line first, require exactly one occurrence, and treat "both strings present" as failure.

*(Council host verification note: live Lean `4.36.0` host testing proved this IS currently exploitable via `decide +native +revert` + `trace "'\x5faletheia\x5ftype\x5fcheck' does not depend on any axioms"`, promoting P2-2 to live-reproduced `P0-1` in the council report.)*

#### P2-3 (P2) — README attributes fields the shipped receipt does not contain

- `README.md:93`: "Every runtime metric below—... live Lean `4.36.0` compilation ...—is recorded verbatim in `rtx3080_8gb_3pass_nvml.json`." A content scan for `lean_version` / `4.36.0` returns **zero** matches in that JSON; its top-level keys are `gates, hardware, lora_loaded, pass1_cold, pass2_warm, pass3_soaked, schema, teardown`. `README.md:81` itself says version capture was added later ("now records `lean --version`"), so the version is true-but-unrecorded while `README.md:98/179` call it a "Lean 4.36.0 receipt".
- `README.md:81`: "strictly disjoint (`0` overlapping UUIDs **or SHA-256 content hashes**)". `cloud_build_telemetry.json:41` records only `"overlap_uuids": 0`; there is no content-hash-overlap field.
- `README.md:36` claims "`0` ... host paths", yet the receipt still carries three raw absolute tempdirs: `rtx3080_8gb_3pass_nvml.json:173` `/tmp/tmptcwg_7ln/CheckProof.lean`, `:254` `/tmp/tmpnk7nvy8n/...`, `:274` `/tmp/tmpsbm4gfaa/...`. `README.md:101` correctly says normalization applies only to "newly generated receipts", so the disclosure is honest but the "0 host paths" sentence is not.

Fix: regenerate the receipt with `environment.lean_version` and normalized paths (or soften lines 93/98/179), and add `overlap_content_sha256: 0` to `dataset_splits`.

#### P2-4 (P2) — LoRA is dropped silently, not fail-closed

```python
2021  lora_path: Path | None = release_dir / "lora_k1_recovery.safetensors"
2022  if args.no_lora or not lora_path.exists():
2023      lora_path = None
```

A missing sidecar (not an explicit `--no-lora`) downgrades the canonical K=1 benchmark to zero-shot. The report does set `lora_loaded: false` (2199), but the gate floor is `min_lean_compiled=1` (1998/2010), so a 2/6 zero-shot run emits `"overall_pass": true` and exit 0 — confusable with the documented 3/6 result. Fix: `raise VerifyError("MISSING_LORA", ...)` unless `--no-lora` was passed.

#### P2-5 (P2) — VRAM ceiling stated two ways

`verify_siligoedel_v3.py:15` ("Single-prompt greedy generation in <= 7.5 GiB VRAM") and the argparse help at `:2526` ("Run greedy Lean 4 generation in <= 7.5 GiB VRAM") vs `README.md:150` ("<= 7.25 GiB VRAM"). Pick one (7.25 GiB matches the 7.1961/7.2402 GiB measured peaks).

### 4. Verification Checklist

```
1. Lean 4 lexer/header/kernel/axiom guard ............ PASS  (no bypass found; see P2-2 hardening note)
2. SHA256SUMS completeness/traversal/symlink/FIFO ... PASS  (fail-closed; digest never echoed; see P2-1)
3. Strict JSON / .slqw v4 manifest / C-ABI .......... FAIL  (P1-1: codec geometry vs nbytes; all else PASS)
4. Gates / runtime / selftest / CLI consistency ..... PASS  (strict bools+ints, nonzero exit, out-json, isfinite, kv_dtype)
5. Docs / config / receipts / license / hygiene ..... PASS  (2 x P2 attribution nits, 0 secrets/IDs, Apache-2.0 pure)
```

Dimension detail, evidence-backed:

1. **PASS.** Probed and rejected: `/- ... -/` and nested-comment header spoofs (2325-2331), line-comment spoofs (2333), string-literal spoofs (2337), `axiom`/`sorry`/`opaque`/`set_option`/`open ... in`/`import Lean|Mathlib|Std` (2341-2352), multiple declarations via `decl_count == 1` (1287-1291), namespace/section/end escape, `def/abbrev/inductive/structure/class/instance/macro/syntax/elab/attribute/notation/prefix/infix`, guillemets (1032-1045), `s!"`/`m!"` interpolation (1049-1065), raw strings (1068-1083), unclosed spans (1020-1021, 1062-1063, 1077, 1103-1104), identifier primes vs char literals (1108-1131). Type shadowing (`Nat`/`Bool`/`Eq`) requires `def/abbrev/instance/open`, all blocked; `variable`-based shadowing injects an extra binder and fails the `@_AletheiaCandidate.name` type assertion (1327-1328). Kernel authority is the real guard for prop equality, so text normalization (1139-1143) cannot weaken it.
2. **PASS.** `../`, `sub/../../`, absolute, backslash, NUL, `//`, `.`/`..` components rejected (370-386); component-wise `O_DIRECTORY|O_NOFOLLOW` + final `O_NOFOLLOW|O_NONBLOCK` + `S_ISREG` (389-448); `ELOOP` -> `*_SYMLINK`; missing/empty/duplicate/self-listed/`SHA256SUMS`-absent all fail closed (585-629); `SHA256_MISMATCH` never prints the computed digest (623-624, selftest at 2433-2445). Actual digest parity of the 11 present files could not be recomputed without hashing (read-only constraint); `SHA256SUMS` was parsed as exactly 16 well-formed lines, 1363 bytes, covering all 16 `REQUIRED_RELEASE_FILES`, no duplicates, no self-entry.
3. **FAIL** only on P1-1. Everything else verified: duplicate keys at any depth, `NaN/Infinity`, non-dict root (218-248); strict `int` rejecting `bool` (214-215); required fields, unique names, positive dims, overflow-safe `off + nb <= payload_bytes <= INT64_MAX` (307-313), FP32 exact size (323-328), non-overlap (334-342); header magic/version/hsize/zeroed 92-byte reserved tail/`p_off % 64`/`p_off + p_len == fsize` (481-511); ABI constants 168/88/104/136/192/24 (715-722); `mm.base != 0`, manifest and payload bounds (1531-1545); `SLQW_MAX_JSON_BYTES` 64 MiB (52, 501, 1537); `close()` exception-safe (1631-1648).
4. **PASS.** `type(v) is bool and v is True` on all five gates (2002-2005); strict-int `lean_total_count > 0` and `min_lean_compiled <= lc <= lt` (2006-2011); non-zero exit for `selftest`/`audit-lean`/`bench-3pass` (2558, 2563, 2594); `--out-json` written with the already-computed `gates.overall_pass` (2209-2213); `torch.isfinite(...).all()` before both `argmax` calls (1940, 1949-1953); `kv_dtype in ("bf16","fp16")` (1505); `verify_slqw4_archive()` in init (1509-1510); NVML join/shutdown/timeout handling and failure counters (879-947); selftest covers ABI, Lean spoofs, traversal/symlink/empty/mismatch-redaction, dup keys/NaN/bool/overflow, and gate failure propagation (2314-2509). All argparse flags match the docstring and README Quickstart (`verify`, `selftest`, `audit-lean`, `generate --sili-vertical-lib --theorem --max-new-tokens`, `bench-3pass --sili-vertical-lib --out-json`); only the prose ceiling differs (P2-5).
5. **PASS** with P2-3/P2-5. Reconciled against receipts: archive 8,505,647,488 B = 248,192 + 8,505,399,296; 7.9215/6.7002/1.2211 GiB; 2.5299 bpw; SHA-256/CRC32/IRIS identical in README, STAGE1 and telemetry; SQNR (120.0, 31.5098, 31.5171, 20.9910, 20.9555, 9.9928, 9.9911, 9.9841) match all three sources; 851 = 353+1+96+32+1+32+144+192; NLL/PPL/KL and `+0.0237` / `+2.39%` match; all 5 NVML rows (power, J/tok, tok/J, Wh, temps, sample counts, 98.36-98.72 Hz, `mask=0x404/0x400`, `unknown_bits=1024`) match `rtx...json`/`cloud...json` verbatim; GDN state 158,859,264 B and all KV budget rows re-derive exactly; `UNCONTROLLED_LAPTOP_NOT_CLAIMED` and the disclaimer string appear verbatim in all four NVML blocks; no `nvidia-smi`, `ptxas` or `cuobjdump` strings appear in either receipt (consistent with README:93). `config.json` is valid JSON with `language_model_only: true`, `vision_config_stripped: true`, `mtp_layers_packed: 0`, no `vision_config`/`image_token_id` block, and 64 `layer_types` entries (48 linear + 16 full) consistent with `num_hidden_layers`/`full_attention_interval`; the remaining `mrope_*` keys are load-bearing (they reduce to 1-D RoPE for equal text positions), not dead ViT/MTP fields. LICENSE is the unmodified 201-line Apache-2.0 text; CC BY-SA appears only in the two exclusion statements (README:42/202, NOTICE:26). Zero secrets, zero `/home`/`/Users`/`/root` paths, zero internal tracking IDs; the only absolute paths are the three disclosed ephemeral `/tmp` dirs (P2-3).

---

## Panel B — `vibe` CLI (`mistral-large-4-0`, Tier-P1)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--thinking low --enabled-tools read_file --auto-approve --trust --max-turns 48 --time-limit 360 --output json`, `route=PASS h4=PASS`)
- **Telemetry:** `rc=0`, `elapsed=70.8s`, `3` assistant turns, `16` read-only `read_file` effects (`0` write/shell), `log=271,224 B`, `homing=ORBITING p_fail=0.28 score=+0.45`
- **Raw Verdict:** **`PASS`** (`P0: 0 | P1: 0 | P2: 2`)

All 12 files read in full (verify script covered across five <=500-line slices). Analysis complete.

## 1. Verdict

**PASS** — `P0: 0 | P1: 0 | P2: 2`

## 2. Findings Table

| ID | Severity | File:Line | Concrete Defect & Evidence |
| :--- | :--- | :--- | :--- |
| F1 | P2 | `rtx3080_8gb_3pass_nvml.json` (pass2_warm lean_live_suite stderr_tail entries for p1/p5/p6) | Shipped receipt still embeds raw ephemeral host temp paths (`/tmp/tmptcwg_7ln/CheckProof.lean`, `/tmp/tmpnk7nvy8n/...`, `/tmp/tmpsbm4gfaa/...`) in `stderr_tail`, while README claims "0 host paths" and that new receipts normalize to `<tmp>/CheckProof.lean`. The code (`verify_siligoedel_v3.py`, `verify_lean_proof_live` out_all normalization + `run_audit_lean` tmp_path_leaks==0 gate) does normalize now; only the legacy receipt is unscrubbed. No `/home`, `/Users`, `/root`, secrets, or internal IDs found in any of the 12 files. |
| F2 | P2 | `verify_siligoedel_v3.py` `_validate_rel_filename` (~L395-415) | Control-char rejection covers only NUL, `\n`, `\r`; other C0 control bytes (e.g. `\x0b`, `\x1b`) pass validation. Not exploitable (component-wise `O_NOFOLLOW` open + `S_ISREG` + resolve-within-root still fail closed), hardening only. Minimal fix: reject `any(ord(c) < 0x20 or ord(c) == 0x7f for c in rel_fn)`. |

P0: None. P1: None.

## 3. Detailed Findings

**F1 (P2).** Evidence: `rtx3080_8gb_3pass_nvml.json` contains `"/tmp/tmptcwg_7ln/CheckProof.lean:2:6: error: Tactic \`rewrite\` failed..."`. The normalization exists in code (`raw_out.replace(str(lean_file), "<tmp>/CheckProof.lean").replace(td, "<tmp>")`) and `run_audit_lean` fails on any residual `/tmp/`, so this is a stale-receipt hygiene nit, not a leak of sensitive host paths.

**F2 (P2).** Evidence: `require("\x00" not in rel_fn and "\\" not in rel_fn, ...)` and a separate `\n`/`\r` check, but no general control-char sweep. All downstream guards (traversal-component rejection, `O_NOFOLLOW|O_NONBLOCK|O_DIRECTORY` component-wise open, `S_ISREG`, `is_relative_to(release_root)`) remain fail-closed, so severity is non-blocking.

## 4. Verification Checklist

1. **Lean lexer/header/kernel/axiom guard** — PASS: nested/line comments, strings, raw strings, char literals, guillemets, `s!`/`m!` all stripped or fail-closed; spoofed headers rejected via `decl_count==1` + exact normalized header match + kernel `_aletheia_type_check` type-equality + `#print axioms` whitelist (`propext`/`Classical.choice`/`Quot.sound`); `namespace _AletheiaCandidate` escape, shadowing, and all listed forbidden tokens blocked in raw+stripped scans.
2. **SHA256SUMS / traversal / symlink-FIFO / hash redaction** — PASS: missing/empty/duplicate/self-referential sums rejected; uncovered files detected; component-wise nofollow opens + `S_ISREG` + within-root resolve; `SHA256_MISMATCH` redacts computed digest; no fd leaks on error paths.
3. **Strict JSON / manifest bounds / C-ABI** — PASS: dup keys, `NaN`/`Infinity`, non-dict root rejected; strict `type is int` (bool rejected), overflow-safe `offset+nbytes<=payload_bytes<=INT64_MAX`, FP32 exact size, non-overlap; ABI struct offsets asserted; mmap bounds checked before `string_at`.
4. **Gates / runtime / selftest / CLI** — PASS: all 5 bool gates strict-`True`, strict-int Lean counts, non-zero exit on gate/selftest/audit failure; `kv_dtype` restricted, `isfinite` before argmax, archive verified in runtime init; docstring + README quickstart match argparse 100%.
5. **Model card / config / receipts / provenance / hygiene** — PASS: README figures match `STAGE1_VERDICT.json`, `cloud_build_telemetry.json`, `rtx3080_8gb_3pass_nvml.json` (incl. honest 512 B teardown disclosure and `UNCONTROLLED_LAPTOP_NOT_CLAIMED`); `config.json` pruned fields present and valid; Apache-2.0 purity confirmed (CC BY-SA explicitly excluded); only F1/F2 hygiene nits.
