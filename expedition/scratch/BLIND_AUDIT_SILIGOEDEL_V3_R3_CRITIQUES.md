# Blinded External Auditor Critiques — `ahrazzle/SiliGoedel-V3` Public HF Release (R3 Delta)

- **Date (UTC):** `2026-12-05`
- **Protocol:** `SOP-11` / `SOP-11b` / `SOP-13` / `SOP-24` (`apros`) / `H4` Strict Zero-Claude Pareto Tier-P1 Panel (`select_pareto_model.py --task delta_audit --domain rl_ml --count 2 --json`; `0` Claude models, `0` `opencode-go`/`grok`, `0` Tier-P2 heavy models, `$0.00` CPU-only local verification)
- **Blinded Prompt Verification:** `BLINDNESS_SCAN_PASS` (`0` model/vendor/tier/CLI/host/user/SOP tokens)
- **Target Snapshot:** `12` inspectable non-weight/non-BPE files copied read-only (`chmod -R a-w`) from `$HOME/hf-releases/SiliGoedel-V3/` (live HF rev `3f691821ab04d02c3017f7481243cec3e6fec815`; binary weights `.slqw`/`.safetensors` and upstream BPE tables excluded from snapshot and verified separately on host; snapshot deleted post-verdict `SNAP_GONE=1`).

---

## Panel A — `hermes` CLI (`deepseek/deepseek-v4.1-flash-1017`, Tier-P1)

- **Invocation:** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 480` (`--oneshot -Q --max-turns 48 --run-budget 480 --in <ro-snap>`, `route=PASS h4=PASS`)
- **Telemetry:** `rc=0`, `elapsed=260.3s`, `log=16,390 B`, `homing=UNCERTAIN p_fail=0.38 score=+0.25`
- **Raw Verdict:** **`HOLD`** (`P0: 0 | P1: 2 | P2: 4`)

## 1. Verdict

```
HOLD            P0: 0 | P1: 2 | P2: 4
```

Scope note (static-only): I read all 12 files in full (`verify_siligoedel_v3.py` in 4 chunks, all 2904 lines). Not executable in this read-only bundle, therefore asserted only by code/data cross-check and never by execution: (a) live SHA-256 of the 12 present files and the 5 omitted ones (`siligoedel_v3.slqw`, `lora_k1_recovery.safetensors`, `tokenizer.json`, `vocab.json`, `merges.txt`); (b) `lean`/Lean-kernel execution, `selftest`, `audit-lean`; (c) NVML/VRAM re-measurement; (d) IRIS/CRC recomputation over the 851-entry manifest (manifest not shipped); (e) upstream license/URL resolution. Everything else below is derived from the shipped text and from arithmetic I re-derived independently.

## 2. Findings Table

```
ID | Sev | File:Line                              | Defect / Evidence
---+-----+----------------------------------------+--------------------------------------------------------------
A1 | P1  | verify_siligoedel_v3.py:2411-2466      | audit-lean trusts receipt-supplied theorem statements/IDs:
   |     | (esp. 2422-2427, 2435-2440, 2456,      | a truncated or rewritten receipt still yields overall_pass=***
   |     |  2460-2463)                            |
A2 | P1  | verify_siligoedel_v3.py:605-636,       | Strict "unexpected dot-file" rejection makes the README's own
   |     |  704-710 + README.md:133-142           | download->verify flow fail: `hf download --local-dir` writes
   |     |                                        | `.cache/huggingface/download/*` into the release dir.
A3 | P2  | verify_siligoedel_v3.py:1046-1049,     | Interpolated-string guard is not exhaustive: unspaced
   |     |  1122-1128, 1318                       | `s!r"..."` / `s!r#"..."#` produces zero hits (spaced form is caught).
A4 | P2  | verify_siligoedel_v3.py:15, 2364-2368, | Enforced bench VRAM ceiling is 7.70 GiB while docstring,
   |     |  2830; README.md:150                   | argparse help and README advertise 7.25 GiB.
A5 | P2  | verify_siligoedel_v3.py:2177, 2189     | Bench gate accepts lean_compiled_count >= 1 (of 6); README claims 3/6.
A6 | P2  | verify_siligoedel_v3.py:630-631,       | On-disk filenames are echoed into VerifyError messages unsanitized;
   |     |  705-710 (vs. 425-429)                 | C0/DEL/C1 filter is applied only to SHA256SUMS entries.
```

## 3. Closure Verification Matrix

```
# | Patched area                              | Status | Citation
--+-------------------------------------------+--------+--------------------------------------------------
1 | Lean verification & lexer (axiom/compile   | CLOSED | lexer 1060-1194; token sets 101-178; guard 1291-1327;
  | spoof)                                     | (P2 A3)| header parser 1204-1243; nonce 1487; temp file 1501-1503;
  |                                            |        | JSON/axiom parser 1330-1424; stderr+rc 1371-1380/1552-1554;
  |                                            |        | env scrub 1019-1024; import whitelist 1246-1272
2 | Quant codec shape-vs-nbytes & runtime      | CLOSED | QUANT_CODEC_SPEC 68-72; FP32 361-366; quant 367-381;
  | bounds                                     |        | overflow 358-360/376-381; overlap 383-393; H2D 1748-1752;
  |                                            |        | embed 1825-1854; LM head 1930-1954; scratch 1874/1884/1938
3 | Directory walk / dot-files / __pycache__   | CLOSED | _collect_release_files 608-636 (walk error 612-614, symlink
  |                                            | (P1 A2)| 620/630, pycache 621, non-regular 631); coverage 704-710;
  |                                            |        | exemption set 605
4 | Control-char path validation               | CLOSED | _validate_rel_filename 421-441 (C0/DEL/C1 at 425-429);
  |                                            | (P2 A6)| per-component nofollow open 444-503
5 | README vs receipts & UUID overlap parity   | CLOSED | README 38-60/85-99/121-124 vs STAGE1_VERDICT 2-62,
  |                                            |        | cloud_build_telemetry 2-56/122-171/282-301, rtx3080 17-414;
  |                                            |        | overlap_uuids 0 (cloud:41) vs README:81; disclosure README:101
6 | Missing LoRA fail-closed                   | CLOSED | _resolve_optional_lora 2194-2205 (MISSING_LORA); callers
  |                                            |        | 2214 + 2876; selftest 2727-2731
7 | VRAM ceiling consistency                   | CLOSED | 7.25 GiB in 15, 2830, README:150; measured 7.2335 GiB
  |                                            | (P2 A4)| (rtx:303); gate uses 7.70 at 2364-2368
```

## 4. Detailed Findings

### A1 — P1 — `audit-lean` receipt anchoring is fail-open
`verify_siligoedel_v3.py:2411-2466`

Root cause. `run_audit_lean()` builds each arm directly from the receipt (`arms_in["cloud_teacher"] = list(cloud["lean_prompts_teacher"])`, 2422-2427) and then verifies each item using the receipt's *own* `theorem` and `id` (`verify_lean_proof_live(str(item["output_text"]), str(item["id"]), str(item["theorem"]), ...)`, 2435-2440). The canonical statements exist in the module (`PURE_INIT_LEAN_PROMPTS`, 182-213) but are never consulted here. Cardinality is pinned for the final arm only (`len(final_cloud_texts) == 6`, 2456); teacher/zeroshot/local arms are scored as `passed == 4/2/3` with `total = len(items)` unchecked, and no ID set is compared to the canonical six.

Counterexamples (both keep `overall_pass: true`):
1. Truncation: delete the two failing teacher entries (`p1_add_comm_assoc`, `p6_exists_even_square`) from `lean_prompts_teacher`, regenerate SHA256SUMS. `audit-lean` reports `cloud_teacher: {passed: 4, total: 4}`, `overall_pass: true` — the documented "4/6" arm is silently now 4/4, and a reviewer reading only `overall_pass` sees a pass.
2. Substitution: replace every `theorem` field with `theorem <id> : True := by` and every `output_text` with the one-line `trivial` proof, keeping the six IDs and both receipts identical. All four arms reach 4/2/3/3 with trivially true statements, `cloud_local_exact` still holds (2456), `tmp_path_leaks == 0` (2465), so `overall_pass` is `true` although no Goedel theorem was re-proved.

Because SHA256SUMS ships in the same repository, the receipt hash "pin" it relies on is not an independent anchor; the whole value of `audit-lean` is that it should not trust publisher-supplied statements.

Minimal fix (in `run_audit_lean`, before scoring):
```python
CANON = {p["id"]: p for p in PURE_INIT_LEAN_PROMPTS}
for arm_name, items in arms_in.items():
    require(len(items) == 6, "AUDIT_ARM_CARDINALITY", f"{arm_name}: {len(items)} != 6")
    require({str(i["id"]) for i in items} == set(CANON), "AUDIT_ARM_IDS", f"{arm_name}: id set mismatch")
    for item in items:
        require(str(item["theorem"]) == CANON[str(item["id"])]["theorem"],
                "AUDIT_ARM_STATEMENT", f"{arm_name}/{item['id']}: statement differs from canonical prompt")
```

### A2 — P1 — Documented download→verify flow breaks on the HF cache directory
`verify_siligoedel_v3.py:605, 608-636, 704-710`; `README.md:133-142`

Root cause. `_collect_release_files()` adds every regular file under the release root except a file named exactly `SHA256SUMS` and a relative path exactly `.gitattributes` (633-635); `verify_release_dir()` then fails closed on `present_files - covered` (704-710). The README instructs:

```
hf download ahrazzle/SiliGoedel-V3 --local-dir ./SiliGoedel-V3
cd ./SiliGoedel-V3
sha256sum -c SHA256SUMS
python3 -I -B verify_siligoedel_v3.py verify .
```

The HF CLI's `--local-dir` mode caches per-file download metadata inside the target directory (`./SiliGoedel-V3/.cache/huggingface/download/<relpath>.metadata`, plus `.lock` files). Those are regular files that are absent from `SHA256SUMS`, so step 4 aborts with `[UNCOVERED_RELEASE_FILE] release files absent from SHA256SUMS: .cache/huggingface/download/README.md.metadata` for every user who follows the documented sequence. Step 3 (`sha256sum -c`) is unaffected, which makes the failure look like a release-integrity failure rather than a tooling artifact.

Static-only note: I could not execute `hf` (no network); the verifier side is proven from the code, the CLI side from its documented `--local-dir` metadata cache.

Minimal fix (pick one):
- README: insert `rm -rf ./.cache` between `cd` and `verify`; or
- verifier: exempt regular non-symlink files under `.cache/huggingface/` (keeping the symlink/`S_ISREG` checks), or add an explicit `--allow-hub-cache` flag that is off by default and prints what it skipped.

### A3 — P2 — Interpolated-string guard misses the unspaced raw form
`verify_siligoedel_v3.py:1046-1049, 1122-1128, 1318`

Root cause. The raw-string branch is gated on `ch == "r" and not _is_lean_ident_char(prev_ch)` (1122), and `_is_lean_ident_char` counts `"!"` as an identifier character (1049). For `s!r#"..."#` the previous character is `!`, so the branch is skipped, `r` and `#` are emitted literally, and when `"` is reached `_last_non_ws_char(out)` is `#`, not `!`, so no `FORBIDDEN_INTERP_STRING` is recorded (1127, 1143). The fallback pattern `!\s*""` (1318) likewise cannot match the rewritten text `s!r#""#`.

Concrete input: `theorem p1_add_comm_assoc (a b c : Nat) : a + (b + c) = c + (a + b) := by\n  let _ := s!r"{1}"\n  omega\n` → `check_lean_forbidden` returns `[]`; the space-separated variant `s! r#"..."#` is correctly flagged at 1127. (Whether Lean's parser accepts a raw literal as the `interpolatedStr` operand determines if this is reachable at all; the guard is documented as exhaustive, so the asymmetry is a defect either way.)

Impact bound. Soundness is not lost: any `sorry` / `native_decide` / `ofReduceBool` / `trace` text inside the interpolation is still caught by the raw-token scan (1301-1304) and by the axiom-set check (1347, 1416), so `compiled=True, axioms_clean=True` cannot be forged via this path. It is a defense-in-depth gap only.

Minimal fix. Change 1122 to `if ch == "r" and prev_ch != "!" and not _is_lean_ident_char(prev_ch):`, and add `r"`/`r#"` after `!` to the stripped-text pattern, e.g. `("FORBIDDEN_INTERP_STRING", r"!\s*(?:r#*)?\"\"")`.

### A4 — P2 — Enforced VRAM ceiling (7.70 GiB) is looser than the advertised ceiling (7.25 GiB)
`verify_siligoedel_v3.py:15, 2364-2368, 2830`; `README.md:150`

The module docstring ("Single-prompt greedy generation in <= 7.25 GiB VRAM", 15), argparse help (2830) and README (150) all promise 7.25 GiB, but the case-sensitive gate is `max(cold, warm, soak peak) <= 7.70` under the key `vram_under_7p70_gib` (2364-2368). A bench run peaking at 7.62 GiB allocated returns `overall_pass: true` and exit code 0 while exceeding the documented envelope by 0.37 GiB; nothing in the receipt or gate output records the 7.25 GiB claim.

Minimal fix. Hoist a single constant, e.g. `VRAM_CEILING_GIB = 7.25`, use it in the gate and rename the key `vram_under_7p25_gib`; or relax the three documentation sites to 7.70 and state that 7.25 is a measured, not enforced, figure.

### A5 — P2 — Bench gate accepts 1/6 compiled proofs
`verify_siligoedel_v3.py:2177, 2189` (call site 2376 omits the argument)

`evaluate_bench_3pass_gates(..., min_lean_compiled: int = 1)` and the bound `min_lean_compiled <= lc <= lt` means a run in which five of six pure-`Init` theorems fail still yields `overall_pass: true` / exit 0, even though README:87 and 98 present 3/6 as the release result. This is a weak (not absent) gate, so it is P2 rather than the P1 "fail-open gate" class — the receipt does record `lean_compiled_count`, so the discrepancy is auditable, just not enforced.

Minimal fix. Call `evaluate_bench_3pass_gates(gates, min_lean_compiled=3)` at 2376 (or `= len(PURE_INIT_LEAN_PROMPTS)` for the shipped receipt), and keep 1 only for `--no-lora` exploratory runs, where the expectation should be recorded in the report.

### A6 — P2 — Unsanitized on-disk filenames echoed into error messages
`verify_siligoedel_v3.py:630-631, 705-710` (filter at 425-429 applies only to SHA256SUMS entries)

`_validate_rel_filename` rejects C0/DEL/C1, but it is only applied to paths parsed out of `SHA256SUMS`. Paths produced by `os.walk` are only compared, then interpolated verbatim into messages: `f"symlink file rejected: {fn}"`, `f"non-regular entry rejected: {fn}"`, `f"release files absent from SHA256SUMS: {', '.join(uncovered)}"`.

Counterexample. A release directory containing a regular file named `ESC ] 0 ; p w n e d BEL` (i.e. `"\x1b]0;pwned\x07"`) makes `verify .` print an OSC-0 title-set sequence to the terminal before the verifier exits non-zero. Impact is limited to terminal/emulator injection from a crafted release — the verification outcome itself is still fail-closed — but it is exactly the class of control-byte exposure the path validator was added to prevent.

Minimal fix. Emit `ascii(name)` or `name!r`, or reuse the C0/DEL/C1 predicate and replace offending characters with `\xNN`, in the four message sites at 613-614, 620, 630-631 and 705-710.

## 5. What I verified clean (no finding raised)

- Weight/footprint arithmetic is exactly self-consistent and reproduces every advertised figure: 851 tensors = 353 + 1 + 96 + 32 + 1 + 32 + 144 + 192; 368 `D4` matrices at 17 B/64 elems + 32 `E8` + `lm_head` at 33 B/64 + 96 `MXFP8` gates at 33 B/32 + 10,582,016 B `FP32` gives 26,895,998,464 params, GPU 7,194,269,696 B, CPU-mmap 1,311,129,600 B, plus 248,192 B header/manifest = the exact 8,505,647,488 B file; 2.5299 bpw, 6.32x/6.43x, and 851/851 tensors all follow.
- LoRA: 50,855,936 params is exactly reproducible from 192 rank-16 adapters on `q_proj`/`o_proj`/`in_proj_qkv`/`out_proj`/`down_proj`, ×2 B + safetensors header = the exact 101,788,256 B.
- Every README §2/§4 number (load 2.7805 s, 7.2335/7.3008 GiB, 1.7420 GiB VmHWM, 5.109–5.446 tok/s, 24,519 soak bursts, 2,363.4 ms, all four NVML rows incl. power/J-per-token/Wh/masks/`unknown_bits`, 439 warm tokens = 3×32 + 343) matches the receipt verbatim; the KV budget table is exactly `6.9429 GiB + T × 65,536/18,432/8,704 B/tok` with a constant 0.28 GiB reserve, and the 151.50 MiB GDN state (158,859,264 B) is exact.
- `STAGE1_VERDICT.json` and `cloud_build_telemetry.json` agree field-for-field on archive, SQNR, NLL/PPL/KL and training wall time; the six shipped `theorem` strings match `PURE_INIT_LEAN_PROMPTS` exactly, and the cloud-final vs local outputs are byte-identical (so `cloud_local_exact` is genuinely satisfiable).
- Hygiene: no secrets, credentials, home directories, internal IDs or tracker jargon in any of the 12 files; the only `/tmp/tmp*` occurrences are the three historical stderr tails explicitly disclosed at `README.md:101`. No TODO/FIXME/placeholder text.
- License posture is coherent: Apache-2.0 `LICENSE` text, `NOTICE_UPSTREAM_LICENSE.txt` pins both upstream repos, records the 333-tensor ViT strip and the quantization as §4(b) modifications, and excludes the CC BY-SA `Goedel-Prover-V3-train` corpus; frontmatter `license`/`license_link`/`base_model` are present and agree with the NOTICE.
- Adversarial Lean probing found no path to `compiled=True, axioms_clean=True`: guillemets blocked (1105-1118), unclosed comment/string/raw-string fail closed (1093-1094, 1133-1135, 1161-1162), `#`-commands, `meta`/`elab`/`macro`/`run_tac`/`IO.`/`Lean.`/`set_option`/`import Lean` all blocked in stripped code (1306-1321), importes restricted to `Init*` with mid-file `import` detection (1246-1272), nonce re-drawn per call via `secrets.token_hex(16)` (1487), and the diagnostic parser demands empty stderr, strictly one strict-JSON message, `kind == "[anonymous]"`, `column == 0`, exact `#print axioms` line and `fileName`, plus non-zero return-code rejection (1371-1424, 1552-1554).
- No native OOB path found in area 2: 2D rank and block-alignment are enforced for every non-`FP32_RAW` codec, `nblocks × block_bytes == nbytes` is checked with an overflow guard before dispatch, spans are sorted and checked for overlap, H2D/embed/lm-head slices are re-bounded against `payload_bytes`/`file_size`, GPU buffers are allocated at exactly `nbytes` with a `numel()` assertion before each kernel, and the reuse scratch is bounds-checked on `bsd == 1` paths.

session_id: local-6478bb2a70575dc298679c6c0ef522c8e2ded25187c665e8f0b546902e3d9738

---

## Panel B — `vibe` CLI (`mistral-large-4-0`, Tier-P1)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--thinking low --enabled-tools read_file --auto-approve --trust --max-turns 48 --time-limit 360 --output json`, `route=PASS h4=PASS`)
- **Telemetry:** `rc=0`, `elapsed=205.4s`, `log=301,237 B`, `20` RO `read_file` effects (`1` denied `bash` blocked by `--enabled-tools read_file`, `0` writes/shell executed), `homing=ORBITING p_fail=0.23 score=+0.54`
- **Raw Verdict:** **`PASS`** (`P0: 0 | P1: 0 | P2: 3`)

All 12 files read in full (verifier: 2904 lines, read in 7 chunks). Static analysis complete — note that live checksum hashing, `selftest`/`audit-lean` execution, and Lean compilation are **static-only** in this read-only environment.

# Independent Read-Only Release Audit — SiliGoedel-V3

## 1. Verdict

**PASS** — `P0: 0 | P1: 0 | P2: 3`

## 2. Findings Table

| ID | Sev | File:Line | Defect / Evidence |
| :--- | :--- | :--- | :--- |
| F1 | P2 | `verify_siligoedel_v3.py:660` (`_collect_release_files`) | Empty hidden dot-directories (e.g. `.foo/`) are not rejected directly; only files inside them fail via `UNCOVERED_RELEASE_FILE`. An empty dot-dir passes silently. |
| F2 | P2 | `verify_siligoedel_v3.py:1030` (`_scrubbed_lean_env`), `:1395` (`verify_lean_proof_live`) | `LEAN_PATH`/`LAKE_*` are scrubbed, but the `lean` binary itself is resolved via inherited `PATH` (`lean_bin="lean"` default). A PATH-hijacked `lean` could spoof `audit-lean` results. Standard threat-model caveat; no env-var bypass found. |
| F3 | P2 | `rtx3080_8gb_3pass_nvml.json` (p1/p5/p6 `stderr_tail` entries) | Historical receipt retains ephemeral `/tmp/tmp*/CheckProof.lean` prefixes in 3 failing entries. Explicitly disclosed in `README.md`; `audit-lean` enforces `tmp_path_leaks == 0` on re-verification and the verifier normalizes new receipts. Non-blocking. |

## 3. Closure Verification Matrix

| # | Targeted Area | Status | Evidence |
| :--- | :--- | :--- | :--- |
| 1 | Lean verification & lexer soundness | **CLOSED** | `verify_siligoedel_v3.py:1105` (nested-comment/string/char/raw-string lexer), `:111-172` (forbidden token lists), `:1237` (`parse_lean_theorem_header`), `:1290` (`check_lean_forbidden` incl. `+native`, `decide (config`, `IO.`, `Lean.`, `#cmd`, interp-string regexes), `:1330` (`_parse_lean_json_axioms`: exactly-one-diagnostic, empty-stderr, line/col/kind/severity pinning, nonce `secrets.token_hex(16)` at `:1440`), `:1395` (`verify_lean_proof_live`: rc!=0 → fail, header equality, `decl_count==1`, kernel type-check via `_aletheia_type_check_*` wrapper) |
| 2 | Quantized codec `shape`-vs-`nbytes` & runtime bounds | **CLOSED** | `:280` (`validate_slqw4_manifest`: strict-int types, overflow guards, offset/overlap bounds, per-codec `nbytes` equality for D4/E8/MXFP8/FP32), `:545` (`verify_slqw4_archive`: magic/version/padding/CRC32/SHA-256/IRIS), `:1830` (`_linear` codec dispatch + `GPU_BUF_NBYTES` + `SCRATCH_OOB`), `:1790` (`_embed_cpu_mmap` codec+bounds+token-id checks), `:1855` (`_lm_head_last`), `:730` (ABI assertions, H2D bounds) |
| 3 | Directory walk / dot-files / `__pycache__` | **CLOSED** | `:660` (`_collect_release_files`: `onerror` raise, symlink dir/file reject, `__pycache__` reject, non-regular reject, SHA256SUMS coverage of all found files), `:700` (`verify_release_dir` uncovered-file check) |
| 4 | Control-char path validation | **CLOSED** | `:425` (`_validate_rel_filename`: backslash, C0 `<0x20`, DEL/C1 `0x7F–0x9F`, `//`, `.`/`..`, absolute), `:450` (`_open_relpath_nofollow_in_dir`: component-wise `O_NOFOLLOW` openat + `S_ISREG` + resolve containment) |
| 5 | `README.md` vs. receipts & UUID overlap parity | **CLOSED** | All figures cross-checked and matching: params 26,895,998,464 / 851 / 333 / 460,730,096; archive 8,505,647,488 B = 7.9215 GiB, SHA-256 `a9933660…`, CRC32 2034414899, IRIS `0xe8352ec3`/`0x3d12f40c`; NLL/PPL/KL (1.0358/2.8174 → 1.3523/3.8662 → 1.0595/2.8848, +0.0237, KL 0.1549); 4/6→2/6→3/6 arms; RTX 3080 load 2.7805 s, peak 7.2335/7.3008 GiB, HWM 1.7420 GiB, 512 B teardown, all NVML energy rows; `cloud_build_telemetry.json` `overlap_uuids: 0`; missing `lean_version` in historical JSON honestly disclosed |
| 6 | Missing LoRA fail-closed | **CLOSED** | `:2280` (`_resolve_optional_lora`: `MISSING_LORA` unless `--no-lora`), gate-failure exit codes at `:2790` (`main`: `return 0 if ok else 1`) |
| 7 | VRAM ceiling consistency | **CLOSED** | Docstring `:18` and argparse help `:2800` both say `<= 7.25 GiB` for `generate`, matching `README.md`; bench gate `vram_under_7p70_gib <= 7.70` at `:2255` vs. 7.7087 GiB CUDA-usable — consistent per-command labeling |

## 4. Detailed Findings

**F1 (P2)** — `_collect_release_files` rejects hidden dot-*files* only indirectly (via SHA256SUMS coverage) and never rejects dot-*directories*; an empty `.dir/` passes. *Fix:* add `require(not d.startswith("."), ...)` for directories. No escape possible — files inside are still coverage-checked.

**F2 (P2)** — The live Lean auditor scrubs `LEAN_PATH`/`LEAN_SRC_PATH`/`LEAN_SYSROOT_EXTRA`/`LAKE_ENV`/`LAKE_HOME` but inherits `PATH`; `--lean-bin` defaults to bare `lean`. A hostile `lean` earlier in `PATH` could emit forged `--json` output. Not exploitable via the release contents themselves (candidate code cannot reference the nonce or forbidden tokens), so P2. *Fix:* resolve `lean_bin` to an absolute path at startup or document the trust requirement.

**F3 (P2)** — Historical receipt `rtx3080_8gb_3pass_nvml.json` embeds `/tmp/tmp*` paths in 3 `stderr_tail` strings. Disclosed verbatim in `README.md` ("historical receipt disclosure"), normalized to `<tmp>/CheckProof.lean` in newly generated receipts (`verify_siligoedel_v3.py:1490`), and `audit-lean` fails if `/tmp/` leaks on re-run. No home paths, secrets, or internal IDs found anywhere in the package.

No P0 or P1 defects found. Adversarial checks for proof-spoofing (comment/string-nested headers, hex-escaped trace spoofing, `decide +native`, interpolated strings, multi-diagnostic JSON, nonce leakage), crafted-archive bypass (shape/nbytes mismatch, codec confusion, offset overlap, overflow), and path/symlink escape all fail closed by code inspection. Live hashing and live Lean execution were not runnable here (static-only), so `verify`/`selftest`/`audit-lean` execution remains to be confirmed on the host.
