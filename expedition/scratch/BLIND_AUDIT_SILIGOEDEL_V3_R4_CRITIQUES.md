# Blinded External Auditor Critiques — `ahrazzle/SiliGoedel-V3` Public HF Release (R4 Final Delta)

- **Date (UTC):** `2026-12-05`
- **Protocol:** `SOP-11` / `SOP-11b` / `SOP-13` / `SOP-24` (`apros`) / `H4` Strict Zero-Claude Pareto Tier-P1 Panel (`select_pareto_model.py --task delta_audit --domain rl_ml --count 2 --json`; off-peak `utc_hour=11`, `weekday=5`, `is_deepseek_peak=false`; `0` Claude models, `0` `opencode-go`/`grok`, `0` Tier-P2 heavy models, `$0.00` CPU-only local verification)
- **Blinded Prompt Verification:** `BLINDNESS_SCAN_PASS=1` (`6,699 B`, `0` model/vendor/tier/CLI/host/user/SOP/round tokens)
- **Target Snapshot:** `12` inspectable non-weight/non-BPE files copied read-only (`chmod -R a-w`) from `$HOME/hf-releases/SiliGoedel-V3/` (live HF rev `2df1ddff2c4f955a7252624cb55b700329824c7b`; binary weights `.slqw`/`.safetensors` and upstream BPE tables excluded from snapshot and verified separately on host; snapshot deleted post-verdict `SNAP_GONE=1`). *(Note: local home path prefix in Panel A's probe note normalized to `$HOME` for host-hygiene compliance.)*

---

## Panel A — `hermes` CLI (`deepseek/deepseek-v4.1-flash-1017`, Tier-P1)

- **Invocation:** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 480` (`--oneshot -Q --max-turns 48 --run-budget 480 --in <ro-snap>`, `route=PASS h4=PASS`)
- **Telemetry:** `rc=0`, `elapsed=437.1s`, `log=33,171 B`, `homing=ORBITING p_fail=0.26 score=+0.47`
- **Raw Verdict:** **`PASS`** (`P0: 0 | P1: 0 | P2: 7`)
- **Host Cross-Check Disposition:** **`PASS`** (`P0: 0 | P1: 0 | P2: 6` valid `P2`s; `F-06` refuted on live Lean `4.36.0` because `constant` is not a valid Lean `4.36.0` keyword: `rc=1`, `unexpected identifier; expected command`).

# Independent Read-Only Release Audit — SiliGoedel-V3

## 1. Verdict

**PASS** — `P0: 0 | P1: 0 | P2: 7`

No exploit, bypass, memory-safety defect, license violation, secret leak, or fabricated claim was found. All seven findings are non-blocking defense-in-depth / documentation issues; none breaks the documented workflow or the verification gates for this release's actual file set.

---

## 2. Findings Table

```
ID    | Sev | File:Line                                                        | Defect / Evidence
------+-----+------------------------------------------------------------------+-------------------------------------------------------------
F-01  | P2  | verify_siligoedel_v3.py:336,346-356,366,369,375,381,393,1871     | Attacker-controlled manifest tensor names and SHA256SUMS
      |     | .py:410-411,415,422-441,761                                      | paths are echoed into VerifyError text without _safe_err_name;
      |     |                                                                  | raw ESC/bidi reaches the operator's terminal.
F-02  | P2  | .py:634-661,700-705,776-782; README.md:133,180                   | HF cache allowlist exempts arbitrary *.metadata/*.lock/trees/*.json
      |     |                                                                  | bytes from BOTH sha256sum -c and verify .; "complete SHA-256
      |     |                                                                  | manifest" is not literally true.
F-03  | P2  | .py:627-631,647                                                  | Legit hf layout with a dot-prefixed component under download/
      |     |                                                                  | (e.g. .github/workflows/ci.yml) fails verify . — not triggered
      |     |                                                                  | by this repo's root-only file list.
F-04  | P2  | .py:2275-2282; chat_template.jinja:163-169                        | format_lean_prompt emits "assistant\n\n" while the shipped
      |     |                                                                  | template with enable_thinking=false emits "assistant\n\n\n".
F-05  | P2  | rtx3080_8gb_3pass_nvml.json:2-10; .py:2285-2317,2497-2510        | Shipped receipt's gates block is not evaluable under the current
      |     |                                                                  | gate set: post_teardown_zero_bytes=false, no vram_under_7p25_gib,
      |     |                                                                  | no overall_pass/failed_gates/min_lean_compiled_required.
F-06  | P2  | .py:102-178                                                      | `constant` (Lean 4 alias for axiom) is absent from both
      |     |                                                                  | denylists; check_lean_forbidden("constant cheat : False") == [].
F-07  | P2  | README.md:139-141,176; .py:2677-2775,3073-3119                    | Quickstart runs `selftest`, which hard-depends on an external
      |     |                                                                  | `lean` binary; without it 2 of 49 checks fail and exit is 1.
```

---

## 3. Closure Verification Matrix

```
Area                                                     Status   Citations
--------------------------------------------------------+--------+---------------------------------------------
1. Release walk & HF local-download cache exemption      CLOSED*  .py:606-789 ; README.md:135-141
2. Receipt anchoring in run_audit_lean()                 CLOSED   .py:183-214,2543-2646
3. Sanitized diagnostics & hidden-directory rejection    OPEN(P2) .py:609-613,664-708 vs 336,482,490,761
4. Benchmark gate thresholds & propagation               CLOSED   .py:2285-2317,2494-2510,3151-3158 ; README.md:150
5. Lean lexer, axiom parser, PATH scrubbing              CLOSED   .py:1091-1126,1165-1432,1435-1686
6. Archive bounds, arithmetic, provenance, hygiene       CLOSED*  .py:290-396,527-603 ; all JSON/MD
```

`*` = closed for the documented case; carries P2 caveats F-02/F-03 (area 1) and F-05 (area 6). Area 3 is OPEN only because the sanitizer is not applied on every echo path; the `UNEXPECTED_HIDDEN_DIR` sub-item is fully closed.

---

## 4. Detailed Findings

### F-01 — P2: unsanitized attacker strings in error output (terminal/OSC/bidi injection)

**Root cause.** `_safe_err_name()` (`.py:609-613`) is applied only in `_collect_release_files` and the Lean path. `validate_slqw4_manifest` interpolates `ent["name"]` raw (`:336 "duplicate tensor name: {name}"`, `:346 f"{name}: offset=…"`, and the same at `:347,350,353,354,355,356,366,369,375,381,393`). `_validate_rel_filename` (`:422-441`) rejects only C0, DEL and C1 (`ord<0x20 or 0x7F..0x9F`) and leaves bidi/format characters intact, and `_open_relpath_nofollow_in_dir`/`verify_release_dir` echo `cleaned` raw (`:482,:490,:761`). `_open_regular_nofollow` uses raw `path.name` (`:410,:411,:415`).

**Counterexample (executed).**
- Synthetic `.slqw` with two tensors named `"\x1b[2J\x1b[31mPWNED\x1b[0m"` →
  `[SLQW_DUP_TENSOR] duplicate tensor name: <raw ESC sequence>`; `"\x1b" in message == True`.
- Overlap case with names `a\u202eX` / `b\u202eY` → `[SLQW_TENSOR_OVERLAP] … a\u202eX[0:4) vs b\u202eY[0:…`; raw RLO present.
- `SHA256SUMS` entry `ev\u202eil.py` → `[MISSING_FILE] ev\u202eil.py` and `[SHA256_MISMATCH] ev\u202eil.py: sha256 mismatch`, both with raw U+202E. (A C0 byte in the same position is correctly rejected with `BAD_SHA256SUMS_PATH` and is *not* echoed.)

**Impact bound.** Output-only. `verify_release_dir` calls `verify_slqw4_archive` at `:719` **before** SHA256SUMS, so the manifest is parsed and echoed from an unverified archive: any downloaded `.slqw` can drive ANSI cursor control, scrollback rewriting, or OSC-52 clipboard writes on the operator's terminal. No code execution, no verifier state change, no soundness impact.

**Minimal fix.** Wrap every on-disk/archive-derived string: `_safe_err_name(name)` in the 12 manifest messages, `_safe_err_name(cleaned)` at `:482,:490,:761`, and extend `_validate_rel_filename` with `require(c.isprintable(), …)`. Add one selftest case per class.

---

### F-02 — P2: cache allowlist is an unverified-content channel under a "complete manifest" claim

**Root cause.** `_is_allowed_hf_cache_file` (`:634-661`) returns True for any `download/**` leaf ending `.metadata`/`.lock` and any `trees/<name>.json|.lock`; `_collect_release_files` `continue`s on those (`:702-705`) so they never enter `found`, hence never trip `UNCOVERED_RELEASE_FILE` (`:776-782`), and they are absent from `SHA256SUMS`, so `sha256sum -c` ignores them too. README (`:133`, `:180`) describes SHA256SUMS as the "complete SHA-256 manifest".

**Counterexample (executed).** `.cache/huggingface/download/weights.metadata` containing `b"MZ" + b"\x00"*4096` → `verify_release_dir` returns `overall_pass: True`; the file is neither hashed nor reported.

**Impact bound.** Unbounded attacker-chosen bytes can sit inside a directory that both advertised checks declare clean. No shipped code path loads `.cache/` (the runtime reads `siligoedel_v3.slqw`, the LoRA sidecar, `tokenizer.json`), so there is no execution path today; the risk is that `hf download` itself consumes `trees/*.json` and `*.metadata`, and that the "every file is checksummed" statement is not literal.

**Minimal fix.** Either state the exemption explicitly in README ("HF cache metadata is intentionally exempt and is not evidence of integrity"), or bound it: HF writes exactly three short lines to `*.metadata`, so reject any `*.metadata` larger than 1 KiB and `trees/*.json` larger than 16 MiB.

---

### F-03 — P2: dot-prefixed path components under `download/` break a legitimate `hf download --local-dir`

**Root cause.** `_is_allowed_hf_cache_dir` (`:629-630`) requires every component after `download/` to not start with `"."`; `_is_allowed_hf_cache_file` (`:647`) does the same for intermediate components.

**Counterexample (executed).** A valid HF layout for a repo that ships `.github/workflows/ci.yml` produces `.cache/huggingface/download/.github/workflows/ci.yml.metadata` → `[UNEXPECTED_HIDDEN_DIR] unexpected hidden directory rejected: .cache/huggingface/download/.github`. Same class: `.circleci/`, `.devcontainer/`.

**Impact bound.** Fail-closed (the run refuses), so no soundness impact; it is a compatibility limitation that contradicts the docstring's "Allow only Hugging Face local-dir cache directories" generality. This release's 16 files are all root-level, so the documented Quickstart for *this* package is unaffected (verified: a realistic root-only layout, including `.gitattributes.{metadata,lock}`, nested sub-directories, `trees/<sha>.json`, `trees/<sha>.json.lock`, passes).

**Minimal fix.** Permit dot-prefixed *intermediate* components under `download/` while still requiring the leaf to be `*.metadata`/`*.lock`, or document the restriction.

---

### F-04 — P2: harness prompt differs from the shipped chat template by two newline tokens

**Root cause.** `format_lean_prompt` (`:2275-2282`) hard-codes `"<|im_start|>assistant\n\n"`. The shipped template (`chat_template.jinja:163-169`, byte-identical to `tokenizer_config.json["chat_template"]` — verified equal, 8 952 bytes) emits `"<|im_start|>assistant\n" + " thinking\n" + "\n" + "\n" + "\n"` for `enable_thinking=false`.

**Counterexample (executed, jinja2 render).** template tail `'|im_start|>assistant\n\n\n'` vs harness tail `'\n<|im_start|>assistant\n\n'`; `suffix_equal == False`.

**Impact bound.** Every reported metric (4/2/3/3 Live Lean, PPL/KL, tok/s) was produced with the harness string, so the receipts are internally consistent; but a user who builds the prompt with `apply_chat_template(..., add_generation_prompt=True, enable_thinking=False)` gets a prompt that differs by one `\n` inside ` thinking` and one trailing `\n` (≈2 tokens, id 198), so reproduction is not bit-identical.

**Minimal fix.** Emit the template's exact suffix (`"<|im_start|>assistant\n\n\n"`), or note in README that the harness prompt is authoritative and the template suffix differs by two newlines.

---

### F-05 — P2: shipped NVML receipt is not evaluable under the current gate set

**Root cause.** `rtx3080_8gb_3pass_nvml.json:2-10` contains `"post_teardown_zero_bytes": false` and omits `vram_under_7p25_gib`, `min_lean_compiled_required`, `overall_pass` and `failed_gates`, all of which current `run_bench_3pass` writes (`:2497-2510`). `evaluate_bench_3pass_gates` (`:2300-2317`) requires `post_teardown_zero_bytes is True`, so this receipt would fail if fed to it.

**Counterexample (by inspection of the receipt + gate code).** `evaluate_bench_3pass_gates(receipt["gates"])` → `failed == ["post_teardown_zero_bytes"]`, `ok == False`.

**Impact bound.** Nothing in the verifier reads that block (`run_audit_lean` reads only `pass2_warm.lean_live_suite.results`), and README:101 explicitly discloses the 512 B `inv_freq` residual and the later `close()` fix. The residual defect is that a reader or third-party tool treating the receipt as a gate record sees a failing gate on a package described as having "all passed" (README:36). README also discloses the missing `lean_version` capture, so the staleness is honest but only in prose.

**Minimal fix.** Regenerate the receipt with the current harness, or add `"schema_version"`/`"superseded_by": "verify_siligoedel_v3.py bench-3pass"` and a one-line note in README that the shipped gates block predates the teardown fix.

---

### F-06 — P2 (hardening): `constant` is not in the Lean denylists

**Root cause.** `FORBIDDEN_LEAN_RAW_TOKENS`/`FORBIDDEN_LEAN_STRIPPED_TOKENS` (`:102-178`) contain `axiom` and `opaque` but not `constant`, which Lean 4 accepts as an axiom declaration.

**Counterexample (executed).** `check_lean_forbidden("constant cheat : False") == []`. A file `constant cheat : ∀ …\n<canonical theorem>\n  exact cheat a b c` is still rejected — but with `rc=-1`, `forbidden_hits=[]`, i.e. because `parse_lean_theorem_header` (`:1309-1348`) requires the source to *begin* with `theorem <name>`, not because the axiom was detected.

**Impact bound.** Not exploitable as shipped: any command preceding the theorem breaks `has_exact_header`, and any actual use of a constant in the proof necessarily appears in `#print axioms`, which `_parse_lean_json_axioms` (`:1481-1529`) rejects as a disallowed axiom. So this is a one-token gap in the stated "fail-closed" guard rather than a soundness hole.

**Minimal fix.** Add `"constant"` to `FORBIDDEN_LEAN_RAW_TOKENS` and a selftest asserting it is flagged.

---

### F-07 — P2: Quickstart `selftest` silently requires an external Lean toolchain

**Root cause.** `run_selftest` (`:2677-2775`) includes `lean_genuine_proof_passes` and `lean_stderr_tmp_normalized`, both of which require `lean` to resolve; `main` returns 1 unless all 49 checks pass (`:3116-3119`).

**Counterexample (by inspection).** With no `lean` on the scrubbed PATH, `verify_lean_proof_live` takes the `rc=-2` branch (`:1607-1619`), `compiled=False`, `stderr_tail="lean binary not found"` → both checks False → `checks_passed=47/49`, exit 1.

**Impact bound.** Fails closed (correct direction), but a user following README:139-141 purely to check download integrity gets a red result that has nothing to do with the download. README:201 only promises stdlib for `verify .`, and nowhere states that `selftest`/`audit-lean` need Lean 4.36.0 on PATH.

**Minimal fix.** Say it in the Quickstart ("`selftest` and `audit-lean` require a Lean 4.36.0 binary on PATH; `verify .` does not"), and have `--help` for those subcommands say so.

---

## 5. Verified Clean Summary

**Executed in this environment (real output, not inspection):**

- `python3 -I -B verify_siligoedel_v3.py audit-lean .` → **exit 0**, `overall_pass: true`, arms `cloud_teacher 4/6`, `cloud_zeroshot 2/6`, `cloud_final 3/6`, `local_rtx3080 3/6`, `cloud_local_output_text_exact: true`, `tmp_path_leaks: 0`, Lean `4.36.0`, `lean_bin_sha256 54238e7f…d0d9b` (no path leaked). Passed IDs match README:85-87 exactly (teacher `p2,p3,p4,p5`; zero-shot `p4,p5`; final/local `p2,p3,p4`).
- `python3 -I -B verify_siligoedel_v3.py selftest` → **exit 0, 49/49** (anti-bypass Lean, SHA256SUMS traversal/symlink/FIFO, manifest bounds, gate propagation).
- 45 synthetic adversarial probes (`$HOME/.hermes/cache/scratch/probe_sv.py`, `probe2.py`, `probe3.py`).

**Area 1 — release walk / cache exemption (CLOSED):** a realistic `hf download --local-dir` layout (`.cache/huggingface/{.gitignore,CACHEDIR.TAG}`, `download/<f>.metadata`, `download/.gitattributes.{metadata,lock}`, nested `download/sub/dir/*`, `trees/<sha>.json{,.lock}`) passes. Rejected as required: `.cache/huggingface/download/evil.py`, `…/trees/evil.py`, `.cache/evil`, `.cache/evil.so`, `.cache/huggingface/evil.py`, `download/.hid/a.metadata`, `download/..metadata`, `trees/"a b".json`, `.CACHE/…`, root `.payload.so`, empty `.cache`, empty `.cache/huggingface`, `.hidden/`, `__pycache__/`, FIFO `x.metadata` (`NON_REGULAR_IN_RELEASE_DIR`), symlink `x.metadata` (`SYMLINK_IN_RELEASE_DIR`), `sub/../../outside` (`PATH_TRAVERSAL`), C0/DEL names, directory shadowing a required file. **No path to the allowlist yields an executable/loaded payload.**

**Area 2 — receipt anchoring (CLOSED):** `run_audit_lean` enforces `isinstance(list)`, `len == 6`, `got_ids == canon_ids` (exact type + order), byte-exact `theorem == canon_by_id[id]`, `isinstance(output_text, str)`, and re-runs `verify_lean_proof_live(output_text, id, canonical_theorem)`. Tamper matrix executed: reorder → `AUDIT_ARM_IDS`; duplicate id → `AUDIT_ARM_IDS`; `output_text=123` → `AUDIT_ARM_OUTPUT`; statement mutation → `AUDIT_ARM_STATEMENT`; missing `theorem` key → `AUDIT_ARM_STATEMENT`; truncation → `AUDIT_ARM_CARDINALITY`; final-arm replaced by teacher outputs → `overall_pass False` (4≠3 and `cloud_local_exact False`); local replaced by teacher outputs → `False`. **No tampered receipt can return `overall_pass: true`**; the hard-pinned 4/2/3/3 counts force real kernel-checked proofs.

**Area 3 — hidden dirs (CLOSED):** no empty dot-directory or unexpected directory inside `.cache/` slips past `UNEXPECTED_HIDDEN_DIR` (empty `.cache` with no allowed cache file → `"empty .cache directory rejected"`; empty `download/` allowed only when an allowed cache file exists elsewhere — verified). Sanitizer coverage is the only gap (F-01); `_safe_err_name` correctly escapes C0/DEL/C1/RLO/ZWSP (unit-tested).

**Area 4 — bench gates (CLOSED):** `7.25` ceiling / `7.70` envelope consistent across README:150, CLI help, docstring and code; `min_lean_compiled = 3` with LoRA / `1` with `--no-lora` computed from the *resolved* `lora_path` (`:2494`) and re-derived from `args.no_lora` in `main` (`:3154`); `--no-lora` exists on both `generate` and `bench-3pass`; gates require `type(val) is bool and val is True`, `lt > 0`, `min <= lc <= lt`; non-zero exit on any failure (`:3158`); `close()` now clears `inv_freq` and `_x_rot_scratch`.

**Area 5 — Lean soundness (CLOSED):** `s!r"…"`, `s!r#"…"#`, `f!r##"…"##`, `s! r#"…"#`, `s!"…"` all flagged `FORBIDDEN_INTERP_STRING`; plain `r"…"`, `r#"…"#`, identifiers with primes, and `'"'` char literals produce no false positive. Live Lean 4.36.0 confirms: genuine `omega` proof passes (`axioms = [propext, Quot.sound]`); `sorry`, `axiom`, `set_option`, `open … in`, `import Lean/Mathlib/Std`, `f!"…"`, `dbg_trace`, `bv_decide`, `IO.println`, two-theorem smuggling, and a `True` theorem under the canonical name are all rejected. `#print axioms` parsing requires empty stderr, exactly one strictly-parsed JSON diagnostic at the exact line with `column==0`, `kind=="[anonymous]"`, `isSilent is False`, `fileName==CheckProof.lean`; a `trace`-spoofed diagnostic is rejected. `PATH` scrubbing drops empty/relative/`.`/non-dir/world-writable entries; bare `lean` resolved to an absolute path; `lean_bin_sha256` recorded with no user/home path emitted.

**Area 6 — archive/manifest/arithmetic (CLOSED):** header struct `"<21I4Q4I32s92s"` = 256 B, field indices and reserved-tail check correct; `m_len ≤ 64 MiB`, `p_off ≥ m_off+m_len`, `p_off % 64 == 0`, `p_off + p_len == fsize` exact; per-tensor `offset/nbytes` in-bounds with no overflow, span-overlap rejected, strict-int type confusion (bool/float) rejected, `codec_id` allowlist, `FP32 nbytes == 4·∏shape`, `QUANT_CODEC_SPEC` exact block math (17/64, 33/64, 33/32) with off-by-one rejected. All derived numbers recomputed and matched: 7.9215 GiB, 6.7002/1.2211 GiB, payload sum 8 505 399 296 = GPU+CPU, 2.5299 bpw, 6.32×/6.43×, 97.07 MiB sidecar, 151.50 MiB GDN state, 6.9429 GiB base, 65 536/18 432/8 704 B/tok, 248 192 payload offset, ΔNLL 0.023672/0.316479, +2.39 % PPL, **LoRA params exactly 50 855 936 over exactly 192 adapters**, tensor-group sum exactly 851 (353+1+96+32+1+32+144+192), 64 layers = 48 linear + 16 full. README/NOTICE/config/telemetry/verdict agree on all shared values; `LICENSE` is the full Apache-2.0 text and `NOTICE_UPSTREAM_LICENSE.txt` carries attribution and the CC BY-SA exclusion; `SHA256SUMS` matches all 11 present files byte-for-byte; **no secrets, home paths, tokens, or tracker IDs in any of the 12 files** (only selftest fixtures such as `outside_secret.txt`, which are not credentials). `tokenizer_config.json["chat_template"]` is byte-identical to `chat_template.jinja`.

**Static-only scope note (explicit):** the following could **not** be exercised here and are *not* certified by this audit: (a) `verify .` end-to-end on the real 16-file release — the archive and 4 other binaries are absent by scope, so it exits 1 at `[SLQW_OPEN] cannot open file: siligoedel_v3.slqw` (fail-closed, as designed); (b) archive CRC-32/SHA-256/IRIS equality, `max_lattice_rt_err = 0.0`, per-group SQNR, `bf16_mean_logit_delta`, effective bpw against real weights; (c) all VRAM/NVML/tok-s/TTFT/energy figures and the 3-pass Cold/Warm/Soaked claims; (d) the `libsili_vertical.so` C ABI, kernel register/spill counters, and the `sm_86` numerics; (e) LoRA sidecar tensor contents; (f) `tokenizer.json`/`vocab.json`/`merges.txt` contents; (g) upstream revision pins and the Apache-2.0 status of the upstream model/datasets. Those are consistent in the shipped metadata and arithmetically self-consistent, which is the strongest claim a text-only bundle can support.

session_id: local-b3d091b8c3a04a31f26351c7950610ea3e662c412915f953498e442d2d8b9efe

---

## Panel B — `vibe` CLI (`mistral-large-4-0`, Tier-P1)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--thinking low --enabled-tools read_file --auto-approve --trust --max-turns 48 --time-limit 360 --output json`, `route=PASS h4=PASS`)
- **Telemetry:** `rc=0`, `elapsed=173.9s`, `log=328,822 B`, `20` RO `read_file` effects (`2` denied `bash` blocked by `--enabled-tools read_file`, `0` writes/shell executed), `homing=ORBITING p_fail=0.19 score=+0.62`
- **Raw Verdict:** `HOLD` (`P0: 0 | P1: 1 | P2: 2`)
- **Host Cross-Check Disposition:** **`PASS`** (`P0: 0 | P1: 0 | P2: 2` — raw `F1` conclusively refuted byte-for-byte & by live `3x -I` `audit-lean`: Panel B misread `lean_prompts_teacher[5]` (`...ring\n\`\`\``) as `lean_prompts_final[5]`; actual `lean_prompts_final[5]` and `local_rtx3080[5]` are both `112 B` byte-identical (`... := by\n  use n * n\n  ring`), and live `audit-lean` exits `0` with `cloud_local_output_text_exact=true` and `overall_pass=true`).

All 12 files read in full (verifier: all 3,164 lines across 7 chunks). Analysis complete. Report below.

---

# Independent Read-Only Audit — SiliGoedel-V3

## 1. Verdict

**HOLD** — `P0: 0 | P1: 1 | P2: 2`

## 2. Findings Table

| ID | Sev | File:Line | Defect / Evidence |
| :--- | :--- | :--- | :--- |
| F1 | P1 | `rtx3080_8gb_3pass_nvml.json` (pass2_warm p6 `output_text`) vs `cloud_build_telemetry.json` (`lean_prompts_final` p6) vs `verify_siligoedel_v3.py:2870-2872` | Cloud-final p6 `output_text` ends `...ring\n``` + closing fence`; local RTX 3080 p6 ends `...ring` with no closing fence (truncated at 50 gen tokens). `run_audit_lean()` requires `cloud_local_output_text_exact` (list equality of all 6 `output_text` strings) for `overall_pass: true`, so `python3 -I -B verify_siligoedel_v3.py audit-lean .` exits 1 on the shipped receipts, contradicting the README Quickstart claim that it passes. |
| F2 | P2 | `verify_siligoedel_v3.py:613-621` (`_is_allowed_hf_cache_file`) | Dot-prefixed leaves under `.cache/huggingface/download/` such as `.evil.lock` / `.hidden.metadata` pass the allowlist (only `..`-prefixed leaves are rejected). Content is inert (never hashed or executed by the verifier), but the leaf rule could be tightened to the known HF set (`.gitattributes.{metadata,lock}` + `<name>.{metadata,lock}`). |
| F3 | P2 | `verify_siligoedel_v3.py:1040-1056` (`_clean_search_path`) | PATH scrubbing drops empty/relative/non-dir/world-writable (`S_IWOTH`) entries but does not exclude group-writable or non-owned directories; bare `lean` still resolves safely to an absolute path and `lean_bin_sha256` records only the digest, so impact is defense-in-depth only. |

## 3. Closure Verification Matrix

| # | Priority Area | Status | Evidence |
| :--- | :--- | :--- | :--- |
| 1 | Release dir walk & HF cache exemption | CLOSED | `verify_siligoedel_v3.py:596-660, 662-724`. Real flat `hf download --local-dir` layout (`.cache/huggingface/{.gitignore,CACHEDIR.TAG}`, `download/**/*.{metadata,lock}` incl. `.gitattributes.*`, `trees/<rev>/*.{json,lock}`) passes; probes `.evil`, `.cache/evil(.so)`, `.cache/huggingface/evil.py`, `download/evil.py`, `trees/evil.py`, hidden subdirs, empty `.cache/`, empty `.hidden/`, symlinks, FIFOs, `__pycache__`, control-char names all fail closed (`UNCOVERED_RELEASE_FILE` / `UNEXPECTED_HIDDEN_DIR` / `SYMLINK_*` / `NON_REGULAR_*` / `UNEXPECTED_PYCACHE`); selftests at lines 2893-2963 confirm each. |
| 2 | Receipt anchoring in `run_audit_lean()` | CLOSED (anchoring sound; see F1 for shipped-receipt outcome) | `verify_siligoedel_v3.py:2799-2895`. All 4 arms: strict `list`, `len == 6`, ordered exact ID match vs `PURE_INIT_LEAN_PROMPTS` (rejects truncation/reorder/duplicates), byte-exact theorem statement, `output_text` must be `str`, canonical theorem passed to `verify_lean_proof_live()`, per-arm `total == 6` and live pass counts 4/2/3/3 required; selftests 2952-2963 confirm truncation and statement-substitution rejection. No tampered receipt can yield `overall_pass: true` without live Lean 4 passes. |
| 3 | Sanitized diagnostics & hidden-dir rejection | CLOSED | `_safe_err_name` (line 589) routes any non-printable/C0/DEL/C1 (incl. bidi Cf) name through `ascii()`; all echo paths in `_collect_release_files` use it; `_validate_rel_filename` (line 430) rejects control bytes in SHA256SUMS paths before any echo; empty dot-dirs rejected via `UNEXPECTED_HIDDEN_DIR` + empty-`.cache` guard (lines 712-715). |
| 4 | Benchmark gates & propagation | CLOSED | `BENCH_MAX_ALLOC_VRAM_GIB=7.25` vs `BENCH_CUDA_ENVELOPE_GIB=7.70` (lines 2283-2284) match README `<= 7.25 GiB` / `7.7087 GiB` envelope; `evaluate_bench_3pass_gates` (2292) requires strict-bool `True` on all 6 gates plus `3 <= lean_compiled <= total` (1 with `--no-lora`); `--no-lora` propagates via `_resolve_optional_lora` and `min_lean_req` (lines 2419-2421); `main` returns non-zero on any gate failure (lines 3132-3137); selftest 3075-3081 confirms. |
| 5 | Lean anti-bypass lexer, axiom parser, PATH scrubbing | CLOSED | `strip_lean_comments_and_literals` (1107) handles nested `/- -/`, `--`, guillemets, `r#*"..."#*`, and flags `!`-preceded raw/interp strings (`s!r"`, `s!r#"..."#`, `f!r##"..."##`, spaced `s! r#`) without flagging plain `r"..."` or identifiers ending in `r`; `_parse_lean_json_axioms` (1431) requires exactly one strict-JSON diagnostic at the exact `#print axioms` line/col 0, `severity=information`, `kind=[anonymous]`, `isSilent=False`, `fileName` match, unpredictable `check_thm` name; `_clean_search_path`/`_resolve_lean_bin`/`_scrubbed_lean_env` (1040-1078) scrub `LEAN_PATH`/`LAKE_*` and non-absolute/world-writable PATH entries; header equality enforced via `parse_lean_theorem_header` + normalized binders/prop + `decl_count == 1` + Lean kernel type-check. |
| 6 | Archive integrity, numeric parity, provenance, hygiene | **OPEN (F1)** | Manifest validation (lines 280-393) fail-closed on bounds/overlap/codec-spec/strict-int (bool rejected); IRIS/CRC/SHA-256 chained; runtime mmap path re-validates (1849-1870). Numeric parity across README/STAGE1_VERDICT/cloud/rtx3080/config/SHA256SUMS otherwise consistent (archive 8,505,647,488 B = 7.9215 GiB; payload split 6.7002+1.2211 GiB; NLL/PPL e^x consistent; 7.2335 ≤ 7.25; 64 layers = 48 GDN + 16 full-attn; Lean 3/6 = p2,p3,p4). Apache-2.0 LICENSE + NOTICE + inheritance disclosures present; no secrets/home paths. Sole break: F1 p6 cloud-vs-local `output_text` mismatch. |

## 4. Detailed Findings

**F1 (P1) — Shipped receipts fail the shipped `audit-lean` gate.**
- Root cause: `run_audit_lean()` (verify_siligoedel_v3.py:2888-2895) hard-requires `cloud_local_output_text_exact` — exact list equality of the 6 `cloud_final` vs `local_rtx3080` `output_text` strings — but the local RTX 3080 p6 generation stopped at 50 tokens before emitting the closing ```` ``` ```` fence that the cloud p6 output contains.
- Reproduction: `python3 -I -B verify_siligoedel_v3.py audit-lean .` on this bundle → `overall_pass: false`, exit 1 (per-arm pass counts still 4/2/3/3; only the exact-match clause fails).
- Impact bound: fail-closed direction (no soundness bypass), but the documented Quickstart workflow fails on the shipped receipts and the README's "reproduce 4/6 → 2/6 → 3/6 via audit-lean" claim is only true at per-arm granularity, not `overall_pass`.
- Minimal fix: either regenerate the local receipt with enough `lean_max_tokens` to include the closing fence, or relax the check to per-item `extract_lean_code_block` equality (fence-insensitive) while keeping the exact-match on extracted code.

**F2 (P2) — Dot-prefixed cache leaf names.** As described above; inert content, no workflow break. Fix: restrict download leaves to `^(\.gitattributes|[^\./][^/]*)\.(metadata|lock)$`.

**F3 (P2) — PATH scrubbing granularity.** Also acceptably mitigated by O_NOFOLLOW file handling and hashed `lean` binary. Fix: additionally reject group-writable (`S_IWGRP`) and non-root/non-owner directories.

## 5. Verified Clean Summary

- `.slqw v4` header/manifest validation: strict-int typing (bools rejected), offset/nbytes bounds vs payload and file size, span-overlap detection, per-codec `(block_elems, block_bytes)` shape/align/nbytes checks, zero reserved header/padding, CRC-32 + SHA-256 + IRIS step/full chaining — all fail-closed; runtime mmap path re-validates bounds before use.
- SHA256SUMS pipeline: O_NOFOLLOW + S_ISREG open, component-wise dir_fd traversal with escape check, control-char/traversal/duplicate rejection, digest-oracle redaction on mismatch, uncovered-file detection.
- HF cache allowlist passes the genuine `hf download --local-dir` layout and rejects all probed bypasses (symlinks, FIFOs, hidden subdirs, empty dot-dirs, `__pycache__`, control chars, non-cache payloads).
- `run_audit_lean` anchoring: no truncation/reorder/duplicate/mutation/type-confusion bypass can produce `overall_pass: true`.
- Lean 4 guard: comment/string/guillemet lexer, raw-interpolated-string detection, forbidden-token raw+stripped scans, structural pattern bans, import whitelist, exact-header + kernel type-equality + strict single-diagnostic `#print axioms` parsing.
- Gate propagation: 7.25/7.70 GiB ceilings, min-Lean 3 (LoRA) / 1 (`--no-lora`), non-zero exit on failure — consistent across code, CLI help, and README.
- License/hygiene: full Apache-2.0 text, upstream NOTICE with pinned revisions and disjoint-split disclosure, no secrets or home paths; numeric claims in README/JSON receipts mutually consistent (except F1).
- **Static-only scope note:** this environment has no GPU, no `lean` binary, and no binary weights/tokenizer tables; all Lean live-compilation (`audit-lean`, `selftest` live arms), CUDA/bench-3pass runtime behavior, and on-disk hash checks of the omitted binaries were verified by static inspection of code paths and selftest assertions only, not executed.
