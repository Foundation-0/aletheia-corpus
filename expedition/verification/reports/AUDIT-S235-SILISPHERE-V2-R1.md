# Adversarial Audit Report: Flagship #4 `SiliSphere-2.0` (`Track S235`) — Round 1

**Verdict:** `FAIL_FIX_REQUIRED`  
**Verified Counts:** `CRITICAL=0`, `HIGH=1`, `MEDIUM=11`, `LOW=7`  
**Audit Mode:** CPU-only, blinded 2-CLI adversarial audit (`vibe` + `qwen`) over read-only snapshot `$HOME/.cache/aletheia-snaps/s235_r1_audit/`, followed by router line-by-line source verification. Zero GPU execution, zero PyTorch weight loading, zero Hugging Face upload.

---

## 1. Independent Router Pre-Checks (CPU-Only)

| Check | Command / Target | Outcome |
| :--- | :--- | :--- |
| C++ ASan+UBSan & Clean | `make test-cpu && make clean` | `PASS` (`ARENA_CPU_SELFTEST_OK`, `0` spill stores/loads, max `40` regs, `0` ELF binaries left) |
| Aletheia Safety & Hygiene | `python3 -B -m aletheia audit-check .../track-s235-silisphere-v2 --safety-scan --include-host-hygiene --strict-ancestors` | `PASS` (`13` files, `0` leaks, `0` symlinks, `0` bare asserts) |
| Unit Tests (`3x -I`) | `test_s235_cpu.py` (`-I -B`, `-I -O -B`, `-I -B -W error`) | `PASS` (`5/5` OK across all 3 modes) |
| Verifier `--check` (`3x -I`) | `verify_s235_silisphere_v2.py --check` | `PASS` (`KILL_FALSIFIED`, `overall_pass=false`, `40/40` R5, `verdict_sha256=e7ff0c7cdba864c2b7b6ae5ac12b1bbe8784d711d202902553335e1eeef002f7`) |
| Verifier `--check-staging` (`3x -I`) | `verify_s235_silisphere_v2.py --check-staging` | `PASS` (`9` SHA256SUMS entries, `11` staging files, `0` leaks) |
| Staging Checksums | `cd .../staging-silisphere-2.0 && sha256sum -c SHA256SUMS` | `PASS` (`9/9 OK`) |
| HF Publish Dry-Run | `publish_hf_artifact.sh --type model --repo ahrazzle/SiliSphere-2.0 ... --dry-run` | `PASS` (`DRY_RUN_COMPLETE=PASS`) |

---

## 2. Confirmed Findings

### HIGH (`1`)
1. **[HIGH] `staging-silisphere-2.0/README.md:29` & `staging-silisphere-2.0/run_silisphere2_inference.py:144-145`** — `README.md` presents `"Verified Highlights & Metrics"` without disclosing that `STAGE1_VERDICT.json` and `verification_receipt.json` record `overall_pass: false` (`KILL_FALSIFIED`, `KG-HS6-4` failed: `B=1` `2652.02 < 3500 tok/s`, train VRAM `4.08 > 3.5 GiB`). Additionally, `run_silisphere2_inference.py:145` accepts `rcpt.get("status") in ("PASS", "FAIL")` and proceeds to generate.  
   *Impact:* Public model card presents a kill-gate-falsified release as verified without surfacing the `FAIL` status in the README.

### MEDIUM (`11`)
1. **[MEDIUM] `track-s235-silisphere-v2/s235_silisphere_v2_arena.hpp:848-854`** — `telemetry_complete` does not require `fn_thr_` (`nvmlDeviceGetCurrentClocksThrottleReasons`) to be non-null or to have succeeded; if `fn_thr_` is missing or fails, `throttle_or_` remains `0` and `unknown_bits == 0ULL` passes.  
   *Impact:* Fail-open NVML throttle telemetry can pass the `unknown_bits == 0` gate.
2. **[MEDIUM] `track-s235-silisphere-v2/s235_silisphere_v2_arena.hpp:323-336` & `track-s235-silisphere-v2/s235_silisphere_v2_kernels_sm86.cu:171-184`** — When `p_all == 1u` and `syn7 > 71u` (an impossible single-bit syndrome in a 72-bit codeword, provably a `>=3`-bit error), both `secded72_check32_heal_host` and `secded72_check32_heal_dev` skip the `syn7 <= 71u` bit-flip block and still `return 1` ("SEC healed").  
   *Impact:* Uncorrectable `>=3`-bit errors with `syn7 > 71` are misclassified as healed single-bit errors instead of triggering DED rollback.
3. **[MEDIUM] `track-s235-silisphere-v2/verify_s235_silisphere_v2.py:2643-2648`** — `run_check_staging` passes raw `load_json_strict(VERDICT_PATH)` directly to `verify_staging_bundle` without calling `verify_verdict_and_report_bundle` (`_rederive_verdict_and_gates`).  
   *Impact:* Forged `kill_gates` in `STAGE1_VERDICT.json` paired with matching staging receipts pass `--check-staging`.
4. **[MEDIUM] `track-s235-silisphere-v2/verify_s235_silisphere_v2.py:2630`** — `run_check` returns `PASS` with `{"staged": False}` when `hf_staging_dir` is absent.  
   *Impact:* Staging-parity gate is silently skipped on a fresh clone without staging present.
5. **[MEDIUM] `track-s235-silisphere-v2/verify_s235_silisphere_v2.py:1070-1077`** — `run_r5_must_fail_probes` catches bare `Exception` in `_expect_fail`, counting any accidental `KeyError`, `TypeError`, or `AttributeError` as a passed must-fail control.  
   *Impact:* Broken negative-control probes can pass without exercising the target validation gate.
6. **[MEDIUM] `track-s235-silisphere-v2/verify_s235_silisphere_v2.py:7` & `track-s235-silisphere-v2/test_s235_cpu.py:59`** — `import ast` in `verify_s235_silisphere_v2.py` is unused; `test_hygiene_and_ast` executes only regex-based `scan_track_hygiene`, where `^\s*assert\b` misses inline assertions such as `if x: assert y`.  
   *Impact:* Advertised AST gate is absent and inline `assert` statements bypass the bare-assert check.
7. **[MEDIUM] `track-s235-silisphere-v2/verify_s235_silisphere_v2.py:72-87`** — `RX_INTERNAL_IDS` matches `Track S\d+` but not bare `S235`/`S224`/`S227`/`S229`, requires digits after `SOP-`/`CS-`, and restricts `AUDIT-` to `S\d+|\d+`.  
   *Impact:* Staging leak scanner has blind spots for bare internal track IDs.
8. **[MEDIUM] `staging-silisphere-2.0/run_silisphere2_inference.py:224`** — `release_dir = args.release_dir.resolve()` resolves symlinks before `verify_release_bundle_preload` invokes `_check_no_symlink_ancestors_pre`.  
   *Impact:* Symlinked `--release-dir` ancestors are canonicalized away before the symlink-ancestor guard runs.
9. **[MEDIUM] `staging-silisphere-2.0/config.json:1-43`** — `config.json` defines custom `model_type: "holosphere_v6"` and `architectures: ["HoloSphereV6ForCausalLM", "SiliSphereForCausalLM"]` without an `auto_map` entry.  
   *Impact:* `AutoModelForCausalLM.from_pretrained(..., trust_remote_code=True)` cannot resolve `modeling_silisphere_v2.py`.
10. **[MEDIUM] `track-s235-silisphere-v2/s235_silisphere_v2_bench_sm86.cu:537,580`** — `--B` is parsed via `std::stoi` with no `1 <= B <= MAX_B (16)` validation; `B=0` causes modulo-by-zero at `:580` and `B>16` causes OOB writes into 16-batch device buffers.  
    *Impact:* Crash or memory corruption on invalid `--B` CLI argument.
11. **[MEDIUM] `staging-silisphere-2.0/run_silisphere2_inference.py:181-190`** — Standalone `.slhs` header validation checks only `magic`, `version`, and 4 dimensions (`d_model`, `n_heads`, `n_layers`, `d_ff`), omitting `chunk_size`, `v_ring_slots`, `vocab_size`, `bos_token_id`, `wb_rank`, `n_a16_tensors`, `had_mode <= 1`, and gamma-cap checks enforced by C++ `load_slhs_file`.  
    *Impact:* Binary-format validation parity gap between standalone Python loader and C++ arena loader.

### LOW (`7`)
1. **[LOW] `staging-silisphere-2.0/run_silisphere2_inference.py:173-176`** — `SHA256SUMS` filenames are joined directly via `release_dir / fname` without rejecting `..` or absolute paths.
2. **[LOW] `track-s235-silisphere-v2/Makefile:74-75`** — `audit-sass` checks `max_regs <= 48` while `README.md` advertises `<= 40` (currently passes at max `40`), and `s235_v6_train_ext.cu` is excluded from `audit-sass`.
3. **[LOW] `track-s235-silisphere-v2/s235_silisphere_v2_kernels_sm86.cu:323-351`** — `smem_qt_hi`/`smem_qt_lo` are reused across loop iterations with `__syncwarp()` before the `lane < 8` read but none after, relying on ITS reconvergence.
4. **[LOW] `track-s235-silisphere-v2/s235_silisphere_v2_arena.hpp:406`** — `f32_to_f16_bits` saturates only `>= 0x47800000` (`65536`), so `[65520, 65536)` rounds to `+inf` (`0x7C00`) rather than `0x7BFF` (function currently unused).
5. **[LOW] `track-s235-silisphere-v2/verify_s235_silisphere_v2.py:782`** — `verify_staging_bundle` does not reject extra unlisted files in staging or verify source equality of `modeling_silisphere_v2.py` / `run_silisphere2_inference.py` against `track-s235-silisphere-v2/`.
6. **[LOW] `track-s235-silisphere-v2/verify_s235_silisphere_v2.py:2465`** — `post_teardown_alloc_bytes` measures PyTorch allocator state before `--bench-all` rather than bench `cudaMalloc` teardown.
7. **[LOW] `track-s235-silisphere-v2/verify_s235_silisphere_v2.py:2416`** — `K=2` parity/bench uses `parity_lcd_w=0.15` fallback while released `config.json` sets `loopcd_w=0.0`.

---

## 3. False-Positive Rejections (with Proof)

1. **Rejected `[HIGH]` `KNOWN_THROTTLE_MASK = 0x7FF` in `s235_silisphere_v2_arena.hpp:721`:**  
   Verified against `/opt/cuda/include/nvml.h:3770-3799`: `nvmlClocksEventReasonAll` explicitly includes `nvmlClocksEventReasonBoardLimit` (`0x200`, bit 9) and `nvmlClocksEventReasonReliability` (`0x400`, bit 10), yielding `0x7FF` (bits 0..10). The mask is exact.
2. **Rejected `[LOW]` `#5/#14/#20/#22/#23` in `HOLOSPHERE_REPO_SYNC_NOTES.md:5`:**  
   These are short public GitHub issue references in the upstream repository notes, not internal `#5xxx` tracking IDs.
