# Adversarial Audit Report: Flagship #4 `SiliSphere-2.0` (`Track S235`) — Round 2

**Audit Verdict:** `PASS` (Partial-Gate Research Checkpoint; `STAGE1_VERDICT.json` honestly disclosed as `KILL_FALSIFIED` / `overall_pass=false`)  
**Verified Counts:** `CRITICAL=0`, `HIGH=0`, `MEDIUM=0`, `LOW=4` (all `1H + 11M + 6L` R1 findings `CLOSED`; `L3` `PARTIAL` -> `LOW`)  
**Audit Mode:** CPU-only, blinded 2-CLI adversarial audit (`vibe` RC=0 + `qwen` RC=0) over read-only snapshot `$HOME/.cache/aletheia-snaps/s235_r2_audit/` (text/JSON/PY only, zero binary `.slhs`/`.safetensors` copies), plus independent router pre-checks and source verification. Zero GPU execution, zero PyTorch weight loading, zero Hugging Face upload.

---

## 1. Independent Router Pre-Checks (CPU-Only)

| Check | Command / Target | Outcome |
| :--- | :--- | :--- |
| C++ ASan+UBSan & Clean | `make test-cpu && make clean` | `PASS` (`ARENA_CPU_SELFTEST_OK d_model=512 n_layers=6 b16_arena_mib=19.44`, `0` spill stores/loads, max `40` regs, `0` ELF binaries left) |
| Aletheia Safety & Hygiene | `python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s235-silisphere-v2" --safety-scan --include-host-hygiene --strict-ancestors` | `PASS` (`13` files, `0` leaks, `0` symlinks, `0` bare asserts, `0` safety findings) |
| Unit Tests (`3x -I`) | `test_s235_cpu.py` (`-I -B`, `-I -O -B`, `-I -B -W error`) | `PASS` (`5/5` OK across all 3 modes) |
| Verifier `--check` (`3x -I`) | `verify_s235_silisphere_v2.py --check` | `PASS` (`KILL_FALSIFIED`, `overall_pass=false`, `51/51` R5, `verdict_sha256=a0e108b0abd4fe431a5b1d2ec2d334446604fc22838ba518343926fbbaccf1e1`) |
| Verifier `--check-staging` (`3x -I`) | `verify_s235_silisphere_v2.py --check-staging` | `PASS` (`9` SHA256SUMS entries, `11` staging files, `0` leaks) |
| Staging Checksums | `cd "$HOME/hf-releases/staging-silisphere-2.0" && sha256sum -c SHA256SUMS` | `PASS` (`9/9 OK`) |
| Track/Staging `.py` Parity | `sha256sum` on `modeling_silisphere_v2.py` & `run_silisphere2_inference.py` | `PASS` (`97127d39...` and `fab5b7d3...` identical) |
| HF Publish Dry-Run | `publish_hf_artifact.sh --type model --repo ahrazzle/SiliSphere-2.0 ... --dry-run` | `PASS` (`DRY_RUN_COMPLETE=PASS`) |

---

## 2. Round 1 Closure Verification (`1H + 11M + 7L`)

| R1 ID | Status | Verification Evidence |
| :--- | :--- | :--- |
| **H1** | **CLOSED** | `staging-silisphere-2.0/README.md:25-28` discloses `status=FAIL`, `overall_pass=false`, missed `B=1` (`2634.02 < 3500.0 tok/s`) & train VRAM (`4.080 > 3.50 GiB`), and `--allow-partial-gates`. `run_silisphere2_inference.py` fails closed on `RECEIPT_STATUS_FAIL` unless `--allow-partial-gates` is passed, and enforces `_CORE_REQUIRED_GATES`. |
| **M1** | **CLOSED** | `s235_silisphere_v2_arena.hpp:744-750, 857-864` requires non-null `fn_thr_` at init and `thr_ok_cnt_ >= 10u && thr_fail_cnt_ == 0u` in `telemetry_complete`. |
| **M2** | **CLOSED** | `s235_silisphere_v2_arena.hpp:324` & `s235_silisphere_v2_kernels_sm86.cu:172` return `2` (DED rollback + canary poison) when `p_all == 1u && syn7 > 71u`; covered by arena selftest, bench odd-MBE trap, and `prove_secded72_exact_q`. |
| **M3** | **CLOSED** | `verify_s235_silisphere_v2.py:2886-2898` `run_check_staging` calls `verify_verdict_and_report_bundle` and passes `rederived` to `verify_staging_bundle`. |
| **M4** | **CLOSED** | `verify_s235_silisphere_v2.py:2872-2874` `run_check` unconditionally enforces `verify_staging_bundle` (fails closed on `MISSING_STAGING_DIR`; R5 probe added). |
| **M5** | **CLOSED** | `verify_s235_silisphere_v2.py:1070-1075, 1265-1275` `_expect_fail` catches only explicit `expected_exc` tuples rather than bare `Exception`. |
| **M6** | **CLOSED** | `verify_s235_silisphere_v2.py:556-566` uses `ast.parse` + `ast.walk` for `ast.Assert` and banned calls; `test_s235_cpu.py:60-71` asserts AST counters; R5 probe `inline_assert_ast` added. |
| **M7** | **CLOSED** | `verify_s235_silisphere_v2.py:72-88` `RX_INTERNAL_IDS` matches bare `S1xx/S2xx/S3xx`, `SOP-`/`CS-` alphanumerics, and unrestricted `AUDIT-`; R5 probes added. |
| **M8** | **CLOSED** | `staging-silisphere-2.0/run_silisphere2_inference.py:337` calls `_check_no_symlink_ancestors_pre(args.release_dir, check_self=True)` before any `.resolve()`. |
| **M9** | **CLOSED** | `staging-silisphere-2.0/config.json:6-9` defines `auto_map` for `AutoConfig` and `AutoModelForCausalLM`; enforced by `verify_staging_bundle`. |
| **M10** | **CLOSED** | `s235_silisphere_v2_bench_sm86.cu:560-570, 627-651` validates `--B` in `[1, MAX_B=16]` (plus `--K`, `--wb-en`, `--loopcd-w`, `--nvml-window-s`) via `parse_int_range`. |
| **M11** | **CLOSED** | `staging-silisphere-2.0/run_silisphere2_inference.py:266-299` enforces `chunk_size`, `v_ring_slots`, `vocab_size`, `bos_token_id`, `wb_rank`, `n_a16_tensors`, `had_mode`, `MesaNet` gamma cap, payload length, and CRCs. |
| **L1** | **CLOSED** | `run_silisphere2_inference.py:234-247` & `verify_s235_silisphere_v2.py:869-882` reject `..`, `.`, `/`, `\`, NUL, and absolute paths in `SHA256SUMS`; R5 probe added. |
| **L2** | **CLOSED** | `Makefile` `audit-sass` enforces `max_regs <= 40` on inference targets and includes `train_ext` (`<= 128`, zero spill). |
| **L3** | **PARTIAL** | Fixed in `cta128_prequant_hrot_r14_sm86` (`kernels_sm86.cu:324, 358`), but `prequant_hrot_batch_imma_sm86` (`kernels_sm86.cu:812-839`) lacks the post-read `__syncwarp()` (see `LOW #1` below). |
| **L4** | **CLOSED** | `s235_silisphere_v2_arena.hpp:402-415` clamps `>= 0x47800000` and post-rounding `>= 0x7C00` to `sign | 0x7BFF`; selftest covers `±65520`/`65535`. |
| **L5** | **CLOSED** | `verify_s235_silisphere_v2.py:835-847, 884-905` rejects unlisted staging files/subdirs and enforces SHA-256 parity of both `.py` files against `TRACK_DIR`. |
| **L6** | **CLOSED** | `verify_s235_silisphere_v2.py:2688-2708` checks PyTorch teardown `== 0` pre-bench and folds `bench_unfreed_bytes` into `post_teardown_alloc_bytes`. |
| **L7** | **CLOSED** | `verify_s235_silisphere_v2.py:2639-2643, 2723` uses `loopcd_w=0.0` from config for `b1_k2_loopcd` and isolates `0.15` in `b1_k2_loopcd_w015`. |

---

## 3. Remaining Findings (`0C / 0H / 0M / 4L`)

### LOW (`4`, non-blocking)
1. **[LOW] `track-s235-silisphere-v2/s235_silisphere_v2_kernels_sm86.cu:812-839` (residual `L3`):** `prequant_hrot_batch_imma_sm86` has `__syncwarp()` before the `lane < 8` `smem_qt_hi`/`smem_qt_lo` read (`:812`), but omits an explicit post-read `__syncwarp()` before the next loop iteration's writes. Currently masked by full-warp `__shfl_xor_sync(0xFFFFFFFF, ...)` collectives in `rotate_32_group_elem`/`warp_max_abs_32`.
2. **[LOW] `track-s235-silisphere-v2/s235_silisphere_v2_bench_sm86.cu:1342`:** `eff_lcd = (fabsf(loopcd_w) > 1e-6f) ? loopcd_w : hdr.loopcd_w` treats `--loopcd-w 0.0` as "use header default" in `--bench-all`, whereas `--dump-logits` uses raw `loopcd_w` (both header and config are `0.0` in this release).
3. **[LOW] `staging-silisphere-2.0/run_silisphere2_inference.py:300`:** Standalone CLI cross-checks `rcpt["slhs_sha256"]` against `.slhs`, while `model_safetensors_sha256`/`model_safetensors_bytes` in the receipt are pinned by `SHA256SUMS` and `verify_staging_bundle` rather than re-checked by the standalone CLI.
4. **[LOW] `track-s235-silisphere-v2/s235_silisphere_v2_arena.hpp:609-668`:** `compute_woodbury_inv8_cpu` Gauss-Jordan lacks an explicit `isfinite`/singularity guard before upload (downstream norm/parity gates fail closed and weights are hash-pinned).

---

## 4. Staging Hygiene & Leak Scan Summary

- **Zero leaks:** Both blinded CLI sweeps and `aletheia audit-check` / `publish_hf_artifact.sh --dry-run` confirmed `0` internal tracking IDs (`S235`, `KG-`, `SOP-`, `AUDIT-`, `EXP-`), `0` `/home/` or `/Users/` paths, and `0` vendor/tool names in `staging-silisphere-2.0/`.
