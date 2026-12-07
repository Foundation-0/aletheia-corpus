# Blinded External Auditor Critiques — Track 2B `.slqw v5` + `A1..A4` + HF Jobs Runner (R1)

- **Date (UTC):** `2026-12-05`
- **Protocol:** `SOP-11` / `profiles/council-router.md` / `H4` Strict Zero-Claude (`0` Claude models, `0` Gemini external auditors, `0` `opencode-go`/`grok`, `$0.00` pre-spend audit only)
- **Blinded Prompt Verification:** `BLINDNESS_SCAN_PASS` (`0` model/vendor/tier/CLI/host/user tokens across both prompt files)
- **Target Snapshot:** `Moissanite-Labs/sili-vertical` `feat/track2b-v5-adapters @ a1b6bcbc381e708f4c981cb3eb853b3833b53bd4` (archived read-only via `git archive`) + `$HOME/Projects/expedition/scratch/track2b_v2/` (`chmod -R a-w`, deleted post-verdict `SNAP_GONE=1`)

---

## Panel A — `qwen` CLI (`qwen4-max`)

- **Invocation:** `ext_worker_run.py --cli qwen --model qwen4-max --read-only --timeout 900` (`--approval-mode plan --safe-mode --allowed-tools read_file grep_search glob --chat-recording=false --max-session-turns 48 --max-wall-time 900s`, `route=PASS h4=PASS`)
- **Telemetry:** `rc=0`, `elapsed=474.3s`, `75` assistant turns, `82` read-only tool calls (`62` `read_file`, `18` `grep_search`, `2` `glob`, `0` write/shell), `log=267,173 B`, `homing=ORBITING p_fail=0.30`
- **Raw Verdict:** **`BLOCK_SPEND`** (`P0: 5 | P1: 6 | P2: 7`)

# Adversarial Pre-Spend Audit Report

## 1. Verdict: **BLOCK_SPEND**

## 2. Severity Counts: **P0: 5 | P1: 6 | P2: 7**

All paths below are relative to the snapshot root. Every claim was verified against the cited lines (no shell execution, no edits).

---

## 3. Findings

### P0 — Spend blockers / guaranteed paid-job failure

**P0-1 — Remote container contains neither the packer code nor a bootstrap; every paid job dies immediately.**
- `sili_vertical/src/sili_vertical/v5_hf_packer.py:1314-1325`, `track2b_v2/converged_v2_packer.py:1328-1351`, `track2b_v2/hf_jobs_staging_plan.json:6-44`
- The generated command is `hf jobs run … pytorch/pytorch:2.6.0-cuda12.6-cudnn9-runtime python3 -I -B -m sili_vertical.v5_hf_packer …` (resp. `python3 -I -B converged_v2_packer.py …`). There is **no** install/bootstrap step anywhere (no `git clone`, `pip install`, or baked image): the stock PyTorch image contains neither `sili_vertical` nor `converged_v2_packer.py`/`converged_v2_registry.py`, so the container exits with `ModuleNotFoundError`/`can't open file`. `-I` (isolated mode) additionally strips `PYTHONPATH`/user-site, so even env-based injection wouldn't help. Furthermore `-v hf://models/<repo>:/models/src:ro` and `--name` are not part of the documented `hf jobs run` flag surface (`--env/--secrets/--flavor/--timeout/--namespace/--detach IMAGE COMMAND…`); no local `huggingface_hub` install exists to validate them, and if rejected the command fails before any compute. Weight staging (`/models/src`) therefore also never materializes.
- **Fix:** build/pin a custom image containing the repo at a pinned SHA plus deps (or a bootstrap shell command that clones+installs), download weights inside the job via `hf download` with `HF_TOKEN`, and restrict flags to the documented CLI surface; re-run `--dry-run` against the real CLI before spend.

**P0-2 — No upload path: finished artifacts vanish on ephemeral container disk; stage-2 cannot see stage-1 output.**
- `sili_vertical/src/sili_vertical/v5_hf_packer.py:906-1184` (`run_live_pack`), `:1186-1290` (`run_live_eval_lora`), `track2b_v2/converged_v2_packer.py:977-1188`, `:1190-1302`
- Grep across both packers finds zero `HfApi`/`upload_*`/`snapshot_download` code (only model-card prose `hf download …` at `v5_hf_packer.py:823`, `converged_v2_packer.py:937`). `run_live_pack` writes `.slqw`, `SHA256SUMS`, `README.md`, `NOTICE_UPSTREAM_LICENSE.txt`, receipt to `/outputs/<slug>` on container-local disk and returns; nothing is pushed to `ahrazzle/<slug>`. The stage-2 job is a **fresh container** with only the read-only source mount (`v5_hf_packer.py:1314-1325`), yet `run_live_eval_lora` expects the stage-1 archive at `out_dir/<slug>.slqw` (`:1236`) → `FileNotFoundError` even if stage 1 succeeded.
- **Fix:** `HfApi.upload_folder` (token from `--secrets HF_TOKEN`) of all artifacts before job exit; carry stage-1 output into stage-2 via the Hub repo or a persistent volume.

**P0-3 — Hard 512 MiB read cap rejects every real shard and every produced archive.**
- `sili_vertical/src/sili_vertical/v5_hf_packer.py:508` (`max_bytes: int = 512 * MIB`), used for shard reads (`:579` → `_safe_read_regular_bytes`), archive re-read (`:1056`), stage-2 verify (`:1236`), and `SHA256SUMS` hashing; `track2b_v2/converged_v2_packer.py:825, 1148, 1240, 1252` (explicit `max_bytes=512*MIB`).
- Real HF BF16 shards are 2–5 GB; the suite's own budgets list archives of 6.32–15.73 GB (`track2b_v2/selftest_receipt.json`, `archive_bytes` 6320061756…15731391232). First shard read raises `FILE_TOO_LARGE`; even a hypothetically packed archive fails re-read, hashing, and stage-2. The mock selftest passes only because its synthetic tensors are 512 B.
- **Fix:** chunked/mmap streaming reads with a cap aligned to `SV_SLQW_MAX_FILE_BYTES` (32 GiB, `sili_vertical/csrc/sili_vertical.h:19`); hash incrementally.

**P0-4 — Pure-Python quantizer is 10²–10³× too slow for the configured `--timeout`, and "streaming" is actually full in-RAM materialization.**
- `sili_vertical/src/sili_vertical/codecs_ref.py:1131-1163` (`pack_d4_4d4star_h64_py`), `:1204-1236` (`pack_d4_shift256_h128_py`), `track2b_v2/converged_v2_packer.py:395-440` (`_pack_d4_group`), `:850` (per-element BF16 `struct.pack`/`unpack`), `v5_hf_packer.py:986,1033` / `converged_v2_packer.py:1038,1084` (`payload = bytearray()` → `bytes(payload)` copy), `:1056` / `:1240` (whole-archive re-read).
- Timeout math: D4_SHIFT256 packing costs 3 mults × 16 quads × 256 codebook points ≈ **12,288 Python distance evaluations per 64 weights** (~0.2–0.4 ms/weight at ~1–2 µs/eval). Gemma-4-31B has ~20.8e9 MLP weights → ~10⁶ s (**weeks**) vs `123m` timeout (`hf_jobs_staging_plan.json:100-104`); D4∪D4* is ~6,144 evals/128 weights, same order. Even E8-only Ministral-14B (~13.9e9 params) needs ~10⁵ s vs `75m`. BF16 decode alone (31e9 elements × ~0.7 µs) ≈ 6 h. RAM: a 5 GB BF16 shard becomes a Python float list of ~2.5e9 objects ≈ 60–80 GB, plus payload + copy + archive re-read — contradicting the README "Streaming safetensors-to-.slqw v5 quantizer" claim (`sili_vertical/README.md`, Architecture §2). The 256 GB flavor RAM may absorb one shard, but the timeout breach is unconditional.
- **Fix:** call the existing native packers (`sv_d4_4d4star_pack_cpu`, `sv_d4_shift256_h128_pack_cpu`, `quant_kernels.c:1778,1980`) via the built lib, stream shard→group→file with bounded buffers, and derive timeouts from measured throughput.

**P0-5 — Batch launcher: blocking `hf jobs run` under a 60 s subprocess timeout → uncaught `TimeoutExpired`, paid jobs left running untracked; job-ID parsing doesn't match real CLI output.**
- `sili_vertical/src/sili_vertical/v5_hf_packer.py:1358, 1373, 1393`; `track2b_v2/converged_v2_packer.py:1380, 1398, 1414`; commands lack `--detach` (`v5_hf_packer.py:1292-1325`, `converged_v2_packer.py:1304-1353`).
- Failure trace: without `--detach` the CLI attaches for the full 75–123 min job; `subprocess.run(..., timeout=60)` raises `TimeoutExpired` (not caught — only `rc` is checked), which propagates out of the `try`; the `finally` cancel loop iterates `active_job_ids`, which is **empty** because the ID is only parsed after a completed runner call → the remote paid job keeps running with no teardown. Killing the local CLI does not cancel the remote job. Additionally the regex `job[_-]?id["']?\s*[:=]…` (`:1373`/`:1398`) does not match the real CLI's job-URL output, so even successful launches may never be tracked. The R5-28 "auto-cancel" control passes only because the mock runner returns `job_id=mock-hf-job-101` instantly (`converged_v2_packer.py:1643-1651`).
- **Fix:** launch with `--detach`, parse the ID from detach output/URL, persist IDs before any wait, poll with a budget-aware deadline, catch `TimeoutExpired` and `hf jobs cancel <id>`; add a negative control with a slow/blocking runner.

### P1 — Correctness / claim defects that must be fixed before spend

**P1-1 — CUDA A2 mutates recurrent state on invalid input (partial mutation) and races error codes; CPU/Python are fail-closed.**
- `sili_vertical/csrc/quant_kernels.cu:2809-2872` vs `sili_vertical/csrc/quant_kernels.c:1613-1631` and `sili_vertical/src/sili_vertical/codecs_ref.py:1024-1036`.
- Validation in `k_mamba2_recurrent_step` is per-block: `dt/a_diag/d_skip` only for that `bh` (`:2813-2823`), `b/c` only for that `(b,g)` (`:2825-2837`), and `x`/`state` only for the warp's own `(bh,d)` (`:2843-2860`). Trigger: `B=2`, `x[b=1, d=0]=NaN` → blocks for `b=0` pass their local checks and write `state[0]` (`:2862-2872`) while the wrapper returns `-18` (`:3224-3247`). CPU pre-validates **all** tensors before any write; Python copies state first. README explicitly claims rejection "before mutating state". Cross-block `atomicCAS(&g_dev_err_flag, 0, …)` also makes `-18` vs `-19` precedence nondeterministic when both faults exist.
- **Fix:** two-phase kernel (grid-wide validation pass + flag barrier, then update) or host-side pre-validation; deterministic error priority.

**P1-2 — `--live-eval-lora` performs no evaluation: no perplexity, no LoRA, no inference; stage-2 H200 spend buys a hash check.**
- `sili_vertical/src/sili_vertical/v5_hf_packer.py:1186-1290`, `track2b_v2/converged_v2_packer.py:1190-1302`.
- The entire function body is: budget/timeout guards → read archive (fails per P0-3) → recompute SHA-256 of staged files → leak scan → receipt. Neither file imports or uses `torch`, `peft`, `transformers`, or any tokenizer/inference path. The `h200` stage-2 flavor at $5/h (`hf_jobs_staging_plan.json:46-79`) is priced for GPU work that never happens.
- **Fix:** implement a real LoRA/perplexity eval (with deps in the image) or move stage-2 to a CPU flavor and rename it honestly.

**P1-3 — `.slqw v5` archives cannot be consumed by the shipped runtime; README overclaims "runtime support across 10 families".**
- `sili_vertical/src/sili_vertical/slqw4_native_runtime.py:48` (imports `parse_slqw_header_py`, never used), `:2358` (reference decoder uses `parse_slqw4_header_py`, which requires `version==4`), `:463-465` (runtime requires `manifest["architecture"]`); `sili_vertical/src/sili_vertical/codecs_ref.py:884-893` (`write_slqw5_archive_py` manifest has no `architecture` key); `v5_hf_packer.py` `extra_manifest` carries only slug/base_model/sha/license.
- C11 `sv_slqw_open` accepts v5 headers (`slqw_mmap.c:196-228`), but the Python end-to-end path fails with `MANIFEST_SCHEMA`/`SLQW_BAD_VERSION` on every v5 archive. The A1–A4 kernels exist, but no v5 family runtime wiring does.
- **Fix:** either wire a v5 runtime path (family dispatch on `v5_ext`, architecture metadata in v5 manifests) or correct the README claim before publication.

**P1-4 — Aggregate budget cap is enforced against an underestimate: the +15 min `--timeout` margin is unpriced.**
- `track2b_v2/converged_v2_packer.py:1323` region & `v5_hf_packer.py:1305` region (`--timeout {hours*60+15}m`), cap checks at `converged_v2_packer.py:1373-1377` / `v5_hf_packer.py:1348`; plan JSON timeouts `105m/123m/87m/…` vs priced hours `1.5/1.8/1.2/…`.
- Worst case (every job runs to its timeout): 10 RTX stages × 0.25 h × $2.75 + 1 H200 × 0.25 h × $5 = **$8.125** over the $45.60 estimate → **$53.73 > FULL10 cap $46** (still under the $60 hard cap). The pre-launch cap check cannot see this.
- **Fix:** compute `est_cost` from the actual timeout value (hours + 0.25) and enforce the cap on that number.

**P1-5 — Codec selection silently falls back to FP32_RAW for 3-D MoE expert tensors; MXFP4/FP8 upstreams abort; budgets don't reflect either.**
- `sili_vertical/src/sili_vertical/v5_hf_packer.py:620-621`, `track2b_v2/converged_v2_packer.py:1047-1048` (`len(shape) != 2 → FP32_RAW`); dtype support only F32/F16/BF16 (`v5_hf_packer.py:602-612`, `converged_v2_packer.py:846-852`).
- Real MoE checkpoints commonly store stacked experts as `[E, 2I, H]` (3-D) → 32 bpw instead of the budgeted 1.5625–2.125 bpw (15–20× size/VRAM blowup, invalidating every `fits_8gb_vram` receipt for those models). `openai/gpt-oss-20b` ships MXFP4-packed weights → `ST_UNSUPPORTED_DTYPE` on the first tensor; FP8 checkpoints likewise. Shard handling is a bare `*.safetensors` glob with no `index.json` weight-map validation (`v5_hf_packer.py:982`, `converged_v2_packer.py:1034`).
- **Fix:** split 3-D expert tensors per-expert before codec selection; add MXFP4/FP8 decode or mark those targets blocked in the registry; validate the shard index.

**P1-6 — track2b NVFP4 "reference" uses a linear scale encoding incompatible with the production uE5M3 format; the k_bias oracle doesn't test the real codec.**
- `track2b_v2/converged_v2_packer.py:453-454, 468` (`sc_u8 = round(scale*32)`, `eff_scale = sc_u8/32.0`) vs `sili_vertical/csrc/quant_kernels.c:80-90` and `codecs_ref.py:270-281` (uE5M3 exponential LUT, code 255 = NaN).
- Bytes from `nvfp4_pack_ref` decode to entirely different values under `sv_nvfp4_gqa_v5_decode_*` (linear range 0.03–7.94 vs uE5M3 up to 57344). `verify_kbias_separation_oracle` (used for the 7.23× ratio in `selftest_receipt.json`) therefore validates a format that production never reads.
- **Fix:** reuse `codecs_ref.nvfp4_pack_py`/`U_E5M3_LUT` nearest-scale encoding in the oracle.

### P2 — Hardening / hygiene

**P2-1 — `SV_ATTN_MASK_VALID = 0x3F` accepts undefined bit 5.** `sili_vertical/csrc/sili_vertical.h:44-49` (only bits 0–4 defined), `slqw_mmap.c:218-220`, `codecs_ref.py:52-57,832`. A v5 header with `attn_mask=0x20` passes every parser. Fix: `VALID=0x1F` or define bit 5.

**P2-2 — Cross-packer routing-metadata divergence for Muse-Glimmer.** `v5_hf_packer.py:716` sets `ATTN_MASK_NOPE`; `converged_v2_packer.py:275-280` never sets bit 4, and hardcodes `n_ssm_layers` (23/48/30) at `:281-283` instead of using spec fields. Same model → different header depending on codepath. Fix: one shared mask/metadata builder.

**P2-3 — A3 ring-buffer aliasing unvalidated; Python A3 bounds looser than C/CUDA.** `seq_len > kv_ring_cap` silently wraps and double-counts stale tokens in all three impls (`quant_kernels.c:1727-1729`, `quant_kernels.cu:2946-2948`, `codecs_ref.py:1101`); no error, undocumented contract. Python also lacks the `hd ≤ 1024` bound enforced at `quant_kernels.c:1677` / `quant_kernels.cu:3263`. Fix: reject `seq_len > cap` when `cap > 0` (or document), align bounds.

**P2-4 — Unchecked `malloc` size overflow in A4 CPU GEMV/GEMM.** `quant_kernels.c:1949` (`malloc(K*sizeof(float))`), `:1971` (`B*K` checked but `×sizeof(float)` not), `:2064`. CUDA wrappers enforce i32 bounds (`:3305-3310, 3342-3347`); CPU gemv does not. Fix: `K ≤ SIZE_MAX/4`-style guards.

**P2-5 — License notice-presence gate hardcoded `True` in live paths.** `v5_hf_packer.py:1301` (and the analogous `run_live_pack` call), `converged_v2_packer.py:1014` — `validate_license_inheritance(..., True)` runs before the NOTICE file is written (`:1106-1111`); the `has_notice_file` gate is only exercised by R5-20 with `False`. Fix: pass the actual post-write existence check.

**P2-6 — A2 overflow mid-update leaves inconsistent partial state; output overflow unchecked.** CPU returns `-18` after earlier writes (`quant_kernels.c:1652`); CUDA `continue`s past the overflowing element while other elements are already mutated (`quant_kernels.cu:2865-2868`); `acc`/`out` can become `Inf` with `SV_OK` in both. Trigger: finite inputs like `state=3e38, dt*b*x=3e38`. Fix: magnitude pre-check or rollback; check `acc` finiteness.

**P2-7 — Self-test receipt cross-parse claim not reproducible in this snapshot.** `selftest_receipt.json:636` asserts `sili_vertical_v4_cross_parse_ok: true`, but the cross-parse path `converged_v2_packer.py:1581` (`_THIS_DIR.parent.parent/"repos"/"sili-vertical"/"src"`) does not exist in this layout (sibling `sili_vertical/`), where the check silently skips and reports `false`. The receipt was generated in a different workspace. Fix: configurable path + fail loudly when a claimed cross-parse is skipped.

---

## 4. Verified Clean Surfaces

- **Container format & parsing:** wire offsets 0..163 / v5 routing 164..195 / zero 196..255, v4 strict-zero 164..255 preserved (`slqw_mmap.c:145-232`); overflow-safe bounds, `pad < 64`, `payload_end == file_size` (`:234-260`); zero padding + manifest CRC-32 + TOCTOU `fstat` re-verify (`:311-345`); `O_NOFOLLOW` ancestor walk (`:101-141`); bounded `sv_slqw_slice_ptr` (`:378-386`). Packed Python struct `"<21I4Q4I32s8I60s"` = 256 B (`codecs_ref.py:60`) agrees with C wire reads and track2b's writer; ctypes `SvSlqwHeader`/`SvSlqwMmap` (`native_bridge.py:63-110`) match C natural alignment (both pad at offset 84), so ABI is consistent.
- **A1:** formulas and guard order identical across C (`quant_kernels.c:1517-1593`), CUDA (`:2727-2786`), Python (`codecs_ref.py:957-1010`): `gelu_pytorch_tanh`, ReLU², bias→clamp→±60-sigmoid clamped SwiGLU, `cap*tanh(x/cap)`; `cap/limit ≤ 0`/NaN → `-1`, NaN input → `-18`, `n==0` → `-1`; elementwise ops alias-safe; CUDA grid/index math bounded (`n ≤ INT_MAX*256`, `:3107` etc.).
- **A3 softmax/sink:** sink correctly enters both maximum-shift and denominator in C online (`:1716-1762`), CUDA online (`:2934-3010`), and Python offline (`codecs_ref.py:1108-1121`); `k_eq_v` pointer/scale reuse correct; uE5M3 `0xFF` → `-17` on **both** K and V scales in all impls; NoPE `rot_dim==0` is a true zero-op (`quant_kernels.c:1344`, `quant_kernels.cu:2444`), odd/oversized `rot_dim` rejected; `attn_scale ≤ 0`/NaN rejected.
- **A4:** 64-pt D4∪D4* and 256-pt D4_SHIFT256 codebooks constructed in identical order in C (`:43-143`), CUDA (`:78-172`), Python (`codecs_ref.py:228-262`) — counts verified combinatorially (32+8+24=64; 32 patterns×8 signs=256); 6-bit cross-byte packing/unpacking round-trips exactly (`:1843-1852`/`:1875-1884`); 25 B/128 = 1.5625 bpw, 33 B/128 = 2.0625 bpw; "H128" is consistently block-diagonal H64⊕H64 (1/√64 per block) in all three impls; `0x7F/0xFF` scale rejection and non-finite input rejection present in pack/dequant/gemv on CPU, CUDA, Python; `cols % 128` enforced.
- **CUDA concurrency hygiene:** every flag-using wrapper holds `g_cuda_err_mu` across reset→launch→`cudaMemcpyFromSymbolAsync`→`cudaStreamSynchronize` (`:3109-3367`); documented lock order err→init respected (`:43-45`); A3/A4 kernels launch fixed 128 threads with all lanes reaching every `__shfl_down_sync(0xFFFFFFFF…)` and no early return before the last `__syncthreads`; A2 `__ballot_sync` masks are warp-uniform; per-device LUT upload cache with reset invalidation (`:212-223, 232-247`).
- **Build:** ASan+UBSan halt-on-error `test-cpu`; `sass-audit` fails closed on missing `nvcc`/`cuobjdump` and on LDL/STL; `clean` removes only enumerated build artifacts (`Makefile:39-65`).
- **Budgets/gates arithmetic:** Fraction-exact codec rates match byte strides; full-10 $45.60 ≤ $46 and core-7 $35.975 ≤ $36 as estimated; gated/custom-license, license-relabel, and all 6 banned operators fail closed in both codepaths (29 R5 controls, `converged_v2_packer.py:1509-1651`); `HF_TOKEN` passed name-only via `--secrets HF_TOKEN` (no literal anywhere); model cards carry the verbatim NVML energy disclaimer and upstream license link; leak scanner covers internal IDs, host paths, and token patterns; C test suite exercises v5 header negative controls and A1–A4 guards (`test_sili_vertical.c:525-678`).

**Bottom line:** the kernel/format layer is largely sound (one real CUDA fail-closed defect, P1-1), but the remote-launch layer is not spend-ready: as generated, every paid job either fails instantly (P0-1), loses its output (P0-2), cannot read real checkpoints (P0-3), cannot finish in its timeout (P0-4), or can leak untracked paid compute on launcher failure (P0-5). Do not authorize spend until all P0 and P1 items are fixed and re-verified end-to-end with a real `hf jobs` dry-run and a small paid canary.

---

## Panel B — `vibe` CLI (`mistral-large-4-0`)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--enabled-tools read_file --max-turns 48 --time-limit 360 --thinking low --output json`, `route=PASS h4=PASS`)
- **Telemetry:** `rc=0`, `elapsed=109.3s`, `8` harness turns, `33` read-only tool calls (`33` `file_system.read_file`, `0` bash/write), `log=483,701 B`, `homing=ORBITING p_fail=0.18`
- **Raw Verdict:** **`BLOCK_SPEND`** (`P0: 4 | P1: 2 | P2: 3`)

# Adversarial Pre-Spend Audit — Final Report

**Verdict: `BLOCK_SPEND`**

**Severity Counts: `P0: 4 | P1: 2 | P2: 3`**

---

## P0 — Blockers (live spend would fail or run away)

**P0-1 — Remote container does not contain the packer script/package.**
`build_hf_job_command` (sili_vertical/src/sili_vertical/v5_hf_packer.py:1290–1320) and `generate_hf_jobs_commands` (track2b_v2/converged_v2_packer.py:1290–1330), and every entry of track2b_v2/hf_jobs_staging_plan.json (e.g. lines 17–42), launch `python3 -I -B -m sili_vertical.v5_hf_packer` / `python3 -I -B converged_v2_packer.py` inside `pytorch/pytorch:2.6.0-cuda12.6-cudnn9-runtime` with the **only** volume being `-v hf://models/<repo>:/models/src:ro`. The stock PyTorch image contains neither the `sili_vertical` package nor `converged_v2_packer.py`/`converged_v2_registry.py`; there is no pip install, git clone, or code upload in any command. Every paid job dies at container start with "No module named …" after spend accrues. *Fix: bake a custom image containing the package, or add `-v hf://datasets/<ns>/sili-v5-code:/code` plus a working-dir/CD, before any live launch.*

**P0-2 — No artifact upload before ephemeral container termination.**
`run_live_pack` in both packers writes only to local `/outputs/<slug>/` (v5_hf_packer.py:991 `out_dir_resolved.mkdir(...)`; artifact writes at 1058–1105; converged_v2_packer.py ~1040–1110). No `HfApi`/`hf upload`/`huggingface_hub` call exists anywhere in the read code. HF Jobs `/outputs` is ephemeral, so the `.slqw` archive, SHA256SUMS, and receipt are destroyed at job end — while `render_hf_model_card` (v5_hf_packer.py:760–800) instructs users to `hf download ahrazzle/<repo>`, which is never populated. *Fix: add an authenticated `upload_folder` step before teardown.*

**P0-3 — Cancel-on-error teardown cannot work: no `--detach`, 60 s subprocess timeout, job ID parsed only from captured output.**
`launch_hf_jobs_batch` (v5_hf_packer.py:1355–1395; converged_v2_packer.py:1381–1420): commands contain no `--detach`, so `hf jobs run` blocks until job completion (75–123 min), but `_default_runner` uses `subprocess.run(..., timeout=60)` (v5_hf_packer.py:1357–1359). The `TimeoutExpired` fires before the job-ID regex (line 1375) ever sees output, `active_job_ids` stays empty, and the `finally` cancel loop (lines 1391–1395) cancels nothing — the remote job runs to its full `--timeout` untracked. *Fix: add `--detach`, parse the job ID immediately, and raise the runner timeout above the job timeout.*

**P0-4 — Pure-Python pack cannot finish inside the staged `--timeout`, and shard reader caps reject real checkpoints.**
Timeouts are 75–123 min (hf_jobs_staging_plan.json), but `run_live_pack` quantizes in pure Python: `_pack_d4_group` does a 64/128-point FWHT plus a 64- or 256-entry nearest-codebook scan per 4-vector in interpreted loops (converged_v2_packer.py:790–830) over 14B–57B parameters. Additionally `_read_safetensors_file_stdlib` reads each shard whole with a 512 MiB cap (v5_hf_packer.py:505 `_safe_read_regular_bytes(st_path)` default `max_bytes=512*MIB`), so real multi-GB BF16 shards (e.g. Qwen4-35B-A3B) are rejected with `FILE_TOO_LARGE` before packing starts. *Fix: stream shards in bounded slices and use a compiled/vectorized quantizer, or raise timeouts and shard caps deliberately with budget re-check.*

## P1 — High

**P1-1 — Stage-2 always fails on real archives (512 MiB read cap).** `run_live_eval_lora` reads the archive via `_safe_open_read_bytes(archive_path, max_bytes=512 * MIB)` (converged_v2_packer.py stage-2) / `_safe_read_regular_bytes(archive_path)` (v5_hf_packer.py:1183), but real `.slqw` archives are multi-GB (README cites a 14.67 GiB v4 archive). Stage-2 verification of any real artifact aborts `FILE_TOO_LARGE`. *Fix: stream-verify with bounded reads like the C mmap reader.*

**P1-2 — Staging plan hard-bakes `--dry-run` into commands that also pass `--confirm-paid-run`.** Every `stage1_cmd`/`stage2_cmd` in hf_jobs_staging_plan.json (lines 8, 37, …) contains both `"--dry-run"` and the inner `"--live-pack", "--confirm-paid-run"`. Executed verbatim: $0 spend but zero work; with `--dry-run` stripped: P0-1..P0-4 apply. The plan is not executable as written. *Fix: regenerate the plan with `--dry-run` only in the plan path, and gate the live path on P0 fixes.*

## P2 — Medium/Low

**P2-1 — A2 CUDA kernel: divergent early-return before full-mask ballot.** In `k_mamba2_recurrent_step` (quant_kernels.cu:2793–2830), `if (d >= D) return;` precedes `__ballot_sync(0xFFFFFFFFU, ...)` and the `__shfl_down_sync(0xFFFFFFFFU, ...)` reduction; when `D % 4 != 0` some warps have exited, making the full-mask sync undefined. *Fix: clamp instead of return, or use `__activemask()`/cooperative guard.*

**P2-2 — A2 CPU: partial state mutation on mid-loop overflow.** sv_mamba2_recurrent_step_cpu (quant_kernels.c:1609–1615) writes `sr[n] = ns` row-by-row and returns `SV_ERR_NAN_INPUT` on a later non-finite `ns`, leaving `state` partially updated. *Fix: compute into a temp row, commit only after validation, or document the partial-mutation contract.*

**P2-3 — `--live-eval-lora` performs no LoRA evaluation.** `run_live_eval_lora` (v5_hf_packer.py:1150–1230) only re-hashes the archive and SHA256SUMS; no LoRA load, eval, or metric exists despite the flag name and the stage-2 h200 budget ($6.00 for Qwen4). *Fix: rename to `--verify-archive` or implement the eval it charges for.*

---

## Verified Clean Surfaces

- **`.slqw v5` header layout**: v5 routing fields at bytes 164–195 + strict zeros 196–255, v4 strict zeros 164–255, `SV_ATTN_MASK_VALID=0x3F`, family 1–9 / ssm 0–2 / act 1–4 enum validation — consistent across `csrc/slqw_mmap.c:172–210`, `codecs_ref.py` `parse_slqw_header_py` (~line 816–850), and `write_slqw5_archive_py`; ctypes `SvSlqwHeader` (native_bridge.py:29–68) is byte-parity with the C struct.
- **mmap reader**: O_NOFOLLOW ancestor walk, pre/post fstat TOCTOU guard, overflow-safe `u64_range_valid` bounds, CRC-32, 32 GiB file cap (slqw_mmap.c).
- **A1 kernels** (C11 quant_kernels.c:1519–1580, CUDA 2728–2780, Python refs): correct formulas, `-18` on non-finite, `-1` on `cap<=0`/`limit<=0`, `n==0` rejected.
- **A3 CPU/CUDA decode**: ring-buffer wraparound, `k_eq_v`, sink-seeded online softmax, uE5M3 `0xFF` → `-17`, GQA `q_per_kv` mapping, smem sized `2*hd*4` B within limits for hd ≤ 1024.
- **A4 codecs**: 25 B/128 (6-bit packing) and 33 B/128 layouts verified identical across C pack/dequant/GEMV, CUDA kernels, and Python refs; `(sc & 0x7F) == 0x7F` → `-17` everywhere.
- **Spend guards**: 6/6 banned operators enforced in `validate_no_banned_operators` (codecs_ref.py:69–76) and called on every live path; license inheritance fail-closed incl. openmdw-1.1 and gated block; exact Fraction budget math totals $45.60 ≤ $46/$60 caps (hf_jobs_staging_plan.json cost_summary); `--dry-run` default with `--confirm-paid-run` + `HF_JOB_ID` guard; hygiene/leak regex scan before SHA256SUMS sealing; atomic O_EXCL writes with partial-archive teardown.
- **Makefile**: `sass-audit` fails closed when nvcc/cuobjdump missing; `clean` only removes build artifacts.

**Bottom line:** the kernel/format layer is in good shape, but the launch path is not spend-safe — jobs would start in a container missing their own entrypoint, produce no uploaded artifacts, and cannot be cancelled on failure. Do not authorize live spend until P0-1 through P0-4 are fixed and re-audited.
