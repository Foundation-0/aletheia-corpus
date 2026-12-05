# Blinded External Auditor Critiques — Track 2B `.slqw v5` + `A1..A4` + HF Jobs Runner (R2 Delta)

- **Date (UTC):** `2026-12-05`
- **Protocol:** `SOP-11` / `profiles/council-router.md` / `H4` Strict Zero-Claude / Pareto Tier-P1 Panel (`0` Claude models, `0` Gemini external auditors, `0` `opencode-go`/`grok`, `$0.00` pre-spend audit only)
- **Blinded Prompt Verification:** `BLINDNESS_SCAN_PASS` (`0` model/vendor/tier/CLI/host/user tokens across both prompt files: `PROMPT_PANEL_A.md` `13,033 B`, `PROMPT_PANEL_B.md` `12,949 B`)
- **Target Snapshot:** `Moissanite-Labs/sili-vertical` `feat/track2b-v5-adapters @ 9772c2666c159eb4686de00bfd1ab675a07bede6` (archived read-only via `git archive`; `repos/sili-vertical` untouched on `main @ d092a47bb4f4dd3ab76f980815afc452d8e2fa96`) + `$HOME/Projects/expedition/scratch/track2b_v2/` (`chmod -R a-w`, deleted post-verdict `SNAP_GONE=1`)
- **Panel A Provenance Note:** Initial `hermes` attempt with unprefixed `deepseek-v4.1-flash-1017` failed fast (`rc=1`, `2.8s`, HTTP 404); intermediate `commandcode` `deepseek-v4.1-flash` attempt timed out (`rc=124`, `660.0s`, `5.10 MB` thinking log with no final message); successful Panel A run completed cleanly via `hermes` `deepseek/deepseek-v4.1-flash-1017` (`rc=0`, `238.4s`, off-peak Saturday UTC).

---

## Panel A — `hermes` CLI (`deepseek/deepseek-v4.1-flash-1017`, Tier-P1 Eastern, Off-Peak)

- **Invocation:** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 480` (`hermes chat --query-file ... --oneshot -Q --max-turns 48 --run-budget 480 --in <ro_snap> -m deepseek/deepseek-v4.1-flash-1017`, `route=PASS h4=PASS`, RO snapshot `chmod -R a-w`)
- **Telemetry:** `rc=0`, `elapsed=238.4s`, `log=22,479 B`, `homing=UNCERTAIN p_fail=0.33`
- **Raw Verdict:** **`BLOCK_SPEND`** (`P0: 2 | P1: 6 | P2: 8`)

## ADVERSARIAL PRE-SPEND AUDIT — ROUND 2 DELTA

### 1. Verdict

BLOCK_SPEND

Both P0 classes below are on the *live* path only (they are invisible to the R5/selftest suite because every test injects a local `model_dir` of real regular files and a mock Hub client).

### 2. Severity Counts

P0: 2 | P1: 6 | P2: 8

---

### 3. Findings

#### P0-1 — Every Hub-fetched shard/config is rejected by the packer's own `O_NOFOLLOW` guard (`SAFE_OPEN_SYMLINK`)

.envidence:
  sili_vertical/src/sili_vertical/v5_hf_packer.py:2346, 2350, 2419
  sili_vertical/src/sili_vertical/v5_hf_packer.py:1073, 1082-1084
  track2b_v2/converged_v2_packer.py:1978, 1981, 2033

Mechanics:
  - `run_live_pack` with `model_dir=None` (the only mode any generated job uses —
    `build_hf_job_command`, v5:3216-3240, never emits `--model-dir`; plan JSON
    `track2b_v2/hf_jobs_staging_plan.json:147-159` confirms) resolves inputs with
    `Path(hf_hub_download(repo_id=..., revision=eff_rev, filename=...))`.
  - `hf_hub_download` without `local_dir` returns
    `$HF_HOME/hub/models--<repo>/snapshots/<sha>/<file>`. On the default Linux cache
    layout that leaf is a **symlink** into `../../blobs/<etag>`.
  - That path is fed to `_safe_read_regular_bytes` (config, index) and to
    `_iter_safetensors_streaming` (shards), which call `_safe_open_regular_fd`.
    At v5:1073 the leaf is opened `os.open(parts[-1], flags_leaf, dir_fd=dirfd)` with
    `flags_leaf` containing `O_NOFOLLOW` (v5:1066); ELOOP is caught at v5:1082-1084 and
    re-raised as `SAFE_OPEN_SYMLINK`.
  - Result: the job dies at the *first* `config.json` read, seconds after the container
    starts — deterministic, before any artifact exists. Identical code path in
    `converged_v2_packer.py` (`_safe_open_read_bytes` → same helper).
  - The unit tests exercise `run_live_pack` only with `model_dir=mock_src` (tests:1924-1932,
    1943-1955), so this is never covered.

Minimal fix: either
  (a) `hf_hub_download(..., local_dir=out_dir/"src")` so files are materialized as regular
      files, or
  (b) `p = Path(hf_hub_download(...)).resolve(strict=True)` before handing it to
      `_safe_open_regular_fd` (resolve follows the blob symlink; the resulting blob is a
      regular file and still passes `S_ISREG`),
  and add a test that feeds a symlinked path to `_iter_safetensors_streaming`.

#### P0-2 — Stage-2 deletes the staging repo on *failure*, destroying the only durable copy of the paid Stage-1 artifact

Evidence:
  sili_vertical/src/sili_vertical/v5_hf_packer.py:3116-3122 (finally block)
  sili_vertical/src/sili_vertical/v5_hf_packer.py:2596-2616 (Stage-1 upload is the only durable copy)
  track2b_v2/converged_v2_packer.py:2491-2497

Mechanics:
  - Stage-1 writes into `/outputs/<slug>` inside the ephemeral job container and then
    uploads to `<ns>/<slug>-staging` (v5:2602-2616). When the job exits, `/outputs` is gone;
    the staging repo is the only surviving artifact.
  - `run_live_eval_lora`'s `finally` runs
    `if cleanup_staging_repo and staging_repo and (stage_failed or (target_repo and target_repo != staging_repo)): delete_repo(...)`.
    Because the generated Stage-2 command always passes `--target-repo ... --cleanup-staging-repo`
    (v5:3240; plan JSON:192-194), **any** exception after that point — SHA256SUMS mismatch
    (v5:3025), family mismatch (v5:3013), an OOM in `_dequant_slqw_entry_from_fd`, a
    `--timeout 72m` expiry — deletes a 8-16 GiB pack that cost $4-11 to produce, and the
    local launcher has no retry and no repo id in its receipt to recover from.
  - Note `stage_failed` is still `True` at that point (it is only cleared at v5:3095, after
    the target upload), so the failure branch is exactly "delete on abort".

Minimal fix: only delete when `not stage_failed and hub_upload_info["uploaded"] and upload_dest != staging_repo`.
On failure, keep the repo and surface `staging_repo` + `commit_sha` in the receipt so a
re-run can skip Stage-1.

---

#### P1-1 — Stage-2 "held-out NLL / perplexity" is a synthetic single-linear-layer proxy, not a language-model evaluation

Evidence:
  sili_vertical/src/sili_vertical/v5_hf_packer.py:2693-2698, 2725-2739, 2775-2793, 2917-2927
  track2b_v2/converged_v2_packer.py:2215, 2223-2245, 2272-2282, 2348-2353
  sili_vertical/README.md:43, v5_hf_packer.py:29-30

Mechanics:
  - Inputs are `torch.randn((32, k_eff))` etc. (v5:2775-2777). There is no tokenizer, no
    embedding, no transformer forward, no tokens. "Classes" are the rows of one weight matrix,
    so `exp(CE)` is `exp(CE over ≤256 output rows)`, not a token perplexity.
  - The teacher is **not** the upstream checkpoint: `model_dir` is `None` in every HF job,
    so `teacher_map` is empty and `w_t = [v + rng_t.gauss(0.0, 0.03) for v in w_q]`
    (v5:2736-2738) — i.e. teacher = the quantized weight plus noise. The "LoRA recovery"
    is therefore guaranteed to improve the metric by construction (which is exactly what the
    test asserts at tests:1936).
  - These numbers are emitted under `teacher_eval_nll/teacher_eval_ppl/zeroshot_quant_eval_ppl/
    final_eval_ppl/kept_by_val_gate` (v5:2918-2927) and a `status: "PASS"` receipt
    (`live_eval_lora_receipt.v2`), and the README claims "Stage-2 GPU LoRA recovery +
    held-out NLL evaluation".
  - Scaling: each target is clipped to 256x256 *after* building the full `torch.tensor` from a
    full Python list (v5:2771), so cost is bounded but the reported metric has no relation to
    model quality.

Minimal fix: rename the receipt surface to what it is (`linear_recovery_proxy_ce`,
`proxy_backend`, `proxy_targets`) and drop `ppl`; or implement a real eval (download the pinned
source weights + tokenizer, run N held-out token windows through the model, report token NLL),
and gate that behind a separate, explicitly priced stage.

#### P1-2 — 2-D blockwise `F8_E4M3` + `*_scale_inv` crashes (torch) / is rejected (stdlib)

Evidence:
  sili_vertical/src/sili_vertical/v5_hf_packer.py:1662-1674 (`val = val * sc_f`)
  sili_vertical/src/sili_vertical/v5_hf_packer.py:1884-1889 (`require(len(sc_vals) == 1)`)
  track2b_v2/converged_v2_packer.py:1506-1513, 1737

Mechanics: only a 0-D scalar `scale_inv` is handled (`sc_f.reshape(())`). A DeepSeek-style
blockwise checkpoint stores `scale_inv` of shape `[out/128, in/128]`; `val * sc_f` with
`val` `[out,in]` raises an unhandled `RuntimeError: shape mismatch` (not a `SiliVerticalError`),
killing the job after the shard download; the stdlib branch fails closed on the same input.
`_iter_safetensors_streaming` also propagates the same `sc_t` to per-expert slices
(v5:1740) without block expansion.

Minimal fix: if `sc_f.numel() != 1`, require `val.shape[0] % sc_f.shape[0] == 0` and
`val.shape[1] % sc_f.shape[1] == 0`, then `repeat_interleave` the scale to `[out,in]`
(or reject with `FP8_BLOCKWISE_UNSUPPORTED` before the shard loop, not mid-pack).

#### P1-3 — NVFP4 global scale (`*_scale_2` / weight_scale_2) is silently ignored

Evidence:
  sili_vertical/src/sili_vertical/v5_hf_packer.py:1707-1711 (`outer_d = ... else 1.0`)
  track2b_v2/converged_v2_packer.py:1565-1568

Mechanics: dequant applies `sc = FP8_E4M3(scale) / outer_denom` only. ModelOpt-style NVFP4
checkpoints carry the per-tensor global scale in `weight_scale_2` (F32) rather than
`weight_outer_scale_denominator`; that tensor is then treated as an ordinary tensor (it is not
in `consumed_aux`) and the weights are dequantized with `outer_d = 1.0` — a silent global
scaling error that survives every CRC/SHA check and is only detectable by comparing logits.

Minimal fix: extend the aux detection to `{name}_scale_2` / `{name}_weight_scale_2` and
multiply (or divide) by it; fail closed with `NVFP4_MISSING_GLOBAL_SCALE` if a U8+F8 pair has
a `*_scale_2`-like companion you cannot interpret.

#### P1-4 — No assertion that packing actually ran on the GPU; silent CPU degradation into a billed timeout

Evidence:
  sili_vertical/src/sili_vertical/v5_hf_packer.py:2433-2435, 1385
  track2b_v2/converged_v2_packer.py:2044-2046

Mechanics: `pack_tensor_vectorized_torch` picks `"cuda" if torch.cuda.is_available() else "cpu"`
and `run_live_pack` only *records* `quant_backend` in the receipt. If the container resolves a
CPU-only torch wheel (or the driver is absent), a 35B pack silently runs the pure-vectorized CPU
path against a `--timeout 90m` hard cap: the job burns the full 90 minutes, then the server
kills it with zero artifacts and zero diagnostics (`quant_backend` is never returned because
the receipt is written at the end).

Minimal fix: after the first tensor, `require(quant_backend == "torch_cuda" or not is_hf_job,
"PACK_CPU_FALLBACK_BLOCKED", ...)` and assert `torch.cuda.get_device_capability()[0] >= 8`
before opening the payload fd.

#### P1-5 — E8 path is FP64 with a 14-iteration refinement per chunk; the ">100M weights/s" claim and the 90-minute cap have no margin

Evidence:
  sili_vertical/src/sili_vertical/v5_hf_packer.py:1367 (claim), 1392 (`w_dt = torch.float64` for E8), 1470-1490
  track2b_v2/converged_v2_packer.py:1340, 1399-1419
  cost/timeout: v5_hf_packer.py:942-961; plan JSON:137-139 (`--timeout 90m` for the 35B pack)

Mechanics: `w_dt` is `float64` for `E8_H64`, and whenever any group is out of lattice the whole
chunk re-runs `_decode_e8_torch` 16 times (1 + 14 binary-search steps + the verification call).
On `rtx-pro-6000` FP64 runs at ~1/64 of FP32. Qwen4-35B assigns `E8_H64` to the sensitive
(≈1.8B) and LM-head (≈0.5B) buckets, so ~2.3B weights go through the FP64 path; the docstring's
">100M weights/s" would require ~42 TFLOP/s of FP64 for that path alone. This is not a
correctness bug, but the priced 90-minute ceiling is the only thing standing between a slow
job and a full-price timeout with no output.

Minimal fix: keep FP64 only for the parity oracle; run the GPU path in FP32 with an explicit
ε-parity test (`max|Δdequant| <= 1e-6`) instead of byte equality, and/or re-price Stage-1
with measured throughput.

#### P1-6 — The live guard depends on `HF_JOB_ID` with no fallback

Evidence:
  sili_vertical/src/sili_vertical/v5_hf_packer.py:2302-2307, 2966-2971
  track2b_v2/converged_v2_packer.py:1949-1951, 2378-2380

Mechanics: `require(confirm_paid_run and bool(job_id), "LIVE_SPEND_GUARD_BLOCKED", ...)` where
`job_id = os.environ["HF_JOB_ID"]`. Nothing in the repo sets or documents this variable and
there is no fallback to `JOB_ID` / `HF_JOB_*`. If the container exports a different name, every
detached job exits immediately after container start (fully billed at minimum granularity) and
the launcher reports `state: FAILED` with an error that looks like a misconfiguration rather
than a platform-contract mismatch. Tests only pass it synthetically (`env={"HF_JOB_ID": ...}`,
tests:1929).

Minimal fix: accept a set of aliases (`HF_JOB_ID`, `JOB_ID`, `HF_JOB_NAME`) or derive "am I in
a job" from a positively-verified signal, and add one real dry-run assertion against the
installed `huggingface_hub` job runtime contract.

---

#### P2 findings

P2-1 Relative script path in the generated converged commands.
  track2b_v2/hf_jobs_staging_plan.json:147,179 → `"converged_v2_packer.py"` (bare filename).
  `generate_hf_jobs_commands` (converged:2558) defaults to that string, so the command only
  resolves when the launcher's CWD is `track2b_v2/`. `launch_hf_jobs_batch` overrides with an
  absolute path (converged:2621), the plan generator does not. Fix: default to
  `str(Path(__file__).resolve())`.

P2-2 `write_slqw_v4_or_v5` builds the entire archive in one `bytes`.
  converged:533 `blob = hdr + manifest_raw + pad + payload` then `_safe_atomic_write_bytes`
  copies it again → ≥2× archive size in RAM. Not on the live path (which uses the streaming
  variant), but any caller that switches to it on a 15.7 GiB pack will OOM.

P2-3 A3 CPU mutates `out` before all validation completes.
  quant_kernels.c:1748 zeroes `op`, then returns `-18` mid-loop at :1784/:1787/:1796, leaving
  earlier heads fully written and the current head partially accumulated. Same pattern in the
  A4 GEMV (`y[r]` written, then `return SV_ERR_NAN_SCALE` at :1981). Harmless while callers
  discard the buffer on `rc != SV_OK`, but contradicts the "fail-closed" wording used for A2.
  Fix: validate all scale bytes in a pre-pass, or document "output undefined on error".

P2-4 CUDA error priority is first-writer-wins, not severity-ordered.
  quant_kernels.cu:2984, 3023 (`atomicCAS(&g_dev_err_flag, 0, SV_ERR_NAN_SCALE)`) and :2937
  (`... SV_ERR_NAN_INPUT`) race: a `-17` seen first masks a later `-18`, unlike the A2 path
  which deliberately gives `-18` priority. Fix: `atomicOr` on bit flags and decode with the
  same precedence as A2.

P2-5 MXFP8 vectorizer drops the sign of negative zero.
  v5:1432-1436 sets the sign bit only when `mag_idx > 0`; scalar `_pack_mxfp8_g32_py`
  (v5:1947-1950) writes `0x80` for any `scaled < 0`, including `-0.0`. Dequantized value is
  identical, but byte-level "bit-exact across all 5 codecs" (tests:2281) holds only for the
  fixed seed and would break on data containing negative zeros.

P2-6 `moe_intermediate_size` defaults to 0, not the spec.
  v5:1237 `int(_pick("moe_intermediate_size", 0))` → for checkpoints whose MoE width lives
  under `intermediate_size` (gpt-oss family) the v5 header carries 0, so any runtime sizing
  from the header (not the manifest) breaks. Use `spec.moe_intermediate_size` as the default.

P2-7 `parse_hf_job_stage` regex fallback can mis-detect terminal state.
  v5:3187 / converged:2553 search the whole stdout+stderr for
  `COMPLETED|RUNNING|...|ERROR` when the JSON lacks `status.stage`; a log line containing
  "error" makes the poller declare `ERROR` and cancel a healthy job. Restrict the fallback to
  a `status`-keyed line or require `--format json` shape.

P2-8 Budget headroom is 2.5 cents on Core-8F.
  `CORE8F_BUDGET_CAP_USD = 36` (v5:583) vs Σ core = $35.975 (7 core specs: 10.125+4.95+4.40
  +3.30+3.85+4.40+4.95). Any rounding change flips `launch_hf_jobs_batch` to
  `BUDGET_CAP_EXCEEDED`. Fail-closed, so no spend risk — but "Core-8F ≤ $36" is true only by
  $0.025, and the tier is 7 specs / 8 *families*; the label invites misreading.

---

### 4. R1 Closure Matrix

  Area                          Status    Basis
  HF CLI / UV                   PARTIAL   Command shape, `--` separator, `--secrets ***
                                          `--detach --format json`, per-flavor `--timeout` are
                                          correct (v5:3216-3240; plan JSON:130-195). Scripts are
                                          self-contained PEP 723 with inline fallbacks
                                          (converged:77-179; v5:107-567), so sibling imports are
                                          not required. Still open: `HF_JOB_ID` contract (P1-6),
                                          relative script path (P2-1), `/outputs` writability
                                          assumed, no `--mount`.
  Hub staging / cleanup         PARTIAL   Real private `create_repo(..., private=True)` +
                                          `upload_folder` (v5:2600-2616), `snapshot_download` +
                                          full SHA256SUMS re-verify (v5:2994-3027), staging delete
                                          implemented (v5:3116-3122) — but deletes the only copy on
                                          failure (P0-2), and Stage-1 cannot read its own Hub
                                          inputs (P0-1).
  Streaming O(1) RAM            PARTIAL   Shard-by-shard, per-expert 3-D/4-D slicing, disk payload,
                                          streaming assembly/hash/verify (v5:2386-2504). Open:
                                          Stage-2 dequantizes full matrices into Python lists
                                          (v5:2728-2739, 2771-2772) and `write_slqw_v4_or_v5`
                                          whole-blob path (P2-2).
  Vectorized quantizer          PARTIAL   Deterministic codebook/scale search matches the scalar
                                          order (strict `<` on ties, `_nearest_lut_idx` parity),
                                          chunked device placement implemented. Open: no CUDA
                                          assertion (P1-4), FP64 E8 throughput (P1-5), FP32-vs-FP64
                                          FWHT means byte equality with C11 is data-dependent,
                                          MXFP8 negative-zero (P2-5).
  Timeout-inclusive caps        CLOSED    `spec_stage_exact_cost_usd` prices *ceil-to-minute*
                                          `--timeout` for both stages (v5:942-969), enforced at
                                          pack (v5:2326-2337), batch (v5:3270-3280) and per-poll
                                          (v5:3321-3323). $35.975 ≤ 36, $45.61 ≤ 46 ≤ 60.
  Upstream formats / 3-D MoE /
  dedup / SHAs                  PARTIAL   F32/F16/BF16/I64, MXFP4 4-D `[E,M,nb,16]`, NVFP4 3-D,
                                          per-expert naming, `index.json` dedup, `consolidated*`
                                          and `mtp.safetensors` exclusion, 40-char regex + exact
                                          `revision=` download all correct. Open: blockwise FP8
                                          (P1-2), NVFP4 global scale (P1-3).
  Stage-2 LoRA + NLL            OPEN      Synthetic surrogate, noise teacher, `ppl` naming (P1-1).
  A2 atomic                     CLOSED    C: full pre-validate pass then commit pass
                                          (quant_kernels.c:1613-1692); CUDA: two launches,
                                          commit=0 writes nothing, commit=1 unconditional
                                          (quant_kernels.cu:2848-2898, host 3257-3294);
                                          `-18` tested ahead of `-19`; zero-mutation tests
                                          (tests:2102-2127).
  A3 bounds / FFI               CLOSED    `seq_len <= kv_ring_cap`, `hd % 16 == 0 && hd <= 1024`,
                                          overflow checks (quant_kernels.c:1696-1719), 7-buffer
                                          length + `min_slots` in the bridge (native_bridge:1499-1518),
                                          pre-`sqrt` dim checks, scale-byte 0x7F rejection.
  v5 runtime / README           CLOSED    `Slqw5ArchiveLoader` re-derives every `nbytes` from
                                          codec+shape and bounds-checks against `payload_bytes`
                                          (runtime:101-169, 2710-2724); mmap reader re-checks
                                          inode/dev/size and zero pad (slqw_mmap.c:310-343);
                                          README explicitly limits end-to-end decode to v4 +
                                          v5 `qwen4_moe`.
  uE5M3 oracle                  CLOSED    `_build_u_e5m3_lut` byte-identical in codecs_ref:272-285,
                                          converged:222-236; 0xFF reserved as NaN; receipt
                                          `ue5m3_production_parity_ok: true`.
  CLI live-batch                PARTIAL   `--live-batch` forces `--live-pack`-equivalent guarded
                                          submission, require `--confirm-paid-run`, per-spec
                                          Stage-1 → Stage-2 sequencing via `poll_for_completion`,
                                          cancel in `finally` with `--namespace`. Open: purely
                                          serial (multi-day wall clock), cancel unreachable on
                                          SIGKILL, `parse_hf_job_stage` fallback (P2-7).
  P2 hardening                  PARTIAL   Good: strict JSON (dup keys, non-finite, CRLF), atomic
                                          O_EXCL writes, leak/APROS scan, NVML "never fabricate",
                                          license notice re-checked after write. Open: items
                                          P2-1..P2-8.

---

### 5. Verified Clean Surfaces

  - Header/binary layout: `_SLQW5_HDR_STRUCT "<21I4Q4I32s8I60s"` == C offsets (routing at 164..195,
    zero 196..255); v4 reserved 92 bytes zero; SKU 1..3.
  - Attn-mask parity: `ATTN_MASK_VALID = 0x1F` identical in `sili_vertical.h:49`, `codecs_ref.py:57`,
    `converged_v2_packer.py:198`, and enforced in both writers, both readers and `build_v5_routing_fields`.
  - Codebook cardinality: D4_SHIFT256 = exactly 256 points (6^4 filtered by even-sum + ‖·‖² ≤ 9),
    D4_4D4STAR = 64 points, so 8-bit / 6-bit packing cannot silently wrap; `argmin` first-index tie
    break matches the scalar loop.
  - Streaming verification: header → manifest CRC → zero pad → payload CRC → payload SHA-256 →
    whole-file SHA-256, all `pread`-chunked with `O(n)` bounds (v5:1127-1176).
  - Sparse/mmap safety: `O_DIRECTORY|O_NOFOLLOW` ancestor walk, post-`pread` `fstat`
    inode/dev/size re-check, `u64_range_valid` on every field, CRC-32 over manifest.
  - A2 zero-mutation: both C and CUDA prove finiteness of every next-state/accumulator/output
    before the commit pass; `-18` deterministically precedes `-19`.
  - A4 overflow guards: `SIZE_MAX/25`, `SIZE_MAX/128`, `SIZE_MAX/33`, `M > SIZE_MAX/(n_grp*25)`
    in pack, dequant, GEMV and GEMM (quant_kernels.c:1820-1822, 1906-1912, 1992-1994, 2011-2013,
    2030).
  - Upstream integrity: exact-match 40-char SHA (`PINNED_SHA_MISMATCH`, v5:2317-2319) and every
    Hub fetch pinned to `revision=eff_rev` — no `main` mount, no `-v hf://...` volume.
  - Cost math: `Fraction`-exact, ceil-minute timeouts, both stages priced, hard cap 60, tier caps
    36/46, per-poll live-spend guard, cancel on exception.
  - MoE slicing: 3-D `[E,out,in]` and 4-D `[E,M,nb,16]` yield one expert at a time with
    `.expert_{e}` naming that routes into the MoE codec path; duplicate tensor names rejected.

Bottom line: the container/kernel layer is in good shape; the spend blockers are both in the
orchestration layer — Stage-1 cannot read the files it just downloaded, and Stage-2 destroys the
artifact it was supposed to publish when anything goes wrong. Both are small, surgical fixes, but
neither can be authorized on the current code.

---

## Panel B — `vibe` CLI (`mistral-large-4-0`, Tier-P1 Western)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--enabled-tools read_file --max-turns 48 --time-limit 360 --thinking low --output json`, `route=PASS h4=PASS`, RO snapshot `chmod -R a-w`)
- **Telemetry:** `rc=0`, `elapsed=182.9s`, `8` assistant turns (`read_file`-only, `0` bash/write), `log=474,042 B`, `homing=UNCERTAIN p_fail=0.31`
- **Raw Verdict:** **`BLOCK_SPEND`** (`P0: 0 | P1: 1 | P2: 3`)

# Adversarial Pre-Spend Audit — Round 2 Delta

## Verdict: `BLOCK_SPEND`

**Severity Counts:** `P0: 0 | P1: 1 | P2: 3`

---

## Findings

### P1
1. **Stage-2 "held-out NLL/perplexity" is a synthetic proxy, not genuine LM evaluation — claim vs. implementation mismatch.**
   - `sili_vertical/src/sili_vertical/v5_hf_packer.py:2715-2721` and `track2b_v2/converged_v2_packer.py:2205-2211`: when the upstream teacher shard is not mounted (the normal remote Stage-2 case — Stage-2 pulls only the staging bundle, no `--model-dir`), the "teacher" is fabricated as `w_t = [v + rng.gauss(0.0, 0.03) for v in w_q]` — i.e., quantized weights plus Gaussian noise.
   - `v5_hf_packer.py:2758-2762`: eval inputs are `torch.randn` Gaussian matrices, and the "NLL/PPL" is cross-entropy of a 256×256 matrix sub-block against softmax of that synthetic proxy — not held-out text tokens. Yet `run_live_eval_lora`'s docstring (`:2951`) and the README (`:46`) advertise "held-out NLL/perplexity evaluation", and the receipt fields are named `teacher_eval_nll`/`final_eval_ppl` as if they were LM metrics. Per the checklist's claim-blocker definition, this overstates what runs.
   - **Minimal fix:** rename receipt/card fields to `matrix_recovery_nll` / `proxy_teacher` and state in the model card that Stage-2 measures quantization-error recovery on synthetic inputs, not held-out language NLL — or actually download tokenizer + a held-out corpus slice and compute token-level NLL.

### P2
1. **Stage-2 dequantizes full target matrices into Python lists before slicing** — `v5_hf_packer.py:2725` (`_dequant_slqw_entry_from_fd` builds `list[float]` of the entire tensor; `converged_v2_packer.py:2219` same). Only afterward is it sliced to 256×256 (`:2758`). A large early-manifest 2-D matrix (e.g. an attention qkv of ~10⁸ elements → multi-GB list, ×4 targets) violates the "< 32 GiB RSS bounded-RAM" claim, though it stays within the 256 GB runner RAM. **Fix:** cap `nbytes` per target or dequant in 256-row tiles.
2. **`--plan-hf-jobs` emits a CWD-relative script path** — `v5_hf_packer.py:3203` (`build_hf_job_command` default `script_path="src/sili_vertical/v5_hf_packer.py"`); only `launch_hf_jobs_batch` resolves `Path(__file__)` (`:3266`). Manually replaying a plan command from another directory fails. **Fix:** default to the resolved absolute path everywhere.
3. **A3 CUDA error-flag priority is first-writer-wins** — `quant_kernels.cu:2952,2985,3007` use `atomicCAS(&g_dev_err_flag, 0, ...)` mixing `SV_ERR_NAN_SCALE (-17)` and `SV_ERR_NAN_INPUT (-18)` nondeterministically, unlike A2's deterministic bitmask priority (`2785-2905`). Fail-closed either way, but non-deterministic code. **Fix:** use `atomicOr` bitmask like A2 and map bits host-side.

---

## R1 Closure Matrix

| Area | Status |
|---|---|
| HF CLI/UV bootstrap (`--` separator, `--secrets HF_TOKEN`, standalone PEP 723 fallbacks in both packers, single-script upload) | CLOSED |
| Hub staging/cleanup (private staging repo, SHA256SUMS verify, target upload, delete on success+abort, Stage-1→Stage-2 sequencing via sequential poll) | CLOSED |
| Streaming O(1) RAM in Stage-1 (shard-by-shard, chunked quantizer, disk payload, streaming verify) | CLOSED |
| Vectorized quantizer (all 5 codecs, finite guards, deterministic tie-breaks, chunked, CUDA-when-available) | CLOSED |
| Timeout-inclusive Fraction caps (Core-8F ≤ $36, Full-10 ≤ $46, live elapsed-spend guard) | CLOSED |
| Upstream formats / 3-D MoE / index.json dedup / pinned 40-char SHAs (`hf_hub_download(revision=pinned_sha)`, `PINNED_SHA_MISMATCH`) | CLOSED |
| Stage-2 LoRA+NLL | **PARTIAL** — mechanics sound (bounded 256×256, val gate, real AdamW LoRA), but the eval is a synthetic proxy mislabeled as held-out NLL (P1 above) |
| A2 atomic two-pass (C11 + CUDA, −18 > −19, zero partial mutation) | CLOSED |
| A3 bounds/FFI (`seq_len ≤ kv_ring_cap`, `hd ≤ 1024`, pre-`sqrt` checks, 7-buffer lengths) | CLOSED |
| v5 runtime/README accuracy | PARTIAL (README's "held-out NLL" wording inherits the P1) |
| uE5M3 oracle parity (`converged_v2_packer.py:221-235` matches C11 LUT, 0xFF NaN sentinel) | CLOSED |
| CLI live-batch (job-ID parse, inspect poll, `hf jobs cancel --namespace`, dry-run vs live) | CLOSED |
| P2 hardening | OPEN (3 items above) |

## Verified Clean Surfaces
- C11 mmap reader: `O_NOFOLLOW` ancestor walk, dual-`fstat` TOCTOU guard, overflow-safe bounds, CRC-32 (`slqw_mmap.c`).
- A2 CPU/CUDA/Python three-way atomicity and error priority (`quant_kernels.c:1600-1705`, `quant_kernels.cu:2785-2905`, `codecs_ref.py:1146-1200`).
- A3 ring-buffer bounds and finiteness chains in C11/CUDA/Python + `native_bridge.py:1475-1580`.
- A4 `SIZE_MAX` guards and FP8 NaN-scale rejection (`quant_kernels.c:1816-2120`).
- `SV_ATTN_MASK_VALID = 0x1F` parity across header, `codecs_ref.py:53`, and `converged_v2_packer.py:198`.
- Stage-1 streaming payload assembly, atomic `O_EXCL` writes, post-write `NOTICE_UPSTREAM_LICENSE.txt` check, leak-scan gate.
- Launcher cancel-on-failure `finally` with active-job tracking and per-job timeout/budget enforcement.

**Bottom line:** one P1 (Stage-2 eval honesty) blocks spend authorization until the claims are corrected or a genuine held-out eval is implemented.
