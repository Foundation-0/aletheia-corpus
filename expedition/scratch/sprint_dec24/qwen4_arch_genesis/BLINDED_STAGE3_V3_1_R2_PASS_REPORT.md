16 files present, matching the expected manifest count. Starting with **Integrity & Manifest** checks.

All 16 files pass with zero mismatches. Now let me read the manifest, prereg, and findings docs, plus run static hygiene scans.

Manifest verified. Now the **Static & Hygiene Audit** — scanning for bare asserts, silent except-pass, NaN/Inf masking.

Zero bare asserts (the single `test_stage3_v3_1_cpu.py:355` hit is a comment). The `finalizer.py:302` `except OSError: pass` is a narrow best-effort lock-file cleanup, not error masking. Let me scan all `except` handling patterns more thoroughly.

The NaN/Inf usages so far are FP64 enclosure/interval-arithmetic (fail-closed NaN propagation, the opposite of masking). Let me examine each `except` block for silent masking.

Guard-pattern `except`s are all fail-closed (returning informative errors or NaN-poisoning the monitor). Now let me get an overview of the large files and check the `HAS_TRITON` fail-closed path.

Pre-norm block and init look consistent so far. Let me verify the config defaults and the attention/causal masking logic.

Attention masking is exactly causal (int64 positions, `-inf` on future, null-sink column). Now let me verify the 4 arm constructions and the causal-leak verification functions.

Causal-leak oracles are sound (future-token mutation + NaN fail-closed). Now checking `loss_mode` enforcement, stratified batching, and the `wd_1d_zero` wiring.

Training loop is arm-uniform: identical loss fn, stratified batching, and metadata recorded for all arms, with `kg_validator` strictly enforcing `loss_mode`/`wd_1d_zero`. Now the full decode kernel audit — reading `fused_bf16_alibi_decode.py` in its entirety.

The decode kernel is fully analyzed. Split coverage, OOB→NaN fail-closed, exact int64 distances, online-softmax NaN handling all check out, and no host-side FP32 KV materialization exists. Now let me verify where the Triton kernel itself is tested (TRITON_INTERPRET parity) and audit the joint-position clustering.

Fix 4 joint-position clustering is faithful to the prereg formula (`w_p = m_h*T/8`, ALiBi heads L2 K-means on `(k_unit, pos·w_p)`, NoPE heads spherical K-means, hybrid mode name matches). Now the test suite outline and the KG-V3.1-3 gate enforcement.

The test suite covers all checklist dimensions. Let me count the mutation entries exactly, then inspect `pre_audit_cpu_gate.py`, `roofline.py:92`, and the KG-V3.1-3 gate logic in `kg_validator.py`.

Mutation counts confirmed: 47 kg_validator mutations + 16 finalizer mutations (grep total 61 = 47+16). The roofline T4 crossover (N*=35,575) is enforced at `roofline.py:99-103`. Now the pre-audit gate structure and the KG-V3.1-3 enforcement section.

Static audit of the gate logic is complete. Now the **Live CPU Verification** phase. First, environment check.

Pre-audit gate passes (2.44s ≤ 5.0s, G1–G6 + HopperGuard all OK). Now the full test suite, three R4 modes.

Run 1 (`-I -B`) — full pass. Now the `-O` and `-W error` variants.

All three R4 modes pass bit-exact identically. A few remaining deep checks: task generator target construction (leakage), the runner script, and a final NaN-masking sweep.

The runner script matches the prereg (mandatory signed G4, `--min-mem-gib 12` via external host-RAM guard, batch 16, seeds 370/371). Task targets are strictly next-token (`tgt[t] = padded[t+1]`) — no leakage. Now verifying the static decoder's KV path (no FP32 re-cast) and the VRAM/speed gate constants.

Static decoder confirmed: BF16 `k_buf`/`v_buf` read directly by the fused kernel, 8KB preallocated FP32 scratch, no re-cast. Conv2-K decode math exactly matches prefill cross-correlation. Final checks: LM window targets, the wikitext loader (self-containment), and arm registry definitions.

All static analysis complete. Final integrity re-verification to confirm the read-only snapshot is untouched after all runs (no `__pycache__`, no modified files).

Zero mismatches on re-verification, no `__pycache__`, no modified files. One last completeness check on the decoder's slot bounds handling.

All audit dimensions are complete. Slot overflow is guarded at both the Python level (`architecture_v3_1.py:2556`) and inside the kernel (OOB→NaN). Compiling the final report.

---

# Pre-GPU Adversarial Verification Audit — `stage3_v3_1_audit/r2` (FC-Static-Deep v3.1, H4=0)

**Audit mode:** read-only CPU verification only (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`, python 3.12.16 / torch 2.15.0+cu132 / triton 3.9.0). No GPU execution performed. Snapshot directory left byte-identical (re-verified post-run).

## 1. Integrity & Manifest

`sha256sum -c SHA256SUMS`: **16/16 files OK, zero mismatches** (all 16 listed files verified; post-audit re-run still 16/16 OK, no `__pycache__`, no file newer than `SHA256SUMS`).

Exact 64-hex digest of `SHA256SUMS`:

```
bae01c81399409f5e5b54a52eda82fc53f1a4251deb67e66f87f34f053d4a334
```

## 2. Static & Hygiene Audit

| Check | Result | Evidence |
|---|---|---|
| Bare `assert` statements | **0 across all 13 `.py` files** | grep scan (sole hit `test_stage3_v3_1_cpu.py:355` is a comment) + live AST walk `test_stage3_v3_1_cpu.py:355-361` (13 files) |
| Silent `except:`/`pass` masking | **0 blockers** | All handlers narrow/fail-closed: `architecture_v3_1.py:188` (Triton guard → informative reject), `fused_bf16_alibi_decode.py:32` (import probe + `_require` fail-closed at :259), `vram_monitor.py:158,218` (NVML fail → NaN poison, not swallowed), `pre_audit_cpu_gate.py:413,510,515,544` (RuntimeError → fail-closed) |
| NaN/Inf masking | **0** | No `nan_to_num`/clamping anywhere; every `isnan/isfinite` use is fail-closed NaN/Inf propagation (e.g. oracles `architecture_v3_1.py:2751-2766`, kernel NaN propagation `fused_bf16_alibi_decode.py:128-139,179-186`) |
| Causality / target leakage (4 arms + 2 ablations) | **0.0 leak, no leakage** | Exact int64 causal masks `architecture_v3_1.py:1944-1957`, causal left-padded convs (:2092, :1974), decode masking `fused_bf16_alibi_decode.py:117,124`; targets strictly next-token `tasks_v3.py:82`; live FP64 + BF16 L=520 leak = 0.0 on all 6 arms |
| Matched per-example CE fairness (4/4 arms) | **Identical** | Shared `per_example_balanced_ce_loss` `train_and_falsify_stage3_v3_1.py:147-161` (exact `1/B` sequence weighting, IGNORE_INDEX-masked) invoked in the single shared training path (:947, :994); metadata attested (:1114-1115) and strictly enforced per-arm `kg_validator.py:253-256`; live 1:1 seq-gradient invariance verified (256-tok LM vs 1-tok state_parity) |
| Unintended FP32 KV copies in `fused_bf16_alibi_decode.py` | **0** | Kernel reads BF16 K/V directly in registers (:120, :142); host wrapper never re-casts KV (:279 only converts the (H,) slopes); static decoder keeps BF16 `k_buf/v_buf` `architecture_v3_1.py:2406-2407` with preallocated 8 KB FP32 scratch (:2414-2416) |

## 3. Mathematical & Algorithmic Audit

- **Pre-Norm + `emb=1` residual scaling:** `norm_style="pre_norm"`, `embed_init_std=1.0` (`architecture_v3_1.py:1847-1848`); `resid_scale = 1/sqrt(2·(3·4+1)) = 1/sqrt(26)` exactly as prereg'd (:2148-2149); raw token identity preserved on the residual highway (:2090-2106). Live parity: FP64 stream/prefill/static = **4.00e-15 / 3.11e-15 / 2.89e-15**, FP64 + BF16(L=520) causal leak **0.0** across all 6 arms, oracles NaN fail-closed (`architecture_v3_1.py:2739-2812`).
- **Per-Example Balanced CE + stratified batching (4/4 arms):** exact `1/B` per-sequence mean with valid-token denominator and empty-sequence exclusion (:147-161); `make_mixed_batch(..., stratified_tasks=True)` in the one shared loop for every arm (:987); 8 LM + exactly 1 of each of the 8 tasks per batch of 16 (`tasks_v3.py:257-293`) — verified live (strat=8/8, task ids 240–247 unique).
- **`fused_bf16_alibi_decode.py`:** split-K coverage exact-once (`tokens_per_split` aligned up to `block_s`, lines :281-282; empty splits store m=−inf/l=0/acc=0, :111-112, :148-150); OOB `slot_idx<0 || >=S_max` → NaN in both kernels and ref (:103-109, :186, :218); ALiBi slope math exact int64 distances with slot-0 null convention matching prefill's zero-bias null column (:124-125 ↔ :1956); online softmax stable (safe-max guard :131-137, no −inf−−inf, NaN propagated, `denom<=0` fail-closed :186). sm_86 PTX gate: split **64 regs/0 spills/0 b8/0 assertfail**, reduce **47 regs/0 spills** (live).
- **Joint-Position ALiBi + NoPE clustering & `wd=0` 1D exclusions:** augmented `(k_unit, (m_h·T/8)·pos/T)` L2 K-means on `m_h>0` heads + spherical K-means on NoPE heads (`architecture_v3_1.py:1181-1229`); `build_fair_adamw_param_groups` puts all 1D params (incl. `log_temp`, norms, biases) at `wd=0.0` on all 4 arms (`train_and_falsify_stage3_v3_1.py:164-180`, optimizer :901, live wd1d=0 4/4); live 4K hybrid prune **H0=91.4% ≥ 90, H1=71.1% ≥ 70 at 0 certificate violations** (rat=6.85e-14 ≤ 1), hot-1K prune 0.926 preserved.
- **`KG-V3.1-3` gates faithfully enforced:** `speed_multiplier_min=1.80` (`kg_validator.py:88`); allocator ≤ 5632 MiB (`VRAM_ALLOC_CEILING`, `vram_monitor.py:23-25`) & physical ≤ 6144 MiB (`VRAM_CAP_MIB` :23, enforced `kg_validator.py:459-486`); 50 Hz sampling floor `0.85·50·max(dur, 0.5·slot)` (`kg_validator.py:471`); ≥ 50% pruning at `local_cert_violations == 0`, `timed_cert_all_ok`, bijective per-head cluster counts (:710-799); backend/cluster attestations `triton_fused_bf16_alibi_decode`, `hybrid_alibi_joint_pos_nope_kmeans`, head policy `joint/joint/spherical/spherical`, FP32 sparse logits, WD-CSD invariance ≤ 1e-11 (:747-776). T4 roofline honesty: sparse wall-clock closed at width=128, N*=35,575 > 4,096 (`roofline.py:99-103`, live `first_win_width128=35575`). GPU runner enforces mandatory signed G4 + `--require-g4` before allocation (`run_stage3_v3_1_gpu.sh:36-45`).

## 4. Live CPU Verification (all three R4 modes, bit-exact identical output)

| Command | Result |
|---|---|
| `pre_audit_cpu_gate.py --sums SHA256SUMS --prereg FC_NET_V3_1_PREREG.md --max-seconds 5.0` | **PASS in 2.44 s ≤ 5.0 s** — G1(std/L=0.213≥0.15, uniq=53≥32) G2(0.6915≥0.65) G3(live sealed) G4(skip-by-design standalone; mandatory in runner) G5(fp64=0.0, bf16_520=0.0) G6(C≤32+FP32 logits) HopperGuard=OK |
| `test_stage3_v3_1_cpu.py` (`-I -B`) | **PASS** |
| `test_stage3_v3_1_cpu.py` (`-I -O -B`) | **PASS** |
| `test_stage3_v3_1_cpu.py` (`-I -B -W error`) | **PASS** |

**Test pass counts (each run):** 7/7 gate banners (Gates 1–6 + runner selftest) · **47/47** kg_validator adversarial mutations rejected · **16/16** finalizer mutations rejected (+ contradictory-seed & concurrent-race fail-closed) · 13/13 `.py` files 0 bare asserts · 6/6 arms FP64+BF16 leak = 0.0 · 4/4 arms wd1d=0 · stratified 8/8 · PTX split=64r/0sp, reduce=47r/0sp, b8=0 · per-ex CE 1:1 gradient equality OK.

## Minor Notes (non-blockers)

1. **Stale comment** — `architecture_v3_1.py:2145` cites induction accuracies 98.96%/97.68%/93.06% from a dev iteration; the preregistered/shipped numbers are 97.14%/93.54%/80.19% (`FC_NET_V3_1_PREREG.md:5`, `V3_1_FINDINGS.md:8`). No gate depends on the comment.
2. **Citation drift** — prereg/FINDINGS cite `roofline.py:92` for the N*=35,575 crossover; that `_require` sits at `roofline.py:99-103` (line :92 is the HD GEMM ledger check). Substance verified live (`first_win_width128=35575`).
3. **Benign `except OSError: pass`** — `finalizer.py:302-303`: best-effort unlink of a 0-byte lock file in a `finally`; narrow, not error masking.
4. **External data pinning** — `tasks_v3.py:31-37` requires the offline WikiText-2 parquet from the pinned HF cache snapshot with fail-closed content-SHA verification; the 16-file code snapshot is self-contained, but the GPU run needs that pinned dataset present (consistent with `HF_HUB_OFFLINE=1` in the runner).

## Blockers

None. All four checklist sections pass with zero mismatches, zero hygiene violations, zero causal/certification violations, and all live gates green across all three interpreter modes.

```
VERDICT: PASS
```
