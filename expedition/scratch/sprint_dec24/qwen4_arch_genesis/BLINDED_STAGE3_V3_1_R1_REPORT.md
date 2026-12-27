I'll start by exploring the snapshot directory structure and then run the audit checklist systematically.

## Step 1: Integrity & Manifest Check

✅ **Integrity check: All 16 files pass, zero mismatches.**

## Step 2: Read documentation & understand claims

✅ **Integrity: 16/16 OK, zero mismatches.** Now the static hygiene audit across all `.py` files.

## Step 3: Static & Hygiene Audit

Zero bare `assert` across all 13 `.py` files. Now checking silent exception handlers and NaN/Inf masking:

Let me examine each `except` handler in context to determine whether any are silent:

Let me do a comprehensive scan for silent `except: pass` patterns and NaN/Inf masking:

The NaN/Inf usage looks like fail-closed poisoning (marking bad values NaN → later rejection), not masking. Let me verify the suspicious-looking spots in `architecture_v3_1.py` (lines 502-639) and check for true masking like `nan_to_num`:

These are rigorous outward-rounded FP64 interval enclosures with NaN *propagation* (fail-closed), not masking. Now let me audit the Pre-Norm architecture and the model classes:

Pre-Norm structure checks out (`n_sub = 3*4+1 = 13` → `resid_scale = 1/sqrt(26)` matches prereg; causal convs pad left; ALiBi mask uses `-inf` for future). Now the arms builder and causal-leak verifiers:

The leak oracles are sound (future-token perturbation → prefix logit invariance, fail-closed on non-finite). Now let me check the baselines (`llama`, `qwen4_mini`) and the balanced-CE implementation:

The balanced CE is exactly `1/B` per sequence (per-seq mean over valid tokens, then mean over non-empty sequences). Now verify identical application across all 4 arms — the training loop, stratified batching, and param groups:

The training loop applies `build_fair_adamw_param_groups` (line 901) and `per_example_balanced_ce_loss` (line 994) identically to every arm. Now check the stratified batching and task construction in `tasks_v3.py`:

Stratified batching is identical for all arms (8 LM + 8 distinct tasks round-robin). Let me verify the eval-side fairness and the IGNORE_INDEX import, then examine the `fused_bf16_alibi_decode.py` kernel:

Now the fused BF16 ALiBi decode kernel audit:

The Triton kernel reads KV as BF16 directly (register-level `.to(tl.float32)`), with masked loads (`s_offs < split_end ≤ S_max`), int64 exact distances, NaN-propagating online softmax, and OOB→NaN fail-closed. Now let me check how the decoder wires this in — KV cache dtype and slot handling:

Decoder confirms: KV cache is BF16 (`self.dtype`), scratch preallocated once, `slot_buf` read on-GPU (zero host syncs), OOB fails closed to NaN. Now the Joint-Position ALiBi clustering and NoPE handling:

Clustering verified: ALiBi heads use augmented `(k_unit, m_h·pos/8)` L2 K-means, NoPE heads use spherical K-means, `cluster_mode` matches prereg, and correctness is enforced downstream by certified enclosures (clustering only selects candidates; the bound certifies). Now the KG-V3.1-3 gate enforcement in `kg_validator.py`:

`roofline.py` confirms the T4 split with exact `Fraction` arithmetic and integer boundary self-checks (`crossover(128, 1/2) == 35,575`, verified at N-1 and N). Now the two remaining Triton kernels — bounds/OOB audit:

Both kernels enforce C==32 strictly, FP32 accumulation, `|q| ≤ 2^20` domain guards, masked loads, and NaN fail-closed merges. Now let me review the pre-audit gate structure (G1–G6) and then run the live CPU verification:

The gate is fail-closed on `CUDA_VISIBLE_DEVICES=""` (line 580). Now let me run the **live CPU verification**. First check the environment and the GPU wrapper script:

Environment: Python 3.12.16, torch 2.15.0+cu132, triton 3.9.0, CUDA unavailable (CPU-only as required). The wrapper's `--min-mem-gib 12` is confirmed as a **host-RAM** guard on `host_resource_guard.py`. Now running the pre-audit gate:

## Step 4: Live CPU Verification

Pre-audit gate: **PASS** (G1 0.213≥0.15/uniq 53≥32, G2 0.6915≥0.65, G3 bijection PASS, G5 FP64=0.0 & BF16@520=0.0 exact, G6 OK, 2.55s≤5s; G4 correctly SKIP — the signed report is produced *by* this audit and enforced fail-closed by the GPU wrapper). Now the full CPU test suite:

All gates pass. Now verifying R4-robustness under `python -O` and `-W error` (the claimed 3x R4 bit-exact runs), plus the standalone kernel/roofline self-checks:

3/3 R4 runs bit-exact. Now the standalone offline kernel gates (PTX sm_86 compile, roofline exact-arithmetic):

All standalone gates pass (PTX `split=64r/0sp`, `reduce=47r/0sp`, `b8=0`, `assertfail=0`; roofline `N*=35,575`). Let me complete the remaining hygiene checks — host-path leaks, the one silent `except: pass` in finalizer, and the bijective per-head cluster checks:

Zero host-path leaks. The `finalizer.py:301-303` `except OSError: pass` is a justified best-effort 0-byte lockfile cleanup in a `finally` (all substantive paths return exit 1 fail-closed). Let me verify the G3 bijection logic (16 files vs 15 prereg entries — the prereg can't hash itself):

G3/G4 are sound (prereg self-hash exclusion handled, mtime seal, HMAC option, wrapper refuses launch without a signed report). Now an **independent adversarial spot-check** with my own probe code (fresh seeds/cuts, not the built-in oracle's), testing causality, per-example CE invariance, and the OOB→NaN contract:

The two "FAIL" lines are bugs in **my probe expectations**, not the audited code: (1) I forgot the `1/B` divisor in my hand-computed expected weight — the measured per-sequence weights are **exactly equal** (0.498046875 == 0.498046875), which is the actual 1:1 invariance claim; (2) the CE internally casts to float32 (`.float()`, a stability choice), so comparing to a float64 `log(256)` at 1e-12 tolerance was wrong. Let me confirm with corrected expectations:

My probe's two "FAIL"s were confirmed as my own expectation bugs — the audited code shows **bit-exact 1:1 per-sequence gradient weight** across LM-256-token and 1-token task sequences, across batch sizes, and in mixed batches. Final hygiene sweep — `contextlib.suppress`, and the fail-closed path when the NVML monitor is unavailable:

No `contextlib.suppress`; monitor backends are explicit and the GPU harness hard-requires `nvml_v2` (lines 770/935 — fail-closed). Last check — confirm the claimed 16/16 finalizer mutation rejections actually exist in the test suite:

All checks complete. The finalizer rejection scenarios (contradictory seed verdicts, `bf16_leak=1.0`, `wd_csd inv=1.0`, concurrent race) are enforced in Gate 5 (test_stage3_v3_1_cpu.py:1156-1237), with 78 total fail-closed `require()` checks in the suite.

---

# Pre-GPU Audit Report — `stage3_v3_1_audit/r1` (FC-Static-Deep v3.1)

## VERDICT: PASS_WITH_MINOR_NOTES

**No BLOCKER findings.** Two cosmetic MINOR notes (below) do not affect any kill gate, fairness property, or correctness guarantee.

## 1. Integrity & Manifest
- `sha256sum -c SHA256SUMS`: **16/16 OK, zero mismatches, zero missing**.
- G3 bijection (SHA256SUMS ↔ live disk bytes ↔ PREREG digest registry, prereg-self-hash correctly excluded): **PASS** (live gate + code review of `pre_audit_cpu_gate.py:240-304`).

## 2. Static & Hygiene
- **Bare `assert`: 0** across all 13 `.py` files (grep + Gate-1 AST check; all checks use fail-closed `require()`/`_require()` raising `RuntimeError`/`ValueError` — verified safe under `python -O`, ran full suite with `-O` bit-exact).
- **Silent `except`/`pass`: exactly 1** — `finalizer.py:301-303` (`except OSError: pass`, best-effort unlink of a 0-byte lockfile inside `finally` after flock release). Justified cleanup; all substantive finalizer paths return exit code 1. → MINOR.
- **NaN/Inf masking: none.** All NaN usage is fail-closed poisoning (NaN propagated then rejected via `require`); `architecture_v3_1.py:493-639` are outward-rounded FP64 interval enclosures (`nextafter` ±inf, `TINY64` underflow floors); no `nan_to_num`/fill-masking anywhere.
- **Causality/target leakage: none.** Targets are masked next-token positions only (`tasks_v3.py:78-83`, `IGNORE_INDEX=-100` elsewhere); perturbation oracles on all arms; my independent probe (fresh seed 977, non-uniform perturbation, own cuts incl. near-tail): **`0.000e+00` prefix leak on all 4 arms** (`llama`, `qwen4_mini`, `fc_v3_nope_warm`, `fc_static_deep_v3`).
- **Per-example CE fairness: exact.** `train_and_falsify_stage3_v3_1.py:147-161` = per-seq mean over valid tokens → `1/B` per sequence; independently verified **bit-equal per-sequence gradient weight** for 256-token LM vs 1-token task sequences (0.498046875 == 0.498046875 at B=4; 0.284598… at B=7 = exact `(1/B)·2·(255/256)`), incl. mixed batches. Identical loss fn (line 994), stratified 8-LM+8-distinct-task batching (`tasks_v3.py:257-293`), identical warmup and `build_fair_adamw_param_groups` (line 901) across all arms.
- **FP32 KV copies in `fused_bf16_alibi_decode.py`: zero unintended.** Triton path loads BF16 KV and converts in registers; decoder KV cache is model-dtype (`architecture_v3_1.py:2406-2407`); scratch preallocated once (`:2414-2417`); `slot_buf` read on-GPU (zero host syncs). FP32/FP64 casts exist only in the intentional exact-reference path (`alibi_decode_ref`, `:190-220`).

## 3. Mathematical & Algorithmic
- **Pre-Norm + `emb=1`:** `resid_scale = 1/√(2·13) = 1/√26` (`architecture_v3_1.py:2148-2149`, `n_sub = 3·4+1 = 13`), `embed_init_std=1.0`, residual preserves raw token identity; causal convs left-padded; ALiBi future = `-inf` (`:1944-1957`). Live parity: stream `4.00e-15`, prefill `3.11e-15`, static `2.89e-15`; FP64+BF16(L=520) leak **`0.0` exact, all 6 arms**.
- **Fused BF16 ALiBi decode:** exact int64 distances (slot 0 = null, dist 0; `:124`), FP32 slopes/bias, disjoint full-coverage splits (`:281-282`), masked loads bounded by `S_max`, sound online softmax (safe-max guard `:131-139`, NaN propagation, `denom≤0 → NaN` `:186`), **OOB→NaN verified for slots {-3, -1, S, S+7, 10⁹}**; independent manual-oracle err `3.86e-3` @slot 519 (BF16 inputs); offline sm_86 PTX: `split=64r/0sp/0 b8/0 assertfail`, `reduce=47r/0sp`.
- **Joint-Position clustering:** `(k_unit, m_h·pos/8)` L2 K-means on ALiBi heads + spherical K-means on NoPE (`architecture_v3_1.py:1181-1233`), `cluster_mode="hybrid_alibi_joint_pos_nope_kmeans"` matches prereg; correctness guaranteed by certified enclosures, not the heuristic.
- **`wd=0` on 1D:** verified live 4/4 arms (11/23/29/29 1-D params at wd=0.0; ≥2-D at 0.1).
- **KG-V3.1-3 faithfully enforced** (`kg_validator.py:411-824`): exact backend string `:422`, 1.80× multiplier `:88,817`, ≥50% prune `:732`, **`local_cert_violations == 0` `:798`**, FP32 logit accum `:750`, bijective per-head cluster counts `:683-727`, WD-CSD invariance ≤1e-11 `:766`, 50 Hz nvml_v2 ≥85% `:469-472`, `prim_vram ≤ base_vram` `:818-820`, BF16 leak exactly 0.0 `:875`. **T4 roofline:** exact `Fraction` arithmetic, `crossover(128, ½) == 35,575 > 4,096` with integer boundary self-checks (`roofline.py:99-103`) — sparse wall-clock honestly not gated at 4K.

## 4. Live CPU Verification (`PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, `-I -B`, torch 2.15.0+cu132/triton 3.9.0, CUDA unavailable)
| Check | Result |
|---|---|
| `pre_audit_cpu_gate.py --sums … --prereg … --max-seconds 5.0` | **PASS** in 2.55s (G1 `0.213≥0.15`/uniq `53≥32`; G2 `0.6915≥0.65`; G3 PASS; G5 fp64=`0.0`, bf16_520=`0.0`; G6 OK; HopperGuard OK) |
| `test_stage3_v3_1_cpu.py` (default) | **PASS** — Gates 1-6 + runner selftest |
| `test_stage3_v3_1_cpu.py` (`-O`) | **PASS** — bit-exact (assert-stripped safety proven) |
| `test_stage3_v3_1_cpu.py` (`-W error`) | **PASS** — bit-exact |
| KG-V3.1 mutations rejected | **47/47** |
| `fused_bf16_alibi_decode.py` standalone (offline sm_86 PTX + ref parity) | **PASS** |
| `roofline.py` self-check | **PASS** (`first_win_width128=35575`) |
| Independent adversarial probe (own seeds/cuts/oracles) | causality `0.0` ×4 arms; CE 1:1 bit-exact; OOB→NaN; slope math OK; wd groups 4/4 |

*Note on G4: my gate run reports `G4=SKIP` — correct and by design, since the signed PASS report is the product of this audit; the GPU wrapper enforces it fail-closed before any launch (`run_stage3_v3_1_gpu.sh:36-45`).*

## MINOR Findings
1. **`finalizer.py:301-303`** — the snapshot's single literal `except OSError: pass` (best-effort 0-byte lockfile cleanup in a `finally`). Benign and justified (stale 0B lock file is re-flockable; all substantive paths fail closed with exit 1), but it is a literal deviation from a strict "zero silent `except: pass`" hygiene reading.
2. **`FC_NET_V3_1_PREREG.md:8`** cites "`roofline.py:92`" for the `N*=35,575` proof; the crossover assertion actually lives at `roofline.py:99-103` (line 92 is inside `decode_us`). Cosmetic line-number nit; the math itself is exact and self-checked.

**Conclusion:** The snapshot is internally consistent, hygiene-clean, mathematically sound, and fully CPU-verified. Cleared for the GPU falsification run (`run_stage3_v3_1_gpu.sh`) once a signed G4 report binding this manifest is produced and the 31 GiB host-RAM / 8 GiB sm_86 budget guards pass.
