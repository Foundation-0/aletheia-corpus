# Blinded 7-Gate Pre-Publication Audit — `LFM3-1.7B-SphereMap-LUT4-Deconv`

Independent adversarial verifier, zero shared code with the deliverable (independent safetensors
parser, cold-reload reproducer, 378-claim reconciliation written from scratch). No file inside the
HF release or `deliverable/` was edited. Audit scratch under `~/.cache/aletheia-snaps/lfm3_deconv_audit/`
was fully deleted (`chmod -R u+w` + `rm -rf` + `rmdir`) before finalization.

## VERDICT: PASS

| Gate | Scope | Result | Key evidence |
|---|---|---|---|
| 1 | Manifest, hygiene, leaks | **PASS** | HF `sha256sum -c`: 15/15 OK, 0 strays; deliverable 45/45 OK, 0 strays, WEIGHTS=0; LICENSE + NOTICE byte-identical to upstream `f72dfe953…`; leak scan of all 13 HF text files: 0 author leaks |
| 2 | Binary storage invariants | **PASS** | 1,304,068,752 B; SHA-256 `a2730da0…`; 439 tensors; 153 packed U8 / 153 F16 pairs, `[rows, groups×32]`, 22,910,464 scales; header SHA-256 `2db4e72c…` == storage.json == verification.json; 0 NaN/Inf in ALL float tensors; 132 BF16 tensors byte-equal to upstream |
| 3 | Cold GPU reload + teardown | **PASS** | `verify_gpu.py` 4/4 fixtures diff 0.0, `cleanup_bytes 0`; independent cold reload: 22,528 targets, 176/176 block hashes, 4/4 split SHA-256 exact, `max_abs_logit_diff == 0.0`; post-exit `nvidia-smi` 2 MiB |
| 4 | 5-arm 2×2 factorial math | **PASS** | 378 claim checks, 0 mismatches vs both READMEs + audit.json + measurements.json; identity residual exactly 0.0e+00 on all 18 split×metric combos; null arm 0/24 short, 0/32 long wins, norm identical to A |
| 5 | R4 unit tests, 3 modes | **PASS** | 11/11 OK in `-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`; 0 bare `assert` in any test/library path; no `__pycache__`; release `test_cpu.py` 3/3 |
| 6 | External writing quality | **PASS** | `apros --dupes --strict`: `0 failure(s), 0 warning(s)` on both READMEs (RC 0) |
| 7 | Teardown + integrity | **PASS** | Scratch dir fully deleted; re-run manifests HF 15/15, deliverable 45/45, zero mutation; `nvidia-smi` 2 MiB < 50 |

## Gate 1 — hygiene
Upstream files byte-identical to `LiquidAI/LFM3-1.7B@f72dfe953…`: LICENSE, NOTICE,
tokenizer.json (`7e226e34…`), tokenizer_config, special_tokens_map, chat_template,
generation_config, config. Leak scan (paths, `aletheia`, LPI-/SOP-/CS-/EXP-Q/Track S/AUDIT-/
GPU_STRIKE/K-1..3/Co-Authored-By, vendor/CLI names): 0 hits in author-written HF files; 17 matches
inside tokenizer.json (`Claude`, `Cursor`, `Expedition`, …) are upstream BPE vocab in a
byte-identical file — not leaks. Deliverable scripts carry internal infra refs (scrub notes below).

## Gate 2 — delta storage (independent parser)
Changed set vs base A == storage.json `changed` exactly: 153 scale tensors + embedding_norm (154);
all other 285 tensors byte-identical, all 153 packed matrices fixed; Δbytes = 0, identical headers,
base sha `6546b73d…` verified. Per-projection changed counts == interventions.json (22,681,347 of
22,910,464); S+R norm differs on 2048/2048 values; every scale ≥ 0; data region exactly covered.

## Gate 3 — cold reload (RTX 3080 Laptop GPU, guarded, offline)
Frozen inputs verified (`data.json` sha `f10bb1bd…`). Reproduced exactly: wiki `6524f7dc…`,
long `61f0f9ae…`, math `a408233a…`, arc `0d6d7a73…`; 176/176 block hashes; `max_abs_logit_diff
0.0` on 4/4 splits; reference files byte-fully consumed; peak VRAM 1462.87 MiB == stored reload
peak; `torch.cuda.memory_allocated() == 0` post-run; post-exit 2 MiB; all 12 measurement stages
show `cleanup_bytes 0` + `post_exit_mib 2` in logs.

## Gate 4 — 378 checks / 0 mismatches (highlights)
- Overlap: 0 shared 8-grams / 0 shared 64-char spans on all 4 splits; 64×256 calibration windows
  (48 WikiText-2 train + 16 code).
- Selection frozen by `fit.json` hash chain (predates test scoring); winner rule on held-out
  windows 56–63 → S+R, KL 0.076828979780 vs 0.077373352620; CV on 48–55 chose R penalty 0.02 /
  hinge 0 and S+R penalty 0.2 / hinge 0.05; pooled 12-setting ridge argmin over 4 folds
  reproduces every stored `index`.
- All 4 splits × 5 arms (KL, NLL, PPL=exp(NLL), Top-1 %, wins, exact16) recomputed from raw
  windows == HF README table, ASTRA 20-row table, audit.json, measurements.json.
- Identity `Scale + Norm + Interaction == (S+R) − A`: residual exactly 0.0e+00 (< 1e-12 required)
  across kl/nll/ppl/top1/exact16 × 4 splits; 16 ASTRA contrast rows reconciled.
- Null control: N_scale embedding_norm byte-identical to A (norm_changed 0); worsened BOTH KL and
  PPL on 4/4 splits; wins 0/24 short, 0/32 long. Slots confirm exact mirror (S−A == A−N_scale)
  within ±25% on all 153 projections; R shares A scales, S+R shares S scales.
- Decode/energy: all 6 trials' tok/s, 4 NVML energy fields, power, temp, Hz, peak MiB recomputed
  from raw traces == stored; medians match both tables (paired +0.931178%, range 95.03%–103.49%,
  retention ≥ 0.985); `UNCONTROLLED_LAPTOP_NOT_CLAIMED` + disclaimer carried everywhere.
- Manifest claims verified: release SHA256SUMS `2e59ca8d…`, deliverable `b5728f82…`; weights
  inventory 1,750 paths; seal.log fixture digests == my live `verify_gpu.py` digests.

## Minor notes for scrubbing the future GitHub PR deliverable
1. `deliverable/` scripts embed internal infrastructure: `$HOME/.venvs/aletheia-gpu/…` (guard.sh,
   run.sh, verify.sh, seal_stage.sh, README.md), `ALETHEIA_RESOURCE_GUARD_ACTIVE` (experiment.py),
   `$HOME/Projects/expedition/scripts/{host_resource_guard,verify_apros_gate}.py`; seal_stage.sh's
   leak-scan grep line itself contains the internal ID tokens (LPI-/SOP-/CS-/EXP-Q/AUDIT-).
2. `corpus.py` reproducibility depends on host-local assets (`~/hf-datasets/lpi239_fable_slice`,
   pinned HF cache snapshot paths) — a public PR needs generic fetch steps or mirrors.
3. HF `config.json` (kept upstream-identical) retains `auto_map` naming
   `configuration_lfm3.py`/`modeling_lfm3.py`, which are not shipped; loading relies on native
   LFM3 support with `trust_remote_code=False` (documented, but older transformers will fail).
4. ASTRA report links to sibling artifacts (`../gpu_strike16…`, `../gpu_strike17…`, `seal.log`)
   that will not resolve inside a standalone GitHub deliverable.

All seven gates pass with zero claim mismatches. The staged HF release is fit for publication.
