# GLIMMER-RUN1-DIAG-FIX · SOP-25
Run 1 `ahrazzle/6b280f251ba84414f287d486` ran 176.375 s (HF 2m56s), estimated $0.244965 at $5/h, exit 1.
`evaluate_cathedral.py:196 → cathedral.py:215 → ValueError: vacuous gauge` on layer 0 self_attn.o_proj.weight, 5-bit, second tensor.
Case 1 consistent with identity-only candidates or identity winning/tie. Q passed nonzero and beat PC/SQ/searched SQ. No universal zero lock.
Identity allowed locally. BF16 inverse, payload, finite scores and original calibration search retained.
Require exact 312-projection coverage, ≥1% nonzero input slots and ≥6/52 active layers.
Total held dyadic < PC and ≤ searched SQ, rechecked before writes. Plain SQ diagnostic.
Flushed matrix geometry, layer timing, error means, activity, VRAM, aggregate win rates and worst ratios.
Exact cold reload, 16,384-token BF16 forward KL ∈ [−1e−6, 0.07], OCR 12/12 and ≤4.5 bpw required.
NVML target 125 Hz, gate ≥95 Hz. Remove conflicting spin in the job image. Private-only upload and integrity checks retained.
Pushed [Moissanite-Labs/siliglimmer#1](https://github.com/Moissanite-Labs/siliglimmer/pull/1) on `feat/dyadic-pcwsc-schur-cathedral`.
Branch and PR head verified at `a7121089242950029d1d12249db992a13ec5e3e4`.
Offline R4 A/B/C each passed 15+11 tests, 78/78 total, three identical probes. Synthetic 312-matrix reload passed.
Bare asserts 0, host paths/internal IDs 0, WEIGHTS=0, hub_check.py PASS.
[Dry run](glimmer_fix_r4/dry.log) PASS, H200 90m, 5100s inner, one attempt. Job not submitted. Live gates and upload pending.
Ready from `siliglimmer_repo` at that HEAD
```bash
bash scripts/h200.sh a7121089242950029d1d12249db992a13ec5e3e4 --submit
```
