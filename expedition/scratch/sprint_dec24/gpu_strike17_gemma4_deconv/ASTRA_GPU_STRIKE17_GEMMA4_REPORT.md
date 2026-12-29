# Gemma 4 E4B IT scale deconvolution

**PROMOTE B3 locally.** KL fell 21.52% on short WikiText-2, 20.61% on the 16,384-target benchmark, 18.26% on GSM8K and 15.28% on ARC-Challenge. The same operator improved fidelity on this attention-only model and on Dory. Two architectures leave universality open.

B3 won 8/8, 7/8 and 8/8 short windows respectively and all 32 long windows. Only the first GSM8K window regressed, from 0.034755 to 0.036830 KL. Both WikiText perplexities fell. The matched null won 0/24.

## All arms

Each test cell gives KL in nats per target, perplexity and top-1 agreement with BF16 in percent. Wins compare short-window KL with A. The last column counts exact 16-token continuations on eight prompts per domain.

| Arm | Validation KL | Wiki 2K | Wiki 16K | GSM8K | ARC-C | Wins / 24 | Exact GSM, ARC |
|---|---:|---:|---:|---:|---:|---:|---:|
| A | n/a | 0.064618 / 95.209 / 89.06 | 0.063268 / 77.918 / 90.09 | 0.031185 / 12.635 / 95.70 | 0.047965 / 25.109 / 91.06 | n/a | 3, 5 |
| N | n/a | 0.118101 / 84.312 / 86.38 | 0.113214 / 69.471 / 86.72 | 0.051422 / 11.918 / 94.24 | 0.080742 / 24.205 / 88.82 | 0 | 1, 4 |
| B1 | 0.0442041 | 0.050684 / 83.861 / 89.70 | 0.050330 / 69.102 / 91.28 | 0.025478 / 11.971 / 95.80 | 0.040765 / 23.357 / 91.75 | 23 | 3, 5 |
| B2 | 0.0447617 | 0.050719 / 83.889 / 89.84 | 0.050640 / 69.046 / 91.23 | 0.025664 / 11.982 / 95.85 | 0.040683 / 23.388 / 91.50 | 23 | 3, 5 |
| B3 | 0.0441123 | 0.050713 / 83.946 / 89.55 | 0.050229 / 69.251 / 91.21 | 0.025491 / 11.986 / 95.85 | 0.040634 / 23.381 / 91.89 | 23 | 3, 5 |
| B2+B3 | 0.0446843 | 0.050703 / 83.872 / 89.75 | 0.050623 / 69.084 / 91.25 | 0.025644 / 11.982 / 95.85 | 0.040698 / 23.403 / 91.50 | 23 | 3, 5 |

We split 16,384 calibration targets into 48 fitting windows, eight for readout selection and eight for arm selection. Each block of four had three spaced prose excerpts and one code excerpt. Full test scans found zero shared token 8-grams or 64-character spans. We froze B3 by mean validation KL before test scoring.

B1 shared penalties across projections with the same input. B2 selected separately and changed 35 of 343 choices. B2 improved ARC KL slightly over B1 but lost on the other three measures of KL. B2 and B2+B3 reduced long WikiText KL by 19.960% and 19.986%, just below 20%.

B3 added a margin hinge to B1 with γ = 0.05. It lowered long WikiText and ARC KL slightly, raised short WikiText and GSM8K KL slightly and raised all four perplexities relative to B1. Neither hinge fit increased exact greedy matches. Eight prompts per domain give limited evidence.

The null retained B3's final norm and reversed 59,830,940 of 60,320,230 changed scales. We kept the sign where reflection would violate FP16 representability or the bounds. Every absolute scale difference, hence each tensor's L2 norm of the change, matched exactly.

## Decode

Three alternating cold pairs used 128 cached steps each on the RTX 3080 Laptop GPU. The paired median change was −0.154%, retaining 99.846% of A. Throughput and energy use medians. Memory uses maxima.

| Arm | tok/s | PyTorch peak MiB | NVML peak MiB | nvml_avg_power_w | energy_j_per_tok | energy_tok_per_j | energy_wh_run |
|---|---:|---:|---:|---:|---:|---:|---:|
| A | 40.664784 | 3499.45 | 4073.19 | 64.142450 | 1.573101 | 0.635687 | 0.055932 |
| B3 | 40.568712 | 3499.45 | 4073.19 | 64.493351 | 1.589731 | 0.629037 | 0.056524 |

Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim)
NVML samples GPU board power at 100 Hz. Wall-plug system energy was outside the measurement. Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## Verification

The unchanged loader reads the same 1,011 tensors and byte-identical header. All values were finite. The 95 LUT4 and 248 W8 projections use FP16 scales per 64 columns. Only those slots and the BF16 final norm could change. Layers 24 through 41 reused layer 22 for sliding attention and 23 for full attention. The checkpoint adds 0 bytes and 0 inference FLOPs.

Fresh disk reload matched all four full logit SHA-256 hashes and 176/176 block hashes across 22,528 targets. Direct comparison gave max_abs_logit_diff = 0.0 throughout. Each guarded process released all CUDA allocations and exited at 2 MiB.

Local release at `~/hf-releases/Gemma-4-E4B-IT-SphereMap-v3-LUT4-Deconv/`. The supplied licence and both notices are intact. The cached upstream card identifies Apache-2.0. No upload or push. The project inventory held the same 1,750 existing weight files before serialization and after staging. This experiment contains none.

R4 passed for the staged CPU test and ten deliverable tests in each mode (`-I -B`, `-I -O -B`, `-I -B -W error`). All returned 0. Staged GPU verification returned 0 with exact hashes, max_abs_logit_diff = 0.0 and cleanup_bytes = 0. Strict apros with duplicate checks returned 0/0 on the card and this report.

[All scores and gates](deliverable/results/audit.json) · [Overlap](deliverable/results/overlap.json) · [Cold reload](deliverable/results/evaluate_reload.json) · [Telemetry](deliverable/results/) · [Protocol](deliverable/protocol.md)

- Model, 6,476,741,268 bytes, SHA-256 `d75626c5969cf45b8afa651f3ff5b3ea644ee54411105b592ffa25e8548a6596`
- Release SHA256SUMS, 16/16 verified, SHA-256 `2de773c985c1dcbfb4df9f96af6ee6840d13867c15b0b28b45d8764a7e2a9c6c`
- Deliverable SHA256SUMS, 65/65 verified, SHA-256 `f4174a6e8cae35030ca19577e5d766f376e607f744fb1c748fc176c09a23b075`
