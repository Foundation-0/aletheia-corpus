# GPU Strike 7 | RTX 3080 Laptop, SM 86, 8 GiB

[Weight-free local package](deliverable/README.md) · [Results](deliverable/RESULTS.md) · [CPU replay](deliverable/reproduce_cpu.sh)

**Gate 1A FAIL for 65/65.** Dory’s initial validation winner increased KL. On fresh text the expanded follow-up lowered KL from 0.08163 to 0.07806 but lost six Top-1 matches and ran at 18.939 versus 19.689 tok/s. The release-layout follow-up reached KL 0.06278 and 88.13% Top-1. At 19.500 tok/s it cleared the v4 speed floor by a narrow margin. NF4 ran at 24.883 tok/s. The matched follow-up retains the original protected weights.

**8B comparison mixed.** Nemotron v5 selected α = 0.75. KL fell to 0.03243 versus 0.04042 for v3 and 0.03846 for NF4. It matched the teacher on 926 of 1,024 first choices, one behind NF4. At 22.039 tok/s, v5 trailed v3 by 1.09%. The native bidirectional decision task is outside this comparison.

**Gate 2 FAIL.** Dory fixed-4 matched 384/384 at 19.417 tok/s. Skip-all-p4 and p3-state-transfer both matched 170. Mlp-skip-state-keep matched 67 at 17.541 tok/s. Ring freezing alone caused 6/64 next-step flips. The short readout caused 16/64 exit flips even with repaired pass-four state. Transfer reduced next-step KL to 0.03244 from 0.10522 with frozen dynamic state.

**Gate 3 PASS for fused batches of 2,048. FAIL at batch one and 512.** With zero flips across 6,144 paired predictions, adaptive inference delivered 1.313× to 1.319× speed and 1.313× to 1.322× tokens per joule over fixed four. Every easy example used two passes and every hard example used four. Mean depth was 3.00. Single-query speedups were 1.210× to 1.215×.

On the synthetic test, all three adaptive models solved 1,024/1,024 hard cases at overall PPL near 1.0001. The shallow controls solved 52, 53 and 47 at PPL near 4.02. The larger batch was an engineering follow-up after earlier timing misses. This finding concerns aggregate throughput on independent programs. It does not establish a single-stream generation speedup of 1.25×.

All three matched seeds use 18,935,808 parameters, 40,960 programs, 163,840 supervised positions and a shared update. The state-tracking result applies to a local sequence model. The standard model’s PPL increased by only 0.029% to 0.054% at eight passes. Both deep arms retained perfect accuracy. A broad depth-stability advantage remains unproven.

**Execution exception.** Every completed GPU stage logged zero live bytes and 2 MiB at exit. An additional conditional-graph trial crashed in `cuGraphInstantiateWithFlags` before timing. I recovered the ordered NVML sample list from that process's local crash dump. It did not reach the allocator check. The board returned to 2 MiB. The all-attempt cleanup requirement therefore remains unmet.

The 14 completed stages ran under the exclusive host guard with a 12 GiB memory minimum, idle-device check, offline mode, expandable segments and a 1,800-second timeout. The highest sampled board usage was 5,391.19 MiB (5.265 GiB). Both flagships stayed under 5.5 GiB. All energy numbers cover the board alone on an uncontrolled laptop.

## Inputs and scope

The hybrid backbone is Dory-2.0-4B. The dense backbone is Nemotron-3.5-Decision-8B. All main references use the local BF16 checkpoints. Nemotron normally selects labels with bidirectional attention. Its figures here are a causal next-token diagnostic. Both checkpoints were present, so there was no substitute. Nothing was uploaded. The prior receipt and checkpoint directories were read only.

| Backbone | BF16 snapshot under `~/.cache/huggingface/hub/` | BF16 files in bytes | Packed folder under `~/hf-releases/` | Packed files in bytes |
| --- | --- | --- | --- | --- |
| Dory | `models--nvidia--NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16/snapshots/d6a003a0790b0bf3b9b03a3b3f9e452b4b50d5be` | 8,232,496,512 | `dory-2.0-4b-spheremap-v4-lut4` | 2,949,579,424 |
| Nemotron | `models--nvidia--NVIDIA-Nemotron-3.5-Decision-8B-BF16/snapshots/cb83b363e8cbef0b2345a5f656eee0c5fc820146` | 16,979,143,792 | `nemotron-3.5-decision-8b-spheremap-v3-lut4` | 6,087,613,448 |

SphereMap v4 protects 29 Dory mixer matrices and both vocabulary matrices. The 65-matrix blueprint also covers conditioning, seams and the output head. I tested the live release layout and an expanded layout with the `model.layers.51.loop_conditioning.adapter_gate` NF4 exception. Coverage counts routing decisions. Individual matrix wins were not tested. The NF4 and rotated arms use identical protection within each layout.

Test targets are independent WikiText-2 raw windows of 256, starting at offset 32,768. The initial validation fit uses 512 targets and the next 512 select α and temperature. After the first failure, I raised the fit to 4,096 tokens and floored channel RMS at 10% of the projection mean. A separate 1,024 targets selected the exponent and temperature. The fresh follow-up uses test offset 65,536. The return to the original slice does not count as independent confirmation.

Teacher logits remain private under `temporary/{hybrid,dense,robust}/`. Independent CPU FP64 checks matched the GPU raw and calibrated teacher PPL within 0.000013. The measured decode rates include host transfers for streamed weights. They exclude prefill and loading. No score from the interrupted graph trial enters a gate.
