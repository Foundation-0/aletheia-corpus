# Strike 2B Round 2 Summary (RTX 3080 Laptop, sm_86)

CPU re-verification: `verify_wht3_and_drought_router.py` exits 0 in all 3 R4 modes
(`-I -B`, `-I -O -B`, `-I -B -W error`) with byte-identical stdout SHA-256
`5a0c80372d94a2a7165c5e2944b5eefa7a664a8ae02a9d8e23989b262dd2d27f`.

## Silicon audit (both widths)
- Register spill: 0 bytes; SASS `STL`/`LDL`: 0; stack: 0 (width-64 and width-40).
- LOP3.LUT instructions: 41,643 (width-64) / 35,242 (width-40); VOTE: 41; POPC: 5.
- `A_16 -> LOP3` bridge: exhaustive 65,536/65,536 patterns bit-exact; 3.36 us (65,536
  blocks) / 6.15 us (262,144 blocks), 42,631 Mblocks/s; router kernel 14 registers.
- Bit-exact inference: 218,090 votes and 21,809 class IDs verified against FP16 reference.

## Latency (width-40 control, cached loads)
- Kernel-only: 46.85 us (65,536 imgs) and 163.12 us (262,144 imgs).
- Pack-charged end-to-end: 563.64 us and 2,160.77 us vs FP16 cublas 525.90 us and
  1,982.95 us. Packing dominates; speed gate FAILS at every batch (speed_pass=false).
- Width-64: kernel 90.42/260.43 us; pack-charged 603.42/2,284.24 us vs FP16 521.83/1,977.45 us.

## Fashion-MNIST, 3 seeds (test disc acc; discretization gap)
| seed | raw_tt | wht3 | even_a16 | fp16 |
|---|---|---|---|---|
| 42 | 0.8527 (0.0033) | 0.8563 (0.0008) | 0.8535 (0.0) | 0.8791 |
| 43 | 0.8564 (0.0007) | 0.8573 (0.0006) | 0.8522 (0.0) | 0.8796 |
| 44 | 0.8605 (0.0003) | 0.8626 (-0.0024) | 0.8541 (0.0) | 0.8795 |
| mean | 0.8565 | 0.8587 | 0.8533 | 0.8794 |

Parity ablation (synthetic Boolean mix, mean of 3 seeds): raw_tt 0.4049, wht3 0.4033,
even_a16 0.4096. wht3 wins on Fashion-MNIST (+0.22 pp) but loses on synthetic, so the
two-dataset training gate FAILS. Width-40 wht3 Fashion-MNIST: 0.8499.

## NVML telemetry
- Training run (width-64): 71.16 W avg, 7.75 Wh, 1,442 samples, peak 1,509 MiB,
  exit `memory_allocated()==0` (0 bytes).
- Sustained inference: 79.88 W avg over 18.90 s, 0.703 uJ/image, 1.422 M images/J,
  peak 1,055 MiB, exit 0 bytes.

## Deficit-Credit Automaton (exact-Q verifier)
- Worst-case slowdown 37/36 (D12_R8, D15_R8, D9_R8) and 69/68 (D18_R16), vs naive
  bait 7/5 and uncapped 7/4; tight cycle length 9 vs naive bait cycle 4.
- Overhead reduction vs naive 72/5 = 14.4x, vs uncapped 27x; renewal rate 25/16 at k=3.
- WHT_3 parity wall: 0 recovered errors on T vs 4 raw dead-corner errors; even-A16
  projection checked on 768 cases; thermometer completion profile [1,7,8].
