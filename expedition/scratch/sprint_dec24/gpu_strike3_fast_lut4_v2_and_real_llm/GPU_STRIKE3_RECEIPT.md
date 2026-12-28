# GPU_STRIKE3 | RTX 3080 Laptop SM 86
Offline cached weights only. WEIGHTS=0 in the experiment. Guarded stages include setup. NVML covers the laptop GPU board only, excluding CPU and RAM.
| Stage | s | W | Wh | Peak MiB | Exit B | Exit MiB |
| --- | --- | --- | --- | --- | --- | --- |
| adaptive | 28.441 | 70.659 | 0.558215 | 3237 | 0 | 2 |
| adaptive_B | 27.452 | 71.551 | 0.545613 | 3237 | 0 | 2 |
| audit | 8.645 | 57.358 | 0.137743 | 419 | 0 | 2 |
| fp16 | 12.066 | 61.440 | 0.205925 | 3577 | 0 | 2 |
| grid0 | 61.104 | 78.680 | 1.335461 | 327 | 0 | 2 |
| grid1 | 67.346 | 78.201 | 1.462921 | 395 | 0 | 2 |
| grid2 | 65.225 | 78.786 | 1.427449 | 395 | 0 | 2 |
| grid3 | 70.050 | 78.659 | 1.530571 | 435 | 0 | 2 |
| grid4 | 67.605 | 78.870 | 1.481116 | 437 | 0 | 2 |
| nf4 | 22.125 | 67.958 | 0.417667 | 3237 | 0 | 2 |
| nf4_B | 23.319 | 68.788 | 0.445577 | 3237 | 0 | 2 |
| states | 17.800 | 38.354 | 0.189643 | 3291 | 0 | 2 |
| uniform | 23.479 | 67.433 | 0.439799 | 3237 | 0 | 2 |

The initial sweep stalled at a partial warp and required termination. Exit 2 MiB. Torch teardown and full energy unverified. Discarded and rerun after fixing shuffle participation.
## Projections | shape order 4096×4096, 4096×11008, 11008×4096, 4096×14336, 14336×4096
| Path | B1 GB/s | B1 × | B4 × | First loss B* |
| --- | --- | --- | --- | --- |
| LUT-4 v2 B hot | 163.14–244.20 | 1.70–2.85 | 0.96–1.23 | 5/4/6/4/5 |
| LUT-4 v2 B flush | 212.88–254.40 | 2.46–2.81 | 1.00–1.24 | 6/5/6/4/5 |
| A hot | 155.16–290.74 | 1.63–3.19 | 0.94–1.58 | 6/4/6/4/6 |
| A flush | 163.84–293.54 | 1.80–3.23 | 1.04–1.49 | 6/6/6/6/6 |
| LUT-4 v1 hot | 132.07–200.37 | 1.37–2.34 | 0.81–1.02 | 6/4/4/4/4 |
| LUT-4 v1 flush | 157.26–215.07 | 1.71–2.50 | 0.86–1.13 | 6/4/5/4/5 |
| Scalar-4 hot | 242.44–314.72 | 2.72–3.46 | 1.40–1.77 | 7/6/6/5/7 |
| Scalar-4 flush | 218.20–285.89 | 2.53–3.33 | 1.48–1.99 | 8/6/8/6/8 |
| GemmEx hot | 318.68–360.77 | 0.93–1.00 | 0.94–0.97 | FP16 |
| F.linear hot | 277.02–361.91 | 0.86–1.00 | 1.00–1.00 | FP16 |

A/B geometric speed ratios 1.0219/1.0264 across 50 primary cells. Faster FP16 API per cell. All integer B from 1 to 16. Hot 220 GB/s B1 2/5, 1.15× B4 2/5.
Zero ordered FP32 bit differences across 320 packed cases. Worst FP64 relative L2 5.1948e-07, infinity 8.772e-07. CUPTI denied stall counters (35). No register spills.
## Qwen2.5-1.5B-Instruct | 4,096 predictions, 196 projections, tied embeddings and lm_head kept FP16
B1 prompt 128, eager/graph, 64 greedy tokens. Top 5 measures set overlap. Weight MiB 2944.40 dense and 1109.20 packed plus 5.25 MiB KV here.
| Arm | PPL | KL | Top 1 % | Top 5 % | t/s | mJ/t | t/J |
| --- | --- | --- | --- | --- | --- | --- | --- |
| FP16 | 8.206991 | 0.000000 | 100.000 | 100.000 | 78.336/85.579 | 948.960/893.531 | 1.054/1.119 |
| LUT-4 v2 | 8.721425 | 0.066448 | 89.209 | 86.582 | 63.266/116.450 | 1135.055/575.024 | 0.881/1.739 |
| NF4 | 8.643149 | 0.073526 | 87.646 | 85.327 | 56.854/137.579 | 1172.240/445.518 | 0.853/2.245 |
| RTN-INT4 | 9.198355 | 0.128485 | 82.910 | 80.415 | 62.053/137.579 | 1098.120/439.947 | 0.911/2.273 |

LUT/FP16 ordered B1/128, B1/512, B4/128, B4/512. Eager t/s × 0.808/0.804/0.881/0.925, t/J × 0.836/0.842/0.890/0.918.
Graph t/s × 1.361/1.330/0.960/0.958, t/J × 1.554/1.509/0.977/0.958. Eager lost 4/4. NF4 won packed PPL, LUT won KL.
Eager B1/128 profiled projections 10.03 ms, attention and KV 4.12, head 1.37, other 3.60. Dispatch overlaps device work.
B narrowly won the grid. A beat B in all four graph cases, including B1/128 at 132.928 t/s, 2.294 t/J.
## Dory-2.0-4B | 65 full matrices, 4.25 bpw, unweighted means
| Codec | Weight error | Output error | Cosine |
| --- | --- | --- | --- |
| adaptive | 0.079523 | 0.073316 | 0.996296 |
| v3 | 0.090093 | 0.083108 | 0.995335 |
| nf4 | 0.097940 | 0.090147 | 0.994325 |
| uniform | 0.122837 | 0.113658 | 0.990725 |
LUT won 64/65 on mixed embedding proxies. No recurrent forward claim. See results/dory2_4b_quant_blueprint.json for six families and the adapter exception.
## ClockGate | 512 calibration + 512 test positions
Oracle and strict calibration both 0/512 flips and 0% saved. Residual 5/512 and 0.104632% saved. Entropy 8/512 and 3.515625%. Only the hindsight oracle certifies.
## TRIAD-GAUGE | final residual rank PR 2.776, 99% rank 894, d 1536
| N | 16 | 32 | 64 | 128 | 256 | 512 | 1024 | 1536 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Top 1 / 640 | 37 | 61 | 86 | 158 | 398 | 627 | 640 | 640 |
| Top 5 / 640 | 130 | 176 | 226 | 311 | 580 | 640 | 640 | 640 |
Self and shared W0 both 640/640. Raw 4/19, shuffle 6/31 top 1/top 5 hits. First perfect tested N*=1024. Low PR did not predict exact recovery.
Manifest SHA-256 `d566c626857844a0030dc537bb3468285052a377b786fd8948d25fbafebad9ee`
