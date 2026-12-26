# ASTRA Wave 2C Strike 1 • Hone-X v2 • 2026-12-11
Local main `fddb18ec71be3178bee4126708e203fc0204c8d9` in [astra-w2c-honex-v2](../../astra-w2c-honex-v2/RESULTS.md), from unchanged M2 `916998529a`. No remote, push or PR.
For A then B, P_AB = P_B ∘ P_A, I_AB = I_A ∘ I_B. pull_A(v,x,c) = (v,x,I_A(c)), push_B(v,x,c) = (v,P_B(x),c).
H_AB = take 7 (map pull_A H_B ++ map push_B H_A). T_AB[k] = pull_A(T_B[k]) if present, else mapOption push_B T_A[k].
e = (id,id,[],all none), (A·B)·C = A·(B·C), e·A = A·e = A. I(P(i)) = i, P(c) = x. O(log T) scan depth. 11+7×3+5×4 = 52 B vs M2 35 B.
Pure Init Lean 4.36.0, 64/64 → 120/120 [] including exact K-key retrieval, S₅ and prefix scan. 0/50 unused Prop, 0/365 unused data. Locked fresh kernel replay RC=0.
Q(t)=clamp(⌊t+½⌋,−127,127), a=z₀+b, F(z)=Q(a+Rz/64). R ternary, maxᵢ Σⱼ |Rᵢⱼ| ≤ 32 (large 48). ‖x−y‖∞ ≤ D ⇒ ‖(64a+Rx)−(64a+Ry)‖∞ ≤ 48D < 64D for D>0.
M2 already had mass ≤48. Q(33−z/64) cycles 32↔33. Three groups read only earlier groups, so F³(x)=F³(y) and F³(x)=F⁴(x).
### Raw final accuracy %, RoPE / M2 / v2. Seeds 17,61,103. Same 600×32×16 training streams. n=768 per length except 192 at 4096.
|Task|16|64|256|1024|4096|
|---|---:|---:|---:|---:|---:|
|4-key recall|99.87/69.14/100|35.29/68.49/100|28.26/69.27/100|23.83/70.70/100|—|
|S₅ bijection|3.12/79.69/100|0.52/67.19/100|0.13/67.32/100|1.56/67.58/100|2.08/66.67/100|

Exact 605 B S₅ tables 2/3 → 3/3. Seed 61 [4,0] fixed, 366 → 600/600 edges. Recall 3/3 exact 41 B tables, 12,500/12,500 transitions each. Renamed IDs also exact.
Law-4 • Opaque IDs and prefix labels only. Four slots and first/last alternatives, 120 candidate bijections. Discrete fit adds work outside matched neural MACs. Both readouts exact.
Settled z₃=z₄, M2 → v2 30.55% → 100% (55,348/181,152 → 181,152/181,152), exact 80K 34.01% → 100%, large v2 100%. Most BPB gain by step one.
Tiny Shakespeare BPB, 60,384 targets, T=32, 1,400 updates. RoPE / M2 / v2 at 80,112 / 80,160 / 80,160 params 2.80832 / 2.75020 / 2.73340. Stationary M2 2.73384, within seed spread.
Exactly 80,000 each with tying, LR .008, RoPE / M2 / v2 2.80758 / 2.74971 / 2.73915. Large RoPE 161,640 / v2 161,732 params 2.76060 / 2.68188 BPB.
### C11 -O3 -march=native -ffp-contract=off, i9-11900H, 1 thread, all logits, exact 80K seed 17, median 16 trials. Rates in tok/s. M2 historical column is mixed precision.
|L|M2 RoPE FP32 / HX INT8|INT8 RoPE / v2|v2/R|FP32 RoPE / v2|v2/R|INT8/FP32 R / v2|
|---:|---:|---:|---:|---:|---:|---:|
|16|150853/440426|120165/351681|2.93×|126878/194129|1.53×|0.95×/1.81×|
|64|123531/429429|101470/338376|3.33×|108511/163860|1.51×|0.94×/2.07×|
|256|76335/420039|67155/296439|4.41×|58157/140177|2.41×|1.15×/2.11×|
|1024|30600/393717|21353/235298|11.02×|25727/145773|5.67×|0.83×/1.61×|
|4096|8617/411563|7917/312034|39.41×|7252/164189|22.64×|1.09×/1.90×|

Law-4 • Shared host, different kernels and context. RoPE INT8 dense/QK/AV and 208L B KV with scales, float nonlinearities. FP32 v2 retains Q. Seed 17 RoPE FP32 → INT8 2.812328 → 2.812382 BPB.
CPU only, CUDA_VISIBLE_DEVICES="". LM peak 321.37 MiB. Initial Lean tree sum 1,582,204 KiB exceeded 1.5 GiB. Identical full rerun under 820 MiB cap peaked at 797,920 KiB.
13 checks byte-identical under -I -B, + -O, + -W error. Zero bare asserts. UBSan 6 builds clean. R5 22 HX controls, 5 RoPE mutants, 13 task controls. C/Python bit-exact 1,048,576 logits per mode.
SHA-256 • SHA256SUMS `1edfef23abd120d54cf458a348c9bb3e4696d4336ff658a01247910eb96fe630`
SHA-256 • lean/HoneXCore.lean `0eb5d407c71b500d79f8f6a6ad90d78220da5b18d5e41a6faabcd636d7507190`
SHA-256 • RESULTS.md `bb2a95a38adbd0197cffc10a4479847287c27e4cea038b60621dc8805f734945`
SHA-256 • results/edge.json `f3e58ecfee1af974031f04b5380c3fe03f9daf4a11159035b7d3c04bde7a594d`
