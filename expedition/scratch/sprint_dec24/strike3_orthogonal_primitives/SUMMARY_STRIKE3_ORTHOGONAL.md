# Strike 3 | Orthogonal primitives

**A PASS | 3a FAIL | 3b FAIL | C FAIL**. Each threshold applies to every seed in order 17/29/43.
[HF Job 6b2d22dab24e6835cb641bfd](https://huggingface.co/jobs/ahrazzle/6b2d22dab24e6835cb641bfd) on NVIDIA L4 l4x1, 45m timeout. Running time 255.804 s at $0.80/h.
Prorated runtime cost is exactly 21317/375000 USD (about $0.056845333). [HF billing](https://huggingface.co/docs/hub/jobs-pricing) uses minutes. Five whole minutes would cost 1/15 USD. The invoice amount was unavailable.
PASS 9/9 planted faults caught. Local CUDA hidden. No weights saved. FP32 without TF32 except exact Bayes arithmetic and FP64 checks.
Timings are synchronized median ms over 25 interleaved batches after five warmups. Ratios rounded to six decimals.

## A | Answer-directed Bayes
- Each deck used 8,192 worlds per seed, 31 targets, ten fair nuisance bits and ten probes with 5% flips.
- PASS ≥93% on both decks. Correct cuts 7766/7774/7784, subsets 7776/7752/7750. Minimum 94.60449219%.
- Exact greedy MAP numerators over 317440000000000 are 301358130342982 (94.933887%) for cuts and 301181143738660/301229412812566/301132874664754 for subsets.
- PASS ≥50 pp. Minimum lead 91.21093750 pp. World IG correct 260/256/249 and 262/241/278.
- Random correct 1839/1823/1760 and 7006/7012/7018. Fixed 2514/2496/2458 and 7306/6999/7524. Bisection tied cuts exactly.
- PASS reversal 24576/24576. PASS sham shifts 0/24576. Each deck used 4,096 paired worlds per seed, first-index ties and no training.
- PASS ≤5 ms per 512, worst 4.912244 ms. PASS ≤2× bisection, worst 1.091379×.

## 3a | Packed S₅ scope scan
- PASS zero wrong images in 99,287,040 parallel outputs. PASS zero failed balanced exits in 9,928,704 closes.
- PASS all 166 ordered noncommuting pairs distinguished. Crossing exits left 166/166 nonidentity products. Retraction requires nesting.
- FAIL speed threshold of 1.5× at L=1024. PASS at all longer lengths. Minimum speedups at 1024/4096/8192/16384/65536 were 0.609686/2.452144/4.309114/8.374909/10.711361× including pairing vs faster serial control.

## 3b | Learned SO(4) prefix scan
- PASS matched controls. Four layers, about 5M parameters, 400 updates × 32 words at L=32. Counts below are per 2,048 at L=128 in SO(4), RoPE, GRU, linear SSM order.
- FAIL ≥95% S₅ exact. SO(4) pooled accuracy 0.748698%. Correct 17/17/12, 21/24/13, 20/28/18, 15/16/16. FAIL against controls. SO(4) at L=32 scored 19/16/23.
- FAIL ≤1.15× RoPE inference. S₅ ratios 3.467398/3.417971/3.479062×. Training ratios 2.975832/3.277556/3.287170×.
- PASS Dyck-4 membership comparison. Depth 1 to 4 correct 1025/1025/1024, 1067/1024/1024, 1245/1141/1139, 1098/1606/1644.
- Depth 48 to 64 correct 1024/1024/1024, 1024/1024/1024, 1256/1075/1097, 1024/1024/1024. FAIL Neon’s 95% Dyck target. Finite depth cannot establish an unbounded limit.
- PASS scan check. Maximum serial disagreement 1.907348633e-06. Minimum tested commutator max norm 0.348127127.
- State-dependent branching probe scored 28/27/28 of 2,048. SO(4) also failed to learn S₅ at L=32.

## C | Monotone equilibrium
- Unique signed-path 2-SAT, 12 to 24 variables, 500 training steps. Dense resolvent propagates globally. Four-layer Transformer uses sign-specific neighbor masks.
- The signed Laplacian supplies the path structure. This restricted family gives no evidence about arbitrary 2-SAT instances.
- PASS ≥30 pp exact gain. K=64 solved 2048/2048/2048 vs 0/0/1 of 2,048. Minimum lead 99.95117188 pp.
- FAIL strict gains. K=16/32/64 each solved all 6,144 cases. Worst residuals 3.305835/2.367801/1.512938.
- PASS ≤4 MiB with 34,056 weight bytes, 8514/8713 parameters. PASS symmetric part minimum eigenvalue 0.0099999905 within FP32 tolerance.
- PASS skew test, zero increases over 64 steps. Norms forward 5063845.717519094 and resolvent 1.69338683e-10. PASS positive IFT maximum error 1.542072026e-12 <1e-5.
- PASS comparison. Batch 128 at 24 variables took 2.479404/2.466032/2.493364 ms at K=64 vs 1.48102/1.48979/1.48428 ms.
- Single N=2048 logical operand bytes 1,806,804,244 vs 706,021,412. Timings 12.372855/12.44438/12.412408 vs 5.381208/5.379488/5.385598 ms.
- FAIL measured DRAM ≤0.8× gate, unverified because the driver restricted counters to administrators and Nsight Compute was absent. Logical bytes cannot certify device traffic or cache residency.
