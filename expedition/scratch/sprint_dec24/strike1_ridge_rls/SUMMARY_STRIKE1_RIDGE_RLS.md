# Streaming ridge and square-root RLS on RTX 3080 Laptop
Stage 1 FAIL. Seeds 17, 29, 43. Means across seeds unless stated. Correlations 0 / 0.80 / 0.95.  

## Gate 1 PASS. Streaming regression
512 streams, 64 chunks of 64, d=64. Drift SD 0.001, noise SD 0.1, γ=1, λ=0.0001/chunk.  
Final MSE 0.0001806 / 0.0008064 / 0.0031558. Worst 0.00316802 ≤ 0.01 PASS. Worst ratio to window 256 was 0.0019923 < 0.5 PASS.  
FP64 MSE gap 2.6553e-08 and prediction MSE 9.5702e-10 ≤ 0.0001 PASS. Peak error 0.0002310 exceeds 0.0001.  

Minimum speedup over full FP32 4.728x ≥ 2x PASS. Worst time ratio to CG8 0.3103 ≤ 0.80 at matched MSE PASS. Minimum shuffled MSE for keys 1.013412, responses 1.015576 ≥ 0.5 PASS. Stationary d=32 replication PASS.  

At ρ=0.95 on 16 streams per seed, median Woodbury MSE for λ=0.0001 / 0.01 / 0.1 was 0.003103 / 0.029869 / 0.433918. Median trajectory at λ=0.0001, QR Woodbury 389.06 ms vs Cholesky 18.72 ms.  
At λ=1e-8 Cholesky failed in 2/3 sweeps. Woodbury worst final MSE vs FP64 was 0.00592141.  

## Gate 2 PASS. Correlated recall
1,876,928 parameters, 500 updates at 0.80. Each episode writes 48 pairs then queries all 48 in random order.  
Ridge 100.000% / 100.000% / 100.000% (≥95% at 0.80 PASS). DeltaNet 91.649% / 12.697% / 2.707% (<50% at 0.80 PASS). Flash 100.000% / 100.000% / 99.829%. Linear 41.300% / 19.146% / 7.334%. Orthogonal recall change ≤1 point PASS.  

Unequal scaling, relative L2 at λ=1e-12 / 1e-4 / 0.01 / 0.1, full rank 4.9558e-11 / 0.0048915 / 0.22983 / 0.48043.  
Trained reads 3.4682e-10 / 0.029228 / 0.29469 / 0.63573. Rotations preserve the ridge penalty. Unequal scaling changes it.  

## Gate 3 FAIL. CPython at 2,048 bytes
Window 512 / DeltaNet / ridge / hybrid. 1,579,968 parameters each. Same 599 updates and dense work, different mixer costs.  
Bits per byte on 376,707 held-out bytes 2.311526 / 2.471682 / 3.171084 / 2.417513. Beyond position 512, 2.293565 / 2.458078 / 3.163467 / 2.401085.  

At six training seconds per arm, 2.694299 / 3.318310 / 3.596583 / 3.053315. The hybrid uses window, ridge, window.  
Savings vs window (≥0.20) / DeltaNet (>0), required on every seed. Ridge -0.859558 / -0.699401 (FAIL / FAIL). Hybrid -0.105987 / +0.054170 (FAIL / PASS). Exact prefix checks 432/432 PASS. CPU 760/760 PASS. Caught 6/6 faults.  

## Gate 4 FAIL. Forward and backward at 4,096 tokens
Median across seeds, batch 2, three heads of 64. BF16 Flash, FP32 DeltaNet and ridge. Memory includes driver reserve.  

| Mixer | ms/step | MiB | tokens/s | tokens/J |
| :--- | ---: | ---: | ---: | ---: |
| flash | 2.2957 | 605.25 | 3543654 | 45244.7 |
| delta | 12.9852 | 765.25 | 626869 | 8066.7 |
| ridge | 14.8980 | 685.25 | 548971 | 7088.8 |
| ridge32 | 23.7937 | 725.25 | 342765 | 4410.2 |

Ridge C=64 vs Flash 6.490x FAIL, vs DeltaNet 1.147x PASS. Limit 1.35x each.  
Isolated timings per batch of 384 matrices (64×64), Cholesky 1.185 ms, Cholesky solve 1.395, triangular solve 0.830, matrix multiply 0.345.  
Four runs, 491.93 s, 74.08 W, 36442.69 J. Excludes interrupted trial. Peak 2087.25 MiB, 2 MiB used after exit. WEIGHTS=0.  
