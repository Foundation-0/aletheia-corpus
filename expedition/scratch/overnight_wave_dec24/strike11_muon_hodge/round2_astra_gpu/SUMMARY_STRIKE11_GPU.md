# BF16 Muon verification on NVIDIA GeForce RTX 3080 Laptop GPU
Seeds 17, 29, 43. Means across seeds unless labelled. All three gates failed.

**K1 FAIL.** Frozen Qwen2.5-0.5B with a rank-16 final MLP adapter, NuminaMath-LEAN then GSM8K. Each task took 64 updates.
A perplexity change / B loss in nats for bare Muon 5.474760 / 1.992107, projected AdamW 0.501639 / 1.976880, post-projection 0.828172 / 2.040552.

Hard SOCA 1.188492 / 2.021040 retained 89.738% of bare B gain, missing the AdamW target. Soft SOCA -0.622108 / 2.043221 retained 81.871% and lost to post-projection.
Linear A MSE changes for hard / soft were 8.497061e-5 / -4.076104e-5. MLP changes were 0.072714 / 0.009270. Neither passed jointly.

**K2 FAIL.** Trained on four steps of dynamics. Square / attention MSE at 48 was 3129.301720 / 1465333.678548 for bare, 1.221882e-7 / 5.122454e-8 for split and 2.015183e-6 / 1.766800e-6 for Rodrigues.
Capping bare Muon gave 3.350754e-7 / 1.023687e-7. Predicting zero gave 1.222190e-7 / 5.121741e-8. Targets decay nearly to zero.

Outside-block curl fraction was 0.617498 bare, 0.008084 raw split, 0 after explicit projection. Worst rotation defect was 1.220087e-5 FP32 and 0.01781412 BF16 against <0.001.

**K3 FAIL.** Order is 5M, 4M+1g5, 4M+1H, 3M+2H. Matched 180 steps, 368640 training bytes per arm per seed, 16384 held-out CPython predictions.
Spread 1.087559 / 0.962150 / 0.901541 / 0.913785. Tightening 1 / 1.130343 / 1.206334 / 1.190169. GPU time ratios 1 / 0.986498 / 1.947111 / 2.838266.

Validation BPB 3.490956 / 3.487333 / 3.494837 / 3.493583. At common time caps 3.522667 / 3.487333 / 3.607568 / 3.679509. Only Taylor improved mean fixed-step BPB. No causal jitter conclusion.

Main guard run, 487 NVML samples in 48.960561 s, 43.963404 W, 2152.472914 J (0.597909 Wh), peak 1955790848 bytes.
Controls, 136 samples in 13.687796 s, 33.216729 W, 454.663807 J (0.126296 Wh), peak 844300288 bytes. Both exited with 0 torch bytes and 2 MiB in nvidia-smi.

[Lean proofs](https://github.com/Foundation-0/math0/pull/322) at 78cce91dc189. All five corrections included. Original output 242cdb84... reproduced.
Revised 49/49 in three modes with 0 stderr, SHA-256 ec9f50c55a2b4d9f58a782302c13d4b21856dcb2c67f0b6fa90afddcb9bda1ad. Sample recomputed, five alterations rejected.

[PR 522](https://github.com/Moissanite-Labs/weft/pull/522) OPEN and MERGEABLE at ed6d213feb5c4c4cdf81ce559046feba18f53d34. Merge status BLOCKED with checks pending at verification.
[Tracker update](https://github.com/Moissanite-Labs/quant/issues/140#issuecomment-8019123895) verified. Both published bodies matched local files. Prose, lanes, sign-off, 30 tool tests and 14 checksums passed. WEIGHTS=0.

Local [package](package/README.md) and [full verdict](package/STAGE1_VERDICT.json). Temporary clone moved to Trash.
