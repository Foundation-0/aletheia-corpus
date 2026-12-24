# LPI-328a | SchurDiff-0.5B-Coder | STAGE1_FAIL
No Stage 2. Local RTX 3080 Laptop GPU only, offline, zero downloads, $0 spent.
256 CPython files, 16,640 masked IDs, seed 328, B=4, frozen BF16 open-dcoder.
Schur 8 restored 1377 IDs (8.2752%). Confidence 8 led with 1418 (8.5216%).
Vs PACT +1.2981 pp, shuffled Gram +0.0361 pp, confidence 8 -0.2464 pp. All miss +2 pp.
Wins/losses/ties vs PACT 106/102/48 and shuffle 79/88/89. Exact Holm-6 p=1 for both.
The 43 encoding files supplied +235 IDs over PACT. The other 213 supplied -19.
Vs confidence 10, 21 fewer IDs and 20.6805 vs 26.0887 s. Wall saved 20.73%, selector 0.833%.
Literal fit prefixes contain two complete test targets. Removing all three affected rows and
using three unused replacements gave 8.3353%, still below confidence 8 and 10.
Initial small-batch L0 update failed with 1.1875 max logit drift. Separate repair achieved
0.0 drift on 512 batch-round checks, 0.279% less wall warm, 0.808% more including setup.
K-frozen rank-8 Delta-V vs repaired L0 lost 61 IDs and took 1.949% longer. L9 had worst KL.
Guarded runs 229.902 + 108.310 = 338.212 s of 840. Peak sampled 2188.94 MiB.
6764 NVML samples, zero 0xc8 faults or Xids, exit allocated 0 bytes, post-exit 2 MiB twice.
CPU D4 32761/20736, D7 TV 1/2, 41/41 faults caught, zero bare assertions, 3/3 identical.
Run `schurdiff_stage1/verify_schurdiff_s1.sh`. [Report](schurdiff_stage1/SCHURDIFF_STAGE1_REPORT.md) | [Replay](schurdiff_stage1/replay_schurdiff_s1.json)
