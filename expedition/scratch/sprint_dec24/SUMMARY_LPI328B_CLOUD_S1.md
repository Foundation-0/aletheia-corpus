# LPI-328b · Crystalline Context · STAGE1_FAIL
[HF job 6b2d62f31ba84414f28f9992](https://huggingface.co/jobs/ahrazzle/6b2d62f31ba84414f28f9992) · l40sx1 · COMPLETED · 1 launch, 0 retries, 30m timeout.
174.442 s elapsed including scheduling. Runtime 83.255 s × $1.80/3600 s ≈ $0.04163.
Seed 328 · 28/28 checkpoints verified · 25/35 FFN blocks outside L0, L26 and L27.

| Arm | C4 mean NLL (600) | WT2 mean NLL (4) | C4 PPL | WT2 PPL |
|---|---:|---:|---:|---:|
| Full W4 | 2.8785066103 | 2.8867589062 | 17.787689 | 17.935086 |
| B | 3.3908499336 | 3.2070723958 | 29.691177 | 24.706649 |
| Memoryless | 3.3929903053 | 3.2077219350 | 29.754795 | 24.722702 |
| Swapped fit | 3.3907902172 | 3.2045964588 | 29.689404 | 24.645553 |

Exact one-sided tail $T(w)=2^{-600}\sum_{k=w}^{600}\binom{600}{k}$. A and C each have two p=1 slots.
- B vs memoryless W/L/T 353/247/0, raw p = T(353) ≈ 8.653618693e−6, Holm-6 p = 6T(353) ≈ 5.192171216e−5, PPL gain +0.213808%.
- B vs swapped fit W/L/T 295/305/0, raw p = T(295) ≈ 0.673292531, Holm-6 p = 1, PPL gain −0.005972%.

KILL_QUALITY · 1/6 passed. Only memoryless Holm passed. Both gains <1%, C4 ratio 1.669198× >1.12×, WT2 PPL >20.1.
Free KL, frozen-mask KL and full-decode speedups vs Full W4 at B=8 and B=32 were unmeasured under the mandatory stop.
63/196 packed-weight and scale hash pairs matched laptop V5. Worst packed projection relative error 2.0511e−5 <0.001.
NVML 1,092 samples at 19.99997 Hz, 52°C peak, 0 faults, 0 Xids. Peak VRAM 5,964.1875 MiB NVML, 4,228.489 MiB PyTorch. Exit 0 B allocated, 0 MiB post.
Offline R4 PASS 3/3 identical, 59/59 faults caught, 0 bare asserts. Stdout SHA-256 `3f74f79e8b9ff7332e0bc563d9a2248ee11f69dbbf742e99042341560f082891`.
- [Report](crystalline_context_s1/cloud_out/CRYSTALLINE_STAGE1_REPORT.md) SHA-256 `17ea4b39dfacaaad6b50da81a72d7d4758273da18de9cd012eb62420910ab605`
- [Replay](crystalline_context_s1/cloud_out/replay_crystalline_s1.json) SHA-256 `48a17c0f8c6a7051673e96844911cccaa60154efd059e7593c40b7850d528fd1`
