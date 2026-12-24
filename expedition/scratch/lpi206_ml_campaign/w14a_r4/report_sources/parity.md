### R4 · 3/3 byte-identical PASS

| Mode | Guard-inclusive wall time | Result |
|---|---:|---|
| `-I -B` | 210.169 s | A |
| `-I -O -B` | 230.765 s | B equals A |
| `-I -B -W error` | 223.919 s | C equals A and B |

The three guarded runs total 664.853 s. All three pairwise `cmp` calls passed. Each snapshot and the delivery file have 1,900,569 bytes. An independent [audit](w14a_r4/verify.py) recomputed hit counts for 35,816 patch trials, checked full-donor top IDs for the three overlapping W13-A tests, reproduced the panel changes from raw data and verified the final Q lens. The [run script](w14a_r4/run.sh) retains per-mode snapshots and logs.

- JSON SHA-256 `12c9bd8e2edaa6687cfbfdd60728a13769da7f817e53a352be2ddec09776892e`
- Probe SHA-256 `45962621ab2223faa5426416ad105c4837dc85105bc292250a688aa00b38ed5f`
