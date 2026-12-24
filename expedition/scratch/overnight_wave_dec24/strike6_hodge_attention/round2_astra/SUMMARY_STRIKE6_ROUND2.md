# Hodge-Split Attention on the RTX 3080 Laptop GPU, seeds 0 to 4
| A MSE, five seeds | T6 | T12 | T24 | T48 | Shift T48 |
| :-- | --: | --: | --: | --: | --: |
| `std_mha` | 0.000429608 | 0.192519 | 26.1414 | 480204 | 502196 |
| `std_mha_prenorm` | 0.00053536 | 0.046425 | 0.211426 | 0.200021 | 0.20932 |
| `kf_rev_attn` | 0.000480546 | 0.000622115 | 0.000655501 | 0.0006625 | 0.0107006 |
| `hsa_ungated` | 0.000446459 | 0.000617165 | 0.000684193 | 0.0006909 | 0.0107163 |
| `hsa_conservative` | 0.000416266 | 0.000575166 | 0.000681502 | 0.000700922 | 0.0109284 |
| `hsa_gated` | 0.000416422 | 0.000578248 | 0.000679356 | 0.000699011 | 0.0109145 |

| B, five seeds | T6 % | T24 % | T48 % | T48 MSE | N18 T48 % |
| :-- | --: | --: | --: | --: | --: |
| `std_mha` | 100 | 68.125 | 41.875 | 1.09226e+16 | 47.8125 |
| `std_mha_prenorm` | 98.984375 | 84.21875 | 58.046875 | 0.102407 | 55 |
| `kf_rev_attn` | 39.0625 | 35 | 34.53125 | 0.00548478 | 50.9375 |
| `hsa_ungated` | 100 | 97.34375 | 99.765625 | 0.00295789 | 99.0625 |
| `hsa_conservative` | 100 | 99.375 | 99.609375 | 0.00238873 | 99.765625 |
| `hsa_gated` | 100 | 99.21875 | 99.53125 | 0.00234961 | 99.765625 |

* Strict A FAIL 4/5 (seed 4 grew 2.0257x), B FAIL 0/5 (KF T24 35% outside chance band). Original means A PASS, B FAIL. Sharp beat both MHA controls at T48 on 5/5 in both tasks with matched parameters and 42% to 45% more MACs.
* Resources PASS. NVML 4,673 whole-device samples, 57.7816 W, 0.188550 J/update, 3.771001 Wh including evaluation. Peak 651.19 MiB, fsynced before cleanup, exit 0 B, post-run 2 MiB. WEIGHTS=0.
* [PR](https://github.com/Moissanite-Labs/weft/pull/520) OPEN, MERGEABLE, blocked by the experiments path check. Commit `10c962552ad0e29c5f3ff920c7686222e450949a`. [Tracker](https://github.com/Moissanite-Labs/quant/issues/140#issuecomment-8018233269)
* Exact checks PASS 46/46 in three modes, stdout SHA-256 `0a74742462fbbbf310c22c963ffcff2a2864765ccbc4e6daf7c4b5d573053189`
* Verdict SHA-256 `3def4033a58470ff73848d9a9bd993e887d15ead0a7fe4f68d24053e45f9874d`, NVML SHA-256 `96de9108cd3cf6b9bba2c1d3a3cb515d0c06eb3cc73ba4178ad7a75fd2f0ce5b`
* Verified SHA256SUMS digest `856be301af0fb8dcb45fb6cc2a95265256e219c9df4f754f072e44ca04997928`
