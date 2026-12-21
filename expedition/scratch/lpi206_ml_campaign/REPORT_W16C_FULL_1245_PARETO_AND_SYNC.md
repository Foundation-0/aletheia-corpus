# W16-C — Full exact matmul corpus and ledger sync

Full corpus: **1,245/1,245 PASS, 0 FAIL, 0 SKIP**; integer 158, dyadic noninteger 646, non-dyadic 441. Three isolated modes produced byte-identical JSON SHA-256 `4f5d8e2c2292b1635cd8d069f9e34d167e3cc79766bade74675f906c35a97a33`. The 25 selected candidates passed the independent rational reference and 60 altered controls were rejected by both checkers in each run.

The minimum exact growth ratio G/(mnp) is **803/20 = 40.15**, attained by `r10/orly_2026-2x10x12_m184.json`; hence G ≥ mnp on all 1,245 checked inputs. This is a corpus result, not a performance benchmark.

## Method and provenance

Local verifier `w15b3_work/verify_w16c_exact.py` SHA-256 `497c17fb20857be65620ea295b196567c5d99b31e9cbc24db5747784c71fea3c`, derived from the W15-C verifier SHA-256 `9f6a99764240373ab287a7d88a02096f9ac62e54509b2e92a4335a7b4beda8a7`. Its contraction checks scaled-integer Brent identities, with bounds before int64 sparse operations and a Python-integer fallback. The independent reference contracts Fraction coefficients after parsing them once and runs selected candidates in parallel; results aggregate deterministically. No bare assert occurs in the verifier. The 60-scheme revised sample matched the earlier sample byte for byte, SHA-256 `6bdad363050b5c8a3bd1db1ade6fd69ffa13f4561bd3eac9e8309f6375acedaf`. The W15-C log shows its corrected run was still contracting at 1,220 schemes after approximately 593 seconds; no completed reference phase was established then.

No network calls are made by the verification script. Inputs are 1,245 local `r*/*.json` files; corpus fingerprint SHA-256 `4ed3afccd39142894770badb91f63ee2ca558412f73d68488b0e5f36901e0b28`, computed over sorted relative file names, each followed by a NUL and the binary SHA-256 of its content. Modes: `-I -B`, `-I -O -B`, `-I -B -W error`; each used four workers. Three JSON outputs and their full progress logs are retained in `w15b3_work/`.

## Corpus-wide top 10 by effective exponent

$\omega_{eff}=3\log(r)/\log(mnp)$; the ranking is floating-point, whereas identity, growth and Pareto comparisons are exact.

| # | File | Shape | Rank | ω_eff |
|---:|---|---|---:|---:|
| 1 | `r10/orly_2026-12x18x19_m2328.json` | 12×18×19 | 2328 | 2.795563039594824 |
| 2 | `r10/orly_2026-9x19x24_m2328.json` | 9×19×24 | 2328 | 2.795563039594824 |
| 3 | `r10/orly_2026-12x24x31_m4824.json` | 12×24×31 | 4824 | 2.796990495860026 |
| 4 | `r10/orly_2026-12x18x20_m2454.json` | 12×18×20 | 2454 | 2.797323377963848 |
| 5 | `r10/orly_2026-9x20x24_m2454.json` | 9×20×24 | 2454 | 2.797323377963848 |
| 6 | `r10/orly_2026-12x24x26_m4108.json` | 12×24×26 | 4108 | 2.798107294050348 |
| 7 | `r10/orly_2026-12x24x29_m4552.json` | 12×24×29 | 4552 | 2.798366409499613 |
| 8 | `r06/orly_2026-6x9x19_m645.json` | 6×9×19 | 645 | 2.799158637568048 |
| 9 | `r10/orly_2026-12x23x30_m4540.json` | 12×23×30 | 4540 | 2.800174224167495 |
| 10 | `r10/orly_2026-12x18x22_m2706.json` | 12×18×22 | 2706 | 2.800470335974576 |

## Full nondominated frontier

All **29** nondominated schemes among 328 eligible candidates are shown; an independently written exact skyline comparison (`w15b3_work/check_frontier_w16c.py`) matched all 29. They are sorted by decreasing product reduction, then increasing exact G/(mnp), direct addition ratio and filename. Eligibility requires integer or dyadic coefficients, max absolute coefficient ≤ 4, and defined addition ratio. The G ≥ mnp condition holds corpus-wide. The three exact objectives maximize `(mnp-r)/mnp`, minimize `G/(mnp)`, and minimize direct additions divided by `mp(n-1)`. Equal objective vectors are retained. These are arithmetic proxies; practical kernel speed and numerical behavior remain untested.

| Scheme | Shape | Rank | Product cut | G/(mnp) | Addition ratio | Max coeff | Class |
|---|---|---:|---:|---:|---:|---:|---|
| `r02/orly_2026-16x22x25_m4994.json` | 16×22×25 | 4994 | 43.2500% (173/400) | 7740509/2200 | 14767/350 | 4 | pure_dyadic |
| `r10/orly_2026-12x16x29_m3180.json` | 12×16×29 | 3180 | 42.8879% (199/464) | 2718181/2784 | 11231/261 | 2 | pure_dyadic |
| `r10/orly_2026-12x19x24_m3132.json` | 12×19×24 | 3132 | 42.7632% (65/152) | 2992069/912 | 2417/64 | 2 | pure_dyadic |
| `r10/orly_2026-12x20x29_m3987.json` | 12×20×29 | 3987 | 42.7155% (991/2320) | 448867/580 | 217609/6612 | 1 | pure_dyadic |
| `r10/orly_2026-12x19x28_m3666.json` | 12×19×28 | 3666 | 42.5752% (453/1064) | 163237/114 | 92741/3024 | 2 | pure_dyadic |
| `r10/orly_2026-11x32x32_m6478.json` | 11×32×32 | 6478 | 42.4893% (2393/5632) | 6694045/5632 | 67641/2728 | 1 | pure_int |
| `r10/orly_2026-9x22x28_m3192.json` | 9×22×28 | 3192 | 42.4242% (14/33) | 804833/792 | 24607/756 | 4 | pure_dyadic |
| `r10/orly_2026-12x21x22_m3192.json` | 12×21×22 | 3192 | 42.4242% (14/33) | 56949/56 | 76169/2640 | 4 | pure_dyadic |
| `r01/orly_2026-24x15x17_m3530.json` | 24×15×17 | 3530 | 42.3203% (259/612) | 769223/765 | 17347/714 | 1 | pure_int |
| `r05/orly_2026-16x19x27_m4738.json` | 16×19×27 | 4738 | 42.2758% (1735/4104) | 1390525/2052 | 53849/2592 | 2 | pure_int |
| `r10/orly_2026-12x20x26_m3609.json` | 12×20×26 | 3609 | 42.1635% (877/2080) | 68097/208 | 4297/247 | 1 | pure_int |
| `r03/orly_2026-26x26x8_m3207.json` | 26×26×8 | 3207 | 40.6990% (2201/5408) | 103877/338 | 22897/1300 | 2 | pure_dyadic |
| `r02/orly_2026-8x22x23_m2454.json` | 8×22×23 | 2454 | 39.3775% (797/2024) | 633145/2024 | 769/46 | 2 | pure_int |
| `r02/orly_2026-8x22x22_m2360.json` | 8×22×22 | 2360 | 39.0496% (189/484) | 600855/1936 | 1324/77 | 1 | pure_dyadic |
| `r10/orly_2026-7x22x30_m2859.json` | 7×22×30 | 2859 | 38.1169% (587/1540) | 88997/330 | 74183/4410 | 2 | pure_int |
| `r07/orly_2026-6x19x22_m1568.json` | 6×19×22 | 1568 | 37.4801% (235/627) | 10955/66 | 4150/297 | 2 | pure_int |
| `r02/orly_2026-5x20x21_m1386.json` | 5×20×21 | 1386 | 34.0000% (17/50) | 81101/525 | 27719/1995 | 2 | pure_int |
| `r10/orly_2026-5x13x16_m715.json` | 5×13×16 | 715 | 31.2500% (5/16) | 76621/520 | 3317/240 | 2 | pure_dyadic |
| `r10/orly_2026-5x13x15_m671.json` | 5×13×15 | 671 | 31.1795% (304/975) | 101453/975 | 3073/225 | 2 | pure_dyadic |
| `r03/orly_2026-4x11x23_m697.json` | 4×11×23 | 697 | 31.1265% (315/1012) | 26030/253 | 239/20 | 1 | pure_int |
| `r10/orly_2026-2x28x28_m1174.json` | 2×28×28 | 1174 | 25.1276% (197/784) | 12105/112 | 17765/1512 | 2 | pure_int |
| `r10/orly_2026-2x27x27_m1094.json` | 2×27×27 | 1094 | 24.9657% (182/729) | 77111/729 | 1363/117 | 4 | pure_dyadic |
| `r10/orly_2026-2x26x26_m1016.json` | 2×26×26 | 1016 | 24.8521% (42/169) | 66035/676 | 14689/1300 | 4 | pure_dyadic |
| `r10/orly_2026-2x25x25_m940.json` | 2×25×25 | 940 | 24.8000% (31/125) | 61261/625 | 4513/400 | 4 | pure_dyadic |
| `r10/orly_2026-2x24x24_m868.json` | 2×24×24 | 868 | 24.6528% (71/288) | 13445/144 | 6029/552 | 4 | pure_dyadic |
| `r10/orly_2026-2x23x23_m798.json` | 2×23×23 | 798 | 24.5747% (130/529) | 48732/529 | 471/44 | 4 | pure_dyadic |
| `r10/orly_2026-2x21x21_m666.json` | 2×21×21 | 666 | 24.4898% (12/49) | 37774/441 | 207/20 | 4 | pure_dyadic |
| `r10/orly_2026-2x20x20_m605.json` | 2×20×20 | 605 | 24.3750% (39/160) | 33113/400 | 3843/380 | 4 | pure_dyadic |
| `r10/orly_2026-2x10x12_m184.json` | 2×10×12 | 184 | 23.3333% (7/30) | 803/20 | 82/9 | 2 | pure_int |

## Ledger sync and boundaries

W16-A marked DONE in the experimentation queue; 24 open status rows remain. The ideas ledger and audit log record W16-A, W16-B2 and this corpus result. Earlier W16-A and W16-B2 evidence is receipt-reported, not independently rerun here. MLP26 intervention and the submitted Lean results retain their stated finite/formal scope; broad circuit and unformalized math claims remain open. Existing historical audit-log and ideas-ledger hygiene findings were not removed. New entries contain no host paths or secrets.

T4: `CERTIFIED_BEDROCK` for these finite exact identity checks, finite corpus metrics and R4 output parity. General performance, numerical stability and deployment claims: `OPEN_BOUNDARY`.
