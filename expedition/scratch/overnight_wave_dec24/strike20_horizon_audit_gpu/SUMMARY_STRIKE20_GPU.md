# Word list horizon audit
[weft#527](https://github.com/Moissanite-Labs/weft/pull/527) · [quant#140](https://github.com/Moissanite-Labs/quant/issues/140#issuecomment-8021971978) · `f4bd16755b7a433f4aa4a75f03166f56ee7c1b84`
Overall FAIL. Byte recovery PASS, static comparisons FAIL, English merging PASS, horizon measurement PASS.
Savings in ideal bits per byte. The last column gives the absolute cost with 8,192 entries.

| Input and limit | Delta_symbolic | Delta_L2 | Delta_horizon | Total | Static gain | Static 8,192 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| English 256 | -0.083607 | +0.122169 | +0.503514 | +0.542075 | +0.291576 | 2.723618 |
| CPython 256 | +0.179856 | -0.061853 | +0.499954 | +0.617957 | +0.246763 | 2.456540 |
| English 512 | -0.023952 | +0.149684 | +0.434810 | +0.560543 | +0.305511 | 2.695893 |

Earlier blocks explain 92.89% of English savings at 256 (p=3.4503e-13), 77.57% at 512 (p=0.0027015) and 80.90% of CPython savings at 256 (p=5.8414e-6).
These fractions apply to the new 160/320 byte blocks. The original 96-position study used a different width, training schedule and segmentation. The document list grows with distinct units.
Reset with merges vs static 2,048 and 8,192 at 256 saved +0.038562 and -0.253015 on English, +0.118003 and -0.128760 on CPython.
English 256 vs no merges and shuffled gave reset p=1.2694e-7 and 7.2214e-8, document p=8.6131e-7 and 1.3025e-6.
136 fits, 10/5/3 paired seeds, extra document shuffle for English 256. Width 128, 1,509,760 parameters, matched dense work. Static 8,192 used 69.46% for token embeddings.
All 720 articles and 174 files recovered. 960 prefix mutations, 36 faults rejected per mode, identical stream hashes across three modes, zero bare asserts.
Guarded RTX 3080, 253.74 s, 5,048 samples, 19,820.53 J, 5.5057 Wh. Verdict flushed before teardown. Zero live bytes, 2 MiB after exit.
WEIGHTS=0. SHA256SUMS verified from the committed archive. Temporary clone removed. [Local evidence](audit/README.md).
All 13 GitHub checks passed on the PR head.
