# Document recency on English and Python

**FAIL overall, four of five checks passed.** [weft PR 526](https://github.com/Moissanite-Labs/weft/pull/526) · [tracker](https://github.com/Moissanite-Labs/quant/issues/140#issuecomment-8021257352)
Commit `63ab27098d5d587fea811ac40c4ff8be8bb7e4c6` adds `tools/lexfree-mtf-layer2-scaling/`.
Five paired seeds, ideal bits per raw byte including every marker, rank and length.

| Method | WikiText 171k | WikiText 1.51M | CPython 1.51M |
|:--|--:|--:|--:|
| Static 512 | 2.927430 | 2.790078 | 2.323848 |
| Static 2,048 | 2.861802 | 2.703065 | 2.313312 |
| Entropy grouping | 3.043794 | 2.938717 | 2.300881 |
| Recency alone | 2.504867 | 2.321944 | 1.787707 |
| Recency with merges | 2.360099 | 2.279313 | 1.763246 |
| Shuffled | 2.503534 | 2.335377 | 1.781499 |

1. PASS. Identical byte recovery on 720 articles and 174 files. Hot plus warm hit rates were 39.5903% and 66.1584%. Full token ratios to static 512 were 0.995655 and 0.762767.
2. FAIL. English saved 0.510765 over small (p = 6.95e-6) and 0.423752 over large (p = 0.000435), but 0.056064 over shuffled had p = 0.020093, above 0.01.
3. PASS. CPython saved 0.550065 over large (p = 1.58e-5) and 0.537634 over entropy grouping (p = 1.67e-6).
4. PASS. Merging saved 0.042631 on English (p = 0.04317) and 0.024461 on CPython (p = 0.04553).
5. PASS. At 4.49M, savings over large were 0.392854 and 0.410731, each 3/3 wins (p = 0.00172 and 0.01348).

[Scaling curves](scaling.svg) use three paired seeds. Neither dataset brackets equal BPB. The 171k merged model beat the 4.49M static model, which used 26.1946× the parameters and 23.2273× the dense training work. These are endpoint ratios.
All 60 test articles favoured merging over large on average. Hit shares spanned 23.7113% to 64.9021%, with no observed break-even point.
Requiring blank rows around titles removed 31 false boundaries. All 72 English fits were replaced. The 48 CPython fits had identical rebuilt streams.
Both guard sessions totalled 507.37 s and 39,550.12 J including discarded fits. Both ended at zero allocated bytes and 2 MiB device use.
Three interpreter modes agreed on 894 documents and 34 planted faults each. All 20 paired tests matched SciPy. SHA256SUMS verified. WEIGHTS=0.
All 13 GitHub checks passed on the signed commit after retrying a macOS runner capacity cancellation. The temporary clone was deleted.
