# Packed LOP3 on an RTX 3080 Laptop GPU, sm_86
- [PR 14](https://github.com/siliconcordat/loom/pull/14) OPEN, MERGEABLE at `d9337e1603d6972e58dcc0e8b04f1d6d34ba791e`. [Tracker update](https://github.com/siliconcordat/.github/issues/7#issuecomment-8020479950)

- K1 PASS. All 35,192 D2 and 65,536 Shannon tables and 16 count states matched. [SASS](lop3-depth2-popcount/receipts/sass.txt) shows five LOP3.LUT, 24 registers, 0 B local and 0 B spills.
- 34,250 require two gates. Bent coverage 864/896. Seven faults caught, 10,000 packed vectors, three modes identical.
- All 24 manifest entries passed. WEIGHTS=0.

- K2 FAIL. Five gates won 2/5 sizes against the packed adder. At 2^24, 42.896 us, 391.11 Gcounts/s, 4.970 Gcounts/J, 0.988x adder, 5.55x byte, 10.66x FP16.

- K3 FAIL. Both packed paths beat dense FP16/FP32 and the conversion control. D2 lost to Shannon in both runs (repeat 25.45 vs 25.23 us).
- Batch 1,024 includes packing through argmax. [Results](lop3-depth2-popcount/STAGE1_VERDICT.json) use sustained energy measurements and model PR 13 conversions at this batch size.

| Path | us | images/J |
| --- | ---: | ---: |
| FP16 | 260.79 | 52,960 |
| FP32 | 993.22 | 13,113 |
| D1 with conversions | 78.36 | 214,269 |
| D1 packed | 31.30 | 961,279 |
| D2 packed | 24.37 | 954,731 |
| D3 Shannon | 24.20 | 921,826 |
| D3 same function as D2 | 30.48 | 912,743 |

K4 PASS for coverage and separation. Separate Fashion-MNIST classifiers, seeds 17, 29, 43. Best of 16 on strict majority 13/15/16, complete graph 12/14/16.

| Mean test accuracy | D1 | D2 | D3 |
| --- | ---: | ---: | ---: |
| 768 features | 0.8144 | 0.8176 | 0.8166 |
| 1,536 instructions | 0.8349 | 0.8176 | 0.8056 |

[Board power](lop3-depth2-popcount/receipts/nvml.json) averaged 64.53 W for D2. Both guarded runs exited at zero allocated bytes and 2 MiB in nvidia-smi. First sampled peak 1.86 GiB.
