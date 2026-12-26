# Repeated names alongside syntax
All five checks passed on the fixed splits. The run covered 120 fits on an RTX 3080 Laptop GPU.
[weft PR](https://github.com/Moissanite-Labs/weft/pull/525) · [tracker update](https://github.com/Moissanite-Labs/quant/issues/140#issuecomment-8020813937)
Commit `16e0bb5f430e50599fd563c077e9ac230e442750` adds `tools/tiered-mtf-inline-layer2/`.

Mean ideal bits per raw byte over five paired seeds, including length and escaped bytes.

| Method | CPython 171k | CPython 1.51M | Grammar 171k | Grammar 1.51M |
|:--|--:|--:|--:|--:|
| Direct | 2.732781 | 2.439258 | 0.395771 | 0.378750 |
| Entropy routing | 2.684021 | 2.367807 | 0.393228 | 0.354150 |
| Separate | 2.266245 | 2.015201 | 0.335315 | 0.316922 |
| Inline without merges | 2.319106 | 2.043334 | 0.326402 | 0.330808 |
| Inline with merges | 2.219733 | 1.977474 | 0.315948 | 0.314338 |
| Shuffled | 2.322255 | 2.044972 | 0.329181 | 0.326873 |

1. PASS. All 32,222 documents recovered exactly. CPython hot plus warm hits 83.20%, main ratio 0.620816, full ratio 0.724906.
2. PASS. At 1.51M, CPython savings over direct prediction were 0.461784 (paired p = 1.704e-7) and over shuffled merges 0.067498.

3. PASS. Savings over entropy routing were 0.390333 on CPython.
4. PASS. Merging helped both sizes and corpora. At 1.51M it saved 0.065860 on CPython and 0.016470 on grammar.
5. PASS. Inline saved 0.046512 and 0.037727 over separate prediction on CPython.

Whole names replace byte fragments, so the earlier hit rate counts different units. Capacity allocation and sampling also change in the separate arm. The gap cannot isolate mutual information.

Guarded run took 274.506 s at 77.326 W and 5.896233 Wh. PyTorch exit allocation was 0 bytes and nvidia-smi showed 2 MiB.
Three interpreter modes matched for unit tests and corpus replay. All 19 planted faults caught. All 20 paired tests independently verified.
WEIGHTS=0. SHA256SUMS verified. Scores and trace in STAGE1_VERDICT.json and device_nvml.csv.
All 13 GitHub checks passed. The temporary clone was removed.
