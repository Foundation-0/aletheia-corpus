# Continuum transformation wave · 12 December 2026
[PR #48](https://github.com/Foundation-0/continuum/pull/48) · `3f9574e8a7b03fd313b1a88d6c8c4d4f3c339df7` · [Study CI, 14 s](https://github.com/Foundation-0/continuum/actions/runs/49026703708) · 27 checks passed. Pages deployment skipped on pull requests.
Strict C11, ASan/UBSan, 17 offline tests per mode and 18 site tests passed. Exact rational parity 5/5, each discrepancy 0/1, byte-identical across three isolated modes.
Nine streams, seven domains. CPU replay 17.75 s, VmHWM 443,464 kB. Z10 4.65–113.39 µs with maximum relative Frobenius error 4.04 × 10⁻¹⁴.
512 draws per family (signed columns, joint rows, Haar). All nulls 0.037–0.429 s per stream, 1.880 s total. Maximum Haar PR/d drift 1.89 × 10⁻¹⁵.
Holm p ≈ 0.017544 (9/513) unless shown. The Haar sparsity test was NULL at p = 1 on every stream.
HC and Q are cubic and quadratic ordered reconstruction, with positive clean and spiked gains required. The paired test requires Q to beat HC on the clean panel. Wrap shows fixed verdict and fixed → adaptive relative squared error.

|Stream|Anisotropy (PR/d)|HC|Q|Paired (p)|Wrap (errors)|CAT (distance)|Spectrum (lower)|
|---|---|---|---|---|---|---|---|
|D1 FlyEM|WIN 0.482|WIN|OBSTRUCTION|NULL 0.01754|OBSTRUCTION 0.5010 → 0.3126|WIN 0.490|WIN 0.80305|
|D2 TESS/Gaia|WIN 0.495|WIN|OBSTRUCTION|NULL 0.11696|OBSTRUCTION 0.5580 → 0.3616|WIN 0.460|WIN 0.84010|
|D3 Heritage|WIN 0.446|WIN|OBSTRUCTION|NULL 0.47368|OBSTRUCTION 0.5581 → 0.3907|WIN 0.401|WIN 0.59870|
|D4a RoPE|WIN 0.742|WIN|WIN|NULL 0.01754|OBSTRUCTION 0.7720 → 0.7260|WIN 0.688|WIN 0.32362|
|D4b KV heads|WIN 0.322|WIN|WIN|NULL 0.47368|OBSTRUCTION 0.1159 → 0.0245|WIN 0.639|WIN 0.37236|
|D5 Brillouin|WIN 0.188|WIN|WIN|NULL 0.47368|OBSTRUCTION 0.1696 → 0.0887|WIN 0.903|WIN 0.32934|
|D5b Frames|WIN 0.110|WIN|WIN|NULL 0.05848|OBSTRUCTION 0.1329 → 0.0791|WIN 1.033|WIN 0.00195|
|D6 abc/MZV|WIN 0.485|WIN|WIN|NULL 0.28070|OBSTRUCTION 0.5597 → 0.4035|WIN 0.607|WIN 0.63587|
|D7 Jing Fang|WIN 0.286|WIN|WIN|NULL 0.02729|WIN 0.2407 → 0.2350|WIN 1.156|WIN 0.35544|

D2 and D4b spent 712 and 311 extra bits at fixed settings. Both selected zero wraps under the same budget. Only D7 retained wraps. The real-cloud rank estimate is descriptive.
MaleCNS had 2,991 backward edges among 39,047 active edges (7.66%). Loop current fell from 0.54029 to 0.42107 after their removal and to zero in the strict DAG. All 25 targets remained reachable.
The study and workflow passed the safety scan with zero secrets, host paths, bare assertions, bytecode or weights. The root scan separately flagged four pre-existing cleanup commands in two other workflows.
[Full tables and curves](https://github.com/Foundation-0/continuum/blob/3f9574e8a7b03fd313b1a88d6c8c4d4f3c339df7/studies/continuum-all-datasets-wave/RESULTS.md)
