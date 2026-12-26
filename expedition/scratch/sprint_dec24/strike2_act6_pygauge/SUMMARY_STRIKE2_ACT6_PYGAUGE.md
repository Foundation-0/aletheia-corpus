# Strike 2 | Act 5 controls and Act 6 PY-Gauge
**Overall FAIL**. All pairs give English / CPython in BPB unless labeled. Lower loss is better.
[HF Job 6b2d24231ba84414f28eccdd](https://huggingface.co/jobs/ahrazzle/6b2d24231ba84414f28eccdd) ran on NVIDIA L4 (l4x1), 45 min limit, 366.163 s elapsed.
At $0.80/h the elapsed cost is $0.081369556 (366163/4500000 USD exactly at that rate). HF invoice unavailable.
60 fits, seeds 17/29/43, 1,509,760 params, width 128, four layers, 300 updates of 12 × 256. WEIGHTS=0.
Test bytes 1,287,656 / 376,707. Full BPB includes 64 bits per document plus 64 global bits.
## Gate 1 PASS | Past the static window
Stride-one Static_8192 used all 256 prior tokens after warmup. The 160-byte reset baseline scored 2.721775 / 2.454684.
For documents over 2,048 B, 1,216,776 / 353,975 target bytes had full context. Mean window widths were 1099.74 / 1240.04 B.
Sliding minus DocScope_MTF_L2 was +0.239594 / +0.359905. Removing older entries cost +0.317007 / +0.212100 against the +0.12 cutoff.
Within-window hits 26,985 / 10,539, beyond-window hits 29,112 / 4,440. MTF gain over sliding on blocks with a distant hit was +0.267226 / +0.383420.
Equal-byte swap (1,200,482 / 289,272 B) gave L0 minus LC +0.677313 / +0.619713 and Lunrelated minus LC +0.608220 / +0.453655.
Sliding minus swapped was -0.367407 / -0.144427. Also matching slot counts (1,143,977 / 242,047 B) gave -0.371696 / -0.167052.
The collapse test uses the sliding comparator. Swapped caches retained +0.069093 / +0.166058 vs empty, so the empty-cache gap did not fully collapse.
## Gate 2 PASS | Gauge-safe L2
NoL2 minus original L2 was +0.103862 / -0.076613 at reset and +0.059817 / -0.033248 in document scope.
NoL2 minus safe L2 was +0.092894 / +0.062057 at reset and +0.059781 / +0.021656 in document scope. Required +0.05 / 0.00 in both.
## Gate 3 FAIL | Cold start
PY-Gauge scored 2.959481 / 2.353567 against 2.7236 / 2.4565. Tied V=2,048 with 263,040 embedding params, 19.5930% including positions.
Each corpus passed 502 PY prefix checks and caught 8 planted faults. Additional CPU checks rejected 52 illegal merges.
Discounted counts and normalized recency use one expected constant-time lookup per unit. Cache storage grows with distinct units.
## Gate 4 FAIL | Full documents
PY-Gauge 2.414488 / 1.975461 vs sliding Static_8192 2.696496 / 2.408358 and DocScope_MTF_L2 2.477856 / 2.078653. Ceilings 2.373 / 1.971.
Two-sided paired seed tests (df=2) gave p=0.00130606 / 0.00658805 vs sliding and 0.0182027 / 0.0302573 vs MTF. Required p < 0.001 for each win.
PY document training 156259 / 130010 active tokens/s, evaluation 951340 / 948340 tokens/s. Cache preprocessing excluded.
Peak PY document allocation 381.18 / 322.90 MiB. Mean PY document training power 66.13 / 64.18 W.
Device peak 8288 MiB and 74.03 W over 716 samples. Dense training positions matched, active token counts differed.
All corpus hashes, common stream hashes and reset sampling hashes match Strike 20. logs.json includes full output and per-document losses.
Rebuild the receipts with python -B receipts.py and python -B report.py. verify.py cross-checks with SciPy.
