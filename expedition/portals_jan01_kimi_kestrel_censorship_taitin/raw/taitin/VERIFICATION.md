# Verification

Each solution carries its code and results under `verification/` in its
folder. Rerunning the script reproduces the results file; the numbers in
the solution page are read from that file.

| Solution | Check |
|---|---|
| 01 Guaranteed ceiling | `solutions/01-guaranteed-ceiling/verification/run.py` → `results.csv`, 0 breaks in 1,380 rows |
| 02 Solution count | `solutions/02-solution-count/verification/run.py` → `results.csv`, median within 0.00015 of 1 |
| 03 Distribution at the door | `solutions/03-distribution-at-the-door/verification/run.py` → `results.csv`, KS ≤ 0.0267 pooled n≥24 |
| 04 Effort | `solutions/04-effort/verification/run.py` → `results.csv`, pooled median ratio 1.0004 |
| 05 Question distance | `solutions/05-question-distance/verification/run.py` → `results.csv`, d2 error 0.000403 |
| 06 Information vs deferral | `solutions/06-information-vs-deferral/verification/run.py`, rule 0.876768, zero guarantee violations |
| 07 SAT door | `solutions/07-sat-door/verification/run.py` → `results.csv`, median/lognormal 0.775–1.075 |
| 08 Formal foundations | `lake build` in `solutions/08-formal-foundations/verification/`, no `sorry` |
| 09 Rejected key archive | `solutions/09-rejected-key-archive/verification/run.py` → `results.csv`, A recognised 948/1000, δ = 0.0320 |
| 10 Collatz descent door | `solutions/10-collatz-descent-door/verification/audit.py` → AUDIT PASS; floor 2×10¹², cycle gate *m* ≤ 10,781,273 |

Python 3.12, standard library only except where a script's header states
otherwise. Scripts write only inside their own folder and carry no device
paths.
