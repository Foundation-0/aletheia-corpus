# Order of work, from the logs

## Author A
- HASHES_A.txt batch 1 (DEFINITIONS_A.md, ra_records.py, ra_math.py, ra_tools.py, ra_trans_probe.py) recorded 2026-11-23T10:39:09Z. The run log says no file under `torus-knot-analysis/` other than the two report texts was opened before that.
- File times agree: ra_math.py 04:38:24 and ra_tools.py 04:39:04 local (UTC minus 6), then sbx.sh 04:39:16. The first outputs that touch corpus tools (out_math_m1.json 04:41:50, out_tools_s19a.json 04:42:08) come after the hash time. The A43 and A44 probes (04:45) and the oracle reads they needed come after it.
- Batch 2 (final hashes) at 10:48:57Z. Changes after batch 1: DEFINITIONS_A.md (two addenda), ra_records.py (set RSb and rule variants added after seeing outputs), ra_trans_probe.py (bio rule). A lists these itself. Rules for A07, A08, A15, the task-log tails and the row set RSb were written or extended after A saw numbers.
- A read the full text of both report files before writing rules, so the claimed numbers were known. A says so.

## Author B
- HASHES_B.txt first block (DEFINITIONS_B.md, part1_B.py, tables_B.py, mathlib_B.py, math_free_B.py) recorded 2026-11-23 10:38:55 UTC. B states that only the report texts and the data formats were read before.
- File times agree: all five files are dated 04:35 to 04:38:49 local, before 04:38:55. The first outputs (out_part1_B.json 04:39:04) follow. The second block (addendum and part1_B_v2.py) is hashed at 10:41:49, after the first comparison, labelled. The third block (after the oracle, audit and test sources were opened for the math instances and the A43 and A44 probes) is at 10:55:03.
- B read the first lines of the task logs before writing the family markers (stated). The ledger parsing bug in v1 (pipes inside backticks) and the Sel-P2 and Sel-R sets were fixed after the first comparison, as an addendum.
- B read the full report text before writing rules, as A did.

## What I could and could not check
- File modification times in the authors' folders are consistent with both logs. They do not prove nothing was read earlier. The order rests on the authors' statements plus those times.
- Both authors, at hashing time, had seen the claimed numbers (reports, CLAIMS). Neither work is blind to the report.
- Both authors ran the sandboxed network denial once. Both state `python3.12 -I -B` and the three extra modes with identical output hashes (A for every script, B for its final scripts).
