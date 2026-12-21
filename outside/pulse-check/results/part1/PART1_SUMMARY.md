# Part 1: exact recount of the report's numbers

Start here. This folder holds the results of Part 1 of the pulse check. Part 1 asks one question. When we count the numbers in the Torus-Knot Pulse reports again, from the frozen record and by our own code, do we get the same numbers?

Part 1 does not test whether the reports' conclusions are right. It tests whether the counted numbers can be reproduced.

## How it was done

- The plan's claims list (`CLAIMS.md`) has 81 rows. They come from four reports, called S19a, S19b, S19c and S19d. Each row is one claim.
- Two authors, A and B, worked apart. Each wrote new code and a written definition for every counted row. Each recorded SHA-256 hashes of the code and definitions before opening any source file of the reports' own check programs (the "oracle"). A recorded its hashes at 2026-11-23 10:39:09 UTC and B at 10:38:55 UTC. The hash files are `author_A/HASHES_A.txt` and `author_B/HASHES_B.txt`.
- Both authors read the report text first. They knew the numbers the reports claim when they wrote their rules. Part 1 is not blind to the report.
- Both ran every command with the network blocked, under `python3 -I -B`, and again in three more modes. Outputs were identical across modes.
- A third worker, the joiner, compared the two result tables row by row and wrote one status per row. The joiner also wrote three fresh parsers of its own for the ledger, the cut at 07:56 and the handoff matching. They gave the same counts as both authors.
- By the lead's ruling the plan's status table was applied literally, with no reclassification by judgment. By the lead's ruling row A28 is RULE_DEPENDENT.
  - REPRODUCED: both authors reach the reported value, even when the rule or row set that gets there was found after the first comparison. Such a row carries the flag "rule found after the fact".
  - RULE_DEPENDENT: only one author's rule reaches it.
  - MISMATCH: neither does, with the source digest matching.
  - NOT_TESTABLE: a statement about access and rules, not about the claim.
  - RETURN_TO_AUTHOR_FOR_DEFINITION: the definition cannot be written from the report text, so the question goes back to the report's authors.
- Flags such as "rule found after the fact" are kept on every row they apply to, with the reason in the row's `note` column. No row was moved to a different status by judgment. Where a different reading could change a status, the `note` column says so.

## Count table

| Status | S19a | S19b | S19c | S19d | Total |
|---|---|---|---|---|---|
| REPRODUCED | 15 | 4 | 5 | 2 | 26 |
| RULE_DEPENDENT | 4 | 6 | 0 | 0 | 10 |
| MISMATCH | 10 | 0 | 0 | 0 | 10 |
| NOT_TESTABLE | 2 | 3 | 2 | 3 | 10 |
| RETURN_TO_AUTHOR_FOR_DEFINITION | 10 | 0 | 0 | 0 | 10 |
| OUT_OF_PART1_CLASS_C | 8 | 2 | 0 | 1 | 11 |
| OUT_OF_PART1_CLASS_D | 1 | 0 | 1 | 1 | 3 |
| OUT_OF_PART1_CLASS_B_PART2 | 0 | 1 | 0 | 0 | 1 |
| Total | 50 | 16 | 8 | 7 | 81 |

The same table is in `COUNT_TABLE.tsv`. The per-row statuses are in `PART1_STATUS.tsv`.

The "OUT_OF_PART1" rows are claims that Part 1 does not test. Class B rows go to the nulls in Part 2. Classes C and D are outside Part 1 by the plan.

### What the 26 REPRODUCED rows rest on

Because the table is applied by its letter, a REPRODUCED row can be one that only a searched-for rule reaches. The 26 split as follows.

| Group | Rows | Count |
|---|---|---|
| Carry the flag "rule found after the fact" or the post hoc label | A02, A03, A06, A09, A10, A11, A13, A14, A17, A18 | 10 |
| Rest on author A's run alone | A47, B16, C01, C02, C03, C05, C07, D03, D05 | 9 |
| Neither | A01, A05, A43, A44, B01, B03, B11 | 7 |

The 9 single-author rows rest on author A alone, because plan section 4.3 names no second runner and the table's "both authors" could not apply.

The 10 flagged rows have these reasons.
- A02, A06, A10, A11, A13, A14 and A17 rest on the 280-row ledger set that both authors found after seeing the plan's 279-row set. A12 (a MISMATCH) rests on it too.
- A03 and A18 use author A's per-log exception for task-2846, which the report text names, and author B's marker list. Both were written after seeing the log headers.
- A09 is the case a reader should look at first. Both authors reach the reported 7,091 seconds only by ending the wait at the cutoff, one of three end rules, chosen by match. Under the plan's pinned matching rules M-A and M-B the same handoff (post 925) resolves at post 936 after 681 seconds. So 7,091 is not a latency under the pinned rules. The status follows the table.
  The reading that reaches the reported value is not the pinned one.

Row A28 is RULE_DEPENDENT by a ruling about transcript material. The plan says biomedical and oncology material is not opened, but gives no threshold.

Author A counted all 17 agents after a few keyword hits in 8 files. It reaches the report's values. Author B withheld one agent's transcript under a density rule it set after seeing hit counts. It could not test the totals. Both handlings are reported in `MATERIAL_RULE.md`. The join worker had left A28 as pending. Row A48 follows the same ruling and is RULE_DEPENDENT.

## The ten MISMATCH rows

A mismatch is a statement about a number in a report. It says the number did not come out of the record under the plan's rules. It does not say anyone erred or that a conclusion is false.

The source digests for the board, the ledger and the task logs matched, so these are not cases of a different source.

| Row | The report says | Recount | Rule |
|---|---|---|---|
| A04 | Coordinator transcript: 5,091 steps. Swarm total: 44,040 steps. | 5,092 coordinator steps (both authors). Swarm total 44,041 (author A only, since B could not total). The coordinator's digest also differs. Planner turns, tool-call turns and calls equal the report. | A step is a transcript line with `created_at` not after the cutoff (plan 4.2 and 4.5). |
| A07 | First-round group R1: 182 rows (105 verified, 76 partial, 1 falsified). Third round: 13 rows (12 verified). | R1: 180 rows (103, 76, 1), by both authors and the joiner. Third round under B's numbering: 15 (14 verified). The category counts equal the report. | Plan 5.2 first-round test. |
| A12 | After the cut at 07:56, first-round group: 50 of 65 (76.92%). | 48 of 63 (76.19%). Before the cut, 55 of 117, equals the report. The same two rows explain A07 and A12. | Plan 5.2 first-round test, strictly-earlier cut, undated rows placed by their announcing post. |
| A31 | 230 handoffs matched (203 before the second verifier, 27 after). 4 pauses over 3 hours. | Matched 213 (204 before, 9 after) under rule M-A and 214 (204, 10) under M-B. 230 handoffs found in all (216, 14). 2 pauses. | Plan 5.2 rules M-A and M-B. |
| A32 | Mean latency before, 165017/203. Active-only mean before, 117940/199. Mean after, 14455/27. Longest before, 12,638. Longest after, 1,660. Peak queue, 7 before and 4 after. | Mean before 200441/204. Active-only mean 59397/101. Mean after 7636/9. Longest before 68,587. Longest after 2,245. Peak queue 15 before and 18 after. | M-A and M-B give the same figures here. |
| A33 | Mean latency changed by -9.67%. | +44.3% under M-A and +40.3% under M-B. The sign is opposite. | M-A, M-B. |
| A34 | Median changed by -12.38%. | +78.0% under M-A and +74.8% under M-B. The sign is opposite. | M-A, M-B. |
| A35 | 90th percentile changed by -0.34%. | Nearest-rank: +111.6% (M-A) and +7.4% (M-B). Interpolated: +28.4% and +17.9%. The sign is opposite. | M-A, M-B, both percentile rules. |
| A36 | Longest latency fell from 3,867 to 1,660. | 7,038 to 2,245. Both numbers differ. The direction is the same. | M-A, M-B. |
| A37 | Peak queue fell from 7 to 4. | 15 to 18. The direction is opposite. | Plan 5.2 queue depth. |

The report's own typed numbers agree with each other. For example, 14455/27 against 117940/199 gives the reported -9.67%. The recount does not give them.

## Does any reading reproduce the report?

The joiner looked for the strongest reading under which each reported number comes out. Details are in `MISMATCH_NOTES.md`.

- A04: one reading does. Drop the coordinator's last line, whose status is RUNNING. Then the step count is 5,091 and the digest equals the report's.
  - Author B found this by searching over dropped lines after seeing the numbers. It was not a rule fixed beforehand.
  - The reading has to assume the report's digest was taken from a snapshot made while that step was still running, or that the report's tool leaves out unfinished steps.
  - It was tested on the coordinator only.
- A31 to A37: none does. One partial coincidence exists. Cutting the 230 handoffs at post 825 instead of post 908 gives 203 before and 27 after, the report's split. For any target count some cut produces it, and the report's own heading says the second verifier arrived at post 908. At post 825 the latency figures still do not match.
- A07 and A12: none does. A reading would have to treat two specific verified rows after 07:56, out of five candidates, as first-round. The row labels do not show that.

If the plan's first-round rule (5.2) does not bind Part 1, then the round part of A07 and A12 becomes a definition question and returns to the authors.

## Rows returned for a definition

These 10 rows cannot be recounted because the report does not say how to count. They are open questions to the report's authors. They are not findings against them. Each lists what is missing.

| Row | The definition that is missing |
|---|---|
| A08 | How a "pass" is counted in the distribution of passes per audit. The 113 verified audits and the four never-verified ids reproduce. Several different pass rules, tried by the two authors and the joiner, all miss the reported distribution. |
| A15 | What counts as an incident of a file changing in the middle of an audit. No written rule gives 1 and then 0. |
| A19 | What counts as a "catch" on an external run. The two raters on author B's side differ by 25 catches on 41 completed runs. |
| A22 | The signature definitions, and the table of which agent found each incident. |
| A25 | The rules for removing duplicates and for matching citations. |
| A26 | The same as A25. |
| A29 | The rule for the polling-task count (reported 32 of 108, where the authors get 30 and 25) and for the other three task categories. They are hand labels. |
| A39 | The rule that puts each row in one of the four buckets. The totals reproduce. |
| A49 | The bucket rule. |
| A50 | What counts as a "catch" on an external run, as in A19. |

## Rows that could not be tested

| Row | Reason |
|---|---|
| A23 | The incident-level table is missing. |
| A27 | Incident counts per defect class cannot be recounted from the record. |
| B02 | The wave-2 pair (89 and 141) is not in the pinned tree, which holds one graph file. The other pair (74 and 116) and the count of 7 reproduce. |
| B04 | The claim concerns the 89-node graph, which is not in the pinned tree, as for B02. Edge rules are also undefined. On the plan's node mapping both authors find an edge for three of four seams in the later graph, against a claim of zero. This is not counted as a mismatch. |
| B12 | The two-rater support check was not run. Live outside repositories cannot be reached offline. |
| C04 | Needs network. |
| C06 | The mutation tool is absent from the check machine. |
| D01 | The mutation tool is absent. |
| D02 | The swap kills belong to Part 5. |
| D04 | The tool is absent. |

The mutation kill counts in the reports (98 of 98, 17 of 17, 105 of 105, 10 of 10) were not tested, because the tool is absent. They are neither reproduced nor mismatched.

## What Part 1 does not show

- It does not show that any claim is false, or that any reported conclusion is wrong. It reports which counted numbers came out of the record and which did not.
- It is not blind. Both authors had read the report text. The order of work rests on the authors' own statements and on file times that agree with them. See `ORDER_OF_WORK.md`.
- Many rows were reproduced only under a rule found after the first comparison. Those carry flags. The 280-row ledger set is the main case. Rows A02, A06, A10 to A14 and A17 depend on it and carry the post hoc label. See the split under the count table.
- Two authors applying the same rule that the plan fixed is weaker than two independent rules. The joiner noted this.
- The 14 rows from the corpus tools (A47, B16, C01 to C07, D01 to D05) rest on a run by author A alone. Plan section 4.3 does not say who runs them, and B left them.
- Rows B05 to B10 (mathematics) are RULE_DEPENDENT only because one author read the instance data from the oracle after its hashes were recorded. Author A's own one-step computation of the g5 value in B06 differs from the report by one unit in the last place (8750753/2^24 against 273461/2^19). Author B reaches the report value with a stepwise recurrence taken from the oracle.
  No other printed value was contradicted. A reconstruction of data the report does not print (graph instances, the matrix T_J0) is not counted as reaching, so B05, B09 and B10 stay RULE_DEPENDENT. This differs from the task-2846 exception, which the report text names.
- The transcript totals depend on the material ruling above.
- Nothing here touches the class b nulls (Part 2), the blind readers (Part 3), the known-answer histories (Part 4) or the upgrade modules (Part 5).

## Files

- `PART1_STATUS.tsv`: one line per claim row, with the value each author reached, the rule used, the status, the reason, the flags and a note.
- `COUNT_TABLE.tsv`: the count table above.
- `DISAGREEMENTS.md`: where the two authors differed and how each row was settled.
- `MISMATCH_NOTES.md`: the ten mismatch rows, with the strongest reading tried for each.
- `AMBIGUITIES.md`: 26 places where the plan or the report was silent or unclear.
- `MATERIAL_RULE.md`, `ORDER_OF_WORK.md`: the material rule and the order of work.
- `author_A/`, `author_B/`: for each author, the definitions, the hash file, the results, the run log, the code and the count outputs.
- Three scripts (`author_A/sbx.sh`, `author_B/sb_B.sh`, `author_B/parity_B.sh`) no longer match the hashes in the authors' hash files, because a path in each was rewritten. `SANITISED.md` gives the hashes before and after.
- The amendment entries for this part are entries 3 to 13 of `AMENDMENTS.md`, two folders up.
- The authors' own definitions and run logs (`DEFINITIONS_A.md`, `RUNLOG_A.md`, `DEFINITIONS_B.md`, `DEFINITIONS_B_addendum.md`, `RUNLOG_B.md`) are kept verbatim as hashed records. They fail the prose check on punctuation and are not edited for style.
- `SANITISED.md`: every change made to the files for publication, and what was left out.
- `SHA256SUMS`: hashes of every file in this folder.

## Slips in the included files

- `MISMATCH_NOTES.md` said 13 of 16 compared agents have equal digests. It now says 13 of 17, which is what the status table and author A give. Author A compared 17 agents and finds 13 equal. Author B opened 16 and also finds 13 equal, so its own text "15 of 16" in `RESULTS_B.tsv` is wrong on digests.
  In both cases the unequal ones are the coordinator and three agents named in the secret-scrub receipt (fractals-probe, gravity-probe, peer-weaver).
- `author_A/RUNLOG_A.md` names three empty files that its own shell loop made. They are left out of this folder.
