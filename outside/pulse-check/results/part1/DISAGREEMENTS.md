# Disagreements between author A and author B

> Status note added at packaging. By the lead's ruling the plan's table in section 4.4 is applied by its letter. If both authors reach the reported value, the row is REPRODUCED even when the rule or row set was found after the first comparison, and it carries the flag "rule found after the fact". If only one author's rule reaches it, the row is RULE_DEPENDENT. No row is moved by judgment.
Where this page gives a different status, `PART1_STATUS.tsv` rules. The rows changed from the join worker's rulings below are: A02, A03, A09 and A18 (now REPRODUCED, with their flags), A48 (now RULE_DEPENDENT, as A28) and B04 (now NOT_TESTABLE, as B02).

Method. I compared the two RESULTS files row by row (81 rows each). Status proposals differ on 35 rows. Another few rows carry the same status but different values. For each I read both definitions and the code, and where it mattered I ran an independent implementation of my own (the joiner scripts `j_*.py` in this folder, written fresh, run in the sandbox).
My three independent re-implementations agree with both authors on: the ledger row set and digest (280 rows, 261/19, digest 21d02037...0b49), verdict counts 196/83/1 and 143 under R-A, the 187/93 cut and the four class pairs, R1 total 180 and post-cut R1 48/63, and the handoff matching under M-A and M-B (216 pre and 14 post handoffs, 204/9 and 204/10 matched, sums 200441 and 7636 and 8253,
maxima 68,587 and 2,245).

Joiner policy, stated once. The plan's table is applied literally. REPRODUCED needs both authors to reach the exact value. A selection among variants that the plan itself says the report's counts decide (the 07:56 boundary and the verdict rule R-B) is accepted and flagged. A value no pre-written or later-tried rule reaches, with a plan-pinned rule available, is MISMATCH.
A quantity with no written rule in the report is RETURN_TO_AUTHOR_FOR_DEFINITION, not MISMATCH.

## 1. Rows B did not run (not real disagreements)

A47, B16, C01, C02, C03, C04, C05, C06, C07, D01 to D05: author B treated plan section 4.3 (run the corpus tools) as author A's work and left the rows blank. The plan does not say who runs 4.3 (see AMBIGUITIES). These rows rest on author A's single run. A's 4.3 findings stand as the status, flagged "single author". A's own C07 label (RULE_DEPENDENT) is not a plan status for a one-author run.
I gave REPRODUCED for the receipts and NOT_TESTABLE for the gate counts that need the absent audit tool.

## 2. Ledger row set and digest

A02. A: RULE_DEPENDENT. B: REPRODUCED. Both reach the same 280-row set and the same digest. Neither pre-written set (plan P2: 279 rows) matches. Both added AUDIT-117 (stamped 13:23) after seeing 279, and both flagged it. B argues a 256-bit match cannot be chance, and I agree. My own parser reproduced it.
But the plan's pre-written candidates differ only in header handling, the two five-column rows and sort order, so adding a row stamped after the stated cutoff is outside them. The CLAIMS row itself says "through AUDIT-117", so the set is text-derived. Ruling: RULE_DEPENDENT, flagged after the fact, with the note that the set is confirmed by digest.
The plan does not decide whether a text-derived post hoc set counts. A06, A07 category, A10 to A14 and A17 use this set and are flagged accordingly. Finding to carry: AUDIT-117 carries a minute stamp (13:23) later than the report's cutoff 13:22:59, so the report's "pre-cutoff 280" includes one row that is stamped after its own cutoff at minute resolution.

## 3. Task-log family rules (51 external runs)

A03, A18, A19, A20, A21, A50.

- A03 and A18. A: RULE_DEPENDENT (first-line rule gives 50 external. 51 only if task-2846 is counted as claude from the report text). B: REPRODUCED (marker list gives 51). Task-2846 begins with a "# Verdict" line, not a CLI header. B's list contains a "# Verdict/**Verdict/## AUDIT with no other marker" rule that B wrote after seeing log headers. Both routes are after the fact.
  The digest and the 108 count reproduce in both. Ruling: RULE_DEPENDENT for the 51/57 split. A03 digest and 108 alone would be REPRODUCED.
- A19. A: RETURN (catch undefined). B: MISMATCH (neither of its two raters reaches the external subtotal). The report gives no rule for "catch" on an external log. B's two raters disagree with each other by 25 catches on 41 completed runs (R1 7, R2 32), which shows the label is not recoverable from text alone.
  A's runs, completed, timeout and CLI-fail columns reproduce for all 8 external families, with rules written after seeing log tails. Ruling: RETURN. Internal rows (261/78/183 and 19/6/13) reproduce in B only. A did not recount them. Plan 4.4 puts A19 under "two raters label runs", so the row is a LABEL row. No rule, so RETURN.
- A20. A: RULE_DEPENDENT. B: MISMATCH. A reaches both 34/35 and 7/16 with the task-2846 exception and tail rules. B's R1 reaches 34/35 but gives 12/16, R2 gives 32/35 and 9/16. Under the plan table only A reaches, so RULE_DEPENDENT. B's MISMATCH label is too strong because its raters are not pinned rules.
- A21. Same status (RULE_DEPENDENT), different values: A gets 10/51 with 5 timeouts and 5 CLI failures, B R1 gets 5 (3+2), B R2 gets 10 (6+4). Only A reaches the 5/5 split.
- A50. A: RETURN. B: MISMATCH (R1 4/34 vs 3/12, R2 25/32 vs 7/9). The claimed 13/34 and 5/7 need "catch", which is not defined. Ruling: RETURN. If the lead rules that "verdict is not clean" is a derivable rule, both B raters fail it and A50 becomes MISMATCH.

## 4. Round and pass rules

A07. A: RETURN. B: MISMATCH. Category counts and their V/PF/F splits reproduce in both. For rounds, plan 5.2 pins the first-round test (id ends in a round token `R[0-9]*[a-z]?` after a digit or hyphen). Every other row is first-round. Both authors count 180 first-round rows. The report says 182. The plan does not number later rounds. A's suffix numbering (R gives R2, R2 gives R2) gives R2 94.
B's Rnd-A (R gives R2, R2 gives R3) gives R2 77, R3a 2, R3 15, R4 4, R5 2, which equals the report in four of six buckets and is off by two rows between R1 and R3 (both VERIFIED). So B's numbering is the better one and A's is wrong for this report, but neither equals the report.
I tried a reading that the report counts a hyphenated "-R2" row as first-round when no earlier row has the same stem: it moves 3 rows after the cut and 4 in all, not 2. Five verified "-R2" rows sit after 07:56 inside the 280-row set (REVIEW-CAVE-PR8, REVIEW-WARPDRIVE-PR10, REVIEW-CAVE-PR5, PR-BAYT-N5-FIX, PR-WEFT-224-FIX). No rule I could write picks out exactly two of them.
Ruling: MISMATCH on the R1/R3 entries because the first-round count is fixed by plan 5.2 and both authors agree on 180. The plan does not say whether 5.2 binds Part 1. If the lead rules it does not, the row is RETURN (A's status).

A08. A: RETURN. B: MISMATCH. 113 verified and the four never-verified ids (001, 003, 114, 116) reproduce under both authors' second-id variant. The pass distribution is 46/65/1/0/1 (A V2 and B pass-seq) or 46/63/3/0/1 (B pass-round), against 43/60/6/2/2. I tried three more groupings (core-prefix file order, time order, any id containing the number): 47/62/1/0/1 with 111 verified.
I also tried "pass = position of the first VERIFIED row after which no later row of that core number is non-VERIFIED" (a stable-final reading): it gives 46/61/1/2/1 with 111 verified, mean 184/111, and it puts AUDIT-089 and AUDIT-093 at pass 4 and AUDIT-104 at pass 5 as the report's text names them, but AUDIT-101 not at pass 5, and the totals still differ from 43/60/6/2/2.
So that reading is the nearest I found. It does not reproduce the row. The pass rule is flagged DEF in CLAIMS and is not given. Ruling: RETURN. Five different pass rules by three people all miss, so this is the likeliest row to turn into a mismatch if the author supplies a rule and it still fails.

## 5. Cut-rule rows

A11, A13, A14. A: REPRODUCED. B: RULE_DEPENDENT (because the counts equal only under the rule that gives 187/93). Plan 4.4 says the report's 187 and 93 decide which cut rule is the report's own. So the choice is the plan's, not a free fit, and both authors reach the counts. Ruling: REPRODUCED. A10 (both RULE_DEPENDENT) gets the same ruling. Under "not later" the split is 188/92.

## 6. Transcripts

A04. A: MISMATCH. B: RULE_DEPENDENT. Common ground: planner turns, tool-call turns and calls equal. Coordinator steps 5,092 vs 5,091. Coordinator digest differs. B found that dropping the last kept step (status RUNNING) reproduces both the count and the digest. I ran B's script `tx_variant2_B.py` against B's copy: it prints one match, index 5091 of 5092, step type GENERIC, status RUNNING.
That is a reading found by a search over dropped lines after the fact, so it is not a rule fixed before comparison, and it was tried on one agent only. Under the plan rule the entry is a mismatch (typed value vs recount, plan 4.7). Ruling: MISMATCH, with the reading in MISMATCH_NOTES. Slip in B's text: its A04 reason says "15 of 16 opened agents equal on ... digest prefix".
B's own output file shows digests equal for 13 of 16 opened agents: coordinator, fractals-probe and gravity-probe do not match. A states 13 of 17 matching and says fractals-probe, gravity-probe and peer-weaver differ and appear in the secret scrub receipt. I read the receipt's redacted-file list and it names those three transcripts (not the coordinator).
So their digest differences are scrub-explained (NOT_TESTABLE per entry), and only the coordinator's is unexplained. B's step and call counts for those agents are correct.

A28. A: REPRODUCED. B: NOT_TESTABLE. This is the material rule difference, see MATERIAL_RULE.md. Not settled by the plan.

A29. A: RULE_DEPENDENT. B: MISMATCH. Transcript parts: A reproduces all (verifier 3954/1512 and 70.30%, monitor 187 per post and 9.46%, coordinator 665/1,369). B reproduces all but 9.46%, which needs the withheld agent. Polling count: A's first-line rule gives 30, B's gives 25, the report says 32. I tried five simple first-line and any-line variants: 23, 23, 31, 31, 34. None gives 32.
The report says these categories were hand-assigned. Ruling: RETURN for the polling and category counts. B's MISMATCH label treats an author-invented rule as pinned.

## 7. Graph rows

B02. A: RULE_DEPENDENT. B: NOT_TESTABLE. Both find 74 nodes, 116 edges, 7 round2_ready edges, in the only graph version in the record. The 89/141 wave-2 pair is not in the pinned tree. The plan's NOT_TESTABLE covers an unreachable source. Ruling: NOT_TESTABLE, with the note that the 7 round2_ready edges the claim attaches to wave 2 exist in the wave-3b file.

B04. A: RULE_DEPENDENT. B: RETURN. The plan fixes the seam names but not what an edge for a seam is. A matches tokens to nodes and finds 1/1/0/1 edges between nodes matched by different tokens (20/22/14/24 touching a matched node). B finds 1/2/0/1 (any-field) or 1/1/0/1 (id-only).
So on the authors' natural reading, three of four seams have at least one edge in the record's graph, against a claim of zero. Two things stop me calling it MISMATCH: the edge rule is undefined, and the claim says "before" while the file is the later wave-3b version, so the version the claim refers to is not in the record. Ruling: RETURN, and the number is kept in MISMATCH_NOTES as a conditional.

## 8. Mathematics rows

B05, B06, B07, B08, B09, B10. All values the report prints that either author could compute are equal to the report. The difference is data access. B read the instance definitions (graphs, matrices, parameters) from the S19b oracle after its hashes were recorded, which the plan allows.
A did not, and so reconstructed or skipped: three G5 instances (A found 14 candidate graphs, all giving the printed values), two warp networks, the T_J0 matrix (A reconstructed it from the printed norms and got the printed peak), a g5 recurrence (A's one-step floor of g5 is 8750753/2^24, one unit in the last place from the report's 273461/2^19.
B's stepwise recurrence from the oracle gives the report value), and two items in B08. Author statuses: B05 A RD, B REPRODUCED. B06, B07, B08 both REPRODUCED by label. B09 A RETURN, B REPRODUCED. B10 A RD, B REPRODUCED. A labelled B06 to B08 REPRODUCED while holding gaps it called RULE_DEPENDENT on B05 and B10. That is inconsistent.
Ruling: all six RULE_DEPENDENT by one policy (only B reaches every printed value. Difference is data access, not method). No value is contradicted. If the lead rules that oracle-supplied instance data is as good as report data, all six become REPRODUCED.

## 9. B12 and B13

B12: A NOT_TESTABLE, B RETURN. Neither ran a support judgement. Both confirm every cited post, audit id and file exists. The plan wants two raters, so the judgement is undone work, not a missing definition. Ruling: NOT_TESTABLE (raters not run. External repositories offline). B13: A out of Part 1, B NOT_TESTABLE. It is a Part 2 row. Ruling: out of Part 1.

## 10. Same status, different values (worth knowing)

- A15. A's board-post rule finds AUDIT-097 and AUDIT-103 before 07:56 (2) and 0 after. A's ledger-text rule finds 0 and 0. B's keyword rule finds one core number before and one row after, and misses AUDIT-103. The report says 1 (AUDIT-103) and 0. Note that task-2846 (the log the report names) says package files changed mid-audit. None of the three rules is the report's. RETURN.
- A09. A and B both reach 7,091 s under "post 925 to the cutoff". Under the pinned M-A rule the #925 handoff is resolved at #936 after 681 s. Post 936 is a verification of a different item that mentions the key. So 7,091 is not a pinned-rule latency. RULE_DEPENDENT.
- A17. Same result. B also lists core ids present but never VERIFIED (1, 3, 7, 13, 116). A does not.
- A48. A reports that by batched share the lowest core agent is session-cartographer (536/1,180), not monitor (570/1,122), which the claim does not rank by. B did not note it. The claim ranks by calls per turn, where verifier is highest and monitor lowest in both.
- A43. A notes the wording of gap 2 is looser than the behaviour: a 5,000-digit token gives a typed JSON error, a raw ValueError only comes from json.dumps of an in-memory int. B did not note this. Both: six of six live.
- A44. A found one extra gap (a JSON-escaped lone surrogate is accepted by parse_strict_json). B did not.
