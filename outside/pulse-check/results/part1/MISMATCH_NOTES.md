# Rows that end MISMATCH, with the steelman

> Status note added at packaging. Row B04 is listed below as RETURN. It is now NOT_TESTABLE, because the claimed graph is not in the pinned tree, as for B02. The A35 figure for M-B is +7.4% (1,140 over 1,061 is +7.446%).

Ten rows end MISMATCH: A04, A07, A12, A31, A32, A33, A34, A35, A36, A37.
The plan's section 10 families (R1 to R7) are written for the class b nulls, not for Part 1 counts, so I applied the idea of section 10 (the strongest reading under which the reported number comes out, whether anyone tried it, what it gives, what it would have to assume) and used the families that fit (R1 cut, R2 population, R5 label, R7 order). Nothing here is a verdict that the claim is false.
Each is a count that did not come out under the plan's rules, with the source digest matching where the plan says that matters (board, ledger and task-log digests match. The coordinator transcript digest does not, see A04).

No MISMATCH below was explained away. For each I say whether a reading reproduces the report.

## A04 (S19a transcripts)

- Both numbers: coordinator steps typed 5,091, recounted 5,092 (both authors). Swarm total steps 44,040 typed, 44,041 recounted (author A. B could not total without the withheld agent). Planner turns 11,856, tool-call turns 10,863 and calls 23,199 all equal. Coordinator digest typed c97deec6..., recounted 693a97d7... .
- Rule: step is a JSONL line with created_at not after 2026-11-22T19:22:59Z. Digest is SHA-256 of those lines each followed by LF (plan 4.2 and 4.5).
- Other digests: 13 of 17 compared agents equal. Fractals-probe, gravity-probe and peer-weaver differ and each is named in the secret scrub receipt's redacted-file list, so those are NOT_TESTABLE per entry, not mismatches. The coordinator is not in that list.
- Steelman. Reading R-X: drop the last kept coordinator step, which has status RUNNING (the 5,092nd line). I ran author B's script: dropping exactly that line gives 5,091 steps and a digest equal to the report's (one match among the candidates searched). Neither author tried it as a rule before seeing the numbers. B found it by a search over dropped lines, so it is post hoc. A did not try it.
  What it would have to assume: the report's digest was taken from a snapshot made while the last step was still in progress, or the tool that made it leaves out steps that are not in a finished state, and the file in the clone later gained or finalised that line.
  Not tested: whether a "leave out RUNNING steps" filter is consistent for the other agents (they match without it, so it only fits if none of them has such a step in the kept range). Verdict on the reading: it reproduces the report for the coordinator only. It is a hypothesis about how the report was made, not a rule the plan or the report states.

## A07 and A12 (round counts)

- Both numbers. A07: first-round R1 typed 182 (105 verified, 76 partial, 1 falsified), recounted 180 (103, 76, 1) by both authors and by the joiner. Later rounds under B's numbering: R3 typed 13 (12 verified), recounted 15 (14). R2, R3a, R4, R5 equal. Under A's numbering (R and R2 both give R2) R2 is 94 and nothing else matches. A12: after-cut R1 typed 50/65 (76.92%), recounted 48/63 (76.19%).
  Before-cut 55/117 equal. The same two verified rows after 07:56 explain all four differences.
- Rule: plan 5.2 first-round test, R-B, strict-earlier boundary, undated rows placed by their announcing post (the combination that gives 187/93).
- Steelman. (1) R5 label: both R-A and R-B were run. R-A does not change the round split. (2) R1 time: not-later boundary moves one row, not two, and does not touch the round test. (3) R2 population: undated rows dropped changes the after count to 91, not the round split.
  (4) A label reading, "a hyphenated -R2 row with no earlier row of the same stem is first-round": it moves three rows after 07:56 (and one before), not two, so it does not reproduce. Five verified -R2 rows sit after 07:56 in the 280-row set. I found no rule that selects exactly two of them. Neither author tried a reading of this kind beyond A's ordinal-by-target variant (R1 195).
- Verdict on any reading: none found reproduces 182/13 or 50/65. What a reading would have to assume: two specific verified rows after 07:56 (among five candidates) are first-round in the report's own labelling, which the id text does not show.
- The plan does not say whether 5.2 binds Part 1. If it does not, A07's round part and A12 become RETURN (the round label is not defined in the report).

## A31 to A37 (verifier latency, queue depth)

- Both numbers, pinned rules M-A and M-B (three implementations agree: both authors and the joiner).

| Quantity | Report | M-A | M-B |
|---|---|---|---|
| handoffs found | 230 "matched" (203 pre, 27 post) | 230 (216 pre, 14 post) | same 230 |
| handoffs matched | 230 | 213 (204 pre, 9 post) | 214 (204, 10) |
| pre-v2 mean, all | 165017/203 | 200441/204 | 200441/204 |
| pre-v2 active mean (<= 7,200 s) | 117940/199 | 59397/101 over 202 | same |
| post-v2 mean | 14455/27 | 7636/9 | 8253/10 |
| pauses over 3 h | 4 | 2 | 2 |
| max latency pre, post | 12,638 (active 3,867), 1,660 | 68,587 (active 7,038), 2,245 | same |
| max queue depth pre, post | 7, 4 (and 7) | 15, 18 | 15, 18 |

- A33 (mean) report -9.67%. Pinned rule +44.3% (M-A) and +40.3% (M-B). A34 (median) report -12.38%. M-A +78.0%, M-B +74.8%. A35 (p90) report -0.34%. M-A nearest-rank +111.6%, M-B +7.4%. Interpolated +28.4% and +17.9%. A36 (max) report 3,867 to 1,660. Pinned 7,038 to 2,245. A37 (queue) report 7 to 4. Pinned 15 to 18. The signs of A33, A34, A35 and A37 are opposite under both pinned rules.
  The report's own typed numbers are internally consistent (14455/27 against 117940/199 gives -9.67%).
- Steelman. Readings tried by authors: both p90 rules, both median rules, active window 7,200 s and 10,800 s, the era cut at post 907/908. Readings tried by the joiner (none by either author): handoff = any post that mentions `@verifier` or `@verifier-2` anywhere with an audit id (pre 428 handoffs, post 34, 22 matched post). Resolution = the ledger row's minute stamp (pre 186 matched, post 11).
  Key = the `#NNN` post reference instead of the audit id (pre 92 matched, post 4). None gives 203/27, none gives 117940/199 or 14455/27. Nearest miss: the pinned pre-v2 active mean is 588.1 s against the report's 592.7 s, which looks close but is not equal and the post side is not close.
- Two partial coincidences, reported because they are the nearest things to a reading. (a) The pinned handoff list has 230 handoffs, equal to the report's 230. Cutting that list at post 825 instead of 908 gives 203 before and 27 after, equal to the report's 203 and 27.
  This is weak evidence, because for any target count there is some cut that produces it, and post 825 is a peer-weaver post with no stated meaning. At that cut the latency figures still do not match (post-cut matched 20 under M-A and 21 under M-B with sums 12,221 and 12,838, against 14,455 over 27).
  (b) Resolving each handoff by the next post of the addressee that cites the handoff's post number gives a post-v2 maximum of 1,660 s at cut 908, equal to the report's 1,660, but its other figures (9 matched, sum 7,219) do not match.
  Extra resolution rules tried by the joiner: next addressee post with any audit key of the handoff (pre 197 matched, post 22), next post of the addressee with no content test (203 and 27 all resolved, sums 61,958 and 7,858, max 2,018), key or post number (pre 201 matched sum 113,796, post 25 sum 13,653). None reproduces 117940/199 or 14455/27.
- What a reading would have to assume: a handoff definition and a resolution rule together, such that all 230 handoffs resolve, 4 of the pre-v2 gaps exceed 3 hours with a maximum of 12,638 s, and the era boundary falls where 27 handoffs lie after it (post 825 on the pinned handoff list, not 908 as the report heading says).
  The report's own heading says the second verifier arrived at #908, so a cut at #825 contradicts the report's own description. I found no combination that does this.
- Reason the pinned rule may misread the board: post 936 (a verifier verification of #885) mentions AUDIT-114 incidentally, so "contains the same key" counts it as resolving the #925 handoff in 681 s. That could inflate matches and deflate latency, but it would make post-v2 handoffs fewer, not more, so it does not explain the 27.
- Verdict on any reading: none found reproduces the report. The row stays MISMATCH under the plan's pinned rules, and the sign flips for four of the five direction claims.

## Rows that would become MISMATCH on a lead ruling

- A08 (pass distribution): typed 43/60/6/2/2, mean 199/113. Recounted 46/65/1/0/1 (mean 184/113) or 46/63/3/0/1 under four author rules. Joiner groupings 47/62/1/0/1 and stable-final 46/61/1/2/1. RETURN because the pass rule is not given.
- A19 and A50 (catch counts): typed 18 of 41 and 13/34 vs 5/7. B raters R1 7 and 4/34, R2 32 and 25/32. RETURN because "catch" is not defined.
- A29 polling: typed 32 of 108. A 30, B 25, joiner variants 23 to 34. RETURN because the category is a hand label.
- A15: typed 1 then 0. No written rule gives that. RETURN.
- B04: typed 0 edges per seam. Authors find 1/1/0/1 (id-only, both) edges between a seam's named parts in the record's graph, which is the later wave-3b file. RETURN because the edge rule is undefined and the graph version the claim means is not in the record.

## Typed-table entries in the S19a oracle (plan 4.7)

The oracle holds typed tables and passes in all modes. Per plan 4.7 each count was recounted outside. Recount differences, typed vs recount: round R1 (105,76,1) vs (103,76,1). Round R3 (12,1,0) vs (14,1,0). Post-cut R1 total 65 vs 63 and verified 50 vs 48. Coordinator steps 5,091 vs 5,092.
Verifier latency snapshot 203/165017/max 12,638/depth 7 vs 204/200441/68,587/15, and 27/14455/1,660/4 vs 9/7636/2,245/18. Polling 32 vs 25 (B) or 30 (A). Core pass distribution 43,60,6,2,2 vs 46,65,1,0,1. Churn 1 and 0 not recountable. Family catch columns not recountable.
Equal: category counts with their splits, all other Erlang entries, 16 agents' counts, internal family rows, coordinator task total 51 (with the task-2846 caveat), ledger-derived rework totals 76/22/4/84, AUDIT_CATEGORY_COUNTS.
