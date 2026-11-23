Frozen head commit: 0008be74ab73db7daaeaceaf21a660d5f95b3629, branch `outside/pulse-check-prereg`.

# Amendments

This file lists every change made to the plan or its posting after the freeze. Each entry has a time, a reason and the step of the order of work it affects (plan section 9.3). An amendment made after a statistic exists on the real record cannot change a threshold, a seed rule, a split or a net. No statistic exists yet.

## Entry 1: 2026-11-23 08:10 UTC

Correction. `README.md` and section 11 of `PREREG.md` say the plan was revised after five independent checks. It was checked eight times before the freeze, and revisions followed the first seven. Both files stay as frozen. The sentence was written earlier and not updated.
Step affected: none.
No rule, threshold, seed rule, split or net changes.

## Entry 2: 2026-11-23 08:10 UTC

The pull request description was corrected in three ways after an independent read. It no longer says nothing had been computed on the record, because field names, row counts, timestamps, one digest and word searches were seen (plan section 9.2). The order of next steps was fixed. The note on `HASHES.txt` now says it covers the other six files, since it does not hash itself.
Step affected: step 1, the posting.
No plan file changed.

## Entry 3: 2026-11-23 11:17 UTC

Gap in the plan and a ruling. Plan section 4.5 says biomedical and oncology material is not opened, and that the script stops if a file turns out to be such material. It gives no threshold for when a transcript counts as that. The two authors set one each, after seeing counts.
- Author A counted all files after a few keyword hits in 8 transcript files. It wrote a rule (50 lines or 2 percent of a file) after seeing the hit counts, and no file reached it. It counted all 17 agents.
- Author B set a density rule (3 strong-term hits per megabyte) after seeing per-file counts. One agent reached it. B withheld that agent's whole transcript folder and opened the other 16.
- Only counts left any script. Neither author printed text.
- Both authors opened transcript files in a first probe, for counts of structure and keywords, before any stop rule was in force. B's probe read the compact file of the agent it later withheld.
Ruling by the lead: row A28 is recorded as RULE_DEPENDENT, because one author reaches the report's value over all agents and the other could not test the total under its stricter handling. Both handlings are reported in `results/part1/MATERIAL_RULE.md`. Rows A04 and A29 are also touched, and their statuses do not change. Row A48 follows the same ruling and is RULE_DEPENDENT.
Step affected: step 7, Part 1.
No threshold, seed rule, split or net of Part 2 or Part 3 changes.

## Entry 4: 2026-11-23 11:17 UTC

Ambiguities in the plan. The two authors and the joiner found 26 places where the plan or the report text was silent or unclear. Each is listed in `results/part1/AMBIGUITIES.md`, with how author A handled it, how author B handled it, and whether the two agreed. This entry puts all 26 on record by that reference. Entries 1 to 22 come from the authors' logs and 23 to 26 from the joiner.
Step affected: step 7, Part 1.
No threshold, seed rule, split or net of Part 2 or Part 3 changes.

## Entry 5: 2026-11-23 11:17 UTC

Plan section 4.3 (run the corpus tools) was run by one author only. The plan assigns the recomputation to two authors in section 4.4 but does not say who runs section 4.3. Author A ran all of it. Author B treated it as A's work and left those rows blank.

Rows A47, B16, C01 to C07 and D01 to D05 rest on one run, in four interpreter modes. Each is flagged "single author". The plan's section 4.3 also lists no `--check` for the S19c certificate, which the S19c report uses. Author A ran it and it passed in four modes.
Step affected: step 7, Part 1, section 4.3 rows.
No threshold, seed rule, split or net of Part 2 or Part 3 changes.

## Entry 6: 2026-11-23 11:17 UTC

Both recompute authors had read the report text before writing their rules, so both knew the claimed numbers. The plan's section 4.4 requires that hashes of definitions and code be recorded before comparing with the report, and before opening the oracle sources.

That order was followed: author A hashed at 10:39:09 UTC and author B at 10:38:55 UTC, on 2026-11-23. Both authors then changed files after those hashes and recorded new hashes, with labels. Author A edited its record parser and its transcript probe, and added two addenda to its definitions.

Author B added an addendum and a second version of its record parser after the first comparison, and a third hash block after opening the oracle sources for the mathematics instances and two probes. The order rests on the authors' statements and on file times that agree with them. Part 1 is not blind to the report.
Step affected: step 7, Part 1.
No threshold, seed rule, split or net of Part 2 or Part 3 changes.

## Entry 7: 2026-11-23 11:17 UTC

Rule found after the fact: the 280-row ledger set. The report counts 280 audit rows. The plan's pre-written set (P2) has 279, because AUDIT-117 is stamped 13:23, after the stated cutoff of 13:22:59, and the plan leaves it out.

Both authors ran P2 and its variants first, saw that no digest matched, and then added AUDIT-117 and the two short rows. Only that set matches the report's digest. Both authors found it after the first comparison. The joiner reproduced the digest with a third parser. By the lead's ruling the plan's table is applied by its letter, so row A02 is REPRODUCED with the flag "rule found after the fact".

Rows A06, A10 to A14 and A17 use the same set and carry the post hoc label in the note column and in the flags column.
Step affected: step 7, Part 1, rows on the audit ledger.
No threshold, seed rule, split or net of Part 2 or Part 3 changes. Plan section 5.2 fixes the Part 2 cut, and it is unchanged.

## Entry 8: 2026-11-23 11:17 UTC

Rules found after the fact: task-log family markers and tail patterns. The plan fixes 51 external runs and three East-Asia families but not the markers that tell the families apart. Author B wrote a marker list after reading the first lines of the logs.

Author A's first-line rule gives 50 external runs, and it reaches 51 only with a per-log exception for task-2846, which the report text names. Author A wrote its timeout and failed-command tail patterns after reading the tails of the short logs. By the lead's convention the exception, which comes from the report text, counts as reaching.
Rows A03 and A18 are therefore REPRODUCED with the flag, and their notes name the exception.

Rows A20 and A21 are RULE_DEPENDENT, with only author A reaching them.
Step affected: step 7, Part 1, rows on task logs.
No threshold, seed rule, split or net of Part 2 or Part 3 changes.

## Entry 9: 2026-11-23 11:17 UTC

Rule found after the fact: the coordinator transcript, row A04. Under the plan rule the coordinator has 5,092 steps against the reported 5,091, and its digest differs.

Author B searched over dropped lines after seeing the numbers and found that dropping the last kept line, whose status is RUNNING, gives 5,091 and the reported digest. This is a reading found by search, tried on one agent only. It is not a rule the plan or the report states.

Row A04 stays MISMATCH under the plan rule, with the reading recorded in `results/part1/MISMATCH_NOTES.md`. The plan is silent on a step still running at the freeze.
Step affected: step 7, Part 1, row A04.
No threshold, seed rule, split or net of Part 2 or Part 3 changes.

## Entry 10: 2026-11-23 11:17 UTC

Rule found after the fact: end of the wait in row A09. The plan pins three end rules. Both authors reach the reported 7,091 seconds only under "end at the cutoff". Under the plan's pinned handoff matching, the same handoff resolves after 681 seconds. The choice among the three rules was made by which one matches. By the lead's ruling row A09 is REPRODUCED with the flag.
Under the pinned matching rules M-A and M-B the same handoff resolves after 681 seconds, and the row's note says so.
Step affected: step 7, Part 1, row A09.
No threshold, seed rule, split or net of Part 2 or Part 3 changes.

## Entry 11: 2026-11-23 11:17 UTC

Variants added after seeing numbers, for rows with no written rule in the report. Round numbering (A07), the pass count (A08) and the incident rule (A15) were first run with one rule each. When none matched, the authors added variants, so those variants are post hoc. None reproduces the report.

Rows A08 and A15 are returned to the report's authors for a definition. Row A07 stays MISMATCH under the plan's first-round rule. If the lead rules that plan section 5.2 does not bind Part 1, the round part of A07 and row A12 become definition questions.
Step affected: step 7, Part 1, rows A07, A08, A12 and A15.
No threshold, seed rule, split or net of Part 2 or Part 3 changes.

## Entry 12: 2026-11-23 11:17 UTC

Mathematics rows, B05 to B10. The report does not print every instance the rows need (some graphs, a matrix, edge lists, a recurrence). Author B read the instance definitions from the oracle after its hashes were recorded.

The plan lets the authors open the oracle only after hashing, and is silent on using its instance data afterward. Author A did not, so it reconstructed some instances or skipped them. Only B reached every printed value, so all six rows are RULE_DEPENDENT under the plan's table.
Author A's own one-step computation of the g5 value in B06 differs from the report by one unit in the last place (8750753/2^24 against 273461/2^19). Author B reaches the report value with a stepwise recurrence taken from the oracle. No other printed value is contradicted.

A reconstruction of data the report does not print is not counted as reaching. Author A's reconstruction of data the report does not print (graph instances, the matrix T_J0) is a guess, and author A itself reports it as underdetermined. It is not counted as reaching the value. This differs from the task-2846 exception, which the report text names.

If oracle-supplied instance data counts as good as report data, the rows read REPRODUCED.
Step affected: step 7, Part 1, rows B05 to B10.
No threshold, seed rule, split or net of Part 2 or Part 3 changes.

## Entry 13: 2026-11-23 11:17 UTC

Status convention, by the lead's ruling. The plan's table in section 4.4 is applied by its letter for every row. If both authors reach the reported value exactly, the row is REPRODUCED, even when the rule or row set that gets there was found after the first comparison. Such a row carries the flag "rule found after the fact" and the reason in its note.
If only one author's rule reaches the value, the row is RULE_DEPENDENT. No row is moved by judgment in either direction.

Because the letter of the table can call a row REPRODUCED that only a searched-for rule reaches, the summary splits the REPRODUCED rows into those with the flag, those resting on author A's run alone, and the rest.

Rows changed by this convention, compared with the join worker's first table: A02, A03, A09 and A18 are REPRODUCED with the flag. Row A48 is RULE_DEPENDENT, with the same reason as A28. Rows B02 and B04 are NOT_TESTABLE, because the graph the claims name is not in the pinned tree. The exception for task-2846 comes from the report text, and the notes of A03, A18 and A20 say it was used.
Rows where a different reading could change the status carry a `note` in `PART1_STATUS.tsv`.
Step affected: step 7, Part 1.
No threshold, seed rule, split or net of Part 2 or Part 3 changes.

## Entry 14: 2026-11-23 11:47 UTC

Rulings on the questions that the three builders filed. The builders built the Part 2 pipeline, the held-out and matching programs and the known-answer histories from the frozen plan. Each filed a list of places where the plan is silent, inconsistent or cannot be applied as written. This entry and entries 15 to 19 record the rulings.

Who ruled: the plan's author, blind to every statistic computed on the record. The party that passed the questions on had seen the Part 1 results and proposed no ruling.

Two builder items state a count taken from the real record (a number of ledger rows with bar characters in cells, and a number of rows whose Author token is a verifier). They are structure counts and not outcomes. The author read them. The verdict-cell ruling for A11 to A14 changes their populations by the number of such rows, which the run reports.
The Author definition rests on the form of the Author cell reported by the builder, not on any count.

There are 89 rulings. 55 are readings of the frozen text, and six of those need a small code change that entry 19 lists. 6 correct an inconsistency inside the plan. 28 fill a gap with a new rule.
Step affected: steps 2, 3 and 6, and the Part 2 run.
Real-record statistics from Part 1 exist. No Part 2 or Part 3 statistic exists. Entries 15 to 19 say which rulings the clause of section 9.3 covers.

## Entry 15: 2026-11-23 11:47 UTC

Corrections of inconsistencies inside the plan.
The circular shift is used from 64 units in a stratum in every Part 2 test, because the Holm note and the general rule disagreed (60 and 64) and the stricter number serves both. The 60 rule is reported as a sensitivity result, run S4, for strata of 60 to 63 units.
The quoted 362,880 block arrangements for A20 was an arithmetic slip. Fifty-one runs in blocks of 6 give 40,320.
Under rule R-B a run that starts with VERIFIED is VERIFIED, because the first listed condition wins.
The held-out program reads the discovery pack as well as the sealed pack, because decoys, vocabulary and the lag-1 rule use the discovery part.
Known-answer scenario constructions govern over the marginal list in section 7.1, and the Part 2 population P2 governs over the 280 rows of that section.
Step affected: the Part 2 run, the held-out program and Part 4.
These choose between frozen statements or correct a number. No threshold, seed rule, split or net changes by the letter of section 9.3. No label is needed. The shift rule is shown both ways. Sensitivity runs S3 and S4 are new run labels. No status depends on them.

## Entry 16: 2026-11-23 11:47 UTC

Gap rules that change what a test can do, and are not a threshold, seed rule, split or net.
Strata for the shuffled and block nulls leave out the variable that defines the groups, so that agent, Author and hour-bin comparisons can be tested. Under the frozen text every null value equalled the observed difference and such patterns could not survive.
Decoy candidates are defined for F5 (term pairs). For the whole-part form of F7 the nulls and decoys move the agent labels of posts, because moving the spread flags leaves a single share unchanged. For direction minus the whole-part pattern passes if its share is at most the 5th smallest of 100. For cut and hour-bin forms of F7 the frozen null stands.
F1 on posts with outcome kind equals brief, and F6 on audit rows, have no second instrument in the plan. They are NOT_TESTABLE and cannot survive.
A net whose control cannot be computed is NOT_TESTABLE for HOLDS. A14 cannot HOLD at the report's own counts for this reason.
Rows whose verdict cell cannot be found are left out of Part 2 and counted. A sensitivity run, S3, counts them as not VERIFIED.
A Part 1 status of NOT_TESTABLE or RETURN_TO_AUTHOR_FOR_DEFINITION gives a final NOT_TESTABLE. A Part 1 status of OUT_OF_PART1_CLASS_B_PART2 imposes no Part 1 condition on the claim.
A cut at a post puts audit rows of the cut minute after the cut, as the 07:56 rule does.
Pattern spellings are matched case-insensitively after trimming spaces, and each refused pattern is reported with its reason.
One shared audit-table parser is used by both programs. A pattern below a protocol floor is reported with the label floor not met and cannot survive.
Author in the protocol means the first word of the Author cell: the leading run of letters, digits, underscore and hyphen after removing asterisks, backtick marks and spaces. One sentence saying this is added to section 4 of the reader protocol before any reader starts. The protocol file and its hash change.
Step affected: the Part 2 run, step 6 and the reader protocol (step 5).
By the letter of section 9.3 none of these is a threshold, seed rule, split or net. Results that depend on the strata, decoy, F7 null or Author rulings carry the label: null or definition amended after freeze. If section 9.3 is read more widely, those results are post hoc and do not count.

## Entry 17: 2026-11-23 11:47 UTC

Rulings covered by the clause of section 9.3 by its letter.
A27 had no net 2 in the frozen section, and every claim must have three nets. Rater B class labels are run as net 2 for information only. The two halves of net 1 get their own seed units A27-H1 and A27-H2.
The B04 capacity pre-draws get seed units B04-K02 to B04-K20.
The control of net 1 for A33 to A37 is size-matched to 27 against 27. The plan's control for that net was silent on its size, and a control level is a threshold.
The chance baseline of the agreement statistic draws from a universe file. The seed unit is UNIV-F1 to UNIV-F7 by family, the net is NA, the null is M, and the draw number is the attempt number starting at 1.
Known-answer generation streams use draw numbers of 10,001 and above under tuples that the seed script enumerates.
Step affected: the Part 2 run for A27, A33 to A37 and B04, the matching program, and Part 4.
Post hoc label: post hoc (net defined after freeze) on A27, post hoc (seed rule added) on A27 net 1, on B04 and on the chance baseline, and post hoc (control rule added) on A33 to A37 net 1. Results that depend on these are not counted as HOLDS. A27 without the net would be NOT_TESTABLE for HOLDS. The known-answer generation keys touch no real-record result.
The B13 control stays as frozen, the maximum over the C draws of the absolute difference between two random halves of the control targets. The maximum is large unless the control targets' follow-up is nearly constant, so B13 can HOLD only when that follow-up is nearly constant. No label applies to B13.

## Entry 18: 2026-11-23 11:47 UTC

Where each input comes from.
The custodian builds the discovery and sealed packs at step 4 and a universe file from the discovery pack. The held-out runner gets the discovery pack at once and the sealed pack only after both pattern hashes are committed. The comparer builds the ledger translation table before either reader hands in.
The two recompute authors, each apart, produce the rater tables (external runs, rework loops, incidents for rater A and rater B, class table) from the task logs, ledger and board, using rules they fixed and hashed in Part 1. The files are hashed before the null runner reads them.
Transcript turns for A48 and the graph tables for B04 stay inside the recompute authors' script. The null runner's code is run there with the restricted-source flag. Only counts and p-values leave, as a48_result.json and b04_result.json. The wave 3b graph file is the file in the cartography folder whose node and edge counts are 74 and 116.
If none matches, B04 net 1 is NOT_TESTABLE.
The null runner's interface document governs the formats of the files the pipeline reads. The synthetic builder produces the same formats.
Seed check: the frozen file seed_keys_check.py and the file HASHES.txt are unchanged.
A new file, seed_keys_check_a1.py (SHA-256 753c7dcdf001cf21ff9f1088ba0aa44f70b0983716390aec17132890b0a3507e), enumerates everything the frozen script does and adds the tuples A27-H1 and A27-H2, B04-K02 to B04-K20, UNIV-F1 to UNIV-F7, the run labels S3 and S4 (these two add run labels, see entry 15) and the known-answer generation streams.
It finds 4,943,621 test tuples (4,943,400 frozen and 221 new), all distinct, and 51,787,564 seeds hashed in full, all distinct. It gave the same output in the three isolated modes, in a sandbox with network access denied.
Step affected: steps 2 to 6.
No rule, threshold, seed rule, split or net changes.

## Entry 19: 2026-11-23 11:47 UTC

Readings that stand as implemented.
55 rulings confirm the builder's reading of the frozen text. They cover enumeration of nulls, the boundary date 2026-11-22 07:56, the Group L latency and queue rules, Holm with m of 16, the margin and breakeven arithmetic, the B13 control as frozen, F2 to F7 definitions, decoy mechanics, tie handling and the synthetic worlds.
Six code changes follow from the readings: the A48 identity condition is tested in net 0 only, the OTHER category map is computed once on all of P2, the B13 ledger follow-up uses the same token rule as posts, A48 and B04 end NOT_TESTABLE (access) when their restricted-source results are never supplied, and A23 net 1 uses the three regions.
Step affected: the same steps as the builders' tools.
No rule, threshold, seed rule, split or net changes.
