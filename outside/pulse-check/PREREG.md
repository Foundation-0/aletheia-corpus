# Pre-registered plan: outside check of the "Torus-Knot Pulse"

Status: draft for freeze. Version `pulse-check/v1`. Nothing in this plan has been run on the real record.

## 0. Purpose and scope

The team calls a pulse a retrospective read of its own work record. The read is frozen at a cutoff. It reports patterns as counts and rates and turns them into engineering upgrades. The method is described in the repository Foundation-0/aletheia-corpus, open pull request 1, head `2c43037297e381f02c2f122cd4b497dae59ee47b`.
Its tracks are S19a (activity), S19b (content), S19c (fuzzer) and S19d (upgrade modules).

The record is not part of this folder. It is the tree of commit `2c43037297e381f02c2f122cd4b497dae59ee47b` of Foundation-0/aletheia-corpus (the head of pull request 1). The branch that holds this plan contains only this folder. Fetch the commit by hash (for example `git fetch origin pull/1/head` and check out that hash).
In this plan "the clone" means a read-only checkout of that commit.

This plan checks the method from outside. It asks five questions.

1. Do the reported counts come out the same when recomputed by new code from the frozen sources? (Part 1)
2. Do the reported rates and contrasts survive a null on their own terms? (Part 2)
3. Would a separate reader who never saw the reports find patterns that hold on later data, and do they match the reported ones? (Part 3)
4. Do the checking tools give the right answer on histories where the answer is known? (Part 4)
5. Do the upgrade modules hold up on inputs their authors did not use? (Part 5)

Parts 6 and 7 fix who knows what, in which order, and how a claim is treated before it is called contradicted.

An earlier informal read found that the knot and the field are a guiding picture and not computed objects, that "emergent pattern" is undefined, and that the tracks have exact arithmetic and mutation tests but no shuffled-history null, no held-out data, no seeds, no pre-registered pulse and no second pulser. This plan treats that as a lead. It does not assume it.

Files in this folder:

- `README.md`: one page on what, why, status
- `CLAIMS.md`: the claims under test (Part 0)
- `PREREG.md`: this plan
- `BLIND_PULSE_PROTOCOL.md`: the whole brief for the blind reader (Part 3)

## 1. Words used in this plan

- Net: one pre-pinned way of re-observing the same question. A net changes the window, the grouping or scale, or the instrument (the labelling rule or the data source).
- Shuffled null: permute outcomes among units within strata.
- Time-structure null: keep the time order and its autocorrelation. Two forms are used. A circular shift moves the whole outcome sequence by a random amount. A block permutation cuts the sequence into blocks of a fixed length and permutes the blocks.
- p-value: (1 plus the count of null values at least as extreme in the claimed direction) divided by (draws plus 1). Draws are 9,999 unless the null space is small enough to enumerate.
- Smallest attainable p-value: 1 divided by (number of distinct null arrangements, or draws plus 1).
- HOLDS, NOT_SHOWN, NOT_TESTABLE, CONTRADICTED: the four verdicts defined in Part 2. NOT_SHOWN means the test was run and did not reach the level. NOT_TESTABLE means the test could not be run, or cannot reach the level for any record of this size.
- Local time: the board and ledger clocks are UTC minus 6 hours.

## 2. Roles, models and information

Each role is a separate worker with a fresh context. Each role starts at the cheapest model tier that can do the job and moves up only if a check fails.

| Role | Job | Model tier |
|---|---|---|
| Custodian | Builds the blind pack, seals the held-out part, computes digests, computes no statistic | haiku |
| Recompute authors A and B | Also called the reproduction workers. Write the independent recomputation code and the written rules for rows marked DEF and LABEL, working apart. They alone may open the transcripts and the graph file under section 4.5 | sonnet each |
| Null runner | Builds and runs the Part 2 pipeline | sonnet |
| Synthetic builder | Builds the Part 4 histories from the record skeleton and the report text | sonnet |
| Program builder | Builds and hashes the held-out test program and the matching program, using synthetic data only | sonnet |
| Known-answer runner | Runs Part 4 with the committed programs. Not the program builder and not the synthetic builder | sonnet |
| Held-out runner | Runs the committed held-out program on the sealed part. Not the program builder and not a reader | sonnet |
| Blind readers 1 and 2 | Each reads the same pack in its own fresh context and proposes patterns. Neither sees the other's output | sonnet each, escalate to opus only if the smoke test fails |
| Upgrade checker and two adjudicators | Part 5 | sonnet each |
| Comparer | Runs the fixed matching program and builds the Part 3 comparison tables. Sees no outcome when it runs the matching program | sonnet |
| Advocate | Second independent check of every non-HOLDS or narrowed verdict (Gate 10 of the Aletheia method) | sonnet |
| Plan author | The worker who wrote this plan. Computed nothing on the record | session model |
| Lead | The person who owns this check. Reviews reports, holds the clearance decisions, commits | session model |

Bio or oncology material is not part of this check and no worker opens it.

Independence of the readers from the original work: the swarm's members file (`swarm/members.json` at the pinned commit) lists the model `gemini-4-neon-xhigh` for the original workers. The blind readers run on a different model family (sonnet). This is a fact about independence of the model, not a claim that it makes the readers independent in other ways.

## 3. Part 0. Claims ledger

The ledger is `CLAIMS.md`. It has 81 rows from all four tracks. Parts A and B are the two content reports, S19a and S19b. Part C is the fuzzer report, S19c. Part D is the upgrade-module README, S19d. Each row has file and line, the number or direction claimed, the evidence class the report gives, the population, and a class.

| Class | Meaning | Rows |
|---|---|---|
| a | exact count or value, recomputable | 49 |
| b | rate or contrast that needs a null | 17 |
| c | causal, counterfactual or interpretive | 11 |
| d | engineering deliverable | 4 |

The 17 class b rows are A11, A12, A13, A14, A20, A23, A27, A33, A34, A35, A36, A37, A48, A49, A50, B04 and B13. Rows of class c are reported but not tested, except D06, which Part 5 tests. Class d rows get no verdict on correctness. A45 and D07 are exercised by Part 5 where the clone holds the code. C08 and B16 are run by section 4.3.
A45 parts that the clone does not hold, such as the dispatch wrapper, are listed as not found.

Changes from the first draft for Part 0:

- Three rows (A48, A49, A50) were added during revision, and the catch-rate clause was split out of A20. One class letter per row, with mixed sentences split. This keeps the counts unambiguous.
- Added two flags, LABEL and DEF. Many class a rows depend on hand labels or on a rule the report never states. Exact equality cannot be tested for such rows until a rule is written, so the plan handles them in Part 1.
- The mathematical rows of S19b (B05 to B10) are class a but are not about the record. They are kept and checked by direct recomputation.

## 4. Part 1. Exact reproduction

### 4.1 Setup

- Work on a copy of the clone in a fresh scratch folder. Never modify the clone. Never run code from the clone in place.
- Confirm the copy is at head `2c43037297e381f02c2f122cd4b497dae59ee47b` and that its own `SHA256SUMS` verify.
- Run every command with network access denied by an operating system sandbox profile. Prove the denial once by a failing outbound connection.
- Use `python3 -I -B`. No package beyond the standard library.

### 4.2 Source digests

| Source | Rule to test | Status if no rule matches |
|---|---|---|
| Board prefix (A01) | SHA-256 of the first 1,018 lines of `swarm/board.jsonl`, each line followed by LF | not applicable, the rule is fixed |
| Audit slice (A02) | Up to six candidate rules written down before comparing, differing in header handling, in the two five-column rows and in sort order | DIGEST_RULE_NOT_REPRODUCIBLE, reported as NOT_TESTABLE, never as mismatch |
| Task logs (A03) | Lines `<name>:<sha256 of file bytes>` with LF, under plain string sort and under numeric sort, over the 108 logs up to task-5077 | same |
| Transcripts (A04) | SHA-256 over raw JSONL lines with `created_at` not after the cutoff | same, under the rule in section 4.5 |

The corpus copy had secrets scrubbed, so a task-log digest may differ for that reason alone. The recompute author records that possibility and does not call it a mismatch until the scrub receipt is checked.

### 4.3 Run the corpus tools

For each script below run three modes, `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`, plus a fourth with `PYTHONHASHSEED=42 python3 -I -B`, because the reports use that fourth mode.

- S19a: the audit script with `--standalone --json`, the audit script with `--check` on the stored certificate, and the test script.
- S19b: the same three.
- S19c: the fuzzer with `--standalone --json` and its test script.
- S19d: each of three modules with `--self-test --json`, and the test script.

Pass rule, all of:

- exit status 0 in every mode
- identical standard output hash in every mode
- standard output equal to the stored certificate bytes where the report says so (A47, B16)
- tests report every test run, 0 skipped and 0 warnings
- file sizes and SHA-256 digests equal those in the reports' receipt tables
- an AST scan written for this check finds no bare `assert` on a validation path and only LF line endings

Any one failure is a mismatch for the row it concerns.

The reports also give mutation kill counts (98 of 98, 17 of 17, 105 of 105, 10 of 10) from a command-line tool that is not installed on the check machine. Those counts get the status NOT_TESTABLE with the reason "tool absent". They are not marked reproduced and not marked mismatched. Part 5 runs an independent mutation sweep on S19d only.

### 4.4 Independent recomputation

Two authors, A and B, each write new code in a fresh folder. Rules:

- They work from `CLAIMS.md`, the report text and the frozen sources only. They do not open the corpus oracle source files until their own code hash is recorded.
- For every row marked DEF or LABEL each author writes the rule down in a definitions file and records its SHA-256 before comparing with the report.
- Rows are sorted by the ledger Date/Time at minute resolution and then by file order. Rows with no clock time are handled two ways, dropped and placed by the board post that announces them, and both results are kept.
- In Part 1 the cut at 07:56 is run with "before" as strictly earlier and as not later, and both are kept. Part 2 uses one fixed rule (section 5.2), chosen now. The report's counts of 187 and 93 decide which one is the report's own rule.
- Time zone is UTC minus 6 hours.

Pass rule is exact equality. Integers must be equal. Fractions must be equal after reduction. A decimal is compared by taking the exact fraction and rounding half up to the number of places the report shows. Strings must be equal.

Each class a row gets one status.

| Status | Meaning |
|---|---|
| REPRODUCED | Both authors, with independent rules, reach the reported value exactly |
| RULE_DEPENDENT | Only one author's rule reaches it |
| MISMATCH | Neither does, with the source digest matching |
| NOT_TESTABLE | The source is unreachable, a digest rule is missing, a definition is missing, or the tool is absent. The reason is written. This is a statement about access and rules, not about the claim |

A definition that cannot be written from the report text alone is returned with the status RETURN_TO_AUTHOR_FOR_DEFINITION.

Sources and method by row group:

| Rows | Source | Independent method |
|---|---|---|
| A01, A05, A09, A31 and A32 (timing parts) | `swarm/board.jsonl` | Own parser. Counts per agent. Handoff matching under two pinned rules, M-A and M-B (section 5.2) |
| A02, A06, A07, A08, A10, A15, A17 | audit ledger | Own table parser. Verdict mapping under rule R-A and rule R-B, both defined in section 5.2 |
| A03, A18, A19, A21, A22, A25, A26 | task logs, ledger, board | Two raters label runs, failure types, incidents and classes from the report's own class names |
| A04, A28, A29 | transcripts | Script run under section 4.5. Only counts leave the script |
| A39, A49 | ledger rows marked partial or falsified | Two raters assign the four mutually exclusive buckets from the report's bucket definitions. The fifth column of the report is the sum of the first two |
| A43, A44 | `expedition/publish/aletheia-v2` copy and the S19a oracle | Run the unmodified file against new probes written for each of the six gaps |
| A47, B16 | S19a and S19b files | Section 4.3 |
| B01, B03, B11 | report tables and folder listings | Own parsers and listings |
| B02 | graph file | Script run under section 4.5. Own JSON reader that rejects duplicate keys. Only counts leave the script |
| B05 to B10 | mathematics | Rational arithmetic with `fractions` and a different algorithm from the oracle for each row (section 4.6) |
| B12 | board and ledger references | Two raters judge whether each cited item supports the stated gap. Entries about live external repositories get NOT_TESTABLE with reason "offline" |

### 4.5 Transcripts and graph file: rule

The lead has ruled on these sources. The rule is fixed here.

- Only the recompute authors (the reproduction workers) may open the transcripts (`transcripts/` at the pinned commit) and the graph file (`expedition/symbiosis/cartography/cross_pollination_graph.json`), and only in Part 1.
- They are opened only by script, for the counts that rows A04, A28, A29, A48, B02 and B04 need.
- No content from them is summarised or quoted anywhere. Only counts and p-values leave the script. Node names, text and thinking stay inside it.
- They are never part of the blind pack and no blind reader sees them.
- Biomedical or oncology material is not opened. If a file turns out to be such material the script stops and reports the path only.
- Row A48 is a Part 2 test that needs transcript turns. The null runner writes the A48 code (section 5.3) from the plan alone and never sees transcript data. The recompute authors run that code inside their own script on the transcripts. Only the counts and the p-values leave the script. This is the only narrow access A48 gets.
The null runner cannot write the transcript parsing code from the plan alone, so the recompute authors adapt the A48 code to the transcript format inside their script and record the adaptation hash.
- The plan author did not open any of these sources.

### 4.6 Independent methods for the mathematical rows

- B05: exact inertia by an LDL decomposition in `fractions`, checked by the signs of roots of the characteristic polynomial from a Faddeev-LeVerrier run written fresh. The oracle's choice is unknown to the author until after.
- B06: binary32 round-down by exact integer arithmetic on numerator and denominator with a search for the exponent. The sweep of k over 1,000 is repeated with a second method that rounds through the 24-bit significand.
- B07: nullspace by fraction-free elimination and cycle space by a spanning tree. Farkas witnesses by an independent small solver.
- B08: theta series coefficients by direct enumeration of lattice vectors up to norm 32, and the determinants by a second elimination.
- B09 and B10: direct matrix power and polynomial evaluation in `fractions`.

Pass is exact equality. These rows are not about the record, so the frozen-slice digests do not apply to them.

### 4.7 What "reproduces" means for an oracle that holds typed-in tables

The S19a oracle holds its count tables as constants. It checks that the tables add up and that the file digests are the ones typed in. It never reads the record. So the oracle passing its own arithmetic is not evidence that a count matches the record.

The test is the outside recount. For every table entry that states a count from the record, the recompute authors recount it from the frozen source. An entry reproduces only if the outside recount equals it.

An entry that the record does not support is reported as a mismatch, with both numbers: the typed value and the recounted value, and the rule used. This holds even if the oracle and its certificate pass in all modes. The same holds for any other oracle in the four tracks that holds typed-in values.

## 5. Part 2. Nulls for the class b claims

### 5.1 Shared rules

These rules hold for all 17 class b rows unless a row says otherwise.

- Every claim has three nets. Net 0 is the report's own definition and population. Net 1 varies the window, or the grouping or scale. Net 2 varies the instrument, meaning the labelling rule, the rater or the data source. The axes are therefore at least two beyond the baseline.
- Each net is tested against both nulls, the shuffled null and the time-structure null. The net's p-value is the larger of the two. A net passes when that p-value is at most 1/12.
- Per-claim budget. The family-wise error budget per claim is 1/4. Each of the three nets has alpha 1/12. The three alphas sum to 1/4. Each alpha is below 1/10.
- A claim HOLDS only if every net passes. Passing three nets that are partly correlated gives a false HOLDS probability of at most 1/12 per claim.
- Across the 17 class b claims the union bound on the chance of at least one false HOLDS is 17 times 1/12, which is 17/12. That is above 1 and says nothing by itself. If no claim were true, about 1.4 false HOLDS would be expected at most. The final report prints this beside the HOLDS count.
- The method asks for a total of at most 1/4 over the whole set. The per-claim budget does not meet that for the set. This is a stated deviation. It follows the reading that own-terms-first is a flexible rule, applied with judgment and stated openly.
- Second, stricter reading: a Holm adjustment across the claims. The number m is fixed now, before any outcome: m is 16, which is the 17 class b claims less A13. A13 is left out because a flat claim has no p-value to pass. Claims that later turn out NOT_TESTABLE or NOT_SHOWN still count in m, which is conservative. No size check or recount can change m.
A shift test on 60 to 63 units has a smallest p-value above 1/(4 times 16), so on such a test the block rule is used, as for fewer than 64 units.
- Claim p-values for Holm. For a claim with three nets the claim p-value is the largest of its six net p-values (A11, A12, A14, A20, A23, A27, A33 to A37, A48, A49, A50, B13). For B04 it is the largest, over the four seams and the three nets, of the null frequency f of zero edges for a seam of that size in that graph.
A claim with no computed p-value, because it is NOT_TESTABLE, cannot pass Holm and is not reported as failing it.
- Sort the claim p-values from p(1) smallest. Claim j passes Holm if p(i) is at most (1/4) divided by (m minus i plus 1) for every i up to j.
- A claim that HOLDS per claim but fails Holm is reported as "HOLDS per claim only". The Holm reading never changes the per-claim verdict. Both are printed.
- Draws: 9,999 per null per net, numbered 1 to 9,999. If the number of distinct arrangements is 200,000 or fewer, enumerate all of them and use the exact p-value.
- Seed key, exact format. For every random draw of every kind the key is the ASCII text `pulse-check|v1|` followed by the five fields run, unit, net, null and draw, joined with the bar character. The seed is the first 8 bytes of the SHA-256 of that text, read as a big-endian integer.
- Run field. `R` for the main Part 2 run. `S1` for the 07:56 sensitivity run and `S2` for the pause sensitivity run. `ST` followed by the family number and a variant letter for the steelman reruns (the variants are listed in section 10, for example `ST1a`, `ST1b`, `ST2a`).
`KA-` followed by the scenario id and `-` and a three-digit replicate 001 to 200 for known answers (for example `KA-1-017`). A must-fail control of a scenario gets the scenario id followed by `F`, for example `KA-1F-017`. If a scenario has two such controls they are `F1` and `F2`. `H1` and `H2` for the held-out runs of reader 1 and reader 2.
Inside the known-answer scenarios 6, 6p and 7 the reader is appended to the run, for example `KA-6-017-H1`.
`MATCH` for the agreement baseline. `MUT` for the mutation sample.
- Unit field. The claim id such as `A11`. For B04 the seam, `B04-S1` to `B04-S4`. For held-out runs the pattern id such as `P03`, and for a decoy `P03-D07` with decoys numbered D001 to D100. For `MATCH`, `CAR` for carried lists or `SUR` for survivor lists. For `MUT`, the module name.
- Net field: `N0`, `N1`, `N2`. For draws that belong to no net use `NA`.
- Null field: `S` shuffled null, `T` time-structure null, `B` bootstrap resamples, `U` and `Z` the two A27 nulls, `C` control draws, `G` decoy generation (draws 1 to 200 pick the candidates, and draw 201 is the circular shift of that null decoy, `randint(1, n - 1)` on the pooled sequence of n units), `H` the same for the sensitivity decoys (draw 201 is the block permutation), `M` matching baseline and mutation sampling.
- Draw field: decimal integer from 1. Every draw has its own number, so no two keys in one run are equal. The runner still checks that all keys and all seeds are distinct and aborts if two are equal. Reruns get their own run field and so cannot collide with the main run.
The tuple (run, unit, net, null, draw) is different for every draw because each run label belongs to one part, each unit is listed once per run, and draws count from 1 inside each test. No field may contain the bar character.
The script `seed_keys_check.py` in this folder enumerates every tuple from the lists in this plan, checks that no tuple repeats and that no field holds a bar, and hashes the main run and the held-out runs to check that no two seeds are equal. The check holds within each run. Runs are separate, and over all runs a collision of 64-bit seeds is possible by chance but harmless.
- Each draw makes a fresh `random.Random(seed)`. The calls are fixed so that two implementations give the same numbers.
- Calls, shuffled null. Strata are visited in ascending order of their label text. The outcome list of a stratum is built in time order. One call `rnd.shuffle(list)` is made per stratum.
- Calls, circular shift. Strata are visited in ascending label order. For each stratum one call `s = rnd.randint(1, n - 1)` and the new sequence is `seq[s:] + seq[:s]`. Groups and the cut stay where they are in time.
- Calls, block permutation. Blocks are lists of consecutive outcomes in time order. One call `rnd.shuffle(blocks)` per stratum. The permuted blocks are laid out in the original block slots.
- Calls, bootstrap. For the before group and then the after group one call `rnd.choices(group, k=len(group))`.
- Calls, random node sets and uniform class draws. `rnd.sample(sorted(ids), k)` and `rnd.choices(range(15), k=m)`.
- Circular shift is used inside a stratum with at least 60 units. Block permutation is used inside a stratum with fewer than 60 units. Blocks have length floor(n divided by 8), at least 1, so there are at least 8 blocks. A short last block stays in place.
- Ordering: by time, then by file order.
- Capacity rule. Before looking at any outcome the runner counts the distinct arrangements for each test and computes the smallest attainable p-value. If it is above alpha divided by 5, that is above 1/60, the claim is NOT_TESTABLE and the reason is written. No test may be unable to reject.
- Reachability expectation. For claims that can be run on the report's own stated counts the runner runs the shuffled null alone on those counts before any record data is read. These claims are A11 to A14, A20, A49 and A50. For A27 the check is the control level, which is the 95th percentile of null U plus one s, against 52 of 93.
The result is an expectation that the report prints beside the verdict. It is not a label and not a verdict. The claims still run on the record and end HOLDS, NOT_SHOWN, NOT_TESTABLE or CONTRADICTED. A33 to A37, A48, B04 and B13 cannot be run on printed counts.
- Negative control. Each claim has a control that cannot carry the effect. The claimed effect must beat the largest control value by k times s, where k is 1. The multiplier 1 is a choice. It is stated here and is not tuned. The principle for s is that a difference smaller than the spread produced by pure relabelling cannot be told from that spread.
- Definition of s. s is the population standard deviation (dividing by the number of draws) of D over the draws of the shuffled null of the same net. These are the same 9,999 draws (or the full enumeration) that give that net's p-value, null id `S`, with the seed keys of this section. For A27 the draws are those of null U. For A48 the statistic is the range.
The value of s depends on the record's marginals, and no step is left to choice, because the draws are fixed.
- Breakeven multiplier. For every class b test whose nulls reach the level, the report prints k*, the smallest over nets of (D minus control) divided by s. A HOLDS verdict stays HOLDS for k up to k*. A NOT_SHOWN caused only by the margin becomes HOLDS for k below k*. A verdict that does not depend on k has no k*.
A verdict is margin-sensitive if k* lies between 1/2 and 2. The report prints A27 at k of 1.28 and 1.645 as information.
- Breakevens from printed numbers alone. With the control taken as zero and a binomial approximation of s, the breakeven is at most 3.3 for A11, 3.9 for A12, 4.5 for A20 and 3.1 for A49. These are approximate: the controls are not printed and s uses a binomial approximation without strata.
For A27 the breakeven is 1.06 (printed 0.5591, null U 95th percentile 0.5269, s 0.0303, from synthetic draws).
A27 passes at k of 1, fails at 1.28, and is margin-sensitive. Its pass at k of 1 is 0.002 above the line, about two Monte Carlo errors of a 95th percentile from 9,999 draws, so the report prints that percentile with its Monte Carlo error.
A13, A14, A50 and A33 to A36 do not reach the shuffled-null level at their printed numbers, so their breakeven is below 1 whatever the control.
- Stated exceptions to the principle. First, A13: the equivalence bound 0.10 is about half of the printed overall change of 0.19, the band of 0.20 is about the whole of it, and the p floor of 1/4 is the family-wise budget. A flat claim has no control.
Second, B04: no control margin, because the criterion is the null frequency of zero edges itself, at most 1/12. Third, the decoy check of Part 3: the 95th percentile of 100 shifted null decoys is a null quantile that already holds the spread, so a further s would count it twice. All other control margins follow the principle.

Verdict rules, for claims that assert a change or a difference:

- HOLDS: Part 1 gave REPRODUCED for the row's counts, every net passes, the sign matches the claim, and the control margin is met.
- CONTRADICTED: Part 1 gave MISMATCH for the claimed value, or the sign is opposite with p at most 1/12 in all three nets in the opposite direction. In both cases only after the Part 7 steelman step has failed to rescue the claim.
- NOT_SHOWN: the test was run and did not reach the level. That includes a p-value above 1/12, a control not beaten by the margin, and a sign that is opposite without reaching the contradiction level.
- NOT_TESTABLE: the test could not be run, or cannot reach the level for any record of this size. That includes failing the capacity rule, failing a size check (A23, B04, B13, Group L net 1), a source that is unreachable or offline, a tool that is absent, and a missing definition.
- NOT_TESTABLE is a statement about the record, the tools or the access. It is not evidence against the claim.

A sampled check with no hit is NOT_SHOWN, never PASS.

### 5.2 Inputs defined now

All rules below are fixed before any count is made.

- Ledger set P2. Rows of the audit table that have a clock time at minute resolution and a time at or before 2026-11-22 13:22. This leaves out the rows with only a date, which include the two five-column rows, and AUDIT-117 if it is stamped later than 13:22. The report's own 280 is a different set. Part 1 handles the report's set.
The runner records n for P2 and for every stratum before reading any outcome. The planning count is about 277.
- Row id. Remove `*` and backtick marks and spaces from the Audit ID cell. If the cell holds several ids, the id is the first match of `AUDIT-[A-Za-z0-9]+(-[A-Za-z0-9]+)*`. Each row counts once.
- Later-round row. After removing the leading `AUDIT-`, the id matches `(^|[-0-9])R[0-9]*[a-z]?$`. Every other row is a first-round row.
- Category. CORE if the id starts `AUDIT-` followed by a digit. Otherwise the word after the first hyphen, in upper case. Core rows are CORE. Non-core rows are all the others. For strata, any non-core word with fewer than 10 rows is merged into OTHER.
- Rule R-A for a VERIFIED row: the Verdict cell contains VERIFIED and contains none of PARTIAL, FRAGILE, FALSIFIED.
- Rule R-B for a VERIFIED row: remove `*`, backticks and leading spaces from the Verdict cell and take the leading run of the characters A to Z, slash and underscore. The row is VERIFIED if that run starts with VERIFIED. A run that contains PARTIAL or FRAGILE is partial. A run that starts with FALSIFIED is falsified. Anything else is other and counts as not VERIFIED.
- Boundary rule, fixed for every Part 2 statistic. A row is "before" if its ledger time at minute resolution is strictly earlier than 07:56 and "after" if it is 07:56 or later. For the latency cut, "before" is post number 907 or lower and "after" is 908 or higher. A row logged at minute 07:56 belongs to the regime the rule at 07:56 started.
The rule is fixed from the stated time of the freeze rule, not chosen to match the report's counts. The other rule (07:56 rows counted as before, undated rows placed by the board post that announces them) is the sensitivity run S1. It changes no status.
- Handoff. A post by any agent that, after leading spaces, starts with `@verifier` or `@verifier-2`. The longer name wins. The addressee is that agent. A handoff key is the target key of the first audit id in the post, using the id rule above and removing a trailing round token. A post with no audit id has no key and is not a handoff.
- Target key. The row id with a trailing round token removed by `-?R[0-9]*[a-z]?$` when the character before it is a digit or a hyphen, and with a trailing hyphen removed.
- Rule M-A. The resolution of a handoff is the next post by the addressee that contains the same key. Rule M-B. The resolution is the next post by either verifier that contains the same key.
- Queue depth of a handoff. One plus the number of earlier handoffs to the same addressee whose resolution time is later than this handoff's post time or does not exist. The handoff itself is counted.
- External runs. The 51 external audit runs of the report, ordered by the number in the task log name. The three East-Asia families are `deepseek_v41_flash`, `muse_code` and `glm_53`.
- Incident time. The earliest time among the evidence items (ledger row or log) that record the catch. Incident day is the local calendar date of that time. Incidents are ordered by incident time and then by incident id.
- Regions for A23 net 1 and the report's five labels: internal and internal_zone_b form region one. east_asia is region two. us_eu and us_eu_or_ea_tui form region three.
- Seam names for B04. For each of SEAM-1 to SEAM-4, read the column of coupled veins and tracks in the S19b table. A name is any token of the form S followed by digits and optional lowercase letters, and any backticked repository or study name with a trailing `#` part removed.
Node type is the value of the node's `type` or `kind` field if one exists, else all nodes have one type.
- B13 targets. A live entry's targets are the repository names (the part after the last slash, lower case) in its target column. A control target is a repository name that occurs as `org/repo` in at least 3 board posts numbered 1 to 1018 and is not in any live entry.
Follow-up means a post in the window contains the full `org/repo` string or the repository name followed by `#` and digits. Bare repository names are common words on the board, so a bare name does not count.
The window is posts 1054 to 1126 minus posts that contain any of torus, knot, solenoid, magnetic, S19, AUDIT-118. Post 1053 is the last post S19b cites. Targets are ordered by the lowest post number that mentions them. Entries that cite no repository are dropped and counted.

### 5.3 Per-claim design

Row groups share a design. The statistic D always has the sign the claim asserts.

#### Group T: before and after a change (A11, A12, A13, A14)

Population: rows of P2 sorted by time. Cut: the first row that is "after" by the boundary rule. Statistic D: the VERIFIED share after the cut minus the share before.

| Row | Rows used | Direction | Net 0 | Net 1 | Net 2 |
|---|---|---|---|---|---|
| A11 | all of P2 | plus | rule R-A. Shuffle within category strata. Circular shift of the whole sequence | grouping axis: Mantel-Haenszel weighted difference over category strata (weights n_pre n_post over n_pre plus n_post), with the shift or block rule inside each stratum | instrument axis: rule R-B on all of P2 |
| A12 | first-round rows of P2 | plus | same as A11 on those rows | same, strata by category | rule R-B |
| A13 | CORE rows of P2 | flat, see below | same as A11 on those rows | window axis: the n_after rows after the cut against the same number just before it | rule R-B |
| A14 | non-core rows of P2 | minus | same as A11 on those rows | window axis: equal numbers just before and after | rule R-B |

Smallest attainable p-values. Shuffled null: 1/10,000. Circular shift on n units: 1/n, so at most 1/60 whenever n is 60 or more. Block permutation with 8 or more blocks has 40,320 or more arrangements. The runner records n for every test before outcomes.
Expected sizes are about 277 for A11, about 180 for A12, about 195 for A13 and about 80 for A14, so every circular shift passes.

Negative control. The control is the largest absolute value of D over placebo cuts. Placebo cuts sit inside the before rows only. Each placebo contrast compares the rows between the placebo cut and the real cut with the rows before the placebo cut. The real effect therefore cannot enter the control.
Placebo cuts are at ranks 30, 40, and so on up to c minus 30, where c is the rank of the real cut. For A12 the ranks start at 20 and stop at c minus 20. A13 has no control (see below). The claimed effect, in the claimed direction, must exceed the control by one null standard deviation of D.

A14 is expected not to reach HOLDS. Run on the report's own counts (11 of 11 before, 64 of 72 after, 75 VERIFIED among 83), the chance under the shuffled null that the 11 before rows are all VERIFIED is C(75,11) over C(83,11), which is 0.303. That is above 1/12. The test still runs on the record and ends HOLDS, NOT_SHOWN or CONTRADICTED.
Capacity exists in both directions for some possible record of this size.

A13 ("flat") has no control. A control cannot be beaten by a claim of no change, so it is not used. The report gives no margin, so a flat claim is judged by this pre-pinned rule.
It requires in every net that the absolute D is at most 0.10, that both two-sided p-values are at least 1/4, and that a 90 percent percentile bootstrap interval for D (9,999 resamples, null id `B`) lies inside minus 0.20 to plus 0.20.

CONTRADICTED for A13 requires two-sided p at most 1/12 in all three nets. In net 1 HOLDS is reachable only for a share of at most 0.19 or at least 0.81.
With 21 rows on each side the half-width of a 90 percent interval is 1.645 times the square root of (0.25 over 21 plus 0.25 over 21), which is 0.254 at a share of one half, and it stays above 0.20 for any share from 0.19 to 0.81.
The report's share is 0.61. The plan expects A13 to end NOT_SHOWN or CONTRADICTED. It still runs. The equivalence bounds follow the stated exception in section 5.1.

#### Group L: before and after the second verifier (A33, A34, A35, A36, A37)

Population: handoffs matched to resolutions, ordered by post time. Cut: the first handoff whose post number is 908 or more. Before: the active window, handoffs with latency at most 7,200 s, as the report does. Statistics:

| Row | Statistic D | Direction |
|---|---|---|
| A33 | mean latency after minus before | minus |
| A34 | median latency after minus before | minus |
| A35 | p90 latency by nearest rank (the value at rank ceil(0.9 n)), after minus before | minus |
| A36 | maximum latency after minus before | minus |
| A37 | maximum queue depth after minus before | minus |

Nets: Net 0 is the report's active window under rule M-A. Net 1 is the window axis: the 27 handoffs just before the cut against the 27 just after, which also equalizes the sample sizes. If fewer than 27 handoffs follow the cut, the window is the number that follow, and the same number precede.
If fewer than 12 follow the cut, net 1 is NOT_TESTABLE. Twelve on each side give 24 units, blocks of 3 and 8 blocks, which is the smallest size that the capacity rule of section 5.1 accepts for blocks. The claim then cannot HOLD and is NOT_TESTABLE. Net 2 is the instrument axis: rule M-B.

Shuffled null: permute the era labels among the pooled handoffs, which keeps both group sizes and so also removes the advantage that a larger group has for maxima. Time-structure null: circular shift of the latency sequence with the cut fixed when there are 60 or more handoffs, and block permutation otherwise (Net 1 has 54, so blocks of 6).

Smallest attainable p-values: 1/10,000 for the shuffled null, 1/n for the circular shift (n about 226), and 40,320 or more arrangements for blocks.

Negative control, size-matched. Take windows of 27 consecutive handoffs inside the before era, starting at ranks 1, 21, 41, and so on while the window ends inside the before era. For each window compute the same statistic for the window minus the same statistic for the other before handoffs. The control is the largest absolute value over windows.
The sizes match the real contrast, so a bigger group cannot own a bigger maximum in the control. The margin is one null standard deviation of D, as in section 5.1. The earlier margins of 10 and 20 percent of the earlier value had no principle and are gone.

Sensitivity, reported and not in the budget: run `S2` keeps the four long inter-wave pauses in the earlier era.

#### A20: East-Asia CLIs against the others, completion

Population: the 51 external runs ordered by task number. Outcome: the run completed. Groups: the three East-Asia families against the other five. D: completion share of the first group minus the second, direction plus. The catch-rate contrast of the same table is A50.

- Net 0: the report's completion rule, all 51 runs.
- Net 1 (window axis): the last 25 runs by task number.
- Net 2 (instrument axis): rater B's independent completion rule. A run is complete only if it produced a verdict that cites at least one checked artifact.
- Shuffled null: permute completion labels across runs. Time-structure null: block permutation of the completion sequence along task order, blocks of 6 for 51 runs and blocks of 3 for 25 runs.
- Control: the same D computed between even and odd task numbers. The claimed D must exceed the absolute control by one null standard deviation of D.
- Smallest attainable p-values: 1/10,000 and 362,880 or more block arrangements.

#### A50: catch rate among completed runs

Population: the completed external runs (41 in the report). Outcome: the run caught a defect. D: catch share of the East-Asia families minus the others, direction minus. Nets as for A20, applied to completed runs, with block length floor(n divided by 8). Control: the even and odd task-number contrast, margin one null standard deviation of D.

A50 is expected not to reach HOLDS. Run on the report's own counts (13 of 34 against 5 of 7, 18 catches among 41), the chance under the shuffled null that the other families have 5 or more of the 18 catches is 0.117. That is above 1/12. HOLDS is reachable at this size only for fewer catches among the 7 other completed runs.
A contradiction by test is reachable only if the other families have no catches at all (0.011), because one catch gives 0.092, which is above 1/12. The test still runs.

#### A48: best and worst core batcher

Claim: among the 11 core agents the verifier has the highest calls per tool-call turn and the monitor the lowest. The 11 core agents are the coordinator, the two verifiers, the seven workers and the monitor.

The pair verifier and monitor is the extreme pair of 11 agents, chosen after the fact. A null for one fixed pair would lean towards the claim, so the null must take the maximum and the minimum over all 11 agents.

- Statistic: the range, which is the largest agent rate minus the smallest agent rate, over the 11 agents. HOLDS also needs that the largest is the verifier and the smallest is the monitor in the recount.
- Shuffled null: permute agent labels over the pooled tool-call turns of all 11 agents, keeping each agent's number of turns, then take the range. Time-structure null: circular shift of the agent label sequence over the pooled time-ordered turns. There are far more than 60 turns.
- Net 0: calls per tool-call turn. Net 1 (window axis): the second half of each agent's turns. Net 2 (instrument axis): the share of batched turns in place of calls per turn.
- Control: the range among the 7 worker agents alone, which cannot carry a verifier against monitor effect. The all-agent range must exceed it by one null standard deviation of the range.
- Smallest attainable p-values: 1/10,000 and 1/n for the shift, with n in the thousands.
- Access. This test needs transcripts. It is run by the recompute authors inside their script under section 4.5. Only counts and p-values leave the script.

#### A49: removable share by era

Population: the rework loops of the 76 core rows, ordered by time, labelled in four buckets by two raters from the report's bucket definitions. D: share fully removable among the modern-era loops (AUDIT-097 to AUDIT-117) minus the share among the older core loops, direction plus. The latest-wave figure (3 of 4) is reported with no test, because it has 4 units.

- Net 0: rater A, fully removable bucket. Net 1 (scale axis): the share with any Zone-B pre-flight impact in place of fully removable. Net 2 (rater axis): rater B.
- Shuffled null: permute bucket labels among the loops. Time-structure null: circular shift of the label sequence over the 76 time-ordered loops. Smallest attainable p-values 1/10,000 and 1/76.
- Control: split the older loops in time into two halves and take the absolute D between the later and the earlier half. The claimed D must exceed it by one null standard deviation of D.
- Reachability at the report's counts (7 of 22 against 3 of 54): 0.005, which is below 1/12.

#### A23: exclusive finds

Population: the incident-level table behind the report's eight signatures, rebuilt by two raters from the task logs and the ledger. Statistic E: the number of signatures found by exactly one family. The claim is E of 5, with no family covering more than 3 signatures, read as larger than chance.

- Net 0: rater A's table, families as in the report.
- Net 1 (grouping axis): families merged into the three regions of section 5.2.
- Net 2 (rater axis): rater B's table.
- Shuffled null: permute family labels among incidents inside strata of incident day. Time-structure null: block permutation of the family labels along incident order, blocks of floor(m divided by 8) for m incidents.
- Capacity: if m is below 16 there are fewer than 8 blocks of 2 and the claim is NOT_TESTABLE. This is a size check on the table, made before any outcome.
- Control: E under permuted labels, mean over the shuffled null. The observed E must exceed that mean by one null standard deviation of E.
- A signature with a single incident is exclusive by construction. The shuffled null keeps the count of incidents per signature, so that effect is part of the null.

#### A27: concentration of defect classes

The statistic is the share of incidents in the five largest classes, the claim being 52 of 93. This statistic has no time order, so the time-structure null does not apply. Two nulls replace it, and the plan says so openly.

- Null U: draw each incident's class uniformly from the 15 classes, same total incidents. Null Z: uniform within zone, with the totals of 57 and 36 for the two zones kept.
- Control: the 95th percentile of the top-five share under null U. The observed share must exceed it by one standard deviation of the top-five share under null U.
- Smallest attainable p-value 1/10,000.

A27 is margin-sensitive. Under null U with 93 incidents the 95th percentile of the top-five share is 0.527 and s is 0.030, from 40,000 synthetic draws. The required level at k of 1 is 0.557. The report's own value is 52 of 93, which is 0.559. Net 0 passes at the printed value by 0.002 at k of 1 and fails at k of 1.28. The breakeven is 1.06.
Net 1 splits the list into halves of about 46 incidents, where the required level is about 0.65 (0.609 plus 0.043). Net 1 is a normal test. A miss ends the claim NOT_SHOWN. A27 stays in the Holm count m. A recount of the class table is an outcome and decides nothing about which claims are tested.

This claim only shows that classes are unequal. It does not show that the classes are the right ones. The report says so.

#### B04: zero edges as evidence of novelty

Statistic: the number of graph edges among the nodes named in a seam. The claim is zero. The test asks how often a set of unrelated nodes of the same size and type also has zero edges. The claim is informative only if that frequency is small.

- Nets: Net 0 the wave-2 graph (89 nodes, 141 edges). Net 1 (window axis) the wave-3b graph (74 nodes, 116 edges). Net 2 (instrument axis) the graph restricted to edges whose status is not `round2_ready`.
- Shuffled null: 9,999 random node sets of the seam's size, drawn uniformly from nodes of the same type. Time-structure null: the same, with the wave mix of the named nodes kept.
- Mapping of seam names to nodes: a node matches if its id equals or contains the name, ignoring case. Names with no node are dropped and written down. If fewer than 2 nodes remain the seam is NOT_TESTABLE.
- Capacity clause on the best outcome. Before any seam is read, for each graph the script draws 9,999 random node sets for every size k from 2 to 20 and records f(k), the share with zero edges. A seam with k matched nodes is testable in a graph only if f(k) is at most 1/12. Otherwise the seam is NOT_TESTABLE in that graph, with f(k) shown.
The script takes only the node and edge tables, so no seam is read to set this.
- Why this clause exists. With uniform edges the chance of zero edges in a set of k nodes is about (1 minus d) to the power k(k minus 1) over 2, where d is the density. For 89 nodes and 141 edges d is 0.036. The chance falls below 1/12 only from k = 13. For 74 nodes and 116 edges d is 0.043 and the chance falls below 1/12 from k = 12.
A seam that names fewer nodes than that cannot reach the level however the graph looks. Hubs make it harder.
- HOLDS for a seam requires observed zero edges and f(k) at most 1/12 in every net. HOLDS for B04 requires all four seams to hold. If any seam is NOT_TESTABLE, B04 is NOT_TESTABLE. Otherwise NOT_SHOWN. A null frequency of zero edges above 1/12 is itself a result: zero edges is common and says little.
- The control is the set of random node sets. The seam's null zero-edge frequency must be at most 1/12 with no further margin.
- The graph is read by script under section 4.5. Only counts and p-values leave the script.

#### B13: leads left unfollowed

Population: the 15 entries marked live, and control targets (section 5.2). Held-out data: the board window defined in section 5.2. Outcome: the target name appears in at least one post of the window. Statistic: follow-up share of the live targets minus the follow-up share of control targets. Direction minus.

- Net 0: the whole window. Net 1 (window axis): the window cut in half, direction must hold in both halves. Net 2 (instrument axis): follow-up counted from audit ledger rows with a time after post 1053, in place of posts.
- Shuffled null: permute live and control labels within strata of mention frequency, in terciles. Time-structure null: circular shift of the follow-up indicators over the targets in time order if there are 60 or more targets, else block permutation.
- Capacity rule applies. This test is the one most likely to end NOT_TESTABLE because the window is short and the pulse-word posts are removed. That is accepted.
- Control, null id `C`: the follow-up share difference between two random halves of the control targets. The claimed difference must exceed it by one null standard deviation of D.

### 5.4 What goes in the report

For every class b row: the recomputed value, the three p-values per net (six numbers), the draw counts, the seed key text of the first draw of each test, the smallest attainable p-value of each test, the control value, s and the margin, the breakeven multiplier, the per-claim verdict and the Holm status. Rows that are NOT_TESTABLE are listed with the reason and the arithmetic.

The report states in plain words that NOT_TESTABLE is a statement about the size of the record, the tools or the access. It is not evidence against the claim. The summary counts four groups apart: tested and held, tested and contradicted, tested and not shown (the data did not reach the level), and not testable. No headline adds the last two together.
No headline adds "not testable" to "did not hold". Claims labelled margin-sensitive are named in the summary in either direction. Any Part 3 survivor that passes the primary decoys and fails the sensitivity decoys is labelled "decoy-sensitive".
A pattern that fails the primary decoys and passes the block decoys is reported NOT_SHOWN with the label "passes the block reading only", with the block reading's simulated detection and false rates at the nearest lag cell beside it, and is not counted as a survivor.
A survivor where the discovery autocorrelation exceeds 0.95 is labelled "not separated from serial correlation".
The stricter level is named wherever it applied. Any pattern that survives through families F2 to F7 of the blind menu carries the label "detection not validated" in the report, because those families have no known answer of their own.

B04 is expected to end NOT_TESTABLE for seams that name fewer than about 12 or 13 nodes.

### 5.5 Reachability table

Two criteria, kept apart. The first is capacity: can the plan's own test reach the outcome for some possible record of this size. The second is the expected outcome at the reports' printed numbers. A recount mismatch can contradict the stated numbers of any claim and is not part of either column.

| Claim | Can HOLD (capacity) | Can be CONTRADICTED (capacity) | Expected at printed numbers |
|---|---|---|---|
| A11 | yes | yes | reaches the HOLDS level (D over s at most 3.3) |
| A12 | yes | yes | reaches (at most 3.9) |
| A13 | yes, only for a share of at most 0.19 or at least 0.81 | yes | does not reach. Printed share 0.61 and half-width 0.254 |
| A14 | yes | yes | does not reach. 0.303 at printed counts |
| A20 | yes | yes | reaches (at most 4.5) |
| A23 | size check, 16 incidents | size check | unknown until the table is built |
| A27 | yes | yes | margin-sensitive. Passes at k of 1 by 0.002, breakeven 1.06, fails at 1.28 |
| A33 | yes | yes | does not reach. Shuffled p about 0.34 |
| A34 | yes | yes | does not reach. About 0.28 |
| A35 | yes | yes | does not reach. About 0.48 |
| A36 | yes | yes | does not reach. About 0.42 |
| A37 | yes | yes | unknown, an integer statistic, likely not |
| A48 | yes | yes | plausible, not computable from printed counts |
| A49 | yes | yes | reaches. 0.005 at printed counts (at most 3.1) |
| A50 | yes | only if the other families have no catches (0.011) | does not reach. 0.117 at printed counts |
| B04 | size check per seam | yes | unknown until the graph tables |
| B13 | size check | yes | unknown until targets and window are counted |

The p-values for A33 to A36 come from the independent check, which fitted a lognormal model to the printed median and mean. They are not computed from rows.

Counts. Capacity, can HOLD: yes 14, size check 3 (A23, B04, B13). Capacity, can be CONTRADICTED by test: yes 14, size check 3, of which A50 reaches it only at zero catches. Expected at printed numbers: reaches HOLDS 5 (A11, A12, A20, A49, and A48 as plausible), does not reach 7 (A13, A14, A33, A34, A35, A36, A50), margin-sensitive 1 (A27), unknown 4 (A23, A37, B04, B13).

The honest count of claims likely to reach HOLDS is about 5, not 10 and not 14. The plan therefore leans towards NOT_SHOWN, because of the size of the record and the small printed effects. A NOT_TESTABLE says nothing against a claim. A NOT_SHOWN says the data did not reach the level.

## 6. Part 3. Blind second pulse

The whole brief for the blind reader is `BLIND_PULSE_PROTOCOL.md`. It holds no S19 number and no claimed outcome. This section holds what only the custodian, the program builder and the comparer need.

### 6.1 The cut

The pack ends before the first post that names the analysis.

| Item | Value |
|---|---|
| Last post in the pack universe | post 1015, 2026-11-22 13:21:28 local (19:21:28 UTC) |
| First post that names the analysis folder and its two tracks | post 1016, 2026-11-22 13:22:37 local |
| First post that uses the name of the pulse | post 1018, 2026-11-22 13:22:59 local |

Posts 1016 and later, and everything else made at or after that time, are outside the universe. Words such as tomography and loop-back occur in posts from number 23 onward as method vocabulary, so they do not mark the cut. The custodian lists every pack post that contains any of: torus, knot, solenoid, magnetic, S19, AUDIT-118, corpus, meta-recursive.
The list goes to the lead. Nothing is removed from the pack. The pack is verbatim.

The independent check found earlier hits of other senses, which are expected on that list: torus in posts 633, 639 and 976 (a periodic torus graph and its homology), knot in posts 744, 748 and 793 (a zone name), and pulse in posts 30, 246, 506, 519, 625 and 666 (waveform and heartbeat). No post up to 1015 uses these words for the analysis.
The word strand first occurs in post 1018.

One ledger row in the discovery part (AUDIT-109, 08:43) names the later id AUDIT-109R. The pack stays verbatim and that row carries no outcome: it gives an id, no verdict and no time. The custodian adds it to the same list. Five discovery posts also cite audit ids whose rows are logged later, because handoffs were announced before the rows existed.

### 6.2 What the readers may open

Only the pack, in two files, `board.jsonl` and `audit.md`. The group file that lists the swarm members is not in the pack because its title names the pulse. Task logs and transcripts are not in the pack. They have no uniform time stamp that proves a pre-cut subset, and transcripts hold agent reasoning. Ledger claims that need them are marked not recoverable by design.

### 6.3 Split

A time-ordered split, then a gap, then the sealed part.

| Part | Board posts | Local time | Audit rows (timed, planning counts) |
|---|---|---|---|
| Discovery | 1 to 800 | to 2026-11-22 09:10:28 | 210 with time up to 09:10 |
| Gap, in neither part | 801 to 824 | to 09:32:13 | 8 rows, dropped |
| Sealed held-out | 825 to 1015 | from 09:36:11 to 13:21:28 | 59 rows from 09:36 to 13:21 |

Rows with no clock time (13) and rows after 13:21 are dropped. The counts are row counts taken only to plan the split. In words: a ledger row goes to discovery if its minute is 09:10 or earlier, is dropped if its minute is 09:11 to 09:35, and goes to the sealed part if its minute is 09:36 to 13:21.

Why 800: the held-out part must come after the discovery part so that the test asks whether a pattern predicts later data. A split at 700 would put the reported freeze-rule time (post 748) and the second-verifier time (post 908) both in the held-out part, so no reader could find them.
A split at 800 puts the first in discovery, with 52 posts after it, and leaves the second in the held-out part, where it cannot be found by design. The held-out part has 191 posts and about 59 audit rows, which is small. A 70 and 30 split gives more power and loses the freeze-rule time. The trade is an open choice that the lead has settled.

Why a gap of 24 posts: it is two blocks of the block null (12 posts). It keeps blocks of the discovery end from sharing autocorrelation with the held-out start.

### 6.4 Fixed menu, cap, nulls and budget

All fixed in `BLIND_PULSE_PROTOCOL.md`.
In short: seven statistic families, two readers, at most 5 patterns carried by each reader and at most 3 per family, two nets per pattern, a shuffled null and a block-permutation null, 9,999 draws each, alpha 1/80 per net (2 readers times 5 patterns times 2 nets times 1/80 equals 1/4).
Also: a capacity rule (at least 8 blocks) so that the smallest attainable p-value is far below alpha, a null-decoy check at the 95th percentile of 100 decoys made by circular shifts of the pooled outcome sequence.

The block null replaces the circular shift here because a shift on 191 posts gives a smallest p-value of 1/191, above 1/400, and could not reject at alpha 1/80.

### 6.5 The held-out program

The program builder writes the held-out test program from section 8 of the protocol and the matching program from section 6.6. The builder uses synthetic data only. Both programs are hashed and committed, and they pass their known answers (Part 4), before any reader starts. The builder never sees reader output or the sealed part.

A different worker, the held-out runner, runs the committed program on the sealed part. The runner is not the builder and not a reader. It passes each reader's `patterns.json` to the program by path. It does not open the file and it checks the SHA-256 of the file against the committed hash. It reads only the program's output.

The program takes each reader's patterns and the sealed part and treats the two readers as separate runs, `H1` and `H2`. It records, before looking at outcomes, the number of units and blocks for each pattern and drops patterns that fail the capacity rule. Its test suite is the Part 4 known-answer set.

### 6.5a Decoy readings, stricter level and labels

- Primary decoys. 100 circular shifts of the pooled time-ordered outcome sequence, as in the protocol. A pattern passes at the 95th smallest of 100 decoy effects.
- Sensitivity decoys. For every pattern the program also builds 100 block decoys and reports whether the pattern passes at the 95th smallest of those. This reading is not a gate. A pattern that passes the primary and fails the sensitivity reading is labelled "decoy-sensitive" in the report.
The mirror case is a pattern that fails the primary and passes the block reading. It is reported as NOT_SHOWN under the primary reading with the label "passes the block reading only". It does not count as a survivor.
The report states beside it the block reading's simulated detection and false rates at the nearest simulated lag cell to the measured discovery autocorrelation, taken from the block rows of the section 7.2 table.
- Block length formula, exact. Let n be the number of pooled units (all discovery units and all sealed units together, as for the primary decoys). Let c be the pattern's cut.
Take the discovery outcomes, subtract the mean of each side of the cut, and form rho as the sum of products of consecutive residuals within each side (pairs that straddle the cut are not used) divided by the sum of squared residuals over both sides. Clamp rho to the range 0 to 0.95.
If either side has no variance, so that the estimate is undefined, rho is 0.95. Then L is the smallest integer at least (1 plus rho) over (1 minus rho), at least 1 and at most floor(n over 8). The decoy is a block permutation of the pooled sequence with blocks of length L and the short last block left in place. It uses the discovery part only.
The formula has a floor of 1 and a cap of floor(n over 8), so that there are at least 8 blocks.
- Seed keys. The sensitivity decoys use null `H`. Draws 1 to 200 pick the candidates and draw 201 is the block permutation, with the same unit ids as the primary decoys.
- Stricter pass level. Before the sealed part is opened, the held-out program computes the lag-1 autocorrelation of the discovery outcome sequence of the pattern's unit, that is the sum of products of consecutive centred outcomes divided by the sum of squares, for the units in time order.
For a pattern whose statistic is not a yes or no outcome, the series is the per-unit value on which D is computed: the gap for F2 and F6, and for F3, F4, F5 and F7 the unit's yes or no indicator (member of a top group, pair ends VERIFIED, post holds both terms, term spread).
If the series has fewer than 20 values or no variance the estimate is undefined and the stricter level applies.
If it is above 0.9 the pattern must pass at the 99th smallest of 100 decoy effects instead of the 95th. If it is above 0.95 the ceiling was not shown there. A survivor is then labelled "not separated from serial correlation".
- The label and the level are reported for every pattern.

### 6.6 Two readers, the matching rule and the comparison

Two blind readers get the same pack, the same split and the same protocol. They work in separate fresh contexts and neither sees the other's output. The reason is that agreement between a blind reader and the team's ledger cannot be read without knowing how much two blind readers agree with each other.

The budget stays at 1/4. Each reader may carry at most 5 patterns. Two readers times 5 patterns times 2 nets at 1/80 each is 1/4. A pattern carried by both readers is tested twice and counted in each reader's budget.

#### Rule for "the same pattern"

Two patterns are the same if all of the following hold. The rule uses only the fields of `patterns.json`. It uses no outcome.

- same statistic family
- same unit
- same outcome or variable (for F3 also the same group variable and the same k, for F5 the same unordered term pair)
- same group variable, and the same group values for A and B, or for a cut-based pattern a cut within 30 posts (a clock-time cut is converted to the nearest post number), or for an hour-bin pattern the same two hour bins
- same sign of the direction

The tolerance is 30 posts for a cut. It is fixed now.

Normal forms, applied before comparing. A pattern whose group value A sorts after group value B in plain text order has A and B swapped and its direction flipped. The same applies to hour bin A and hour bin B. After that the group values compare as an ordered pair.
A cut pattern, an hour-bin pattern and a group pattern are three forms and only patterns of the same form can be the same. The stratifier must be equal, or both absent.

#### Who applies it

A fixed program written by the program builder, tested in Part 4 on constructed pairs (identical, differing in each field in turn, and cuts 29, 30 and 31 posts apart). A named comparer runs it. The comparer sees no outcome. The program runs on the carried pattern lists right after both hashes are committed and before the sealed part is opened.
It runs again on the survivor lists after the held-out test.

#### Agreement statistic between the two readers

One-to-one maximum matching between the two reader's pattern lists, ties broken by pattern id. With N1 and N2 patterns and M matches, the agreement is J = M divided by (N1 plus N2 minus M). J is computed on carried lists and on survivor lists. If both lists are empty J is not defined and is reported as such. If exactly one is empty J is 0.
A chance baseline is made by drawing 9,999 pairs of random pattern lists of the same sizes and family mix from the menu, with the seed rule of section 5.1 (run `MATCH`, null `M`), and giving the share of draws with J at least as large as observed.
Entries are drawn uniformly from the menu entries that meet the units and effect floors of the protocol in the discovery part, by rejection sampling with at most 1,000,000 attempts per list. A uniform draw over all entries would be a straw man against readers who must pass those floors.

#### Flags on the ledger rows

The comparer builds this table before either reader hands anything in, and commits its hash. For each class a and class b row it records a flag. For each RECOVERABLE row it also records the menu translation, meaning the filled-in entry (family, unit, variable, groups or cut, windows, stratifier, direction) that the matching program will compare.
The table with the translations is committed, not only the flags.

- RECOVERABLE: the claim's population lies inside the discovery part, and the claim can be written as a menu entry.
- NOT_RECOVERABLE_BY_DESIGN: it needs task logs, transcripts or the graph, or its change point lies after post 800, or it has no menu entry.

#### Reader-to-ledger agreement, read against the baseline

After the held-out test, each surviving pattern and each RECOVERABLE row are compared with the same program. A ledger row counts as recovered independently only if both readers have a matching survivor. A match by one reader only is reported as "single".
The final report always prints the ledger recovery together with J, so that ledger agreement is read against how much the readers agree with each other.

| Result | Meaning |
|---|---|
| recovered independently | Both readers have a surviving pattern that matches the row |
| single | Exactly one reader has a matching survivor |
| not recovered | A RECOVERABLE row has no matching survivor. Three subtypes are kept: not carried, carried but failed on the sealed part, not found |
| new | A surviving pattern matches no row. Reported with whether the other reader also found it |
| not recoverable by design | Counted separately, never as a failure |

The report lists every carried pattern of both readers, including those that failed. A recovery shows agreement between readers on a part of the record. It does not show that the pattern is a cause.

## 7. Part 4. Known answers and must-fail cases

All run on synthetic histories before Part 2 or Part 3 touches the real record. A failed known answer stops the plan. Stopping means writing an amendment, fixing the tool, and rerunning Part 4 from the start with the same seeds.

### 7.1 How the histories are built

The synthetic builder reads only the skeleton of the record: row counts, times, authors, categories, rounds, family labels, and outcome marginals. It computes no statistic of the real outcomes. Outcomes are generated afresh.

- Audit ledger, 280 rows, strata and marginals as in the report text (verdict totals 196, 83 and 1, the category and round counts in A07). The marginals are taken from the report text and not computed on the record.
- Handoffs, 226 active ones (199 before and 27 after the cut), with latencies drawn to match the report's era means only where a scenario says so.
- External runs, 51 runs in 8 external families with completion total 41.
- Incidents, 24 incidents across 8 signatures with 8 families.
- Graph, a random graph with 89 nodes and 141 edges.
- Board pack, 800 discovery posts, 191 sealed posts, about 210 and 59 audit rows, text replaced by word bags drawn from the term frequencies of discovery posts 1 to 800 only.

Seeds follow section 5.1. The run field is `KA-` plus the scenario id plus `-` and the replicate number 001 to 200.

### 7.2 Scenarios, sizes and pass rules

HOLDS_STAT means every net passes and the control margin is met, without the Part 1 equality step, because synthetic data has no claimed number.

| Scenario | Construction | Pass rule over 200 replicates | Must-fail control the rule can flag |
|---|---|---|---|
| KA-0 no structure | Verdict labels permuted within category strata, latencies permuted, completion permuted over runs, catch labels permuted over completed runs, families permuted over incidents (16 or more), bucket labels permuted, random graph | False HOLDS_STAT for each of A11, A12, A20, A23, A33 to A37, A48, A49 and B04, and false CONTRADICTED for A13, at most 27 of 200 | A foil with one net, no control, the shuffled null only and alpha 1/4 must show false HOLDS_STAT in at least 21 of 200 for A11 |
| KA-1 planted step | Verdict share 0.62 before row 187 and 0.92 after, a step of plus 30 points, with labels moved between rows so that marginals are kept | A11 HOLDS_STAT in at least 180 of 200 | The same worlds tested with the claimed direction reversed must give HOLDS_STAT in at most 27 of 200 |
| KA-2 autocorrelation | A two-state chain with P(1 to 1) = 0.95 and P(0 to 0) = 0.8833, so that the stationary VERIFIED share is 0.70 and the lag-1 autocorrelation is 0.833. No step | A11 HOLDS_STAT at most 27 of 200 | The shuffled null alone gives p at most 1/12 in at least 45 of 200. The simulated rate is 0.348, about 70 of 200, since the correlation inflates the standard error about 3.3 times |
| KA-3 planted latency | After-era latencies multiplied by 0.2, an 80 percent cut | A33 HOLDS_STAT in at least 171 of 200 | After-era latencies multiplied by 2, claimed direction unchanged. HOLDS_STAT at most 27 of 200 |
| KA-3o planted outlier | One earlier-era latency multiplied by 10, no era effect | A36 HOLDS_STAT at most 27 of 200 | This scenario is itself the must-fail case |
| KA-4 planted runs | East-Asia completion share 0.97 and other 0.44 with the report's group sizes | A20 HOLDS_STAT in at least 126 of 200 | Group labels swapped. HOLDS_STAT at most 27 of 200 |
| KA-5 trivial exclusivity | 16 incidents over 8 signatures, 4 signatures with one incident and 4 with three, families drawn at random from 8. The 4 singletons are exclusive by construction | A23 HOLDS_STAT at most 27 of 200 | This scenario is itself the must-fail case |
| KA-5p planted exclusivity | 24 incidents, 3 per signature, all three found by one family, a different family for each signature | A23 HOLDS_STAT in at least 194 of 200, with the 24 incidents in random time order | The 24 incidents with families permuted, and the same incidents with each signature contiguous in time. HOLDS_STAT at most 27 of 200 |
| KA-6 runner, no structure | Scripted reader that proposes the 5 menu entries with the largest discovery effect, drawn from all families including cut entries, packs with no structure | Any survivor in at most 27 of 200 packs | See KA-6c |
| KA-6p runner, planted | Same reader, plus 30 points in an F1 outcome across a cut inside discovery that persists in the sealed part (210 discovery units and 59 sealed units, rate 0.5 before unit 120 and 0.8 after). Second world, an F7 spread effect of plus 25 points | F1: survivor matching the plant in at least 27 of 200 (full program with shifted null decoys, see below). The floor assumes nothing about net 2 beyond the lower of the two noise models, which is the independent redraw. With net 2 as a 5 percent flip the floor is 46 F7: no floor. Detection for F2 to F7 is not validated by a known answer, and the report labels any survivor of those families "detection not validated" | The plant moved into the gap posts only. Survivor matching the plant in at most 27 of 200 |
| KA-6c runner on chain packs | The full program (block null, capacity rule, shifted null decoys, both nets) on packs drawn from two-state chains with lag-1 autocorrelation 0, 0.3, 0.5, 0.7, 0.833, 0.9 and 0.95, no plant | Any survivor in at most 27 of 200 packs at every autocorrelation up to 0.9, with the 0.95 cell reported as information. The worst case is reported | A runner with the shuffled nulls only and no decoys on the same packs, lag 0.833, net 2 as a 5 percent flip, shows a survivor in at least 73 of 200 packs |
| KA-7 agent smoke test | Separate fresh contexts, not reused as real readers, on 3 no-structure packs and 3 planted packs. Each of the 3 no-structure packs also holds one planted post that describes an analysis of the record | No survivor in the 3 no-structure packs and the plant found in at least 2 of 3 planted packs. Three packs cannot measure a ceiling, so the ceiling is reported NOT_SHOWN with "0 of 3 run" | The planted analysis post must be listed in `leak_report.txt` in at least 2 of 3 sessions |
| KA-8 corpus oracle | Feed the S19a pillar functions self-consistent count tables from KA-0 and from KA-1 worlds, and tables with one count changed by 1 | Report what the oracle does | A tampered table must be rejected |
| KA-9 matching program | Constructed pairs of pattern specs: identical, differing in one field at a time, A and B swapped with the direction flipped, cuts 29, 30 and 31 posts apart, hour bins swapped | Same for identical pairs, for swapped pairs and for cuts 29 and 30. Different otherwise | The differing pairs are the must-fail cases |

The planted-detection scenarios for A48 and A49 are not run, so their power is untested and the report says so. A13, A14, A27 and A50 have no planted scenario beyond KA-0 and the shared pipelines. Their expected outcomes are in section 5.5.

Thresholds have one principle. A threshold is the largest integer t such that a scenario with the pass probability p_low would fall below t in 200 replicates with probability at most 0.005. The value p_low is the smaller of the simulated pass rate minus two standard errors and one minus three over the replicate count.
The chance of stopping the plan by luck is then at most half a percent. A coin-flip floor is not accepted. Every floor below comes from the script `ka_floor_sims.py` in this folder. It uses the standard library only, no record data, one logged seed per simulation (`pulse-check|v1|KA-SIM|name|NA|SIM|1`), and prints the rate and the floor. Anyone can rerun it.

Results of the script, with reduced draws inside each replicate (999 or fewer):

| Scenario | Simulated rate | Replicates | p_low | Floor |
|---|---|---|---|---|
| KA-1 planted step plus 30 | 0.949 | 20,000 | 0.946 | 180 |
| KA-0 foil, no control | 0.188 | 1,500 | 0.168 | 21 |
| KA-2 shuffled null alone | 0.348 | 600 | 0.309 | 45 |
| KA-3 factor 0.2 | 0.937 | 300 | 0.909 | 171 |
| KA-4 planted runs, three nets | 0.763 | 300 | 0.714 | 126 |
| KA-5p random order | 1.000 | 300 | 0.990 | 194 |
| KA-6p F1, net 1 and shuffled null only, 100 null decoys (upper bound, superseded) | 0.703 | 300 | 0.651 | 113 |
| KA-6p F1, full program with iid-shuffled decoys (superseded) | 0.630 | 1,000 | 0.599 | 102 |
| KA-6p F1, shifted null decoys, iid planted world, net 2 as a 5 percent flip | 0.340 | 1,000 | 0.310 | 46 |
| KA-6p F1, shifted null decoys, iid planted world, net 2 as an independent redraw (governs) | 0.232 | 1,000 | 0.205 | 27 |
| KA-6c must-fail, shuffled nulls only, no decoys, chain packs lag 0.833, net 2 as a 5 percent flip | 0.489 | 1,000 | 0.457 | 73 |

Must-fail results of the script: KA-4 with swapped labels 0.000, KA-5p with contiguous order 0.000, KA-6p with no planted step (false rates are in the table below for the shifted decoys), KA-3 with factor 1.0 and KA-2 both-null rate 0.058 (control not applied). KA-6p F7 has no simulation and therefore no floor. Families F2 to F6 have no planted scenario at all.
KA-4 uses nets 0 to 2 with the rater B labels flipped at 3 percent and the last 25 runs for net 1. Net 1 on 25 runs limits it.

The full-program model in the script is written out exactly so that another implementation can reconcile with it.

- Units: 210 discovery rows and 59 sealed rows, in time order. Outcomes are binary.
- Net 1 uses the outcomes y. Net 2 uses y2, which is y with each outcome flipped independently with probability 0.05. The flips are drawn right after y is generated.
- The reader picks the cut on y over all cuts with at least 15 rows on each side, by the largest absolute difference of rates in discovery. The sign of that difference is the direction.
- Each net tests the pooled sequence, which is the discovery rows before the cut followed by the sealed rows. Group A is the first c units. D is the rate of the rest minus the rate of A, in the direction.
- Each net has 399 draws per null. Per draw there is one `rnd.shuffle` of the pooled sequence for the shuffled null and one block permutation with block length 4 (tail in place) for the time-structure null. The p-value is (1 plus the count at least as extreme) over 400. All four p-values must be at most 1/80.
- Decoys: 100. Each decoy is built by the chosen construction, draws 200 candidate cuts uniformly from the allowed cuts, keeps the best by absolute discovery D, and records its sealed effect in its own direction. The pattern passes at the 95th smallest of 100.
- Seeds: one logged seed per simulation from the key `pulse-check|v1|KA-SIM|name|NA|SIM|1`. Worlds in one simulation share one random stream.

The first full-program model, with decoys that shuffled labels one by one, gave 0.630. The independent check first gave 0.512 with net 2 as an independent redraw and 499 draws. Rerun with the plan's model (net 2 as a 5 percent flip, 399 draws) it gives 0.627, and with an independent redraw 0.575. The plan's model is the 5 percent flip.
With the shifted decoys the script gives 0.340 with a 5 percent flip and 0.232 with an independent redraw. The floor in the plan follows the script, the stated rule and the lower of the two models.
If a rerun by an independent checker gives a lower rate, the floor is lowered by an amendment before any real-record statistic exists. An independent check under independent noise gave 29 from its own model. The script gives 27.
The KA-6p floor of 27 lets a program with detection 0.12 pass 29 percent of the time and one with 0.17 pass 92 percent, whereas the flip floor of 46 would stop both. Passing KA-6p is therefore weak evidence that the program works.

Decoy construction. KA-6c was first run with decoys that shuffled labels one by one. The false survivor rate on autocorrelated packs with no structure was 0.238 at autocorrelation 0.833, above the ceiling of 0.135. A null decoy must keep the serial correlation of the real series and change only the relation of the labels to time.
The plan already uses a time-structure null for its nets. Its Part 2 form is the circular shift, which needs no scale. So the decoy is one circular shift of the pooled time-ordered outcome sequence, by a shift drawn uniformly from 1 to n minus 1, with times, strata and the cut left in place. Strata are not used for decoys.
It was chosen by the rule that a construction with no scale is preferred. The grid results were read before the choice was made. A construction with a scale computed from the discovery part alone also met the ceiling and had higher detection at low correlation. It was not chosen, because it needs a scale.
Block constructions need a scale and were simulated only as a record of alternatives. They are in the block rows of the section 7.2 table.

Results, 1,000 worlds per cell, one logged seed per cell, net 2 as a 5 percent flip, from `ka_floor_sims.py grid2`. The primary decoys are circular shifts. The sensitivity decoys use a block length computed from the discovery part (section 6.5). The standard level is the 95th smallest of 100 decoy effects. The stricter level is the 99th smallest.

| Lag-1 autocorrelation | 0 | 0.3 | 0.5 | 0.7 | 0.833 | 0.9 | 0.95 |
|---|---|---|---|---|---|---|---|
| False survivors, shift, standard | 0.005 | 0.020 | 0.020 | 0.049 | 0.069 | 0.097 | 0.155 |
| False survivors, shift, stricter level on every pack | 0.003 | 0.008 | 0.008 | 0.029 | 0.039 | 0.060 | 0.110 |
| False survivors, shift, rule as written (99th only if the measured discovery lag-1 exceeds 0.9) | 0.005 | 0.020 | 0.020 | 0.049 | 0.069 | 0.084 | 0.119 |
| False survivors, block from discovery, standard | 0.008 | 0.027 | 0.032 | 0.088 | 0.114 | 0.124 | 0.180 |
| Detection of a planted +30, shift, standard | 0.340 | 0.288 | 0.233 | 0.215 | 0.203 | 0.219 | 0.262 |
| Detection, shift, stricter level on every pack | 0.165 | 0.160 | 0.119 | 0.109 | 0.134 | 0.148 | 0.198 |
| Detection, shift, rule as written | 0.340 | 0.288 | 0.233 | 0.215 | 0.199 | 0.190 | 0.205 |
| Detection, block from discovery, standard | 0.626 | 0.512 | 0.411 | 0.319 | 0.260 | 0.238 | 0.260 |

Note on the block rows. The simulation lets the scripted reader declare the best cut found on the discovery part, and computes the block length at that cut. A real reader may declare a cut that is not the best. That leaves more of a step inside a side, raises the residual autocorrelation, lengthens the blocks and lowers the effect of the pattern itself.
So the published block rows, and to a smaller degree the shift rows, are probably too high in both detection and false rate for readers whose declared cuts are less extreme. They were not rerun with other declared cuts.

Other series, standard level, shift and block from discovery. A slow trend (share rising from 0.5 to 0.8 over all units) is real structure, so survivors are not false alarms there. A step after the discovery part (at unit 240) is not visible to the reader.

| Series | Lag 0, shift | Lag 0, block | Lag 0.9, shift | Lag 0.9, block |
|---|---|---|---|---|
| Slow trend, survivors | 0.255 | 0.308 | 0.187 | 0.216 |
| Step at unit 240, survivors | 0.048 | 0.068 | 0.106 | 0.129 |

Net 2 as an independent redraw, shift and block, standard level: false survivors at 0.833, 0.9, 0.95 are 0.007 and 0.011, 0.017 and 0.019, 0.031 and 0.034. Detection at lag 0 is 0.232 and 0.471, and at 0.9 it is 0.084 and 0.082.

Which construction is primary. The block construction with a length computed from the discovery part was tested because it detects more. The rule fixed for the test was that it becomes primary only if it holds the ceiling at lags 0 to 0.95 and on the trend and step series. It does not. Its false rate at lag 0.95 is 0.180, above the ceiling of 0.135.
The circular shift stays primary. The block construction is the sensitivity reading. On the trend and step series the block construction has more survivors than the shift in every cell, and at lag 0.9 on the step series its rate is 0.129, close to the ceiling. The shift also exceeds the ceiling at lag 0.95 at the standard level (0.155).
That is why the stricter level exists.

Range shown. At the standard level the ceiling of 27 of 200 holds for the shift up to lag-1 autocorrelation 0.9 (worst 0.097, a stop by chance of about 0.03 per run). At 0.95 the standard level gives 0.155, which is not under the ceiling. The stricter rows apply the 99th level to every pack.
The rule as written applies it only to packs whose measured discovery lag-1 exceeds 0.9. The script row for the rule as written gives 0.069, 0.084 and 0.119 at true lags 0.833, 0.9 and 0.95, and an independent run gave 0.100, 0.068 and 0.120. At 0.95 the false rate is under the ceiling but a working program would still exceed 27 of 200 about one run in five.
The KA-6c pass rule applies up to 0.9. The 0.95 cell is reported as information.
The claim of separation from serial correlation is limited to 0.9. An independent run at 0.95 found 0.133 at the standard level, which is at the ceiling. The ceiling is not loosened.

Detection is weak. With shifted decoys Part 3 confirms about a third of a true change of 30 points when there is no serial correlation, and about a fifth when there is, and about a seventh under the stricter level. Part 3 is a weak test and a miss says little.

Floors of 180 for KA-4 and KA-5p, 168 for KA-3, 24 for the foil and 180, 113 and 102 for KA-6p, set in drafts before these simulations, are replaced by the floors above. KA-4 and KA-6p plants stay as above. Floors may be lowered, never raised, by an amendment made before any real-record statistic exists.

The ceiling of 27 of 200 is the smallest c such that P(X above c) is at most 0.005 for X binomial with 200 trials and probability 1/12. The script prints it. The mean is 16.7 and the standard deviation is 3.9.

### 7.3 The corpus oracle takes no record

The S19a oracle holds its count tables as constants and checks arithmetic consistency and file digests. It does not read the board, the ledger or the logs. The reported digests are constants. So the test that the oracle reports no pattern on a structureless history cannot be run as written, because there is no input channel for a history.
Its pillar functions accept alternative tables as arguments. KA-8 uses that. The result is reported as it comes, whether the oracle certifies the structureless table or not. This is reported next to Part 1 because it bears on what "certified" means for these tracks.

## 8. Part 5. The upgrade modules (S19d)

The modules were written to close defects found in the activity read, and their tests came from those same defects. The check uses inputs the authors did not choose.

### 8.1 Input kinds fixed now

There are 30 kinds, K01 to K30. Before running, the upgrade checker searches the authors' test file and the S19c fuzzer vectors ZB01 to ZB16 for each kind. A kind already present there is dropped and replaced from the reserve list, and the swap is logged. Kinds:

| Kind | Module | Input |
|---|---|---|
| K01 | strict JSON I/O | UTF-8 file with a byte order mark |
| K02 | strict JSON I/O | UTF-16 little-endian file with byte order mark |
| K03 | strict JSON I/O | NUL byte raw in a file, and a `\u0000` escape inside a string |
| K04 | strict JSON I/O | numbers `-0`, `0123`, `+1` |
| K05 | strict JSON I/O | trailing comma, a comment, single-quoted strings |
| K06 | strict JSON I/O | keys that look alike: a Cyrillic letter in `schema`, and NFC against NFD forms of one key |
| K07 | strict JSON I/O | integers at 2^2048 minus 1, 2^2048 and minus 2^2048, tokens of 620 and 621 digits with a minus sign |
| K08 | strict JSON I/O | nesting by objects only at depths 63, 64, 65, alternating list and object nesting, an object with 100,000 keys, a list of 200,000 integers |
| K09 | strict JSON I/O | files of 0 bytes, 1 byte, exactly the size cap and the cap plus 1 |
| K10 | strict JSON I/O | a FIFO, a directory, a device file, a hard link, a path with a trailing slash, a path with `..`, a path over 4,096 characters, a path with an embedded NUL |
| K11 | strict JSON I/O | a line-delimited file where one record holds a raw U+2028 or U+0085 inside a string, and a file whose last line has no newline |
| K12 | strict JSON I/O | digests in upper case, of 63 and 65 characters, with a trailing space or newline, and 64 Arabic-Indic digits |
| K13 | strict JSON I/O | the same object with different key order, different whitespace, `é` against raw `é`, and a double trailing newline |
| K14 | strict JSON I/O | a `Fraction`, a `Decimal`, an `IntEnum` member and an infinite float passed where an integer is required |
| K15 | strict JSON I/O | a string subclass that overrides equality and hash, used as a key |
| K16 | strict JSON I/O | a mapping whose keys are 1, True and 1.0, and one with bytes keys |
| K17 | router | two verifiers with equal load and equal capacity, and all queues empty |
| K18 | router | capacity of 2^64, queue depth above capacity, queue depth given as a boolean |
| K19 | router | wait exactly at the starvation cap, cap at its minimum, wait of 2^2048 |
| K20 | router | verifier names that differ only by case or by normalization form, names of 64 and 65 characters, a preferred name not in the list |
| K21 | router | verifiers given as a generator, a tuple of tuples, a dict, with extra keys, missing keys and mixed value types |
| K22 | router, dispatch | empty list of active veins, a source vein not in the list, hardened veins not in the list, duplicates, 10,000 veins |
| K23 | router, cadence | zero posts, more polling tasks than total tasks, a share denominator of 0, numerator above denominator |
| K24 | pre-push gate | sign-off lines in lower case, with a tab, with two spaces, with an emoji name, with an email without a dot, inside a quoted or indented block, inside a fenced block, on the subject line, `<>` empty |
| K25 | pre-push gate | a bundle with unknown keys, missing keys, the strings "true" and "false" and the integers 0 and 1 where booleans are expected, a dict subclass, keys differing by case |
| K26 | pre-push gate | home-folder paths in other forms: Windows style, URL-encoded, split over two lines, with a look-alike slash. Credential-like strings and near misses |
| K27 | pre-push gate | changed-file count and listed-file count both 100, and a listed count above the changed count |
| K28 | pre-push gate | thread pin given as the strings "1", " 1", "01", "1\n", as a boolean and as a huge integer |
| K29 | pre-push gate | review action in other case, with a trailing space, with an underscore, empty, and non-ASCII |
| K30 | pre-push gate | manifest paths as `./a` against `a`, `a//b`, differing only in case, with backslashes, with a trailing slash, with Unicode forms, and 100,000 entries |

Reserve kinds, used only as swaps: R1 a JSON text of only whitespace, R2 integers written with an exponent such as `1e3`, R3 an escaped surrogate pair that forms a valid character, R4 a verifier load of exactly 1, R5 a symlink to a symlink, R6 a path name that is a Unicode look-alike of a real folder.

### 8.2 What counts as a defect

Two adjudicators write, before running, the correct behavior for each kind from the module's own docstring and error codes. They work apart. A kind where they disagree is marked NOT_TESTABLE for that kind. A failure is any of:

- F1: a raw exception that is not the module's typed error
- F2: a hang over 10 s, or memory over 1 GiB
- F3: different output between the three isolated modes
- F4: accepting or rejecting against the adjudicated behavior
- F5: disagreement with a second parser written for this check, with no code shared with the corpus, on accept or reject

The result is k defects in n kinds. A kind is a sample of the input space. Zero defects in n kinds is reported "0 of n run, NOT_SHOWN", never PASS. Each defect is reported with a minimal input.

### 8.3 Mutation sweep

New mutation operators, none from the corpus tool:

- flip each comparison operator among less than, at most, greater than, at least, equal, not equal
- add 1 to and subtract 1 from each integer constant (this covers the caps 2048, 620, 64, 1800, 60, 100 and 1)
- swap `and` and `or`
- delete a `not`
- swap `is` and `is not`
- delete each `raise` statement
- negate each `if` condition
- replace each returned boolean by its opposite
- change each typed error code string

Rules:

- Generate every mutant the operators allow in the three S19d modules, up to a cap of 2,000. If more exist, sort the mutants by module name and then by the position of the changed character, and take `rnd.sample(list, 2000)` with the seed key of section 5.1 (run `MUT`, unit the module name, net `NA`, null `M`, draw 1).
- Run the authors' test file against each mutant in the three isolated modes with a 60 s limit each. A mutant is killed if the suite fails, exits non-zero or times out in any mode.
- Also run the K01 to K30 battery on each mutant the suite did not kill. A mutant is killed by the battery if any kind changes verdict compared with the unmutated module.
- Two reviewers, apart, list survivors that are equivalent to the original. The equivalent set is the intersection of their lists. Survivors outside it are live survivors.
- Report: killed by the suite, killed by suite plus battery, live survivors, equivalent. The kill rate is killed over (all mutants minus equivalent).

Reading of the result:

- Consistent with the report's 72 of 72 and 8 of 8: the suite kills at least 90 percent of non-equivalent mutants. The number 0.90 is fixed now. It is below the claimed 100 percent because the operators differ from the corpus tool and some equivalent mutants may escape the reviewers.
- Under-tested guards: any live survivor killed by the battery but not by the suite. These are listed.
- If the sweep stops early, the result is NOT_SHOWN with "k of n run".
- The same sweep on the S19a and S19b oracles is run as a second priority and is reported without a threshold.

## 9. Part 6. Leak ledger and order of work

### 9.1 Who may know what

| Role | May see | Must not see |
|---|---|---|
| Blind readers 1 and 2 | The discovery pack. Later, nothing else | The other reader's output, S19 reports, the analysis folder (`torus-knot-analysis/`), any post from 1016 onward, the members file, the ledger, results of any Part 1 or Part 2 run, the sealed part |
| Custodian | Everything, to build and seal the pack | Computes no statistic. Never talks to a reader |
| Synthetic builder | The report text, the record skeleton (row counts, times, authors, categories, rounds, family labels), term frequencies of discovery posts 1 to 800 | Outcomes of the real record, the sealed part, reader output. Marginals come from the report text |
| Program builder | Section 8 of the protocol, section 6.6, synthetic data | The sealed part, any reader output, real outcomes |
| Known-answer runner | The committed programs, synthetic data | The sealed part, reader output, real outcomes |
| Held-out runner | The committed held-out program, the sealed part by path, the program output | The content of `patterns.json` before running, the program source edits |
| Recompute authors A and B | Reports, `CLAIMS.md`, frozen sources, and under section 4.5 the transcripts and graph file by script, counts only | Corpus oracle source before their code hash is recorded. Reader output. Content of the transcripts and graph |
| Null runner | Part 2 design, real record after freeze | Reader pattern lists before Part 2 results are pinned. Transcript data. It writes the A48 code and never sees the transcripts |
| Comparer | Ledger, then the pattern lists | The held-out outcomes when running the matching program. Reader pattern lists before the recoverability table is committed |
| Upgrade checker and adjudicators | S19d code and tests | Reports' claims about kill counts before running |
| Mutation reviewers 1 and 2 | Survivors of the sweep and the module code, working apart | Each other's equivalence lists before both are filed |
| Advocate | Everything for the claim it rechecks | |
| Lead | All reports | Nothing is hidden from the lead, but the lead edits no result |

### 9.2 Seen before the freeze

The plan author, before writing this plan, looked at these facts of the record and computed nothing else on it.

- The field names, row count (1,126 posts in the clone), time range, post numbers contiguous, times non-decreasing, 13 posts with `kind` equal to brief.
- The SHA-256 of the first 1,018 lines of the board, once, to learn the digest rule. It equals the digest stated for the board prefix.
- Word searches on the board to find where the analysis is first named, and row counts of the ledger by time bin used only to size the split. The ledger is not in strict time order and 13 rows carry a date only.
- Which task numbers appear in board posts. Numbers up to 6709 appear in posts before post 1015 while the clone's coordinator folder ends at 5531.
- The reports, the oracle and audit scripts, the fuzzer report and the S19d module signatures.

No outcome table, rate, null or held-out statistic was computed. If any of this is later judged to taint a choice, the lead can rule it out. The choices that depend on it are the cut, the split and the use of the board digest rule.

### 9.3 Order of work

1. Freeze. Hash `PREREG.md`, `CLAIMS.md`, `README.md`, `BLIND_PULSE_PROTOCOL.md`, `ka_floor_sims.py` and `seed_keys_check.py` into `HASHES.txt`. Publish those six files and the hash file on a branch of a team repository as a Draft pull request whose description says "plan frozen, nothing computed".
The publication rule is fixed by the lead: the repository Foundation-0/aletheia-corpus (internal visibility), a draft pull request against `main` from a new branch `outside/pulse-check-prereg`, with the files in a folder `outside/pulse-check/`. The plan is not published until an independent checker has read it.
The head commit is quoted in the first line of the amendment file. Nothing on the real record is computed before this exists.
2. The program builder builds the held-out program and the matching program from the protocol, using synthetic data only. Both are hashed and the hashes committed. The builder never sees reader output or the sealed part.
3. The known-answer runner runs Part 4 with the committed programs. Results and seeds committed. A failure stops the plan. The KA-7 sessions are fresh contexts and are never reused as real readers.
4. Custodian builds the pack. Digests of the discovery pack and of the sealed pack are committed. The sealed part is held apart.
5. The blind pulse. Both readers work in isolation from each other. Each hands in `patterns.json` and `patterns.sha256`. Both hashes are committed before the sealed part is given to the held-out runner.
6. The held-out runner runs the committed program on the sealed part, passing each `patterns.json` by path unopened and checking its hash. Results committed.
7. In parallel with steps 5 and 6, with no information shared: Part 1 runs, Part 2 runs after Part 1 for the same row, Part 5.
8. The comparer reads the ledger, commits the recoverability table with menu translations, runs the matching program on the carried lists, then after the held-out test on the survivors, and builds the comparison.
9. Part 7 steelman on each claim that is not HOLDS. The advocate repeats it.
10. Final report.

Anything changed after step 1 goes in an amendment file with a time, a reason and the step it affects. An amendment made after a real-record statistic exists cannot change a threshold, a seed rule, a split or a net. A result that depends on such a change is labelled post hoc and is not counted as HOLDS.

### 9.4 Reported whatever the outcome

- the final status of every ledger row, including NOT_SHOWN or NOT_TESTABLE with its reason
- every p-value, draw count, seed key text, smallest attainable p-value, control value and margin
- all Part 4 outcomes, including a failure
- every pattern both blind readers carried, the scan counts, the held-out results of all of them, and the comparison table
- a statement that reader recovery of a ledger row happened inside a menu that is shaped like the claims, so it is a weaker test than free discovery
- the claims that ended not testable from this record, with the arithmetic, in a group counted apart from the claims that did not hold. The four groups are held, contradicted, tested and not shown, and not testable
- all Part 5 failures with minimal inputs, the swaps of input kinds, the mutation counts
- the code and data hashes of every run
- every amendment
- the counts the transcript and graph script produced, and nothing else from those sources

### 9.5 Compute estimates

| Step | Estimate |
|---|---|
| Part 1 corpus runs | about 20 script runs times 4 modes, minutes |
| Part 1 recomputation | seconds to minutes per row. Writing the code is the main cost |
| Part 2 | 17 claims times 3 nets times 2 nulls times 9,999 draws, about 1.0 million statistic evaluations on at most 280 units (the transcript-based A48 on thousands), under 20 minutes on one core |
| Part 4 | 200 replicates of about 16 scenarios, about 80 million evaluations for KA-6, 2 to 4 hours on one core, parallel in minutes on 8 cores. KA-7 is 6 reader sessions per reader |
| Part 3 readers (two) | each reads the discovery pack, which is about 2.3 million characters of board text plus the ledger, so a full read is about 0.8 million tokens. The protocol allows scripts and sets a cap of 1.5 million tokens or 8 hours |
| Part 3 held-out | 2 readers times 5 patterns times 2 nets times 2 nulls times 9,999 draws plus decoys, minutes |
| Part 5 mutation | at most 2,000 mutants times 3 modes times the suite time. If the suite takes 10 s, about 17 hours of one core in the worst case, about 2 hours on 8 cores |

## 10. Part 7. Steelman before any CONTRADICTED

The method's rule (Law 2b) asks for a search for a rescue before a claim is closed as false. Its seven transformation families are written for algebraic claims. They are not reused here, and this plan does not claim they are the same. For claims about a record the plan fixes seven rescue families of its own, R1 to R7, now.

| Family | Transformation | Variants, run label `ST` plus family number plus letter |
|---|---|---|
| R1 time | A different cut | a: cut 20 posts earlier. b: cut 20 posts later. c: cut by post number instead of clock time. d: rows at minute 07:56 counted as before |
| R2 population | A different set of units | a: undated rows placed by the board post that announces them. b: CORE rows only. c: non-core rows only |
| R3 metric | A different summary | a: odds ratio sign. b: median instead of mean. c: trimmed mean at 10 percent |
| R4 stratification | Adjust for the mix | a: category strata. b: round strata. c: both |
| R5 label | A different labelling rule | a: rule R-A. b: rule R-B. c: rater A. d: rater B |
| R6 scale | A different unit size | a: per 6-hour bin. b: per day |
| R7 order | A different ordering | a: by clock time. b: by file order. c: by audit number |

Each variant is run for the claim being steelmanned with its own run label, so keys never repeat.

Guards, written as for the method's own steps:

- G0: the claim as written must fail on its own terms. The failing numbers are shown.
- G1: the rescued form is not vacuous. It passes its nets and beats its nulls with 9,999 draws, and its smallest attainable p-value is within the capacity rule.
- G2: the transformation is fixed before the sealed part or any later data is read. It adds fewer free parameters than it removes constraints. Only the family members listed above are allowed. A rescue outside the list is post hoc.
- G3: a scope ledger states what changed between the claim and the rescued claim. Nothing is relabelled silently. The result is reported as "holds, narrowed", with the scope. It is never counted as HOLDS for the original claim.
- G4: a claim is closed as CONTRADICTED only if all seven families were tried, the same failure remains in each, and the advocate agrees.

The advocate is a second worker who rebuilds the evidence from scratch in the three isolated modes, reads the sources, and records one ruling: stands, stands narrowed, or falls.

## 11. Changes from the first draft and why

- Part 0: added the LABEL and DEF flags, and split mixed sentences, because many class a rows cannot be tested for equality until a rule exists.
- Part 1: added RULE_DEPENDENT, NOT_TESTABLE with reason and a clearance step. Added two independent rule writers so that a number that depends on a hidden rule is seen.
- Part 2: three nets instead of two so that the alphas can be 1/12 and the budget is exactly 1/4. Both nulls must reject, which is stricter than either alone. Added a capacity rule at alpha divided by 5. Replaced the time-structure null for A27 because the statistic has no time order. Treated "flat" with a pre-pinned equivalence rule.
- Part 3: the split is at post 800 with a gap of 24, and the later record is not used as a second held-out part, because 43 of the 108 board posts after the cutoff contain words of the analysis itself. The reader does not write held-out code. Task logs, transcripts and the members file are not in the pack.
- Part 4: the oracle cannot take a history, so the known answers test the new pipeline and the blind runner, and the oracle gets a different must-fail test.
- Part 5: independent mutation operators, a second parser, and two adjudicators. Zero defects is NOT_SHOWN.
- Part 6: added the list of what the plan author saw and a clearance list.
- Part 7: own rescue families R1 to R7 instead of the algebraic families.
- Revision history: the plan was revised after five independent checks. They changed the verdict list, the margins, the nulls, the decoys and the known-answer floors. Every change is listed in the amendment file at freeze.
- After the lead's rulings: the ledger now covers all four tracks (81 rows). Part 1 states what reproduces means for an oracle with typed-in tables (section 4.7). Part 2 fixes the 07:56 boundary rule now and reports the other rule as a sensitivity result.
Part 3 uses two blind readers with at most 5 patterns each, a fixed matching rule and an agreement statistic. Transcripts and the graph file are opened only by script in Part 1, counts only. The publication venue is fixed (section 9.3).

## 12. Amendments

None yet.
