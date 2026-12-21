# Claims under test

Status: frozen with the plan. Nothing in this file has been computed or judged.

This file lists what the four tracks state about the work record and about their own tools. The two content reports (S19a and S19b) come first. The fuzzer report (S19c) and the upgrade-module README (S19d) follow with their headline claims.
Each row says where the statement sits, what number or direction is claimed, which evidence class the report itself gives, which population it covers, and what kind of claim it is. It does not say whether a claim is right.

## How to read the table

Report names used below:

- S19a-R is `torus-knot-analysis/track-s19a-torus-activity-tomography/TORUS_ACTIVITY_REPORT.md`
- S19b-R is `torus-knot-analysis/track-s19b-torus-content-weaving/TORUS_CONTENT_REPORT.md`
- S19c-R is `torus-knot-analysis/track-s19c-zone-b-fuzzer/ZONE_B_FUZZER_REPORT.md`
- S19d-R is `torus-knot-analysis/track-s19d-aletheia-v21-magnetic-field-upgrades/README.md`

All four are in the repository Foundation-0/aletheia-corpus, open pull request 1, head `2c43037297e381f02c2f122cd4b497dae59ee47b`. The location column gives report file and line.

Evidence class given by the report:

- EEC means the report header says "exact+empirical-corpus" (S19a-R line 6).
- EX means the report header says "exact" (S19b-R line 5). S19c-R gives "exact+adversarial-corpus" and S19d-R gives "exact" in their headers, written EAC and EX.
- None means the sentence carries no class of its own and sits under the header class.

Claim class, one letter per row:

- a: a count or exact value that can be recomputed exactly from a named source
- b: a rate or contrast that needs a null before it means anything
- c: a causal, counterfactual or interpretive reading
- d: an engineering deliverable (code, module, specification, forecast of its use)

Where one sentence mixes classes it is split into separate rows.

Two flags in the Notes column matter for the plan:

- LABEL means the number depends on labels an analyst assigned by hand. Recomputing it needs two independent raters.
- DEF means the report does not give the rule that defines the number. Recomputing it needs a written rule fixed before comparison.

Local time on the board and in the audit ledger is UTC minus 6 hours. The report's cutoff 2026-11-22T19:22:59Z equals 2026-11-22 13:22:59 local.

## Part A: S19a (activity read)

| ID | Where | Claim as stated | Number or direction | Evidence class | Population | Class | Notes |
|---|---|---|---|---|---|---|---|
| A01 | S19a-R:32 | Board prefix frozen at seq 1 to 1018 | 1,018 messages, 2026-11-20 17:14:56 to 2026-11-22 13:22:59, digest `5f5f7a66...7e1d` | EEC | `swarm/board.jsonl` | a | Digest rule is stated only as "exact prefix" |
| A02 | S19a-R:33,77 | Audit ledger slice frozen before cutoff | 280 rows (278 nine-column rows through AUDIT-117 and 2 five-column rows), 261 by one verifier and 19 by the second, digest `21d02037...0b49` | EEC | `expedition/verification/AUDIT_LOG.md` | a | DEF: digest rule not stated. Ledger rows are not all in time order |
| A03 | S19a-R:34,127 | Coordinator task logs frozen | 108 logs up to task-5077, of which 51 external audit runs and 57 other runs, digest `39a49ca5...0c4d` | EEC | `tasks/task-*.log` | a | DEF: manifest rule given only as `<name>:<sha256>` lines |
| A04 | S19a-R:38-59 | Seventeen agent transcripts, per-agent step counts | Totals 44,040 steps, 11,856 planner turns, 10,863 tool-call turns, 23,199 tool calls, 17 per-agent digests | EEC | transcripts folder | a | DEF: "turn", "planner turn" and "tool-call turn" are not defined. The plan author did not open this source |
| A05 | S19a-R:42-59 | Board posts per agent add up to the board total | 285, 228, 17, 93, 87, 84, 80, 74, 62, 6, 2 and zeros, sum 1,018 | EEC | `swarm/board.jsonl` | a | Can be recomputed from the board alone |
| A06 | S19a-R:77-80 | Overall verdict split of the 280 rows | VERIFIED 196 (70.00%), PARTIAL/FRAGILE 83, FALSIFIED 1 | EEC | audit slice | a | DEF: verdict mapping rule not stated |
| A07 | S19a-R:82-93 | Verdict counts by category and by round | Category: CORE 197, PR 28, REVIEW 45, SPECIAL 10. Round: R1 182, R2 77, R3a 2, R3 13, R4 4, R5 2, with VERIFIED counts and exact rates | EEC | audit slice | a | DEF: category and round assignment rules not stated |
| A08 | S19a-R:98-99 | Convergence of the 117 core track IDs | 113 reach VERIFIED (43, 60, 6, 2, 2 on passes 1 to 5), 91.15% within two passes, mean 199/113 passes | EEC | audit slice | a | DEF: pass counting rule not stated |
| A09 | S19a-R:100,121,217 | One core track sat in a verifier queue with no ledger entry | 7,091 s (118.2 min) since post 925 | EEC | board and audit slice | a | Needs a rule for "queue start" |
| A10 | S19a-R:106-107 | Counts split at the freeze-rule time | Before 07:56: 187 rows, after: 93 rows, with per-class counts in the table | EEC | audit slice | a | DEF: boundary rule for rows at 07:56 and for undated rows |
| A11 | S19a-R:108 | Overall VERIFIED rate rose after the freeze rule | 63.64% to 82.80%, +19.16 percentage points | EEC | audit slice, 187 vs 93 rows | b | |
| A12 | S19a-R:109 | First-round VERIFIED rate rose after the freeze rule | 47.01% to 76.92%, +29.91 points | EEC | R1 rows, 117 vs 65 | b | |
| A13 | S19a-R:110,114 | Core-track VERIFIED rate stayed flat | 61.36% to 61.90%, +0.54 points | EEC | core rows, 176 vs 21 | b | "Flat" has no stated margin |
| A14 | S19a-R:111 | Non-core VERIFIED rate fell | 100.00% to 88.89%, -11.11 points | EEC | non-core rows, 11 vs 72 | b | |
| A15 | S19a-R:112 | Live mid-audit file changes went from one to none | 1 to 0 | EEC | audit slice and board | a | |
| A16 | S19a-R:104,114 | The freeze rule and a mix shift explain the pattern. Two opposing forces cancelled in core tracks | Non-core share 72/93 after vs 11/187 before | None | audit slice | c | The two shares are counts, the causal reading is the claim |
| A17 | S19a-R:119-121 | Three defects in the ledger itself | 0 pre-registered entries, 2 five-column rows, 1 unlogged queue-starved track | EEC | audit slice | a | |
| A18 | S19a-R:127 | Total verification runs | 336 = 280 + 5 + 51 | EEC | ledger and task logs | a | |
| A19 | S19a-R:131-144 | Per-family run table for 11 verifier families | Runs, completed, catches, passes, timeouts and CLI fails per family. External subtotal 51, 41, 18, 23, 5, 5 | EEC | task logs, ledger | a | LABEL: family assignment and the meaning of "completed" and "catch" |
| A20 | S19a-R:145-148 | East-Asia headless CLIs completed more runs than the other CLIs | 34/35 (97.14%) vs 7/16 (43.75%) completion. The catch-rate contrast is row A50 | EEC | 51 external runs | b | |
| A21 | S19a-R:148 | Share of external runs lost to harness failures | 10 of 51 (19.61%), 5 timeouts and 5 flag, workspace or TUI failures | EEC | 51 external runs | a | LABEL: failure type |
| A22 | S19a-R:152-163 | Eight failure signatures and which families found them | 5 of 8 found by one family only. No family covers more than 3 of 8 | EEC | hand-built table | a | LABEL: signature definitions and discoverer per incident |
| A23 | S19a-R:152,165 | Exclusive finds show the families are not redundant | Exclusive count 5 of 8 | None | same table | b | Needs the incident-level table |
| A24 | S19a-R:165 | Any single family alone would have leaked severe defects | Five named defects | None | counterfactual | c | |
| A25 | S19a-R:171-175 | Defect taxonomy size and split | 15 classes, 93 deduplicated incidents, 345 board citations, 57/93 zone-B and 36/93 hygiene | EEC | ledger, board, 51 task logs | a | LABEL and DEF: incident deduplication and citation matching rules |
| A26 | S19a-R:179-193 | Per-class incident and board-message counts | 15 rows, for example 14, 11, 10, 9, 8 incidents for ranks 1 to 5 | EEC | same | a | LABEL and DEF |
| A27 | S19a-R:174-175 | Defects concentrate in a few classes | Top five hold 52/93 (55.91%), 80% reached at rank 9 | None | the 15 classes | b | |
| A28 | S19a-R:201 | Tool-call batching across all agents | 4,816 serial and 6,047 batched turns, 55.67% batched, 2.136 calls per turn | EEC | transcripts | a | DEF: serial and batched not defined |
| A29 | S19a-R:202-204 | Per-agent batching and polling figures | Verifier 659/252 calls per turn and 70.30% batched. Monitor 187 planner turns per board post, 9.46% of all turns. Coordinator 665/1,369 serial turns and 32/108 polling tasks | EEC | transcripts, task logs | a | DEF as in A28. The task categories 51, 32, 13, 10, 2 are hand-assigned (LABEL) |
| A30 | S19a-R:203-204,217 | Three "process drag" findings | Monitor polling, coordinator polling, static role routing | None | A28 and A29 figures | c | |
| A31 | S19a-R:208-213 | Handoffs matched to resolutions | 230 matched (203 before the second verifier, 27 after), 4 pauses over 3 h, 199 active before | EEC | board | a | DEF: matching rule not stated |
| A32 | S19a-R:210-214 | Latency and queue statistics by era | Means 165017/203, 117940/199, 14455/27 s. Medians, p90, maxima 12,638, 3,867, 1,660 s. Max queue 7, 7, 4 | EEC | matched handoffs | a | DEF: queue depth and p90 rules not stated |
| A33 | S19a-R:215 | Mean latency fell after the second verifier | -9.67% | EEC | 199 vs 27 handoffs | b | |
| A34 | S19a-R:215 | Median latency fell | -12.38% | EEC | same | b | |
| A35 | S19a-R:215 | p90 latency fell slightly | -0.34% | EEC | same | b | |
| A36 | S19a-R:215,217 | Maximum latency fell | 3,867 s to 1,660 s (2.33x) | EEC | same | b | Maxima of samples of 199 and 27 |
| A37 | S19a-R:215,217 | Peak queue depth fell | 7 to 4 (-42.86%) | EEC | same | b | |
| A38 | S19a-R:217 | Adding the second verifier cut tail latency and queue depth. Static routing starved one track | Causal reading of A33 to A37 and A09 | None | board | c | |
| A39 | S19a-R:231-234 | Counterfactual rework table | 76, 22, 4 and 84 rework loops split into four mutually exclusive buckets (the fifth column, any Zone-B pre-flight impact, is the sum of the first two), for example 10 of 76 fully removable | EEC | 84 partial or falsified rows | a | LABEL: bucket assigned by hand reading |
| A40 | S19a-R:236-238 | Fuzzing would have removed named loops. 47/76 (61.84%) irreducible. 6 of 6 review rows caught by hooks | Counterfactual percentages | None | same | c | |
| A41 | S19a-R:19 | A contract broadcast at post 1011 fused separate anomalies and cut later rework | "Discrete reconnection" | None | board | c | |
| A42 | S19a-R:16-20 | The workflow is a continuous solenoidal field with Hodge decomposition and zero dropped defect sinks | Guiding picture, the report says it is not a PDE claim | None | none | c | No computed object is named |
| A43 | S19a-R:242-251 | Six live gaps in the unmodified `strict_io.py` at lines 53 to 118 | 6 gaps | EEC | `expedition/publish/aletheia-v2` copy | a | Can be tested by running the unmodified file |
| A44 | S19a-R:262 | Twelve attack vectors all blocked by the track's own oracle | 12 of 12 | EEC | S19a oracle | a | |
| A45 | S19a-R:240-270 | Five upgrades: strict certificate I/O, a pre-flight fuzz command, a pre-push hook, a dispatch wrapper, a dual-verifier router | Specifications and code | EEC | code | d | |
| A46 | S19a-R:267,270 | The wrapper removes the 19.61% failure rate. Event-driven polling reclaims 10 to 15% of turns | Forecasts | None | none | c | No derivation is given |
| A47 | S19a-R:10,280-302 | Gate results and file receipts | 98/98 and 17/17 kills, 9 of 9 tests, 4-mode parity digest `5223f581...`, file sizes and digests | EEC | S19a files | a | The mutation tool named is not installed on the check machine |
| A48 | S19a-R:202-203 | The verifier is the best core batcher and the monitor the worst | Verifier 2.615 calls per turn and 70.30% batched, monitor 1.520 calls per turn | EEC | transcripts, 11 core agents | b | DEF as A28. Needs transcripts under section 4.5 of the plan |
| A49 | S19a-R:231-234,238 | The removable share of rework loops rises with era | 13.16% (all core), 31.82% (modern era), 75% (latest wave, 3 of 4) | EEC | 76 core rework loops | b | LABEL as A39. The latest wave has 4 loops |
| A50 | S19a-R:145-148 | Catch rate among completed external runs is lower for East-Asia CLIs | 13/34 (38.24%) vs 5/7 (71.43%) | EEC | 41 completed external runs | b | Split from A20 |

## Part B: S19b (content read)

| ID | Where | Claim as stated | Number or direction | Evidence class | Population | Class | Notes |
|---|---|---|---|---|---|---|---|
| B01 | S19b-R:8 | The mined snapshot | Board seq 1 to "1033+", graph files, 22 research tracks, reports for rounds 3 to 10, five portal files, ledger | EX | several sources | a | No cutoff digest is given. The board end is open |
| B02 | S19b-R:8,143,167 | Size of the cross-pollination graph | 89 nodes and 141 edges (wave 2) with 7 edges at status `round2_ready`. 74 nodes and 116 edges (wave 3b) | EX | `expedition/symbiosis/cartography/cross_pollination_graph.json` | a | The plan author did not open this path |
| B03 | S19b-R:8 | Number of research tracks | 22: s1 to s18, s4b, s15b, s15c, s15d | EX | track folders | a | |
| B04 | S19b-R:14,18-21,167 | The four seams had no edge in the graph before, offered as evidence they are new | 0 edges for each of SEAM-1 to SEAM-4 | EX | graph | b | Needs a null for how often an unrelated bridge also has no edge |
| B05 | S19b-R:28-51 | SEAM-1 rank-one update and inertia law, six certified instances | Table values for h, delta, gamma and inertia, and shifts 2/3 and 0 | EX | mathematics, not the record | a | Exact rational recomputation |
| B06 | S19b-R:55-74 | SEAM-2 rounding envelope | 8 golden rationals, 503/1000 overshoot, 5-hop sums, LP loss 9/4 below n, K-stage ratios 1, 8, 64, 512 | EX | mathematics | a | Some items cite external repositories not present offline |
| B07 | S19b-R:78-97 | SEAM-3 cycle space and Farkas grounding, six networks | Betti numbers, flows, powers, witnesses | EX | mathematics | a | |
| B08 | S19b-R:101-120 | SEAM-4 character, code, lattice and Bareiss chain | 17 of 17 shells, ball counts 1, 961, 355201, 61898881, 4920068161, 240 roots, determinants 128, 16, 1, speedup 1830/1249, caps 3/8 and 391/128 | EX | mathematics | a | |
| B09 | S19b-R:126-133 | Volkersen transfer matrix profile and the spectral-radius counterexample | Profile 11/28, 3/28, 3/28, 11/28. Peak 203541903/8388608 | EX | mathematics | a | |
| B10 | S19b-R:22-24,71-74,95-96 | Three tempting bridges are refuted by minimal exact witnesses | F1, F2, F3 witnesses | EX | mathematics | a | |
| B11 | S19b-R:139-160 | Tally of the missed-portal ledger | 18 entries, 15 live, 2 closed, 1 blocked. Tiers 4 at N0, 13 at N1, 1 at N2 | EX | the 18-row table | a | |
| B12 | S19b-R:143-160 | Each entry's origin references support its stated gap | 18 entries, each with board numbers, audit ids or file names | EX | board, ledger, files | a | LABEL: whether the cited text supports the gap. Several entries describe live external repositories, which cannot be checked offline |
| B13 | S19b-R:139 | The 15 live entries are leads nobody followed | 15 of 18 "awaiting" | None | board after the entry dates | b | Needs a base rate for how often listed topics get follow-up |
| B14 | S19b-R:6,164-167 | Novelty: four bridges are new at tier N1, the rest is classical at N0 | N1 and N0 labels | None | prior art | c | Mechanism-first prior-art search is not shown in the report |
| B15 | S19b-R:7 | A summed field with zero divergence couples all veins and one repository is a peer among equals | Guiding picture | None | none | c | |
| B16 | S19b-R:167,174-189 | Deliverable certifier and ledger, receipts | 105/105 and 10/10 kills, file sizes and digests, certificate digests | EX | S19b files | d | The mutation tool is not installed on the check machine |

## Part C: S19c (fuzzer)

| ID | Where | Claim as stated | Number or direction | Evidence class | Population | Class | Notes |
|---|---|---|---|---|---|---|---|
| C01 | S19c-R:16-17,29 | The fuzzer codifies 16 recurring attack vectors and fires a fixed number of probes | 16 vectors ZB01 to ZB16, 23 command-line probes, 18 in-memory probes | EAC | `zone_b_fuzzer.py` | a | Count by running the tool and listing its probes |
| C02 | S19c-R:23,56-57 | The reference checkers reject every probe cleanly | 23 of 23 and 18 of 18 REJECTED_CLEAN, 0 bypasses, 0 crashes | EAC | built-in reference checkers | a | |
| C03 | S19c-R:23,58-64 | Seven deliberately weak foils are each caught by the named vector | 7 foils, each with a named verdict (CRASH, BYPASS or BASELINE_FAILED) | EAC | the fuzzer's own foils | a | |
| C04 | S19c-R:85-92 | Live read-only run against six independent checkers | Three give 23 of 23 clean. Three give 19 clean and 4 bypasses, on ZB10 and ZB14 | EAC | six checkers in other repositories | a | Targets are in other repositories, so offline status is likely NOT_TESTABLE |
| C05 | S19c-R:111-112,123-125 | Four-mode parity, 13 tests, stored certificate reproduced bit for bit | 13 of 13 tests with 0 skipped, standard output equal to certificate digest `d9e6aaf3...` | EAC | S19c files | a | |
| C06 | S19c-R:113-115 | Mutation and operator-swap kills | 69 of 69 and 30 of 30 killed, 0 survived | EAC | `zone_b_fuzzer.py` | a | The mutation tool named is not installed on the check machine |
| C07 | S19c-R:117-125 | Static and safety gate result and file receipts | 4 files scanned, 2 of 2 R4 scripts, sizes 49,621, 46,333 and 2,223 bytes, three digests | EAC | S19c files | a | |
| C08 | S19c-R:12-23,100-101 | The fuzzer as a reusable module, with proposed command and test-gate integration | Specification and code | EAC | code | d | |

## Part D: S19d (upgrade modules)

| ID | Where | Claim as stated | Number or direction | Evidence class | Population | Class | Notes |
|---|---|---|---|---|---|---|---|
| D01 | S19d-R:8,74 | Live mutation kills across the three modules | 72 of 72 (56, 8 and 8), 0 survived | EX | three modules | a | The mutation tool is not installed on the check machine |
| D02 | S19d-R:8,74 | Exhaustive and/or swap sweep | 8 of 8 (5, 1 and 2) killed | EX | three modules | a | |
| D03 | S19d-R:8,69-72 | Four-mode parity of self-test output and 5 of 5 tests | Three self-test output digests (one per module, identical in all four modes) and 5 of 5 tests in all modes | EX | S19d files | a | |
| D04 | S19d-R:75 | Static and safety gate result | 5 files scanned, 4 of 4 R4 scripts, 0 findings | EX | S19d files | a | |
| D05 | S19d-R:69-72 | File receipts | Lines 420, 277, 238, 602 and bytes 17,497, 11,188, 10,742, 29,065, with digests | EX | S19d files | a | |
| D06 | S19d-R:12-50 | The modules close the named defect classes and the six gaps in the unmodified module | Closure of DEF-01, 02, 03, 08, 09, 10, 12, 13, 14, 15 | None | the modules | c | Tested by Part 5 on inputs the authors did not use |
| D07 | S19d-R:12-50 | Three drop-in modules: strict certificate I/O, a starvation-capped router, a pre-push gate | Code | EX | code | d | |

## Count by class

The counts below are of the rows above and were made by counting table rows, nothing else.

| Class | S19a | S19b | S19c | S19d | Total |
|---|---|---|---|---|---|
| a | 26 | 11 | 7 | 5 | 49 |
| b | 15 | 2 | 0 | 0 | 17 |
| c | 8 | 2 | 0 | 1 | 11 |
| d | 1 | 1 | 1 | 1 | 4 |
| Total | 50 | 16 | 8 | 7 | 81 |

Rows needing a rater (LABEL): A19, A21, A22, A25, A26, A29, A39, A49, B12.

Rows needing a written rule (DEF): A02, A03, A04, A06, A07, A08, A10, A25, A26, A28, A29, A31, A32, A48.

Rows whose source the plan author did not open: A04, A28, A29 and A48 (transcripts), B02 and B04 (graph file). Part 1 may open them by script under the rule in section 4.5 of the plan, and only counts leave the script. Row A05 can be recomputed from the board alone.
