# RUNLOG_B (author B, plan section 4)

All run in the sandbox of section 4.1 through `sb_B.sh` (network denied, writes only inside this folder, `python3.12 -I -B`, `nice -n 10`, at most 3 processes). Network denial proved once: `./sb_B.sh netcheck_B.py` printed `outbound denied: PermissionError [Errno 1] Operation not permitted`. No `rm`, no `sed -i`, nothing written outside this folder, no use of the system temp folder.

## Setup
- `cp -R` of the record into `corpus/`; `git rev-parse HEAD` = 2c43037297e381f02c2f122cd4b497dae59ee47b; `shasum -a 256 -c SHA256SUMS`: 2436 lines, all `OK`.
- Read before any code: PREREG.md, CLAIMS.md, README.md, AMENDMENTS.md, the S19a and S19b report text. Looked at data formats only (board field names, ledger table layout, first lines of the 108 task logs). The first lines of the task logs showed which CLI each log came from, so the family markers in my rule were written after I had seen those headers (not after any count was compared).
- Order: DEFINITIONS_B.md and code hashed at the first block of HASHES_B.txt, before any file under `torus-knot-analysis/` other than the two report .md files was opened.

## Runs, in order
1. `part1_B.py corpus` (v1). A01, A05, A03, family counts came out equal at once. The ledger tables were wrong (see mistakes 1 and 2). Output kept as `out_part1_B_v1_buggy_parse.json`.
2. `DEFINITIONS_B_addendum.md` written after the first comparison (cell split fix, Sel-P2, Sel-R post hoc), `part1_B_v2.py` hashed. `out_part1_B_v2.json`.
3. `tables_B.py corpus`, `math_free_B.py` (B06, B08 without the oracle): both ran before the oracle was opened.
4. Oracle and audit source opened after the hash block: S19a oracle typed tables (for the plan 4.7 comparison), S19b oracle instance definitions (graphs, matrices, parameters) for `math_inst_B.py`, `publish/aletheia-v2/aletheia/strict_io.py` for A43.
5. `math_inst_B.py`, `probe_A43_B.py`, `probe_A44_B.py`.
6. Section 4.5 scripts: `tx_probe_B.py` (key and label counts), `tx_bio_scan_B.py` (keyword counts per file, counts only), `tx_count_B.py`, `tx_variant_B.py`, `tx_variant2_B.py`, `graph_probe_B.py`, `graph_count_B.py`. Only counts and digests were printed.
7. `parity_B.sh` over part1_B_v2, tables_B, math_free_B, math_inst_B, graph_count_B, tx_count_B, probe_A43_B in `-I -B`, `-I -O -B`, `-I -B -W error`: identical output hash in all three for every script (in `parity/`). `probe_A44_B.py` the same (hash bfd201023246b5fe in all three).
8. `results_B.py` builds `RESULTS_B.tsv` (81 rows) and `TYPED_RECOUNT_B.tsv` (71 typed-table entries, plan 4.7).

## Results in one place
Statuses proposed (my side only): REPRODUCED 17, RULE_DEPENDENT 8, MISMATCH 14, NOT_TESTABLE 6, RETURN_TO_AUTHOR_FOR_DEFINITION 8, class c 10, class d 4, outside my role 14. The two latency and queue claims (A31-A37) are mismatches under the pinned M-A and M-B rules and the sign of A33-A35 and A37 is opposite under them; that is Part 1 only and the Part 7 steelman has not been run.

Findings worth reading first:
- The report's 280-row ledger slice reproduces exactly (digest 21d02037..0b49) only for the set "clock rows <= 13:22 plus AUDIT-117 (stamped 13:23) plus the two five-column rows by the board post that first names them", rows only, file order, LF after each line. AUDIT-117 carries a minute stamp (13:23) after the stated cutoff 13:22:59.
- Verdict rule R-B reproduces 196/83/1 and the four categories. R-A does not (143 VERIFIED).
- 187/93 and the Erlang table reproduce only with strictly-earlier boundary and undated rows placed by their announcing post. Under "not later" it is 188/92.
- Round buckets do not reproduce: first-round 180 vs 182 (103 vs 105 VERIFIED), R3 15 vs 13. Two verified rows after 07:56 sit in R3 under my token rule and in R1 in the report. A12's after side is 48/63 not 50/65.
- Handoff matching under the pinned rules does not reproduce the report: 213/214 matched of 230 handoffs; post-v2 9/10 matched not 27; max queue 15 and 18 not 7 and 4.
- Coordinator transcript: 5,092 steps and a different digest under the plan rule; dropping the last step (status RUNNING) gives 5,091 and the report's digest. (Found by a search over dropped lines: post hoc.) The other 15 opened agents equal in every count and digest.
- peer-weaver withheld (see judgement 1). Its path only: corpus/transcripts/peer-weaver. The sum of my 16 agents equals the typed totals minus the typed peer-weaver values for planner turns, tool-call turns, calls, serial and batched; steps are one higher (the coordinator line).
- B02: the graph file in the pinned tree has 74 nodes, 116 edges, 7 edges at `round2_ready`. The 89/141 wave-2 pair is not in this tree.
- Run-label raters R1 and R2 do not reproduce the family table; R2 reaches 41 completed and 10 harness failures in total, with a 6/4 split instead of 5/5.

## Judgements I made (the lead may overrule)
1. Oncology stop rule (plan 4.5 gives no threshold). I counted strong-term hits (cancer, tumour, oncology, carcinoma, chemotherapy, TCGA, glioma, melanoma, leukaemia, lymphoma and similar) per MB in every transcript file and set the stop at 3 per MB in any file of an agent, applied per agent. Only peer-weaver reached it (about 5 to 6 per MB in one file; the others sit at 1.5 or below). I set the number after seeing the per-file counts (counts only were printed). The effect is only to withhold.
2. Counts-only printing. The probe printed field names (up to depth 3), counts of tool names and of the small label sets (`type`, `source`, `status`, tool names). No text value was printed. The graph script printed counts of node kinds (kind labels) and edge status values.
3. Sel-R is post hoc and labelled; so are the "drop last RUNNING step" variant for the coordinator and the second-pass A19 internal split.
4. Name matching for B04 (substring on node id or any string field) is mine; the plan fixes names, not edge matching.

## My own mistakes
1. `part1_B.py` split ledger rows on every unescaped pipe. 17 rows hold pipes inside backticks or math, so their verdict cell was wrong. Found when the first VERIFIED total (184 under R-B) did not look like a verdict problem but the "other" bucket was 16. Fixed in v2 (addendum A1).
2. My first row selection Sel-T used the first `#NNN` in the Target cell for date-only rows. For two rows that is an earlier post, not the announcing one. Added Sel-P2 and Sel-R after the comparison (addendum A2); Sel-T/F/C stay in the tables.
3. Transcript probe, first version: loose keyword stop applied per file and with a different pattern, so the compact file of peer-weaver was read for structure counts before the per-agent rule was added. Nothing from it was printed (its output file was overwritten by the later run, which skips the agent). The per-agent rule is in the final scripts.
4. A44, first probe of V07 treated a valid JSON `{"a": true, "b": 1}` as an attack, so 11 of 12 showed. A valid boolean is not an attack. Moved to the controls, rerun: 12 of 12.
5. `DEFINITIONS_B.md` wording for A15 and for the PF-A rule is clumsy. Not changed after hashing; the code is the definition.
6. `results_B.py` first runs failed on two format-string slips. No data impact.
7. `DEFINITIONS_B.md` says the family rule had `task-4922` excluded by name; the code does the same. The one log that matches no marker and is not 4922 is task-2981 (first line `[mcp-sdk]`), left out as not external; the report counts 5 claude runs and mine are the same 5.

## What the plan leaves ambiguous (for the lead)
- 5.2 says P2 leaves out AUDIT-117 if stamped after 13:22; the report's own slice includes it. The plan's "report's set" is not given.
- 4.5 has no number for "turns out to hold oncology material".
- 4.4 pass rules for A08 (what counts as a pass) and for p90 and median are not given; I kept both p90 variants.
- The plan does not define "an edge for a seam" (B04) beyond the names.
- Rows A49, A39, A22, A25, A26, B12 need hand labels with no rule in the report; I returned them.

## Not done
- A48 null code from the other role: not available, row left open (point estimates only).
- A47, B16, C and D rows: plan 4.3 (author A) or Part 5.
- Mutation kill counts: tool absent (author A's row).
