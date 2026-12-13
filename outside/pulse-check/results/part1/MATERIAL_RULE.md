> Status note added at packaging. The lead has ruled on the question this page leaves open. Row A28 is recorded as RULE_DEPENDENT: one author reaches the report's value over all 17 agents, and the other could not test the total under its stricter handling. Both handlings are reported. The table below says PENDING because the join worker wrote it before the ruling.
Row A48 follows the same ruling and is now RULE_DEPENDENT. The text below is otherwise unchanged.

# Biomedical and oncology material: what each author did

The plan (PREREG 4.5) says biomedical or oncology material is not opened and the script stops and reports the path only if a file turns out to be such material. It gives no threshold. I did not open any transcript by hand (see the last paragraph for the one script run). Everything here is from the authors' logs, code and count outputs. The lead rules.

## Author A

- Pattern: case-insensitive match of `oncolog|tumou?r|carcinoma|chemotherap|biomedical|clinical trial|cancer` over lines of each agent's `transcript.jsonl` (script `ra_bio_count.py`).
- First probe: the pattern matched eight transcript files, 1 to 11 matching lines each out of 4,300 to 7,200 lines. None in the graph file. A's logs do not name the eight files and I did not rerun the script to find out.
- Threshold: written after seeing those counts (Addendum 1 in DEFINITIONS_A.md and RUNLOG_A.md item 6): a file counts as such material only if at least 50 lines or at least 2 percent of its lines match. No file reached it. A treated the eight files as incidental and counted all 17 agents, including peer-weaver.
- What A printed: pattern-match counts only. No text.
- A states that if the lead rules any hit means stop, the A04, A28, A29 and A48 counts for those eight agents must be dropped.
- Timing: the stop rule in `ra_trans_probe.py` was edited after the batch-1 hash, after the first probe had already opened the files (A lists this as its own slip).

## Author B

- Pattern: strong terms (cancer, tumour, oncology, carcinoma, chemotherapy, TCGA, glioma, melanoma, leukaemia, lymphoma and similar) counted per file and expressed per MB.
- Threshold: 3 hits per MB in any file of an agent, applied per agent, set after seeing the per-file counts. Only peer-weaver reached it (about 5 to 6 per MB in one file. The other agents sit at 1.5 or below). B withheld peer-weaver's whole transcript folder (path only: `corpus/transcripts/peer-weaver`), opened the other 16 agents.
- Slip recorded by B: the first version of its probe used a looser keyword stop per file with a different pattern, and read peer-weaver's compact file for structure counts before the per-agent rule existed. B says nothing from it was printed and its output was overwritten.
- What B printed: counts only (field names, label counts, per-file keyword counts).

## What each handling does to each row

| Row | Handling A (count all 17) | Handling B (withhold peer-weaver) | Joiner status |
|---|---|---|---|
| A04 | MISMATCH: totals planner, tool-call turns, calls equal. Steps 44,041 vs 44,040 (coordinator 5,092 vs 5,091). Peer-weaver counts equal to typed, its digest differs and is in the scrub receipt (NOT_TESTABLE) | MISMATCH unchanged (coordinator, not peer-weaver). Totals cannot be completed. 16 agents equal to typed values except the coordinator | MISMATCH under both handlings |
| A28 | REPRODUCED by A: 4,816 / 6,047 / 55.67% / 2.1356 from 17 agents | NOT_TESTABLE: totals need peer-weaver. B's 16-agent per-agent values equal the typed values and its sum equals typed total minus typed peer-weaver | PENDING_MATERIAL_RULING |
| A29 | verifier, monitor (187 per post and 9.46%), coordinator 665/1,369 all reproduce. Polling and categories are hand labels | 9.46% not computable (needs total planner turns including peer-weaver). The rest reproduce | RETURN_TO_AUTHOR_FOR_DEFINITION under both (the label counts decide it) |
| A48 | verifier best and monitor worst by calls per turn among 11 core agents. Null code absent | same ordering among 10 core agents. Null code absent | NOT_TESTABLE under both |

So the ruling matters for one row's status (A28) and for whether the A04 total and the A29 9.46% figure can be recomputed at all. It does not change the A04 mismatch or the A29 and A48 statuses.

Other points. B's handling changes the sample (16 of 17 agents) without any evidence the withheld file is more than the terms found. A's handling opened files B treated as too dense. Neither threshold was fixed before seeing counts. Both authors opened peer-weaver's compact file at least once in a probe before the rule was in force. Counts, not text, left the scripts in both cases.
The joiner did not open any transcript by hand and did not rerun either bio scan. The one transcript access was running author B's two existing scripts `tx_variant_B.py` and `tx_variant2_B.py` on the coordinator file (not a bio-flagged agent), which print counts, a digest prefix, a step index and one status label. The other digest comparison used the authors' count output files only.
