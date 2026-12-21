"""Author B: build RESULTS_B.tsv and TYPED_RECOUNT_B.tsv from the output files of the other scripts.
Run: python3 -I -B results_B.py <work_dir>   (reads out_*.json, writes the two tsv files; stdlib only)
Only counts and digests from transcripts and the graph are used here."""
import json
import os
import sys

W = sys.argv[1]
def J(n):
    return json.load(open(os.path.join(W, n), encoding="utf-8"))
P1 = J("out_part1_B_v2.json")
TB = J("out_tables_B.json")
MF = J("out_math_free_B.json")
MI = J("out_math_inst_B.json")
TX = J("tx_count_out_B.json")
A43 = J("out_A43_B.json")
A44 = J("out_A44_B_IB.json")
GR = json.load(open(os.path.join(W, "parity", "graph_count_B__IB.out"), encoding="utf-8"))
L = []
def row(i, claimed, got, rule, status, why):
    L.append("\t".join([i, claimed, got, rule, status, why]))

SR = "Sel-R(posthoc)"
key = SR + "|strict|undated=P2"
A10 = P1["ledger_A10_A11_A14"]
Dst = A10[key]["R-B"]
Dnl = A10[SR + "|notlater|undated=P2"]["R-B"]
Ddr = A10[SR + "|strict|undated=drop"]["R-B"]
cat = P1["ledger_A02_A06_A07"][SR]
rb = cat["R-B"]
ra = cat["R-A"]
HA, HB = P1["handoff_rule_A"], P1["handoff_rule_B"]
def hs(H):
    pre, post = H["pre_v2"], H["post_v2"]
    return "matched=%d pre=%d post=%d; pre-all mean=%s median=%s p90nr=%s max=%d; pre<=7200 n=%d mean=%s max=%d; post n=%d mean=%s median=%s max=%d; max depth pre=%d post=%d; gaps>10800 pre=%d" % (
        H["matched_total"], pre["matched"], post["matched"], pre["stats_all"]["mean"], pre["stats_all"]["median"], pre["stats_all"]["p90_nearest_rank"], pre["stats_all"]["max"],
        pre["active_le_7200"]["n"], pre["active_le_7200"]["stats"]["mean"], pre["active_le_7200"]["stats"]["max"],
        post["matched"], post["stats_all"]["mean"], post["stats_all"]["median"], post["stats_all"]["max"], pre["max_depth_all"], post["max_depth_all"], pre["pauses_gt_10800"])

row("A01", "1018 posts, digest 5f5f7a66..7e1d", "digest=%s count=%d first=%s last=%s" % (P1["A01_digest_first1018_lf"], P1["A01_count"], P1["A01_first_time"], P1["A01_time_at_1018"]), "plan 4.2 fixed rule", "REPRODUCED", "exact digest and times equal")
row("A02", "280 rows (278+2), 261/19, digest 21d02037..0b49", "Sel-R+C2 digest equals; Sel-R n=280, 19 verifier-2 by Author cell; pre-registered sets Sel-T/F/C/P2 give n=280/260/280/279 and no digest match", "6 candidate digest rules x 5 row sets; set Sel-R (POST HOC, addendum A2) with rule C2 (rows only, file order, LF each)", "REPRODUCED", "digest match under one set/rule pair; the set rule was found after the first comparison, but a 256-bit match is not chance")
row("A03", "108 logs, 51 external + 57 other, digest 39a49ca5..0c4d", "digest numeric sort with .log names equals; string sort %s...; no-.log forms differ; external=%d other=%d" % (P1["A03_digest_with_log_string"][:12], P1["external_runs_count"], P1["tasklogs_count"] - P1["external_runs_count"]), "plan 4.2 two sort rules, two name forms", "REPRODUCED", "numeric sort with file names; scrub receipt touches tasks/task-2592.log but digest still equals")
ag = TX["agents"]
def tt(a, k):
    return ag[a]["transcript.jsonl"][k]
row("A04", "17 transcripts, totals 44,040/11,856/10,863/23,199, 17 digests", "15 of 16 opened agents equal on steps, planner turns, tool-call turns, calls and digest prefix; coordinator steps=%d (claimed 5,091) digest differs (equals if the last step, status RUNNING, is dropped: post hoc); peer-weaver NOT opened (oncology density rule)" % tt("coordinator", "steps"), "step=line with created_at<=cutoff; plan 4.2/4.5", "RULE_DEPENDENT", "coordinator off by one line under the plan rule; totals need peer-weaver which the stop rule withheld (path only: corpus/transcripts/peer-weaver)")
row("A05", "per-agent posts sum 1018", "; ".join("%s=%d" % (kv[0], kv[1]) for kv in P1["A05_counts_1018"]) + "; sum=%d" % P1["A05_sum"], "count of agent field", "REPRODUCED", "all counts equal")
row("A06", "VERIFIED 196 (70.00%), PF 83, FALSIFIED 1", "R-B: %d/%d/%d; R-A: %d/%d/%d (set Sel-R, n=280)" % (rb["overall"]["VERIFIED"], rb["overall"]["PF"], rb["overall"]["FALSIFIED"], ra["overall"]["VERIFIED"], ra["overall"]["PF"], ra["overall"]["FALSIFIED"]), "R-B vs R-A, set Sel-R", "RULE_DEPENDENT", "only R-B reaches the report; R-A gives 143 VERIFIED")
c4 = rb["category4"]
row("A07", "Cat CORE 197 (121/75/1), PR 28 (27/1/0), REVIEW 45 (39/6/0), SPECIAL 10 (9/1/0); R1 182 (105/76/1), R2 77 (74/3/0), R3a 2, R3 13 (12/1), R4 4 (3/1), R5 2", "categories under R-B equal: " + "; ".join("%s %d (%d/%d/%d)" % (k, v["n"], v["VERIFIED"], v["PF"], v["FALSIFIED"]) for k, v in c4.items()) + "; rounds Rnd-A: " + "; ".join("%s %d (%d/%d/%d)" % (k, v["n"], v["VERIFIED"], v["PF"], v["FALSIFIED"]) for k, v in rb["rounds_Rnd-A"].items()) + "; Rnd-B R1 %d R2 %d R3 %d R4 %d" % tuple(rb["rounds_Rnd-B"][r]["n"] for r in ("R1", "R2", "R3", "R4")), "R-B, plan 5.2 round token, two round variants", "MISMATCH", "category part reproduces; round split does not: R1 180 vs 182 (103 vs 105 VERIFIED) and R3 15 vs 13 (14 vs 12) under Rnd-A; Rnd-B differs too; R2, R3a, R4, R5 equal under Rnd-A")
a08 = P1["ledger_A08"]
k08 = SR + "|ids=all|order=file|R-B"
row("A08", "113 reach VERIFIED (43,60,6,2,2), 91.15% in two, mean 199/113", "verified ids=%d (never: %s); pass-seq dist %s mean %s; pass-round dist %s mean %s; ids=first variant verified=%d" % (a08[k08]["verified_ids"], a08[k08]["never"], a08[k08]["pass_seq_dist"], a08[k08]["mean_seq"], a08[k08]["pass_round_dist"], a08[k08]["mean_round"], a08[SR + "|ids=first|order=file|R-B"]["verified_ids"]), "pass = position or round of first VERIFIED row, ids all vs first, file vs time order", "MISMATCH", "113 and the four never-verified ids (001,003,114,116) match; the pass distribution does not under either pass rule")
row("A09", "7,091 s since post 925", "post 925 time=%s; seconds 925->1018 (cutoff) = %d; handoff to @verifier key AUDIT-114 at #925 resolved by M-A/M-B at #936 after 681 s; AUDIT-114 has no ledger row (A17)" % (P1["A09_post925_time"], P1["A09_secs_925_to_1018"]), "queue start #925, end = frozen prefix end, resolution = ledger row", "RULE_DEPENDENT", "7091 equals the time from #925 to #1018; under pinned M-A/M-B the handoff counts as resolved in 681 s")
row("A10", "before 187, after 93 (07:56)", "strict+undated by P2: %d/%d; strict+drop: %d/%d; not-later+P2: %d/%d" % (A10[key]["before"], A10[key]["after"], A10[SR + "|strict|undated=drop"]["before"], A10[SR + "|strict|undated=drop"]["after"], A10[SR + "|notlater|undated=P2"]["before"], A10[SR + "|notlater|undated=P2"]["after"]), "set Sel-R, boundary strict vs not-later, undated dropped vs P2", "RULE_DEPENDENT", "187/93 only with strictly-earlier and undated rows placed by their announcing post (P2); the report's own rule is strict + placed")
def dd(D, k):
    return "%s -> %s (%s) delta %s" % (D[k + "_before"]["rate"] if k + "_before" in D else "", "", "", "")
row("A11", "63.64% -> 82.80%, +19.16 pp", "strict+P2: %s (%s%%) -> %s (%s%%), %s pp; not-later+P2: %s%% -> %s%%, %s pp; strict+drop %s pp" % (Dst["overall_before"]["rate"], Dst["overall_before"]["pct"], Dst["overall_after"]["rate"], Dst["overall_after"]["pct"], Dst["overall_delta"]["pp"], Dnl["overall_before"]["pct"], Dnl["overall_after"]["pct"], Dnl["overall_delta"]["pp"], Ddr["overall_delta"]["pp"]), "R-B, Sel-R, strict, undated P2", "RULE_DEPENDENT", "equal under the rule that also gives 187/93")
row("A12", "47.01% -> 76.92%, +29.91 pp (117 vs 65 rows)", "R1(Rnd-A or B): %s (%s%%) before (n=%d); %s (%s%%) after (n=%d), %s pp" % (Dst["R1_A_before"]["rate"], Dst["R1_A_before"]["pct"], Dst["R1_A_before"]["n"], Dst["R1_A_after"]["rate"], Dst["R1_A_after"]["pct"], Dst["R1_A_after"]["n"], Dst["R1_A_delta"]["pp"]), "R-B, Sel-R, strict, P2, round variants A and B (equal for R1)", "MISMATCH", "before equals (55/117); after is 48/63 not 50/65 (the same two-row round-token difference as A07)")
row("A13", "61.36% -> 61.90%, +0.54 pp (176 vs 21)", "%s -> %s, %s pp, exact %s" % (Dst["core_before"]["rate"], Dst["core_after"]["rate"], Dst["core_delta"]["pp"], Dst["core_delta"]["exact"]), "same rule", "RULE_DEPENDENT", "equal under the rule that gives 187/93; 'flat' has no stated margin")
row("A14", "100.00% -> 88.89%, -11.11 pp (11 vs 72)", "%s -> %s (n=%d), %s pp" % (Dst["noncore_before"]["rate"], Dst["noncore_after"]["rate"], Dst["noncore_after"]["n"], Dst["noncore_delta"]["pp"]), "same rule", "RULE_DEPENDENT", "equal under the rule that gives 187/93")
row("A15", "mid-audit file changes 1 -> 0", "keyword rule K: before %s, after %s (not AUDIT-103)" % (P1["ledger_A15_keyword_incidents"][SR + "|strict"]["before"], P1["ledger_A15_keyword_incidents"][SR + "|strict"]["after"]), "keyword rule K on ledger text", "RETURN_TO_AUTHOR_FOR_DEFINITION", "the incident rule is not in the report; my keyword rule does not find the one incident the report names")
row("A17", "0 pre-registered, 2 five-column rows, 1 unlogged track", "pre-registered rows=%d; five-col rows in Sel-R=%d; core numbers with no row at all=%s; present never VERIFIED (R-B)=%s" % (P1["A17_pred_nonplaceholder_rows"], P1["A17_five_col_rows_in_sets"][SR], P1["A17_core"][SR]["missing_core_numbers"], P1["A17_core"][SR]["present_never_verified_R-B"]), "plan row id rule, Sel-R", "REPRODUCED", "AUDIT-114 is the only core id with no row; 001,003,116 present but never VERIFIED")
a19 = P1["A19_internal_by_author_cell"][SR + "|R-B"]
r1, r2 = P1["tasklog_rater_R1"], P1["tasklog_rater_R2"]
row("A18", "336 = 280 + 5 + 51", "280 (Sel-R) + 5 (blind-verifier transcript folders) + %d external = %d" % (P1["external_runs_count"], 280 + 5 + P1["external_runs_count"]), "counts", "REPRODUCED", "equal; the 5 is a folder count, the 280 depends on the Sel-R set (279 under Sel-P2)")
row("A19", "11 family rows; external subtotal 51/41/18/23/5/5", "internal: v1 %d runs %d catches %d verified; v2 %d runs %d catches %d verified (equal to 261/78/183 and 19/6/13); external totals rater R1 %s, R2 %s" % (a19["verifier_1"]["runs"], a19["verifier_1"]["catches_pf_or_falsified"], a19["verifier_1"]["verified"], a19["verifier_2"]["runs"], a19["verifier_2"]["catches_pf_or_falsified"], a19["verifier_2"]["verified"], json.dumps(r1["external_total"], sort_keys=True), json.dumps(r2["external_total"], sort_keys=True)), "internal: ledger Author cell and R-B; external: raters R1 and R2 (DEFINITIONS_B.md)", "MISMATCH", "internal rows reproduce; neither of my raters reaches the external subtotal (family counts 16/15/4/5/1/3/4/3 do equal)")
row("A20", "34/35 (97.14%) vs 7/16 (43.75%) completion", "R1: %d/%d vs %d/%d; R2: %d/%d vs %d/%d" % (r1["east_asia"]["completed"], r1["east_asia"]["runs"], r1["others"]["completed"], r1["others"]["runs"], r2["east_asia"]["completed"], r2["east_asia"]["runs"], r2["others"]["completed"], r2["others"]["runs"]), "raters R1, R2", "MISMATCH", "rater R1 reaches 34/35 but not 7/16 (gives 12/16); R2 gives 32/35 and 9/16")
row("A21", "10 of 51 (19.61%): 5 timeouts + 5 flag/workspace/TUI failures", "R1: %d (timeouts %d, cli %d); R2: %d (timeouts %d, cli %d)" % (r1["harness_failures"], r1["external_total"]["timeouts"], r1["external_total"]["cli_fails"], r2["harness_failures"], r2["external_total"]["timeouts"], r2["external_total"]["cli_fails"]), "raters R1, R2", "RULE_DEPENDENT", "total 10 only under R2; the 5/5 split is reached by neither")
row("A22", "8 signatures, 5 of 8 exclusive, max 3 of 8 per family", "not rated", "none", "RETURN_TO_AUTHOR_FOR_DEFINITION", "signature definitions and discoverer per incident cannot be written from the report text")
row("A23", "exclusive finds 5 of 8", "not computed", "none", "NOT_TESTABLE", "needs the incident-level table (A22); plan lists A23 under size checks")
row("A25", "15 classes, 93 incidents, 345 citations, 57/93 and 36/93", "typed table sums 93, zones 57/36 (arithmetic on typed entries only); no outside recount possible", "none", "RETURN_TO_AUTHOR_FOR_DEFINITION", "dedupe and citation matching rules absent")
row("A26", "per-class incident and board counts", "not recounted", "none", "RETURN_TO_AUTHOR_FOR_DEFINITION", "as A25")
row("A28", "4,816 serial + 6,047 batched, 55.67%, 2.136 calls/turn", "16 agents opened: serial %d batched %d tc-turns %d calls %d; typed total minus typed peer-weaver = serial 4310 batched 5482 tc 9792 calls 20653 (equal); peer-weaver not opened" % (sum(ag[a]["transcript.jsonl"]["serial"] for a in ag), sum(ag[a]["transcript.jsonl"]["batched"] for a in ag), sum(ag[a]["transcript.jsonl"]["tool_call_turns"] for a in ag), sum(ag[a]["transcript.jsonl"]["tool_calls"] for a in ag)), "serial=1 call, batched>=2 calls per tool-call turn", "NOT_TESTABLE", "the totals need peer-weaver (withheld under the oncology rule); per-agent serial/batched equal the typed values for all 16 opened agents")
row("A29", "verifier 659/252 and 70.30%; monitor 187 turns per post, 9.46%; coordinator 665/1369, 32/108 polling, 51/32/13/10/2", "verifier %d/%d calls per turn, %d/%d batched; monitor 1122 turns/6 posts=187 (9.46 percent needs the total incl. peer-weaver); coordinator serial %d of %d; polling logs by first-line rule=%d of %d; external=%d" % (tt("verifier", "tool_calls"), tt("verifier", "tool_call_turns"), tt("verifier", "batched"), tt("verifier", "tool_call_turns"), tt("coordinator", "serial"), tt("coordinator", "tool_call_turns"), P1["A29_coordinator_logs_first_line_aletheia1_poll"], P1["A29_logs_total"], P1["external_runs_count"]), "DEFINITIONS_B.md sections X and T", "MISMATCH", "transcript parts equal; polling count 25 under my first-line rule vs 32 (LABEL); 13, 10 and 2 not labelled (RETURN); 9.46% needs peer-weaver")
row("A31", "230 matched (203 + 27), 4 pauses >3 h, 199 active before", "M-A: " + hs(HA) + " || M-B: " + hs(HB), "plan 5.2 pinned handoff, M-A, M-B", "MISMATCH", "total handoffs under the pinned rule = 230 but 213 (A) or 214 (B) match; post-v2 only 9-10 vs 27; pauses 2 vs 4")
row("A32", "means 165017/203, 117940/199, 14455/27; max 12638, 3867, 1660; max queue 7, 7, 4", "see A31 row: pre-all mean %s max %d; pre<=7200 mean %s max %d; post mean %s max %d; max queue 15 and 18" % (HA["pre_v2"]["stats_all"]["mean"], HA["pre_v2"]["stats_all"]["max"], HA["pre_v2"]["active_le_7200"]["stats"]["mean"], HA["pre_v2"]["active_le_7200"]["stats"]["max"], HA["post_v2"]["stats_all"]["mean"], HA["post_v2"]["stats_all"]["max"]), "plan 5.2 queue depth and M-A, M-B", "MISMATCH", "no equal entry; both numbers shown in A31")
def dlt(H, k):
    return H[k + "_le_7200"] if k + "_le_7200" in H else None
row("A33", "-9.67% mean latency", "M-A %s%% ; M-B %s%% (sign opposite)" % (HA["delta_mean_le_7200"]["pct"], HB["delta_mean_le_7200"]["pct"]), "pinned rules, active <=7200", "MISMATCH", "underlying counts differ (A31); under the pinned rule the mean rises; post-v2 n=9 or 10")
row("A34", "-12.38% median", "M-A %s%% ; M-B %s%%" % (HA["delta_median_le_7200"], HB["delta_median_le_7200"]), "pinned rules", "MISMATCH", "as A33")
row("A35", "-0.34% p90", "nearest-rank: M-A %s%%, M-B %s%%; interpolated: M-A %s%%, M-B %s%%" % (HA["delta_p90_nearest_rank_le_7200"], HB["delta_p90_nearest_rank_le_7200"], HA["delta_p90_interp_le_7200"], HB["delta_p90_interp_le_7200"]), "pinned rules, two p90 rules", "MISMATCH", "as A33")
row("A36", "max 3,867 -> 1,660 (2.33x)", "active max %d -> %d (ratio %.2f)" % (HA["pre_v2"]["active_le_7200"]["stats"]["max"], HA["post_v2"]["stats_all"]["max"], HA["pre_v2"]["active_le_7200"]["stats"]["max"] / HA["post_v2"]["stats_all"]["max"]), "pinned rules", "MISMATCH", "different maxima; sample of 9-10 post handoffs")
row("A37", "peak queue 7 -> 4", "max depth pre %d, post %d (rises)" % (HA["pre_v2"]["max_depth_all"], HA["post_v2"]["max_depth_all"]), "plan queue depth", "MISMATCH", "different values and opposite direction under the pinned rule")
row("A39", "76, 22, 4, 84 PF/F rows; bucket cells e.g. 10 of 76", "PF/F rows under R-B, Sel-R/Sel-P2: all %d core %d modern %d latest %d (equal to 84/76/22/4); buckets not rated" % (P1["A39_totals"][SR + "|R-B"]["all"], P1["A39_totals"][SR + "|R-B"]["core_001_117"], P1["A39_totals"][SR + "|R-B"]["modern_097_117"], P1["A39_totals"][SR + "|R-B"]["latest_112_113_115_116"]), "R-B", "RETURN_TO_AUTHOR_FOR_DEFINITION", "row totals reproduce; the four buckets depend on a hand reading with no rule in the report")
row("A43", "6 live gaps in strict_io.py :53-118", "%d of 6 gaps confirmed by fresh probes; anchors at lines %s (isinstance str) and %s (CRLF check); no parse_int hook, no real depth validation" % (A43["gaps_confirmed_count"], A43["anchor_lines"]["isinstance_raw_text_str"], A43["anchor_lines"]["crlf_check"]), "fresh probes on the unmodified copy", "REPRODUCED", "all six present; gap grouping follows the report's six table rows")
row("A44", "12 of 12 attack vectors blocked", "%d of %d vectors blocked (all probes typed errors) under -I -B, -I -O -B, -I -B -W error with identical output hash; controls accept valid input" % (A44["vectors_blocked"], A44["vectors_total"]), "fresh probes on the S19a oracle functions", "REPRODUCED", "my first V07 probe wrongly treated valid JSON booleans as an attack; fixed and rerun, logged in RUNLOG_B.md")
row("A47", "98/98, 17/17, 9 of 9 tests, 4-mode parity, receipts", "not run by author B", "none", "NOT_MY_PART", "plan 4.3 is author A's work")
row("A48", "verifier 2.615 and 70.30%, monitor 1.520; best/worst core batcher", "verifier 3954/1512=2.615, monitor 1706/1122=1.520 equal; among the 10 opened core agents verifier is highest and monitor lowest; peer-weaver withheld; Part 2 code from another role not yet available", "calls per tool-call turn", "NOT_TESTABLE", "left open as instructed: A48 null code does not exist yet")
row("A49", "13.16% / 31.82% / 75% removable share", "not computed", "none", "RETURN_TO_AUTHOR_FOR_DEFINITION", "bucket assignment is a hand label with no rule (as A39)")
row("A50", "13/34 (38.24%) vs 5/7 (71.43%)", "R1: %d/%d vs %d/%d; R2: %d/%d vs %d/%d" % (r1["east_asia"]["catches"], r1["east_asia"]["completed"], r1["others"]["catches"], r1["others"]["completed"], r2["east_asia"]["catches"], r2["east_asia"]["completed"], r2["others"]["catches"], r2["others"]["completed"]), "raters R1, R2", "MISMATCH", "neither rater reaches either side (LABEL)")
row("B01", "board 1 to 1033+, graph, 22 tracks, rounds 3-10, five portal files, ledger", "board max seq %d; 22 tracks (B03); ROUND3..10 report files found for rounds %s; five portal files and ledger and graph each found once" % (TB["B01_board_max_seq"], [r for r, _ in TB["B01_ROUNDn_md_files"]]), "listings", "REPRODUCED", "all named items exist at the pinned commit (no ROUND4 .md file, the round4 folder exists)")
gc = GR
row("B02", "89 nodes/141 edges (wave 2) with 7 round2_ready; 74 nodes/116 edges (wave 3b)", "file holds %d nodes, %d edges, edge status counts %s; duplicate keys %d" % (gc["nodes"], gc["edges"], gc["edge_status_counts"], gc["duplicate_keys"]), "own JSON reader, duplicate keys rejected", "NOT_TESTABLE", "74/116 equal and 7 round2_ready edges exist in this file, but the 89/141 wave-2 version is not in the pinned tree")
row("B03", "22 tracks s1-s18, s4b, s15b, s15c, s15d", "%d wanted names, missing %s, extra %s" % (TB["B03_wanted_count"], TB["B03_wanted_missing"], TB["B03_found_extra"]), "folder listing", "REPRODUCED", "equal")
row("B04", "0 edges for each of SEAM-1 to SEAM-4", "edges between different named parts, any-field match: %s; id-only match: %s; names with a node %s" % ([GR["seams"]["any|SEAM-%d" % k]["edges_between_names"] for k in range(1, 5)], [GR["seams"]["id|SEAM-%d" % k]["edges_between_names"] for k in range(1, 5)], [GR["seams"]["id|SEAM-%d" % k]["names_with_a_node"] for k in range(1, 5)]), "plan 5.2 seam names + my edge rule", "RETURN_TO_AUTHOR_FOR_DEFINITION", "the plan fixes the names but not which edges count for a seam; under my edge rule 3 of 4 seams show an edge between two of their named parts")
row("B05", "six SEAM-1 instances: h, delta, gamma, inertia, shifts 2/3 and 0", "h=%s; gamma=%s; In(M(delta))=%s; quad=%s; Reff 8/3->3 (1/3); LODF 2/3 and 0; all dual checkers agree, regimes I,II,III,I,II,III" % ([c["h"] for c in MI["B05_cases"]], [c["gamma"] for c in MI["B05_cases"]], [c["In_Md_ldl"] for c in MI["B05_cases"]], [c["quad_vMdv"] for c in MI["B05_cases"]]), "LDL congruence + Faddeev-LeVerrier/Descartes (fresh)", "REPRODUCED", "instance matrices read from the oracle after the hashes were recorded; algorithms mine")
row("B06", "8 golden rationals, 503/1000, 5-hop sums, LP loss 9/4, ratios 1,8,64,512", "goldens equal (both methods); overshoot %d/1000; 5-hop 201/200 (+1/500), %s, floor %s slack %s; LP loss int %s; ratios %s; g5 %s" % (MF["B06_overshoot_nearest_of_1000"], MF["B06_nearest_thousandth_then_nearest_f32_5sum"], MF["B06_floor_5sum"], MF["B06_floor_slack"], MI["B06_LP_int"]["loss"], MI["B06_k_stage_ratios_k_cubed_k_1_2_4_8"], MI["B06_choke_5_steps"][-1][1] + " / " + MI["B06_choke_5_steps"][-1][2]), "exact integer floor via exponent search and via 24-bit significand", "REPRODUCED", "external-repository items (exo#7, quotient-lp-bounds, weft#224 code) not run offline; only the quoted exact numbers")
row("B07", "six networks: Betti numbers, flows, powers, witnesses", "beta1 0,1,1,1,2,3; flows and potentials equal to the report (D4 q=[1,1,-1,-1] power 4, phi [0,1,1,2]; C3 z [1,1,1]; leak q 1/7.. power 16/7 z [0,0,0,0,0,1,0,1])", "spanning tree + fraction-free rank + own solver", "REPRODUCED", "instances read from the oracle after the hashes")
row("B08", "17/17 shells, ball counts, 240 roots, det 128, 16, 1, speedup 1830/1249, caps 3/8, 391/128", "shells match 240*sigma3 for m=0..16 (%s); ball counts %s; roots %d, isometry %s, full-weight images %d; det %s/%s Gram %s/%s scaled Gram %s; control min weight %d lambda1^2 %s; speedup %s; caps %s" % (MF["B08_shells_match_jacobi"], MF["B08_E8x4_cumulative_0_4"], MI["B08_E8_roots"]["count"], MI["B08_E8_roots"]["wht_isometry_all"], MI["B08_E8_roots"]["full_weight_images"], MF["B08_det_parity_or_rep_k1"][0], MF["B08_det_hamming_k4"][0], MF["B08_gramdet_parity_or_rep_k1"], MF["B08_gramdet_hamming_k4"], MF["B08_scaled_gramdet_hamming_k4"], MI["B08_control_code"]["min_weight"], MI["B08_control_code"]["lambda1_sq"], MF["B08_amdahl_speedup"], MF["B08_caps_2m_s2"][:2]), "parity-class convolution; Gaussian elimination", "REPRODUCED", "the 4096x factor is the leaf/block ratio only")
row("B09", "profile 11/28,3/28,3/28,11/28; peak 203541903/8388608", "profile %s; det 1; peak at t=6 %s" % (MI["B09"]["forces"], MI["B10_F3"]["norm_sq_t1_to_t6"][-1]), "direct linear solve; direct matrix power", "REPRODUCED", "equal")
row("B10", "F1, F2, F3 witnesses", "F1 beta1 1 q [1,1,-1,-1] phi [0,1,1,2]; F2 diff 1 -> floored 2; F3 charpoly (t-3/4)^3, In(I-T^T T)=(2,1,0), norms 27/8, 1215/128, ..., 203541903/8388608", "fresh code", "REPRODUCED", "equal")
row("B11", "18 entries, 15 live, 2 closed, 1 blocked; tiers 4/13/1", "entries %d; dispositions %s; tiers %s" % (TB["B11_entries"], TB["B11_dispositions"], TB["B11_tiers"]), "own table parser", "REPRODUCED", "equal")
row("B12", "18 entries each with board numbers, audit ids or file names", "18 of 18 entries carry at least one such token (regex check only)", "regex", "RETURN_TO_AUTHOR_FOR_DEFINITION", "whether the cited text supports the gap is a judgement with no rule; entries about live external repositories would be NOT_TESTABLE offline")
for r_, c_ in (("A16", "c"), ("A24", "c"), ("A30", "c"), ("A38", "c"), ("A40", "c"), ("A41", "c"), ("A42", "c"), ("A46", "c"), ("B14", "c"), ("B15", "c")):
    row(r_, "class c reading", "not tested", "none", "NOT_TESTED_CLASS_C", "plan: class c rows are reported, not tested")
for r_ in ("A45", "B16", "C08", "D07"):
    row(r_, "class d deliverable", "not tested", "none", "NOT_TESTED_CLASS_D", "class d gets no correctness verdict; B16 receipts are plan 4.3 (author A)")
for r_ in ("A27", "B13", "A35x"):
    pass
row("A27", "top five 52/93 (55.91%), 80% at rank 9", "typed table arithmetic only: 14+11+10+9+8=52, cumulative at rank 9 = 76/93 = 81.72%, at rank 8 = 71/93 = 76.34%", "arithmetic on typed entries", "NOT_TESTABLE", "Part 2 row; incident counts have no outside recount (A25)")
row("B13", "15 of 18 awaiting", "not computed", "none", "NOT_TESTABLE", "Part 2 row for the null runner; not part of the author B role")
for r_ in ("C01", "C02", "C03", "C04", "C05", "C06", "C07", "D01", "D02", "D03", "D04", "D05", "D06"):
    row(r_, "S19c/S19d row", "not in author B scope", "none", "NOT_MY_PART", "plan 4.3 (author A) or Part 5")
open(os.path.join(W, "RESULTS_B.tsv"), "w", encoding="utf-8").write("row_id\tclaimed\trecomputed_under_each_rule\trule_used\tproposed_status\treason\n" + "\n".join(L) + "\n")
# status counts
cnt = {}
for l in L:
    s = l.split("\t")[4]
    cnt[s] = cnt.get(s, 0) + 1
print(json.dumps(cnt, sort_keys=True), len(L))

# ---------------- 4.7 typed-table recount
T = []
def t(table, entry, typed, recount, rule, verdict):
    T.append("\t".join([table, entry, typed, recount, rule, verdict]))
cats = rb["category4"]
tyc = {"CORE_TRACK": (121, 75, 1), "PR_CLEARANCE": (27, 1, 0), "REVIEW_CLEARANCE": (39, 6, 0), "SPECIAL": (9, 1, 0)}
for k, v in tyc.items():
    c = cats[k]
    got = (c["VERIFIED"], c["PF"], c["FALSIFIED"])
    t("AUDIT_CATEGORY_COUNTS", k, str(v), str(got), "R-B, Sel-R", "equal" if got == v else "MISMATCH")
tyr = {"R1": (105, 76, 1), "R2": (74, 3, 0), "R3a": (0, 2, 0), "R3": (12, 1, 0), "R4": (3, 1, 0), "R5": (2, 0, 0)}
for k, v in tyr.items():
    c = rb["rounds_Rnd-A"][k]
    got = (c["VERIFIED"], c["PF"], c["FALSIFIED"])
    t("AUDIT_ROUND_COUNTS", k, str(v), str(got), "R-B, Rnd-A, Sel-R", "equal" if got == v else "MISMATCH")
for k, v in {"verified_pass_1..5": "(43,60,6,2,2)"}.items():
    t("CORE_CONVERGENCE_TABLE", k, v, "seq " + str(a08[k08]["pass_seq_dist"]) + " round " + str(a08[k08]["pass_round_dist"]), "ids=all, R-B, Sel-R", "MISMATCH")
t("CORE_CONVERGENCE_TABLE", "terminal_falsified / open_or_catalog_pf / unlogged", "1 / 2 / 1", "never-verified ids %s" % a08[k08]["never"], "ids=all", "equal")
ty = {"pre": dict(total=187, verified=119, r1_total=117, r1_verified=55, core_total=176, core_verified=108, non_core_total=11, non_core_verified=11),
      "post": dict(total=93, verified=77, r1_total=65, r1_verified=50, core_total=21, core_verified=13, non_core_total=72, non_core_verified=64)}
for side, D in (("pre", Dst), ("post", Dst)):
    pass
b_ = Dst
got = {"pre": dict(total=A10[key]["before"], verified=b_["overall_before"]["v"], r1_total=b_["R1_A_before"]["n"], r1_verified=b_["R1_A_before"]["v"], core_total=b_["core_before"]["n"], core_verified=b_["core_before"]["v"], non_core_total=b_["noncore_before"]["n"], non_core_verified=b_["noncore_before"]["v"]),
       "post": dict(total=A10[key]["after"], verified=b_["overall_after"]["v"], r1_total=b_["R1_A_after"]["n"], r1_verified=b_["R1_A_after"]["v"], core_total=b_["core_after"]["n"], core_verified=b_["core_after"]["v"], non_core_total=b_["noncore_after"]["n"], non_core_verified=b_["noncore_after"]["v"])}
for side in ("pre", "post"):
    for k, v in ty[side].items():
        t("ERLANG_BOUNDARY_COUNTS", side + "." + k, str(v), str(got[side][k]), "strict, P2, R-B, Rnd-A, Sel-R", "equal" if got[side][k] == v else "MISMATCH")
t("ERLANG_BOUNDARY_COUNTS", "mid_audit_churn_incidents pre/post", "1 / 0", "keyword rule K: %s / %s" % (P1["ledger_A15_keyword_incidents"][SR + "|strict"]["before"], P1["ledger_A15_keyword_incidents"][SR + "|strict"]["after"]), "rule K", "NOT_RECOUNTABLE (no rule)")
for who, typed in (("verifier_1", (261, 261, 78, 183)), ("verifier_2", (19, 19, 6, 13))):
    a = a19[who]
    got_ = (a["runs"], a["runs"], a["catches_pf_or_falsified"], a["verified"])
    t("VERIFIER_FAMILIES_TABLE", "swarm_" + who + " (runs, completed, catches, passes)", str(typed), str(got_), "R-B, Author cell", "equal" if got_ == typed else "MISMATCH")
for fam, typed in {"deepseek_v41_flash": (16, 16, 7, 9, 0, 0), "muse_code": (15, 14, 3, 11, 0, 1), "glm_53": (4, 4, 3, 1, 0, 0), "claude_code": (5, 4, 4, 0, 0, 1), "gpt_6_luna": (1, 1, 1, 0, 0, 0), "grok_cli": (3, 1, 0, 1, 0, 2), "mistral_vibe": (4, 1, 0, 1, 3, 0), "qwen_code": (3, 0, 0, 0, 2, 1)}.items():
    for rn, RR in (("R1", r1), ("R2", r2)):
        d_ = RR["per_family"][fam]
        got_ = (d_["runs"], d_["completed"], d_["catches"], d_["passes"], d_["timeouts"], d_["cli_fails"])
        t("VERIFIER_FAMILIES_TABLE", fam + " (runs, completed, catches, passes, timeouts, cli_fails)", str(typed), str(got_), "rater " + rn, "equal" if got_ == typed else "MISMATCH")
for a in ag:
    pass
oracle_typed = {"coordinator": (5091, 1460, 1369, 2313, 665, 704), "verifier": (6839, 1642, 1512, 3954, 449, 1063), "verifier-2": (834, 208, 195, 447, 66, 129), "session-cartographer": (4649, 1263, 1180, 2307, 644, 536), "fractals-probe": (4551, 1252, 1108, 2495, 476, 632), "spectral-prover": (4399, 1180, 1041, 2449, 483, 558), "continuum-bridge": (4307, 1159, 1039, 2418, 398, 641), "gravity-probe": (3990, 1113, 997, 2143, 458, 539), "monitor": (4001, 1122, 1122, 1706, 552, 570), "bio-geometry": (303, 85, 71, 163, 23, 48), "browser-subagent": (125, 44, 35, 52, 20, 15), "blinded-verifier-1": (98, 38, 33, 52, 21, 12), "blinded-verifier-2": (116, 38, 32, 69, 13, 19), "blinded-verifier-3": (62, 26, 24, 32, 19, 5), "blinded-verifier-4": (62, 25, 19, 29, 13, 6), "blinded-verifier-5": (51, 20, 15, 24, 10, 5)}
for a, typed in oracle_typed.items():
    r = ag[a]["transcript.jsonl"]
    got_ = (r["steps"], r["planner_turns"], r["tool_call_turns"], r["tool_calls"], r["serial"], r["batched"])
    t("AGENT_TELEMETRY_17", a + " (steps, planner turns, tc turns, calls, serial, batched)", str(typed), str(got_), "step=line created_at<=cutoff", "equal" if got_ == typed else "MISMATCH")
t("AGENT_TELEMETRY_17", "peer-weaver", "(4562,1181,1071,2546,506,565)", "not opened", "oncology density stop rule", "NOT_TESTED")
for era, typed, H in (("pre_v2_all", (203, 165017, 830, 1299, 12638, 7), HA["pre_v2"]["stats_all"]), ("post_v2_active", (27, 14455, 722, 1176, 1660, 4), HA["post_v2"]["stats_all"])):
    t("VERIFIER_LATENCY_SNAPSHOT", era + " (matched, sum, median_x2, p90, max, max depth)", str(typed), "M-A: (%d, %d, %s, %s, %d, %s)" % (H["n"], H["sum"], str(2 * __import__("fractions").Fraction(H["median"])), H["p90_nearest_rank"], H["max"], HA["pre_v2" if era.startswith("pre") else "post_v2"]["max_depth_all"]), "plan M-A", "MISMATCH")
t("COORDINATOR_TASK_DRAG_COUNTS", "external run / polling / ops / misc / probe", "51 / 32 / 13 / 10 / 2", "%d / %d / not labelled" % (P1["external_runs_count"], P1["A29_coordinator_logs_first_line_aletheia1_poll"]), "first-line rule", "51 equal; 32 MISMATCH (25); rest NOT_RECOUNTABLE")
t("COUNTERFACTUAL_REWORK_COUNTS", "row totals 76 / 22 / 4 / 84", "76 / 22 / 4 / 84", "%d / %d / %d / %d" % (P1["A39_totals"][SR + "|R-B"]["core_001_117"], P1["A39_totals"][SR + "|R-B"]["modern_097_117"], P1["A39_totals"][SR + "|R-B"]["latest_112_113_115_116"], P1["A39_totals"][SR + "|R-B"]["all"]), "R-B, Sel-R", "equal")
t("COUNTERFACTUAL_REWORK_COUNTS", "bucket cells", "(10,17,2,47) etc.", "not rated", "none", "NOT_RECOUNTABLE (no rule)")
t("PARETO_DEFECT_TAXONOMY", "incidents and board_msgs per class", "93 incidents, 345 citations", "not recounted", "none", "NOT_RECOUNTABLE (no rule)")
t("ORTHOGONAL_CATCH_SIGNATURES", "8 signatures", "5 of 8 exclusive", "not rated", "none", "NOT_RECOUNTABLE (no rule)")
open(os.path.join(W, "TYPED_RECOUNT_B.tsv"), "w", encoding="utf-8").write("table\tentry\ttyped_value\toutside_recount\trule\tverdict\n" + "\n".join(T) + "\n")
mm = [x for x in T if x.endswith("MISMATCH") or "\tMISMATCH" in x]
print("typed entries", len(T), "mismatch lines", len(mm))
