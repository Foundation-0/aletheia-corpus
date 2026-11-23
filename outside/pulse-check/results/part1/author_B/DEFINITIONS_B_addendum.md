# Addendum to DEFINITIONS_B.md (written AFTER the first comparison run; labelled, nothing here is a pre-comparison rule)

The first run of part1_B.py (hash in HASHES_B.txt) was compared with the report. Three things came out of it. They are logged here as changes, with the reason, so that no later number is mistaken for a pre-registered rule.

A1 (bug fix, my mistake). Ledger rows hold pipe characters inside backtick or $...$ spans. Splitting on unescaped pipes misaligned 17 rows (verdict cells like "C_{ij}"). Fix: pipes inside backtick or $..$ spans are not separators; try backtick+math, then backtick only, then plain; keep the first split that gives 9 or 5 cells. Result: 291 nine-cell rows and 13 five-cell rows, no row left misaligned. The first run's output is kept as out_part1_B_v1_buggy_parse.json.

A2 (selection variants added after seeing the first result). In the first run Sel-T gave 280 rows, but it held three date-only rows chosen by the first `#NNN` in the Target cell (P1), which for two of them is an earlier post cited in the text, not the announcing post, and it left out AUDIT-117 (stamped 13:23). The report text says the two five-column rows were "logged at #1014/#1015" and that the 278 nine-column rows run "through AUDIT-117". So two variants were added:
- Sel-P2 (rule-based, written from the plan's own P2 idea): clock rows with time <= 13:22, plus date-only rows whose P2 post (first board post containing the id) is <= 1018. Gives 279.
- Sel-R (POST HOC): Sel-P2 plus the row AUDIT-117. Gives 280. This variant was fitted to the report's wording after a comparison and is labelled post hoc. A status resting only on Sel-R is RULE_DEPENDENT at best.
All five sets are printed in every table.

A3. Rows 'A39 totals' are now computed for every selected set.

The pinned plan rules (R-A, R-B, M-A, M-B, strict 07:56, P2 for undated) were not changed.
