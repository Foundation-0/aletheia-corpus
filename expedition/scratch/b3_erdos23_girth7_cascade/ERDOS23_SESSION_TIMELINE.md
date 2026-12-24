# Erdos #23 / Odd-Girth-7 Session Timeline

Source: `parse_erdos23_logs.py` output over 9 raw logs, plus the two Astra referee reports and the prior-art lock receipt. `PINGPONG_R1_PEER1.md` was not re-read in this fast-finish pass (it lives only in the corpus copy under `publish/aletheia-corpus/.../erdos23/`); no claim below depends on it.

## 9-stage table (T^0 = first in-log timestamp, UTC, 2026-12 date shown)

| # | Stage | Model / CLI | T^0 start | End | Turns | Notes |
|---|-------|-------------|-----------|-----|-------|-------|
| 1 | Opus R1 | claude-opus-5-6, CLI 2.1.354 | 12-21T23:42:47.644Z | 12-21T23:53:46.448Z | 21 (21 Bash) | 7 lean/err lines |
| 2 | Astra R1 | codex format (no in-log timestamps, no model field) | n/a (mtime 12-22T00:06:13Z) | n/a | 50 cmds, 66 tool calls, 6 agent msgs, 7 web searches | 2 nonzero exits |
| 3 | Opus R2a | claude-opus-5-6, 2.1.354 | 12-22T00:08:40.172Z | 12-22T00:19:27.287Z | 19 (19 Bash) | 1 lean/err line |
| 4 | Opus R2b | claude-opus-5-6, 2.1.354 | 12-22T00:20:42.125Z | 12-22T00:31:40.311Z | 25 (24 Bash) | 658217 ms wall, 415749 ms api, cost 2.48 USD, 4 lean/err lines, 2 pivot sentences, end_turn success |
| 5 | Astra Audit1 | codex | n/a (mtime 12-22T00:46:22Z) | n/a | 13 cmds, 15 tool calls, 4 agent msgs | 649267 input tok (609850 cached), 5730 output; verdict PASS_WITH_SCOPE_TIGHTENING |
| 6 | Opus E2E | claude-opus-5-6, 2.1.354 | 12-22T00:50:00.301Z | 12-22T01:00:59.107Z | 12 (12 Bash) | 4 lean/err lines |
| 7 | Opus E2E finish | claude-opus-5-6, 2.1.354 | 12-22T01:02:08.309Z | 12-22T01:12:06.799Z | 17 (17 Bash) | 16 lean/err lines (heaviest build-fix stage) |
| 8 | Astra Audit2 | codex | n/a (mtime 12-22T01:19:25Z) | n/a | 10 cmds, 26 tool calls, 3 agent msgs, 14 web searches | 1.42M input tok (1356973 cached), 4410 output; verdict FAIL (report errors only) |
| 9 | Sonnet pkg | claude-sonnet-5-5, 2.1.354 | 12-22T01:21:17.640Z | 12-22T01:26:32.501Z | 21 (20 Bash) | 314891 ms wall, 107878 ms api, cost 0.62 USD, 0 lean/err lines |

Turn counts for Claude stages are derived as tool calls + 1 where a result record exists (stages 4 and 9 also report `num_turns` 25 and 21 directly, matching).

## Turning points
1. Stage 1 to 4: Opus rounds produced the flag-SDP certificates and the Lean file; Astra R1 and Audit1 independently re-enumerated all 3^10 colourings (7,159 and 19,091 admissible, 127 and 279 orbits).
2. Audit1 verdict PASS_WITH_SCOPE_TIGHTENING: graph theorems sound, but Lean then covered only certificate algebra, not the graph theorems.
3. Stages 6 and 7: the end-to-end Lean file (`Erdos23EndToEnd.lean`) closed that gap (sampling, blow-up, cycle counting, cut theorem inside Lean).
4. Audit2 verdict FAIL: Lean passes (4.36.0 and 4.37.1, zero sorry, axioms within propext, Classical.choice, Quot.sound), report text has errors.

## Referee findings (Audit2, report-side)
- P1, report section 6 lines 145 to 146: omitted factor 2 in `B_code = 2 max sum m_a x_a`; wrongly adds `W_11` to the numerator (Python uses it only for pruning).
- P1, line 147: component-wide half-integrality claim is false (looped vertex next to loopless vertex gives extreme point (1/2, 0)).
- P2, section 5: heading claims certificate independence despite qualification; `w` must be evaluated at maximizing weights.
- P2, section 8: Lean proves exhaustive coverage but not completeness of the specific 127-entry list (list matches Python, confirmed independently).
- P2, section 1: Conj. 14.12 attribution confirmed; "strong form" overstates; page range 189 to 190.
- Audit1 P1: obstruction scope (section 6 needs standalone definitions of recolouring rows and flip-budget constraints). No P0 in either audit.

## Dead ends and tool pivots
- Dead end: prior-art search could not obtain the EGS 1992 full text; arXiv API returned empty for all queries; Semantic Scholar rate limited (429). Pivot to OpenAlex, zbMATH, erdosproblems.com.
- Pivot: Astra logs are codex format, so timing uses file mtime only; this is a measurement limit.
- Pivot: Audit1 asked for Lean to cover the graph layer; this triggered stages 6 and 7.
- Lean build errors: the logs show lean/err line counts only (7, 1, 4, 4, 16, 0). Individual error messages were not extracted in this pass, so no specific error is asserted here.

## Separation of claim types
- **Logical dependencies** (what the theorems rest on): Lean declarations in `Erdos23EndToEnd.lean`, plus exact Python for the order-6 obstruction and its written proof. See the dependency map.
- **Workflow interventions** (not logical): model rounds, Astra audits, report corrections, packaging by Sonnet.
- **Unmeasured claims**: in-log timing for Astra stages; per-error Lean build detail; EGS 1992 content (verified only via zbMATH summary and BCL 2021 quotes); primary-source check of the Erdos citation discrepancy (erdosproblems cites Er92b, FS cites Erdos 1986).
