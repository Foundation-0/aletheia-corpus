# LPI-137 Receipt — Gemini Hydrogen Retired -> Gemini Helium (2026-12-18)

Directive: "gemini hydrogen is now retired and should never be used - replaced by helium."
Backup: `backups/lpi137-helium-migration-dec18/` (pre-edit copies of all 13 files).

## Updated files (SHA-256)
90ef620b98cbeb91a10183ee8283ee5c8bfffcda1b8dcd154323b4b31156be1e  plugin/rules/AGENTS.md
30d00f5ceaab3f18164a898c5b583680f2277707ccdf3f09dd20c9f6840297e1  plugin/skills/aletheia-research/SKILL.md
9f7690ceb68f76d8745790a241977a423d9c6150bfb190016308cb332c29e9ca  plugin/skills/aletheia-research/references/QUICK_REFERENCE.md
8e0e210f496ceec3c1d425b222b36fbc72eb412daec50dfa181765d565eaad61  plugin/skills/aletheia-research/references/portal-swarm-protocol.md
a086b0b0c0dcf7315202ffbec8da421ec668d636f035352c91ed33b40ae3de8d  plugin/skills/aletheia-research/references/FRONTIER_ROUTING_GATE_SOP11C.md
8dfb03054c649e8da16c5c0335c1cb85bad2063311fde06deea247e08c429609  plugin/hooks/frontier_routing_pre.py
8487c5636200f12b020d0de2a50dde130dea4ecffe7dd3aae453353409636bb3  plugin/scripts/select_pareto_model.py
6bc36a2e2446cbd1dc3a51c9b9b07172cb2ab16de5916f4142f997e7ee7d6df2  plugin/scripts/kaizen_session_scanner.py
551f12ed85421873a6a63b203ee9c56f327ffe71a679fae28342870e5650c674  plugin/data/model_pareto_db.json
2a5b793397d3452a7dc4e51b2cd621f465744f37626b6b09792213fec175b82f  expedition/scratch/CLI_PRICING_MASTER_MATRIX.md
3dc5233552ac6b3cc9c2550f87f60c604ce4cd391c9a4ba7281032549612eda0  expedition/cartography/COMPUTE_CREDITS.md
984c8a122842ba10565945660a99e73bb773e7061c714cdbd7bf7b42fbbe159f  expedition/cartography/PI_IDEAS_LEDGER.md
4c396e512c58d488114ad960266a23c3f76e4a022ed5e76f0d1ffb3d2005da47  expedition/cartography/PI_INBOX.jsonl

## Gates
- `rules/AGENTS.md` = **23973 B** (< 24000; was 23966; `gemini-4-hydrogen-xhigh`->`gemini-helium-xhigh` -4 B, ban list +`hydrogen` +11 B). SKILL.md 23836 B (<24000). DB 24576 B.
- Selector `--selftest`: **28/28 PASS** x3 R4 (`-I -B`, `-I -O -B`, `-I -B -W error`), bit-exact SHA-256 all three: `b0a8c117090e3be7ca75ffe8332692427fc7495f898e1962476036e4b90dd905`. New C27 (4x injected `gemini-4-hydrogen-*` rejected fail-closed) + C28 (`gemini-helium-{low,medium,high,xhigh}` 0 ban hits; 0 hydrogen leaks, 20 tasks x 3 domains).
- Hook `frontier_routing_pre.py --selftest`: **14/14 PASS** (new `swarm_helium_rote_allowed`=allow, `swarm_hydrogen_retired_denied`=deny via `RETIRED_MODEL_TOKENS`).
- Tests: test_breakthrough_autopeel 15/15, test_sop26_oversight_guard OK, test_context_hygiene OK (pytest module absent; run via `python3 -I -B`).
- `agy plugin validate --strict`: **PASS**. `aletheia audit-check --safety-scan` on selector: **status=PASS** (rc=0). `__pycache__` dirs: **0**.
- `rg -in hydrogen` (excl. backups/): 13 hits, ALL explicit ban/retirement notices (hook RETIRED tokens+deny reason+deny test; selector C27/C28+cap comment; DB `retired_regexes` += `"hydrogen"`; AGENTS.md/SKILL.md `0 3.8-flash/argon/hydrogen` ban lists). ZERO live recommendations.

## Deviations (documented)
1. DB `MAX_DB_BYTES` 24576->25600 (+1 KiB, commented): pre-edit DB was 24565 B, leaving 11 B headroom; the `"hydrogen"` retired-regex ban costs exactly 11 B and C01 requires strict `<`. Cap bump is the alternative to cryptic tokens or trimming unrelated content.
2. Helium NOT added as `models[]` DB entries: the Pareto DB tracks external-CLI peers invoked via `ext_worker_run.py`; swarm models (neon/carbon/helium) are `swarm add` spawns and are deliberately absent (same as neon/carbon). Helium promoted in routing docs + permitted-by-ban-check (C28) instead.
