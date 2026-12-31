# Clean-Room Public Packaging & Anti-Self-Seal R4 Upgrade for Hodge–Grothendieck Frontier Round 3

You are packaging the already R4-sealed Round-3 pure-mathematics study from:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/vibe_swarm_hodge_grothendieck_frontier/`
into a clean, model-neutral, public-PR-ready and blinded-audit-ready directory:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/lpi443_hg_frontier_clean/`

## Non-Negotiable Preservation & Cleanliness Rules
1. **NEVER modify anything inside `vibe_swarm_hodge_grothendieck_frontier/`!** Treat it strictly as read-only source (`11/11` SHA OK, `39/39` checks, `56,336` items, `85/85` mutants).
2. **ZERO internal/project/model/vendor identifiers anywhere inside `lpi443_hg_frontier_clean/`!**
   - Remove ALL internal tracking names and model/vendor/harness references across every `.md` and `.py` file (specifically zero occurrences of `OPUS-*`, `ASTRA-*`, `LPI-*`, `SOP-*`, `EXP-*`, `AUDIT-*`, `CS-*`, `K-*`, `codex`, `claude`, `gpt-*`, `gemini`, `mistral`, `vibe-swarm`/`vibe_swarm`, `antigravity`, `aletheia`, `openai`, `anthropic`, `/home/<user>`, `/Users/<user>`).
   - Replace internal cross-references (such as `OPUS-70`, `OPUS-69`, `OPUS-50`, `OPUS-23`, `astra80`, `SOP-27`, `s105`) with honest, self-contained mathematical descriptions or generic references to companion studies (matching the public style of `Foundation-0/math0#533` — NO internal labels, NO em/en dashes `U+2013`/`U+2014` in prose, NO `@`-mentions in prose!).
   - Fix the stale line in `HG_FRONTIER_SYNTHESIS.md:4` ("final R4 seal pending oracle run") so all documents accurately reflect the final verified R4 seal, AND include a crisp Scope Note in `MANUSCRIPT.md` / `STUDY_REPORT.md` honestly acknowledging which Round-3 open questions (`OPEN #1/#2/#3`) are recorded as open within this self-contained study (without making any `N2_prov` or worldwide priority claims!).
3. **Preserve 100% of the mathematical substance and all 39 checks (`56,336` items, `22` groups) AND upgrade the R4 suite to anti-self-seal standards:**
   - Consolidate cleanly into a tight public bundle inside `lpi443_hg_frontier_clean/`:
     - `MANUSCRIPT.md` (clean public manuscript combining `MANUSCRIPT_HG_FRONTIER.md` + essential derivations from `B1_CONGRUENCE_SHADOW.md` and `VECTOR1..3`, passing `verify_apros_gate.py --dupes --strict` `0/0` hard failures! Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!)
     - `STUDY_REPORT.md` (clean executive summary + full results table + falsified dead ends + open items, passing `apros --dupes --strict` `0/0`!)
     - `hg_frontier_certificates.json` (machine-readable exact rational/integer certificates emitted by the verifier — zero floats!)
     - `verify_hg_frontier.py` (all 39 mathematical checks / `56,336` items preserved verbatim + new template-bound `theorem_statements` check binding ALL headline theorems, counts, 11-wall table entries, `12` falsified items, and `7` open items in `MANUSCRIPT.md` & `STUDY_REPORT.md` + `reviewed_text` section digests! Pure stdlib `int`/`Fraction`, zero floats, zero bare `assert`s!)
     - `independent_checks.py` (100% zero-shared-code independent recomputation of the core algebraic/positivity/shadow/cone/Gram invariants directly from first principles, verifying `hg_frontier_certificates.json`!)
     - `mutate_hg_frontier.py` (all `>= 85` structural + constant mutations preserved + prose-binding mutations + `>= 10` on-disk fresh-write refusal tests proving `run_r4.py --write` refuses false code/data/prose bundles without touching seals! `0` survivors, `0` misattributions, `0` exception-only!)
     - `run_r4.py` (`--write --jobs 2` and `--check --jobs 2`, 3 Python modes `-I -B` / `-I -O -B` / `-I -B -W error` byte-identical stdout, AST-folded generic cleanliness check covering ALL tracked files including `R4_RECEIPT.json` with ZERO private wordlists inside `run_r4.py`, pre-commit `R4_FAILURE.json` usability guard, atomic seal staging, `PYCACHE=0`!)
     - `R4_RECEIPT.json` & `SHA256SUMS.txt`
4. **Verify Everything Before Receipt:**
   - Run `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --write --jobs 2`
   - Run `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2`
   - Run `sha256sum -c SHA256SUMS.txt`
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict MANUSCRIPT.md STUDY_REPORT.md` (`0/0` hard failures!)
   - Run an independent regex + AST-folded scan confirming **0** internal IDs / model names / vendor names / home paths / em-en dashes / `@`-mentions / `__pycache__` (`PYCACHE=0`)!

## Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/LPI443_R3_CLEAN_RECEIPT.md` (outside `lpi443_hg_frontier_clean/`) containing pinned R4 counts, fresh-write refusal counts, `apros 0/0` results, leak scan confirmation, and full `SHA256SUMS.txt`.
