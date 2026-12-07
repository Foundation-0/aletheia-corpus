# Mission: Targeted R7 Blinded External Verification — Foundation-0/aletheia

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.
HARD RULES:
- **ZERO Claude (`H4` / cost policy)** — use ONLY 2 non-Gemini, non-Claude external CLIs via `scripts/ext_worker_run.py`:
  1. `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
  2. `qwen` (`qwen4-max`, `--max-session-turns 36 --max-wall-time 600`)
- **ZERO model/vendor/tier/CLI names inside audit prompts!** Record CLI/model names ONLY in the final report and `AUDIT_LOG.md`.
- Keep your own context `<300K`: do not inline large files; snapshot repo to ONE clean directory `$HOME/.cache/aletheia-snaps/aletheia_r7_audit/`, delete & `rmdir` post-verdict.

## Target to Verify
- Local repo: `$HOME/Projects/expedition/publish/aletheia-wave-b-cs33-cs34-cite-audit`
- Branch / commit: `feat/cs33-cs34-cite-audit @ 643d7b5ada447853f29987f1c2a3887e4bede89f` (delta from `ee0456ba`)
- Receipt: `$HOME/Projects/expedition/scratch/WAVE_B_ALETHEIA_R7_FIX_RECEIPT.md`
- Scope: Verify closure of all 4 R6 findings and check for any new P0/P1 regressions:
  1. `P1-1`: chained `/ExtGState` & `/GSx` refs (depth<=8, cycle/dangling/non-dict fail-closed)
  2. `P1-2`: token-aware `stream`/`endobj` scan (`/Title (stream)`, `(endobj)`, hex, comments + stream-stripped `/Info`)
  3. `P1-3`: C-speed views + trie prefilter + 2048-char chunked DP + 100x Flate ratio guard (`<10 MB` RAM on 200K `'a\u0301'` and 4,623 B PDF bomb)
  4. `P2-1`: `U+FFFD` class-1 views (PDF `\xff`/`\377`/hex + CS-33/CS-34 caught, PDFDocEncoding clean)
- Also independently confirm `3x -I` `run_all.py` (`448/448`), `audit-check --safety-scan --include-host-hygiene`, `0` host paths / internal IDs / secrets, and Lean `leanchecker --fresh RC=0` on `Sop12` (`11/11 []`) & `Law2b` (`11/11 []`).

## Output
1. Write full report to `$HOME/Projects/expedition/verification/reports/AUDIT_WAVE_B_ALETHEIA_R7_DEC04.md` (with verdict `PASS` or `FAIL`, P0/P1 counts, SHA-256, exact commands).
2. Clean up `$HOME/.cache/aletheia-snaps/aletheia_r7_audit/`.
3. DO NOT push to GitHub (coordinator will dispatch clean shipper after PASS).
4. Post `<=8L / <=1,500 B` `[done]` message to `@coordinator` with report path, SHA-256, and verdict, then call `swarm_wait`.
