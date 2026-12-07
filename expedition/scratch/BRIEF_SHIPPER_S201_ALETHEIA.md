# Ship `Track S201` (`PASS 0H/1M`, `358/358` Mutate) `research_dag.py` & `aletheia research-verify` PR to `Foundation-0/aletheia` (`shipper-s201-aletheia`)

## Mission (`SOP-14` + `SOP-15`, STRICTLY CPU-ONLY — ZERO GPU/CUDA/PyTorch/Claude!)
Promote our 2-CLI non-Claude R8-audited (`PASS | 0H/1M/14L`, `vibe 0H/0M/0L`, `AUDIT-S201-RESEARCH-DAG-R8.md` `0f1f1c2b...`) pure-stdlib `research_dag.py` (`SubTrackBudget`, exact SHA-256 reverse-offset `CitationSpan`, `ConflictNode`, `GapHandoff`, strict printable-ASCII allowlist + scoped RTL BiDi safety, and `runner-strips`/`rejudge-from-main`/`outside-guard` full-ancestor `O_NOFOLLOW` proof-harness checks) from `$HOME/Projects/expedition/track-s201-research-dag/` into a clean public PR on **`Foundation-0/aletheia`**!

## Strict Pre-Flight Checks
1. Verify `gh repo view Foundation-0/aletheia --json isPrivate,defaultBranchRef` (`isPrivate == false`!), enumerate existing branches & open PRs (`SOP-9`), and check `gh api repos/Foundation-0/aletheia/code-scanning/default-setup --jq .state 2>/dev/null` (if `"configured"`, do NOT add duplicate `codeql.yml`!).
2. Clone fresh into `$HOME/Projects/expedition/scratch/pr_aletheia_s201` (delete cleanly after PR + CI GREEN; NEVER mutate `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine/`!).
3. Read `$HOME/Projects/expedition/track-s201-research-dag/PATCH_READINESS_REPORT.md` (`ed1f367e...`) and cleanly wire `aletheia/research_dag.py`, CLI subcommand `aletheia research-verify`, `tests/test_research_dag.py`, and docs/README into `Foundation-0/aletheia`!
   - Also fold the tiny 1-line non-blocking `R8-M1` polish (`research_dag.py:875` covering `"The measurement failed."` / `"No, it failed."`) cleanly and verify ALL existing `Foundation-0/aletheia` test suite + new `research_dag` tests (`19+` tests, `71+` negative controls!) pass `3x -I` bit-identically!
4. **HARD PUBLIC HYGIENE GATES (`SOP-13`/`SOP-14`/`SOP-15`):**
   - **ZERO internal IDs** (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#50xx`, `unix_home_path`) anywhere in commits, PR title/body, code, README, or tracker comments! *(Keep public `aletheia` Cave-Shadow terms only if already used natively in `Foundation-0/aletheia` itself, zero internal track/queue/audit IDs!)*
   - **ZERO ELFs / weights / `__pycache__` / `.pyc` / symlinks.**
   - Run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) full test suite + `PYTHONPATH=. python3 -B -m aletheia audit-check <SINGLE_PATH> --safety-scan --include-host-hygiene` PASS on ALL added/modified files (NEVER `-I` on `audit-check`!).
   - Use `git commit -s` (NO `--draft`, NO `--admin`, NO `--force`). Wait for ALL GitHub Actions CI + CodeQL checks on the PR to turn GREEN!
   - Update (or open if absent) the `Foundation-0/aletheia` Breakthrough Tracker issue (`SOP-15`, `0` internal IDs, verified remotely!).
   - Never touch `track-s201-research-dag/` or `AUDIT_LOG.md`. Remove `$HOME/Projects/expedition/scratch/pr_aletheia_s201` after PR + CI GREEN.

## Handoff
Keep context `< 240K`. Post a **`<= 8`-line and `<= 1,500 B`** `@coordinator [done]` summary with live PR URL, HEAD OID, CI+CodeQL counts, tracker URL, `3x -I` & `audit-check` PASS, and cleanup confirmation, AND call `swarm_wait` in the same final turn!
