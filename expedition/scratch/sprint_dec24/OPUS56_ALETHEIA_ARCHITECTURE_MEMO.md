# Aletheia architecture memo: three upgrades worth making (2026-12-25)

Paths starting `scripts/` or `hooks/` are in `~/.gemini/config/plugins/aletheia-research/`. `aletheia/` lines are at PR #174, commit `1823cd4`.

## 1. Run the live CLI from a fixed commit
**Problem.** Every `aletheia` call runs whatever is in the working folder of a feature branch.
- The launcher points at that folder (`~/.local/bin/aletheia:4`), and so do `scripts/kaizen_mechanical_sync.py:61` and `scripts/reanchor_receipt.py:290`.
- That folder is 53 commits behind `main` and has 18 uncommitted files. Run from `/tmp`, `cite-audit` and `research-verify` do not exist (exit 2), although both are on `main`.
- `python3 -m` looks in the current folder first. From a folder holding another `aletheia/`, the launcher ran that one instead (reproduced).

**Change.** Export a chosen commit to its own folder and point all three places at it. Add `-P` to the launcher's `python3` calls, which stops the current-folder lookup (checked: it still finds the right package). Print the engine commit in the `diagnose` JSON, so a receipt can be rerun on the same code.

**Do first.** Merge #173. On the expedition folder, `main` takes 4.3 s for `diagnose` and exits 1 on a false `CS-10` alert. #173 reports HEALTHY, and the WIP with the same speed work takes 1.4 s. Moving the CLI to `main` without #173 would turn the health check red.

## 2. Give checks a "not checked" result
**Problem.** `HEALTHY 100.0` includes checks that read nothing. The sync (`scripts/kaizen_mechanical_sync.py:658`) and the re-anchor receipt (`scripts/reanchor_receipt.py:295`) both ask for the confirmation-stall check (`--check-sop12`) but pass no board or transcript, so it scores 0 risk every time.

**Done in #174.** The pattern now says `not checked` (`aletheia/sop12_guard.py:818`), and the standalone command exits 2.

**Next.** Leave unchecked patterns out of the average in `diagnose` and show `checked=13/14` in both receipts. Then pass the live board. A full scan of the 19.5 MB board costs about 5 s, so remember the last byte read and scan only new lines.

## 3. Make the safety hook ask when it breaks
**Problem.** `hooks/deterministic_safety_pre.py:341` allows a command when its input cannot be parsed, and `:344` allows it when the hook crashes. Failing open suits the context and routing hooks (`hooks/frontier_routing_pre.py:344`), where a crash should not stop work. It does not suit the hook that guards destructive commands.

**Change.** In that one hook, return "ask" instead of "allow" on both paths, and have `scripts/runtime_doctor.py` report how often each hook failed open. Not done here: it changes what every running session is allowed to do, so it needs your decision.
