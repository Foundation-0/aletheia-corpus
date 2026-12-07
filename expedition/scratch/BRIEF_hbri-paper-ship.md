# Brief: hbri-paper-ship

Role: Surgical final-polish + blinded diff-verify + public publisher for `Foundation-0/hbri-platos-key` (PI explicitly approved: "plato's key adjacent research is hot right now, let's publish our own work on the area including the findings we arrived at regarding the underlying mechanisms and mathematical/geometric structures that lead to the existence of plato's key").

## Context & Required Profiles
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` and `$HOME/.agents/skills/apros/SKILL.md` (`SOP-24` for repo description & Issue `#1`).
- Read `$HOME/Projects/expedition/verification/reports/AUDIT_HBRI_PAPER_R2_DEC05.md` (`sha256:b20b7b67...`).
- Local repo: `$HOME/Projects/expedition/publish/hbri-platos-key/` (`commit a03a612b`, `0|0|2` hermes / `0|0|0` vibe, ONLY 1 bibliography title typo `P1-1`!).

## Tasks
1. **Fix `P1-1` + `P2-1..2` (Do NOT touch `lean/HBRIIntertwiner.lean` or `python/` so Lean `353/353 []` & Python exact-Q stay bit-exact!):**
   - `P1-1`: Fix `wu2026rsinfer` (`arXiv:2612.05815v1`) at `paper/references.bib:69` & `PAPER.md:203` (and check `paper/main.tex` / `README.md`) to exact title `"RSInfer: Re-architecting LLM Serving Engines for Fast, Safe, and Accountable Self-Improvement"`.
   - `P2-1`: Wrap `tab:exactq_sep` (`paper/main.tex:239-258`) cleanly with `\resizebox{\linewidth}{!}{...}` so zero overfull hbox risk.
   - `P2-2`: Fix `sharma2026ladybug` URL/attribution (don't conflate `blog.ladybugmem.ai` with `latentpedia.org`) & `cheng2026platoskey` subtitle accurately across `references.bib` and `PAPER.md`.
2. **Re-Verify 100% + Blinded Diff Verification:**
   - Regenerate sorted `SHA256SUMS` and run `sha256sum -c SHA256SUMS` (`17/17 OK`).
   - Run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_hbri_exact_q.py --check` + `test_hbri_exact_q.py`, confirm `lean/HBRIIntertwiner.lean` SHA-256 unchanged, run `aletheia audit-check --safety-scan --include-host-hygiene --lean-audit` (`18/18` PASS, `0` leaks/paths/internal IDs, `WEIGHTS=0`, `ELF=0`, `DOT_LAKE=0`, `PYCACHE=0`).
   - Commit cleanly (`dirty=0`).
   - Run a fast blinded diff check (`scripts/ext_worker_run.py` with `vibe/mistral-large-4-0` or `hermes/deepseek-v4.1-flash-1017`, 0-Claude, clean neutral prompt) on the tiny `a03a612b..HEAD` diff + `SHA256SUMS` confirming `0 P0 | 0 P1` (`CLEAR_FOR_PUBLIC_RELEASE`). Append brief R3 micro-verdict to `AUDIT_LOG.md`.
3. **Publish LIVE PUBLIC `Foundation-0/hbri-platos-key` (`BypassSandbox` standalone `gh`/`git push` commands — NEVER chain `&&`/`;` on unsandboxed push/gh!):**
   - Check if `Foundation-0/hbri-platos-key` exists (`gh repo view`). If not, create public repo `Foundation-0/hbri-platos-key` (`--public`, concise `apros` description, zero internal IDs).
   - Push `main` cleanly (`1` or clean history, `dirty=0`).
   - Check `gh api repos/Foundation-0/hbri-platos-key/code-scanning/default-setup --jq .state 2>/dev/null`; set `not-configured` if appropriate per `SOP-14`.
   - Open Issue `#1` (Breakthrough Tracker per `SOP-15`, authentic `apros` prose, `0` internal IDs/host paths) summarizing the verified theorems (`353/353 []` Pure-Init Lean `4.36.0`), exact-Q suite, and open frontier questions.
   - Verify unauthenticated `HTTP 200` on `https://github.com/Foundation-0/hbri-platos-key` & `README.md`, `isPrivate: false`, `main` SHA parity!
4. Write receipt to `$HOME/Projects/expedition/scratch/HBRI_PAPER_PUBLIC_LIVE_RECEIPT.md`.

## Constraints
- Only push after `0 P0 | 0 P1` diff confirmation and `18/18 audit-check PASS`!
- Final turn: `post_message` (`<=8L / <=1,500 B` `[done]` with live GitHub URL, `main` SHA, Issue `#1` URL, `HTTP 200`, receipt path + SHA-256) + `swarm_wait`.
