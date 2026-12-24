# Brief: `upstream-sop23-publisher` — Item 2 of 3: Verified `SOP-23` Upstream Bug Reports (`whitecircle/halo` & `lamm-mit/FormalGen`, `$0` Spend)

## 1. Mission & Strict `SOP-23` / `SOP-24` / `H4` Discipline
PI explicitly signed off on filing verified 3rd-party upstream bug reports on:
1. **`whitecircle/halo`** (`v1.3.1` 4 verified code bugs + empirical `hopper-1.3.1` SM90 cuDNN 9.19 SDPA fallback + AdamWBF16 SR convergence regression)
2. **`lamm-mit/FormalGen`** (`@84c9d2a5`: `lean_static.py:429` `nonempty_O` vacuity bug where `10/11` empty fibers pass + concise exact-$\mathbb{Q}$ Timoshenko/Schur reproducibility note)

**NON-NEGOTIABLE `SOP-23` & `H4` RULES:**
- **Strict `H4` (`0` Claude):** ZERO Claude models/CLIs on `whitecircle/halo` (RL/training infrastructure). Use non-Claude blinded peer (e.g., `devin` RO `data/devin_ro_config.json`, `qwen`, or `vibe` RO via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --read-only`) with **ZERO model/vendor/tier/CLI names in the blinded review prompt**!
- **Mandatory `apros` (`SOP-24`):** Load `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `references/source-examples.md` (bounded). Write naturally, concisely, constructively, in Raz's voice — zero generic AI filler, zero performative politeness, high technical signal.
- **Strict Privacy & Hygiene (`0` Leaks):**
  - ZERO internal IDs (`Track S*`/`EXP-*`/`KG-*`/`SOP-*`/`CS-*`/`AUDIT-*`/`#73xx`/`LPI-*`/`Portal 549`)
  - ZERO private repo slugs (`halo-private`, `wc-opti`, `wc-spec`, `wc-showcase`, `aletheia-corpus`) or private checkpoints/datasets
  - ZERO `/home/<user>` paths, ZERO `chabi/` touches, ZERO secrets, `PYTHONDONTWRITEBYTECODE=1`, `python3 -I -B`, `<200K` ctx.
- **GitHub Auth Hygiene:** Check `gh auth status` first; remember original active user (`orda-aska`), switch cleanly via `gh auth switch --user ahrazzle` to file BOTH upstream issues as `@ahrazzle` (the registered HALO competitor & researcher), and switch back via `gh auth switch --user orda-aska` at the end so local org automation stays unchanged!
- **Clean Cache Teardown:** Put blinded review snapshots under `$HOME/.cache/aletheia-snaps/upstream_sop23_audit/` and delete + `rmdir` cleanly post-verdict!

## 2. Target 1 — `whitecircle/halo` (`v1.3.1` Public Upstream Report)
1. **Duplicate, License & `CONTRIBUTING.md` Check:**
   - Query `gh repo view whitecircle/halo`, check `CONTRIBUTING.md` / `LICENSE` (via `gh api`), and list recent open/closed issues & PRs (`gh issue list -R whitecircle/halo --state all --limit 30`, `gh pr list -R whitecircle/halo --state all --limit 20`) to verify NONE of our 5 bugs are already reported or fixed on `competition`!
   - Re-verify the exact file paths & line numbers on public `whitecircle/halo@competition` (`f46dfdbb0bd1217101ed308fd449485d0602d01e`) by reading primary evidence from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_WC_HALO_V131_AUDIT_DEC09.md` (bounded `<=100L`) AND cross-checking those exact files via `gh api repos/whitecircle/halo/contents/<path>?ref=f46dfdbb0bd1217101ed308fd449485d0602d01e` (so every single line citation is 100% verified against public upstream `f46dfdbb`!).
   - Also check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_HALO_FT_META_V131_DEC09.md` (`<=35L`) ONLY for the generic public `hopper-1.3.1` vs `hopper-1.3.0` SM90 H200 cuDNN 9.19 SDPA fallback + AdamWBF16 SR `eval_loss` stall (`-0.1587` vs `-0.16716`, base invariant) — strip ALL private track/branch/dataset names!
2. **Draft Clean Upstream Issue(s) in `apros` Prose:**
   - Write crisp, concrete, actionable GitHub issue draft to `$HOME/.cache/aletheia-snaps/upstream_sop23_audit/ISSUE_WHITECIRCLE_HALO.md` (decide cleanly whether 1 well-structured consolidated `v1.3.1` bug report issue covering the 4 code bugs + `hopper-1.3.1` SM90 SDPA/SR note is cleanest — yes, 1 crisp high-signal issue with exact `file:line`, concrete minimal fix suggestions, and clear separation between static code defects and observed H200 `hopper-1.3.1` training regression is far cleaner than spamming 5 micro-issues!).
3. **Blinded Independent Verification (`PASS` Mandatory Before Posting!):**
   - Run an isolated read-only blinded peer review via `ext_worker_run.py --read-only` (non-Claude, e.g. `devin` RO or `qwen` or `vibe`, zero vendor/CLI names in prompt) checking: (a) technical accuracy against exact upstream code excerpts included in the snapshot dir, (b) `0` internal IDs / `0` private repo slugs / `0` `/home/` paths, (c) constructive `apros` tone. Address any valid critique and confirm `PASS`!
4. **Post Live Issue on `whitecircle/halo`:**
   - Using `gh auth switch --user ahrazzle`, create the issue via `gh issue create -R whitecircle/halo --title "..." --body-file ...`, capture exact issue URL & number!

## 3. Target 2 — `lamm-mit/FormalGen` (`@84c9d2a5`, Apache-2.0)
1. **Duplicate, License & `CONTRIBUTING.md` Check:**
   - Query `gh repo view lamm-mit/FormalGen`, check `CONTRIBUTING.md` / `LICENSE`, and list ALL open/closed issues & PRs (`gh issue list -R lamm-mit/FormalGen --state all --limit 30`, `gh pr list -R lamm-mit/FormalGen --state all --limit 20`) so we don't duplicate existing issues!
   - Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ARXIV_2611_41809_DEC09.md` (`27L`) AND fetch the exact public lines around `lean_static.py:429` via `gh api repos/lamm-mit/FormalGen/contents/...` (confirming exact file path, line numbers, and commit SHA on public `main`!).
   - Verify a crisp, self-contained 10-line Lean 4 / Python minimal reproduction showing why `nonempty_O` (`Nonempty (Σ p, O p)` / single-fiber witness vs `∀ p, Nonempty (O p)`) lets `10/11` empty fibers pass vacuously, plus the exact 1-line suggested fix and a concise verified note on the Timoshenko shear-ratio bound ($(\ell/r_o)^* = \sqrt{163075/4843} \approx 5.8028$) / Schur positivity check!
2. **Draft Clean Upstream Issue in `apros` Prose:**
   - Write to `$HOME/.cache/aletheia-snaps/upstream_sop23_audit/ISSUE_FORMALGEN.md` (zero internal IDs, zero `/home/` paths, natural `apros` prose).
3. **Blinded Independent Verification (`PASS` Mandatory Before Posting!):**
   - Run isolated read-only blinded peer review via `ext_worker_run.py --read-only` (zero vendor/CLI names in prompt) checking mathematical/code accuracy against the fetched `lean_static.py` lines, zero internal IDs/leaks, and tone. Address any critique and confirm `PASS`!
4. **Post Live Issue on `lamm-mit/FormalGen`:**
   - Post via `gh issue create -R lamm-mit/FormalGen --title "..." --body-file ...` (as `@ahrazzle`), capture exact issue URL & number!

## 4. Update Queue, Restore Auth & Deliver Receipt
1. Restore `gh auth switch --user orda-aska` cleanly and confirm `gh auth status`.
2. Update the corresponding 2 entries in `$HOME/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md` with the live public issue URLs & status `FILED_PUBLIC`!
3. Delete `$HOME/.cache/aletheia-snaps/upstream_sop23_audit/` + `rmdir` cleanly (`PYCACHE=0`, `chabi=0`).
4. Write compact `<=30L` receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_UPSTREAM_SOP23_FILED_DEC09.md` with:
   - Exact live GitHub Issue URLs for `whitecircle/halo` and `lamm-mit/FormalGen`
   - Duplicate/license/`CONTRIBUTING.md` check results
   - Blinded review verdict (`PASS` on both) & exact privacy/hygiene zero-leak receipt
   - Updated `UPSTREAM_PR_QUEUE.md` status
5. Post `<=8L / <=1,500 B` `[done]` mentioning `@coordinator` with both live issue URLs and receipt SHA-256, then call `swarm_wait` in the same final turn.
