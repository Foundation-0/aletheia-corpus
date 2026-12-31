# Public PR Ship Brief — `Foundation-0/math0` (`studies/j3o-g9-supremum/`)

## Mandatory Skills & Rules (Read First!)
Before drafting ANY public text (`README.md`, PR title/body, or `#54` tracker comment), you MUST read:
1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
2. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md`
3. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`

Follow `apros` strictly: Raz's voice, British spelling where natural, direct causal prose, ZERO em dashes (`—`) or en dashes (`–`), ZERO `@`-mentions, ZERO internal IDs (`OPUS-68*`, `LPI-*`, `SOP-*`, `CS-*`, `EXP-Q*`, `AUDIT-*`, `KG-*`, `Track S*`), ZERO model/vendor/CLI names (`astra`, `codex`, `opus`, `claude`, `gemini`, `mistral`, `vibe`, `qwen`, `gpt-6`, `openai`), and ZERO `/home/<user>` host paths.
End BOTH the PR body and the `Foundation-0/math0#54` tracker comment with the exact line:
`Posted via an automated research workflow on behalf of ahrazzle.`

## Source Directory (Keep Source Immutable; Edit Only in Staging)
- Source dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus68_j3o_g9_supremum`
- Source files:
  - `MANUSCRIPT.md`
  - `OPUS68_J3O_G9_SUPREMUM_REPORT.md` (reference only; replace with clean public `README.md` in PR)
  - `verify_j3o_g9_supremum.py`
  - `mutate_j3o_g9_supremum.py`
  - `run_r4.py`
  - `AUDIT_OPUS68C_DELTA_VERDICT.md` (blinded delta audit verdict: `PASS_WITH_FIXES | P0:0 | P1:0 | P2:3`; read to verify the 3 tiny P2 fixes below)
- Staging clone dir: `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/opus68_math0` (cleanly clone `Foundation-0/math0` default branch, create branch `study/j3o-g9-supremum`, target folder `studies/j3o-g9-supremum/`).

## Required Surgical P2 Polish (in Staged Copy Only!)
Apply ALL 3 minor P2 findings from `AUDIT_OPUS68C_DELTA_VERDICT.md` cleanly in `studies/j3o-g9-supremum/`:
1. **P2-A (`verify_j3o_g9_supremum.py` around line 613):** Fix the printed `S.adjugate_form` note from `|conj(e) m-e p|` to `|e m-conj(e) p|` to match the exact polynomial computed at lines 608-612 and `MANUSCRIPT.md` lines 91 & 115.
2. **P2-B (`mutate_j3o_g9_supremum.py` around lines 103 and 115):** Cases 79 and 90 (0-based) currently apply the identical `80/81 -> 79/81` source replacement in `eval_even` (testing groups `W` vs `K`). Give one of those two cases a distinct mutation (e.g., changing `80/81` to a distinct fraction or mutating a distinct constant in the relevant branch) and verify programmatically that all `107` mutation cases produce **`107` distinct mutated sources** and **`107/107` are killed on their assigned check** (`0` survivors, `0` misattributed)!
3. **P2-C (`README.md` + `SHA256SUMS.txt` + `run_r4.py` + `MANUSCRIPT.md`):**
   - Replace `OPUS68_J3O_G9_SUPREMUM_REPORT.md` with a clean public `README.md` in `studies/j3o-g9-supremum/` (written per `apros`, `0/0` strict; clearly stating exact theorems proved: exact supremum `(50053 + 95489*sqrt(2329))/6718464` of `||G_9(A,B,C)||^2` over spin-1 triples on the normalized spheres, explicit sharp local maximum on normalized spheres, exact global bracket `v <= sup <= 3v` for general traceless `C` with `sup = v` explicitly left open, reproduction commands, and cross-links to `Foundation-0/math0#521` and `#527`).
   - Update `run_r4.py` to reference `README.md` instead of `OPUS68_J3O_G9_SUPREMUM_REPORT.md`, and audit `MANUSCRIPT.md` so any reference to `OPUS68_J3O_G9_SUPREMUM_REPORT.md` or `REPORT.md` points to `README.md` and `MANUSCRIPT.md:288` explicitly specifies local maximum on the normalized spheres (and zero internal IDs, model/vendor/CLI names, or host paths appear anywhere in `studies/j3o-g9-supremum/`).
   - Run `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --write` (using `--jobs 4` max so host CPU stays moderate!), then generate `SHA256SUMS.txt` covering all 6 files (`MANUSCRIPT.md`, `README.md`, `verify_j3o_g9_supremum.py`, `mutate_j3o_g9_supremum.py`, `run_r4.py`, `R4_RECEIPT.json`), then run `python3 -I -B run_r4.py --check` AND `sha256sum -c SHA256SUMS.txt` (both MUST exit `0`, with `0` `__pycache__` files/dirs).

## Pre-Push, Live PR, CI, Fresh-Clone & Hygiene Gates
1. Check `gh pr list --repo Foundation-0/math0 --state open` and `git ls-remote --heads` first so branch `study/j3o-g9-supremum` and path `studies/j3o-g9-supremum/` have zero collisions. Also inspect `Foundation-0/math0#521`, `#523`, `#527`, and `#54` briefly so cross-references are exact.
2. Run `$HOME/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on staged `README.md`, staged PR body file, and staged `#54` comment file — ALL MUST PASS **`0/0`** before pushing/posting!
3. Run leak scan across the entire `studies/j3o-g9-supremum/` tree + PR body + `#54` comment: ZERO `/home/`, ZERO `OPUS-68`/`LPI-`/`SOP-`/`CS-`/`EXP-Q`/`AUDIT-`/`KG-`/`Track S`, ZERO model/vendor/CLI names (`astra`, `codex`, `opus`, `claude`, `gemini`, `mistral`, `vibe`, `qwen`, `gpt-6`, `openai`), ZERO `__pycache__` or `.pyc`.
4. Push `study/j3o-g9-supremum` to `Foundation-0/math0` and open a clean PR via `gh pr create`.
5. Wait for GitHub CI checks on the PR (`gh pr checks <num> --repo Foundation-0/math0 --watch` or bounded loop) until all checks pass GREEN (fix immediately if any check fails!).
6. Perform a **fresh shallow clone** of `study/j3o-g9-supremum` into `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/opus68_math0_fresh`, verify `6/6` file SHA-256 parity (`sha256sum -c SHA256SUMS.txt`) and `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check` (`exit 0`, `0` `__pycache__`), then delete the fresh clone!
7. Post a concise, `apros 0/0` tracker update comment on `Foundation-0/math0#54` linking the new PR.
8. Fetch the LIVE PR body and LIVE `#54` comment back from GitHub (`gh pr view`, `gh api`) and re-run `verify_apros_gate.py --dupes --strict` on the live text (`0/0` PASS).
9. Update canonical expedition trackers cleanly (NO `/home/<user>` paths!):
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md` (add live PR URL, commit SHA, CI status, and `apros 0/0`)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` (update relevant entry with shipped PR URL + commit SHA)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md` (append `AUDIT-OPUS68C-SHIP-20261231` entry with delta audit `30491a87ceeb`, live PR URL, commit SHA, CI status, fresh-clone SHA check, `apros 0/0`, and `STAGING_OPUS68_DELETED_OK`)
   - Check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` open count stays `<= 25` (archive/mark shipped if `OPUS-68` has an open row).
   - Run `$HOME/.local/bin/aletheia diagnose` (confirm `HEALTHY`).
10. Delete BOTH `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/opus68_math0` and `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/opus68_math0_fresh` and verify neither exists (`STAGING_OPUS68_DELETED_OK`).

## Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus68_j3o_g9_supremum/SHIP_OPUS68_RECEIPT.md` (`<= 80` lines) containing:
- Live PR URL, branch, exact commit SHA, CI check table, and `#54` comment URL.
- Confirmation of all 3 P2 fixes (`P2-A`, `P2-B` with `107/107` distinct mutated sources killed, `P2-C` `6/6` `SHA256SUMS.txt`).
- Fresh-clone `sha256sum -c SHA256SUMS.txt` and `run_r4.py --check` RC=0 results.
- `verify_apros_gate.py --dupes --strict` staged & live results (`0/0`), leak-scan `0`, `aletheia diagnose` health, canon file hashes, and `STAGING_OPUS68_DELETED_OK`.
