You are shipping an independently audited pure-mathematics Fast Matrix Multiplication & Oblique Tensor deliverable (`8` exact scheme improvements, `58` oblique identities, `7` mod-4 lifting obstructions, `90` zero-axiom Lean 4.37.1 theorems across 4 modules) to `Foundation-0/math0`, remediating the 2 audit items before pushing!

### Source Deliverable (READ-ONLY — NEVER mutate source!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local49_fast_ultra_fmm_oblique_cross/deliverable`
- Verified `166/166` SHA256SUMS, `90` zero-axiom Lean theorems (`leanchecker --fresh` 4/4 PASS), `0/0` strict `apros` on all 3 `.md` files, zero C++ `cpp/int-overflow` hazards!

### Target Repo & Branch
- Repo: `Foundation-0/math0`
- Branch: `feat/fmm-oblique-and-lifting-obstructions` (fresh off `origin/main`)
- Path in repo: `studies/fmm-oblique-and-lifting-obstructions/` (matches canonical `studies/` layout like PR #421!)

### Exact Protocol
1. **Log Staged Upstream Reader Fixes (`SOP-23` — ZERO 3rd-party PRs opened!):**
   - Inspect the last 30 lines of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md` to match its exact table/entry format.
   - Append concise `STAGED (awaiting PI approval)` entries for:
     (a) `peer_contributions/sparse_reader.patch` & `peer_contributions/rational_parity.patch` (from FMM oblique/fastmatrixmultiplication deliverable — `8` sparse + `5` parity reader failures fixed; zero 3rd-party PR opened, awaiting PI approval), AND
     (b) `jschmied/slrn#135` draft technical comment on `O(d)` gauge obstruction for cross-executor cartridge exchange (`H4/D3`, Procrustes / canonical `W_0` arm, logged for PI review only — zero GitHub post made).
2. **Clone & Copy Deliverable:**
   - Clone `Foundation-0/math0` into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr90_math0_fmm_oblique`.
   - Verify source baseline `sha256sum -c SHA256SUMS` is `166/166 OK`.
   - Copy ONLY the exact 167 files (166 hashed + `SHA256SUMS`) from `deliverable/` into `studies/fmm-oblique-and-lifting-obstructions/` inside the clone.
3. **Remediate Audit Gate-3 Bare `assert`s IN THE PR COPY ONLY:**
   - Replace the 19 bare `assert` statements in:
     - `src/strip.py` (12 bare asserts)
     - `src/identities.py` (5 bare asserts)
     - `src/reduced.py` (2 bare asserts)
     with explicit `if not (...): raise ValueError("...")` checks (preserving exact logic!).
   - Verify via AST scan (`python3 -I -B`) that **ZERO `ast.Assert` nodes** remain anywhere across `src/*.py` and `tests/*.py`!
4. **Full Clean Verification Inside PR Copy (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`):**
   - Run `./reproduce.sh` inside `studies/fmm-oblique-and-lifting-obstructions/` and confirm exit 0 (and byte-identical `results/`).
   - Run verifiers under `-I -B`, `-I -O -B`, and `-I -B -W error` (all exit 0!).
   - Clean all generated build artifacts (`.lake/`, `__pycache__/`, `*.o`, compiled binaries, temp files) so ONLY the exact 166 manifest files + `SHA256SUMS` remain!
   - Recompute `SHA256SUMS` over the exact 166 files (updating only the 3 modified `src/*.py` hashes) and confirm `sha256sum -c SHA256SUMS` passes **166/166 OK**!
5. **Hygiene & Prose Gate:**
   - Case-insensitive grep across all added files (excluding `seeds/LICENSE.flips:674` GNU license boilerplate URL) for `/home/|sprint_dec|local4[0-9]|local5[0-9]|lpi-|exp-q|sop-|cs-|track s|\.html|co-authored-by`: **0 matches**!
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <md> --dupes --strict` on `README.md`, `MATHEMATICS.md`, and `PORTAL_EXCAVATION.md` (`0/0` each!).
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` briefly and draft a crisp, honest PR body `/tmp/pr90_body.md` in Raz's voice reporting the 8 exact scheme improvements, 58 oblique identities, 7 mod-4 lifting obstructions, 90 zero-axiom Lean 4.37.1 theorems, and explicit scope limits (no global minima claimed, no lower general small-shape ranks claimed, Issue #37 honestly cited, staged upstream reader patches held for review). End with exactly one footer line:
     `> Automated posting by agentic team with human oversight.`
   - Run `verify_apros_gate.py /tmp/pr90_body.md --dupes --strict` (`0/0` required!).
6. **Commit, Archive Check, Push & Open PR:**
   - Stage via `git add -f`, commit with `--author="shahid arifuddin <shahid@askaconsult.com>"` (NO `Co-Authored-By` trailer!).
   - Verify `git archive HEAD:studies/fmm-oblique-and-lifting-obstructions | tar -x -C /tmp/pr90_check && (cd /tmp/pr90_check && sha256sum -c SHA256SUMS)` passes **166/166 OK**!
   - Push `git push -u origin feat/fmm-oblique-and-lifting-obstructions` and open PR against `Foundation-0/math0:main`.
   - Re-fetch live PR body (`gh pr view <PR_NUM> --repo Foundation-0/math0 --json body -q .body > /tmp/pr90_live.md`) and confirm `verify_apros_gate.py /tmp/pr90_live.md --dupes --strict` passes `0/0`!
7. **Watch ALL CI & CodeQL Checks:**
   - Run `gh pr checks <PR_NUM> --repo Foundation-0/math0 --watch` (up to 6 min). Confirm ALL CI & CodeQL checks pass 100% GREEN!
8. **Clean Teardown & Receipt (`<=35` lines):**
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr90_math0_fmm_oblique` (`chmod -R u+w` first), `/tmp/pr90_*`.
   - Verify source tree `sha256sum -c SHA256SUMS` is still `166/166 OK` untouched!
   - Write receipt to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local49_fast_ultra_fmm_oblique_cross/NANO_SHIP_LOCAL49_RECEIPT.md`
     with PR URL, commit SHA, 19 bare-assert replacements confirmed, `UPSTREAM_PR_QUEUE.md` entries confirmed, `166/166` `git archive` OK, `0/0` live `apros`, and 100% GREEN CI status.
