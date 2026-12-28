# Ship Audited Study to `Foundation-0/math0` — 116 Zero-Axiom Hamming Covering-Code Lower Bounds (`studies/hamming-covering-code-lower-bounds/`)

You are a clean git-and-PR shipping worker (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`). Ship the audited study package from:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local19_open_conjecture_resolution/deliverable`
to **`Foundation-0/math0`** under `studies/hamming-covering-code-lower-bounds/` via a clean branch + PR (do NOT modify any file inside the source `deliverable/` directory!).

## Mandatory Verification & Shipping Steps
1. **Source Integrity & Clean Scan (Read-Only):**
   - Run `sha256sum -c SHA256SUMS` inside the source `deliverable/` (`20/20 OK`).
   - Confirm ZERO `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`, `/home/`, `/Users/`, or internal IDs (`LOCAL19`, `LPI-`, `SOP-`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`).
2. **Duplicate PR Check & Clean Clone:**
   - Check `gh pr list --repo Foundation-0/math0 --state all --limit 30 --json number,title,headRefName` to ensure no duplicate PR exists for `hamming-covering-code-lower-bounds`.
   - Clone `Foundation-0/math0` cleanly into `$HOME/.cache/aletheia-snaps/pr56_math0_covering116/` (`git clone --depth 1 https://github.com/Foundation-0/math0.git ...`), create branch `study/hamming-covering-code-lower-bounds` from `main`.
3. **Copy, Force-Add Any Gitignored Checksummed Files & Verify Committed Tree:**
   - `mkdir -p studies/hamming-covering-code-lower-bounds && cp -a [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local19_open_conjecture_resolution/deliverable/. studies/hamming-covering-code-lower-bounds/`
   - Verify `sha256sum -c SHA256SUMS` inside `studies/hamming-covering-code-lower-bounds/` (`20/20 OK`).
   - `git add -f studies/hamming-covering-code-lower-bounds/` (to prevent `.gitignore` from swallowing any checksummed `.log`/`.txt` files!) — verify `git status --short` contains EVERY file in `SHA256SUMS` plus `SHA256SUMS` itself, and ZERO untracked/junk files!
   - Commit cleanly with author `shahid arifuddin <shahid@askaconsult.com>` (ZERO `Co-Authored-By`, ZERO model/vendor/CLI names, ZERO internal IDs), e.g. `"Add 116 certified lower bounds for q-ary Hamming covering codes with zero-axiom Lean proofs"`.
   - Verify committed archive: `mkdir -p /tmp/pr56_tree_check && git archive HEAD:studies/hamming-covering-code-lower-bounds | tar -x -C /tmp/pr56_tree_check && (cd /tmp/pr56_tree_check && sha256sum -c SHA256SUMS)` (`20/20 OK`!).
4. **Push, Draft & Gate PR Body (`apros`), Open PR & Verify Live Body:**
   - Push branch `study/hamming-covering-code-lower-bounds` to `origin`.
   - Write PR body to `/tmp/pr56_covering116_body.md` in crisp, restrained British-English prose (summarizing the 3-free-coordinate inequality, 116 lower-bound improvements including all 58 entries of Marosi's Table 2, 4 in Gijswijt & Polak's Table 3, 54 Kéri entries, and $K_5(9,3) \ge 355$ on Leaps in Bounds, up to $+28.1\%$ at $K_{21}(8,4) \ge 4212$, zero-axiom `Init`-only Lean 4.37.1 verification with `leanchecker --fresh -v Cubes`, C++/Python 3-mode parity + corruption rejections, and honest Law-4 scope). NO internal IDs, NO `/home/` paths, NO em-dashes `—`, NO model/vendor/CLI names! End with EXACTLY ONE closing line:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" /tmp/pr56_covering116_body.md --dupes --strict` (`0` failures, `0` warnings!).
   - Open PR with `gh pr create --repo Foundation-0/math0 --base main --head study/hamming-covering-code-lower-bounds --title "Add 116 certified lower bounds for q-ary Hamming covering codes with zero-axiom Lean proofs" --body-file /tmp/pr56_covering116_body.md`.
   - Fetch live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body --jq .body > /tmp/pr56_covering116_live.md` and re-run `verify_apros_gate.py /tmp/pr56_covering116_live.md --dupes --strict` (`0` failures, `0` warnings!).
5. **Watch CI & Clean Up:**
   - Watch CI with `gh pr checks <num> --repo Foundation-0/math0 --watch` until ALL checks pass!
   - Remove `$HOME/.cache/aletheia-snaps/pr56_math0_covering116/`, `/tmp/pr56_covering116_body.md`, `/tmp/pr56_covering116_live.md`, and `/tmp/pr56_tree_check/`.
   - Confirm source `deliverable/` still passes `sha256sum -c SHA256SUMS` untouched (`20/20 OK`).
6. **Receipt:** Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local19_open_conjecture_resolution/NANO_SHIP_LOCAL19_RECEIPT.md` (`<= 35 lines`) with PR URL, commit SHA, `git archive` checksum result, `apros` staged & live results, and CI checks table.
