# Package `Foundation-0/math0` Study PR: `studies/erdos23-odd-girth-7-sharp/`

You are staging a clean, CI-green, `apros`-compliant git branch in an NVMe worktree for `Foundation-0/math0`. Do NOT push or run `gh pr create` (the coordinator will push and open the PR standalone).

## Step 1 — Read Mandatory Writing Skill & Existing `math0` Study Layout
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and check `[REDACTED_SECRET:unix_home_path]/Projects/math0/studies/` to match exact directory/CI/Lean conventions, including `.github/workflows/`!).
2. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/REFEREE_ERDOS23_E2E_ASTRA.md` (`23 lines`).

## Step 2 — Create Clean NVMe Worktree
1. In `[REDACTED_SECRET:unix_home_path]/Projects/math0`, run `git fetch origin main` (read-only/local fetch if needed, or branch cleanly from `origin/main`).
2. Create worktree `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/math0_erdos23_girth7` on new branch `study/erdos23-odd-girth-7-sharp` from `origin/main` (if the worktree or branch already exists, clean and recreate cleanly).

## Step 3 — Stage `studies/erdos23-odd-girth-7-sharp/`
Copy from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi277_opus56_frontier/erdos23/`:
- `Erdos23EndToEnd.lean`
- `Erdos23Bounds.lean`
- `verify_erdos23.py`
- `REPORT_ERDOS23.md`

**Apply ALL 5 remaining P1/P2 edits from `REFEREE_ERDOS23_E2E_ASTRA.md` to the staged `REPORT_ERDOS23.md`:**
1. **P1 (Section 6, lines 145-146):** Fix `B_code = 2 * max sum m_a x_a` (include the factor of 2!) and remove the erroneous `W_11` addition from the numerator so Section 6 matches `verify_erdos23.py` verbatim!
2. **P1 (Section 6, line 147):** Remove/correct the false component-wide half-integrality assertion (a looped vertex adjacent to a loopless vertex admits `(1/2, 0)`!) so the justification accurately matches the exact LP / half-integral extreme points actually used in `verify_erdos23.py`.
3. **P2 (Section 5):** Remove the overbroad "certificate-independent" phrasing in the heading and opening sentence (qualify accurately for `w > 0`, and note `w` is evaluated at the maximizing `F`!).
4. **P2 (Section 8):** Clarify that Lean proves exhaustive coverage directly over all admissible 5-point colourings (`enumA_ok` / `enumB_ok`), independently of the 127-entry canonical table list.
5. **P2 (Section 1):** Confirm exact attribution: Erdos (1986), "Two problems in extremal graph theory", Graphs Combin. 2:189-190, Conjecture 14.12 & ref [75] in Furedi-Simonovits (`arXiv:1306.5167`, p. 84), also posed on `erdosproblems.com/23`.

Write `studies/erdos23-odd-girth-7-sharp/README.md` AND `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/math0_erdos23_girth7/PR_BODY_ERDOS23.md` (note: do NOT commit `PR_BODY_ERDOS23.md` — save it to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/PR_BODY_ERDOS23.md` instead!) following **`apros`** strictly:
- Raz's authentic voice (plain, clear, dense mathematical substance, zero stock intros, zero hype, zero em dashes `U+2014`, zero en dashes `U+2013`, ZERO internal/model/vendor/CLI names or `/home/` paths!).
- Highlight exact verified results:
  - End-to-end zero-import Lean 4 finite-graph proof (`Erdos23EndToEnd.lean`, Lean 4.36.0 + 4.37.1 + `leanchecker --fresh`, `[propext, Classical.choice, Quot.sound]` only, 0 `sorry`, 0 `native_decide`):
    - `Erdos23E2E.erdos_odd_girth_7_bipartization`: every simple `{K_3, C_5}`-free graph on `N` vertices satisfies `D_2(G) <= N^2 / 49` (resolving the `k = 3` case of Erdos's 1986 odd-girth bipartization conjecture, Conj. 14.12).
    - `Erdos23E2E.c7_blowup_sharp`: balanced `C_7` blow-up sharpness `D_2 = m^2 = (7m)^2 / 49` for every `m`.
    - `Erdos23E2E.erdos23_low_c5_bipartization`: every triangle-free graph with `#C_5(G) <= N^5 / 60000` satisfies `D_2(G) <= N^2 / 25`.
  - Exact rational verifier (`verify_erdos23.py`, 3-mode identical, 0 floats, 0 bare `assert`s) including the 38-weight order-6 flag-SDP obstruction (`3728561333/80150983996 > 93/2000`).
  - Honest Law-4 prior-art summary (104 forward-citing works scanned via OpenAlex + `arXiv:1306.5167` + `erdosproblems.com/23` + EFPS 1988 + BCL 2021; no prior proof found for `k = 3` odd-girth >= 7 or the `#C_5` threshold).

## Step 4 — Verification & Clean Local Commit
1. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes` on `studies/erdos23-odd-girth-7-sharp/README.md`, `studies/erdos23-odd-girth-7-sharp/REPORT_ERDOS23.md`, and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/PR_BODY_ERDOS23.md` -> MUST pass with `0F/0W`!
2. Run BOTH Lean 4.36.0 and Lean 4.37.1 (`TMPDIR=[REDACTED_SECRET:unix_home_path]/.cache/aletheia-tmp`) on `Erdos23EndToEnd.lean` AND `Erdos23Bounds.lean`, AND run 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_erdos23.py` inside the worktree!
3. Check `rg` for ZERO `/home/`, ZERO model/vendor/CLI/internal names, ZERO em/en dashes (`\x{2014}|\x{2013}`), and check if any `math0` repo CI workflow scripts should also pass cleanly.
4. Commit cleanly in `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/math0_erdos23_girth7` with:
   `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`
5. Return a crisp <=20 line receipt with branch name, commit SHA, file list, `verify_apros_gate.py` result, and Lean/R4 verification status!
