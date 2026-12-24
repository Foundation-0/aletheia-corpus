You are executing Wave 5 (Surgical Fix of ALL findings from both independent pre-publication referee reports) across BOTH `Foundation-0/math0` PR #310 (`study/erdos23-girth9-and-why-peels`) AND `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/alphaxiv_package/`.

Read the findings sections of:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/V2_SIGNOFF_ASTRA.md` (lines 1-115)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/V2_SIGNOFF_QWEN4MAX.md` (lines 75-94)

---

### PART 1: Fix `Foundation-0/math0` PR #310 (`study/erdos23-girth9-and-why-peels`) cleanly in a sparse worktree

1. Create a clean sparse worktree at `/tmp/wt_math0_pr310_fix` from `[REDACTED_SECRET:unix_home_path]/Projects/math0` on existing branch `study/erdos23-girth9-and-why-peels`:
   - Remove any stale `/tmp/wt_math0_pr310_fix` first (`git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 worktree prune`).
   - Use sparse checkout containing ONLY:
     - `studies/erdos23-odd-girth-9-and-stability`
     - `docs/FUTURE_BACK_UNLOCKS_ODD_GIRTH_AND_PINGPONG.md`
   - Verify `git status` is clean on commit `3d77f612e5812e7621a3790a53234f0ef7e55f75`.

2. **Fix P0-1 (`colour_obstruction` / `falsified` in `probe_erdos23_neighbors.py` and `ERDOS23_NEIGHBORS_CERT.json`):**
   - Inspect how `probe_erdos23_neighbors.py` computes/reports `colour_obstruction` and `falsified`, AND extract the **exact rational value of the pentagon correction multiplier `nu`** (from the B25 certificate payload inside `probe_erdos23_neighbors.py`, plus the exact verifier check enforcing `nu >= 0` — if the verifier does not already explicitly assert/check `nu >= 0` without bare `assert`, add an explicit `if nu < 0: raise ValueError(...)` check AND a tamper test for negative `nu`!).
   - Replace the false `k=5,6` colour-barrier assertion with the **true, sharp 3-point closed-odd-walk colour barrier**:
     - With positive colours `{1, ..., c}` (alphabet `{0, 1, ..., c}` of `c+1` colours), any 3-point concatenation has sum `d_1 + d_2 + d_3 <= 3c`.
     - Therefore `3c < 2k - 1` (equivalently `c < ceil((2k-1)/3)`, i.e. `c <= floor((2k-2)/3)`) is a strict barrier: no 3-point rule in `{0, ..., c}` can forbid `C_{2k-1}`.
     - Exact small values verified directly on `C_{2k-1}`:
       - `k = 3` (`C_5`): `ceil(5/3) = 2` -> `c = 1` (2 colours `{0,1}`, max sum `3 < 5`) cannot forbid `C_5`; needs at least 3 colours `{0,1,2}` (triple `(1,2,2)`).
       - `k = 4` (`C_7`): `ceil(7/3) = 3` -> `c = 2` (3 colours `{0,1,2}`, max sum `6 < 7`) cannot forbid `C_7`; needs at least 4 colours `{0,1,2,3}` (triple `(2,2,3)` or `(1,3,3)`). **The `k=4` 3-colour barrier survives.**
       - `k = 5` (`C_9`): `ceil(9/3) = 3` -> 4 colours `{0,1,2,3}` (`c = 3 = k-2`) ALREADY detects `C_9` via `(3,3,3)` (vertices `0, 3, 6` of `C_9`, sum `9`). Thus `k = 5` is NOT blocked from forbidding `C_9` by using 4 colours `{0,1,2,3}`; only `c <= 2` (`3` colours) is blocked by the 3-point sum bound.
       - `k = 6` (`C_11`): `ceil(11/3) = 4` -> 5 colours `{0,1,2,3,4}` (`c = 4 = k-2`) ALREADY detects `C_11` via `(3,4,4)` (vertices `0, 3, 7` of `C_11`, sum `11`). Only `c <= 3` (`4` colours) is blocked.
   - Regenerate `ERDOS23_NEIGHBORS_CERT.json` cleanly via `probe_erdos23_neighbors.py` (ensure the JSON also explicitly records `nu` as exact rational `[num, den]` in the B25 section AND records the exact `c_min(k) = ceil((2k-1)/3)` barrier verification!).
   - Verify `probe_erdos23_neighbors.py` passes ALL 3 R4 execution modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on BOTH `--check-only` AND `--self-test` (confirm 0 bare `assert`s, 0 floats in exact verification, all tampered certs rejected!).
   - Update `studies/erdos23-odd-girth-9-and-stability/README.md` and `docs/FUTURE_BACK_UNLOCKS_ODD_GIRTH_AND_PINGPONG.md` anywhere they mention the old `k-2` colour barrier so they accurately state the sharp `ceil((2k-1)/3)` barrier and note the `k=5` 4-colour non-obstruction unlock honestly.
   - Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes` (`0 FAIL / 0 WARN`) on the modified markdown files and `aletheia audit-check --safety-scan --include-host-hygiene` (`PASS`) on all modified files in `/tmp/wt_math0_pr310_fix`.
   - Commit the fix cleanly on `study/erdos23-girth9-and-why-peels` inside `/tmp/wt_math0_pr310_fix` with:
     `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`
     (DO NOT run `git push`! Leave `/tmp/wt_math0_pr310_fix` intact on disk so the coordinator can run standalone `git push`.)
   - Copy the updated `probe_erdos23_neighbors.py` and `ERDOS23_NEIGHBORS_CERT.json` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/` so scratch matches PR #310 byte-for-byte.

---

### PART 2: Fix ALL Findings in `alphaxiv_package/` (`paper.tex`, `paper.md`, `references.bib`, `METADATA.json`)

Using the NEW PR #310 commit SHA (record its full 40-char SHA and standardize on an 8-char prefix everywhere!) and the NEW SHA-256 digests of `probe_erdos23_neighbors.py` and `ERDOS23_NEIGHBORS_CERT.json`, apply ALL fixes:

1. **P0-1 (Section 8.2 & Table 4 — Sharp 3-point colour barrier `ceil((2k-1)/3)`):**
   - Rewrite Section 8.2 and Table 4 to state and prove the exact 3-point colour barrier `c_min(k) = ceil((2k-1)/3)`: with positive colours at most `c`, every 3-point walk concatenation has length at most `3c`, so `C_{2k-1}` cannot be excluded by any 3-point rule when `3c < 2k - 1`.
   - Prove cleanly that `k = 4` (`C_7`, `ceil(7/3) = 3`) genuinely requires at least 4 colours `{0,1,2,3}` (3 colours `{0,1,2}` give max sum `6 < 7`), while explicitly demonstrating with the counterexamples `C_9` at `(0,3,6)` -> `(3,3,3)` (`k = 5`) and `C_11` at `(0,3,7)` -> `(3,4,4)` (`k = 6`) that `k - 2` positive colours ALREADY exclude `C_{2k-1}` at `k = 5, 6`!
   - Rename Table 4's columns clearly (resolving Qwen P2-2 too!) so it unambiguously shows `k`, `C_{2k-1}`, `c_min = ceil((2k-1)/3)`, minimal forbidden triple on `C_{2k-1}`, and whether `k - 2` positive colours already detect `C_{2k-1}`.
   - Update Open Problem 2 / Section 9.1 if it claimed `k` colours are strictly forced at `k = 5` (note honestly that 4 colours `{0,1,2,3}` already forbid `C_9` via `(3,3,3)`, so whether 4 colours or 5 colours suffice for `D_2 <= N^2/121` is open!).

2. **P1-1 (Clear distinction between summary manifest JSON and embedded rational payloads):**
   - Throughout Sections 1.2, 4, 7, 10, Table 7, `references.bib`, and `METADATA.json`, explicitly describe `ERDOS23_NEIGHBORS_CERT.json` as the **certificate summary and digest manifest**, and state explicitly that the complete rational certificate payloads (`R, P`, cut multipliers, stability vectors, pentagon multiplier `\nu`, trade-off multipliers) are embedded inside the self-contained verifier `probe_erdos23_neighbors.py` (PR #310) and the Lean files (PR #309).

3. **P1-2 (Section 7.2 — Exact nonnegative pentagon multiplier `\nu > 0`):**
   - State explicitly in Section 7.2 (both `paper.tex` and `paper.md`) that the exact rational pentagon multiplier `\nu` in the certificate is strictly positive, give its exact rational value `\nu = <num>/<den> > 0` (matching the updated JSON/verifier), and note that `probe_erdos23_neighbors.py` explicitly verifies `\nu >= 0` (and rejects negative `\nu` in its tamper suite).

4. **P2 polish items from BOTH referees:**
   - **Astra P2-1 + Qwen P2-3:** In `paper.md`, strip raw `\begin{equation}\label{eq:tr}...\end{equation}` from inside the fenced math block (use clean renderer-safe display math without `equation`/`\label`, keeping the prose cross-reference clean).
   - **Astra P2-2:** Standardize the PR #310 commit abbreviation consistently to 8 hex chars across `paper.tex`, `paper.md`, `references.bib`, and Table 7 (using the NEW PR #310 commit SHA!).
   - **Qwen P2-1:** In Section 7.3 (both `paper.tex` and `paper.md`), add one explicit sentence clarifying that `\varphi` there denotes the dedicated trade-off certificate (96 cut rows, 9 blocks, 8 root types), distinct from Theorem 1's 28-row `k=3` certificate, and that the inequality is checked across all 279 orbits of the triangle-free lift.

5. **Rebuild & Full Gate Verification:**
   - Compile `paper.pdf` with the working TinyTeX/TeXLive `pdflatex` + `bibtex` (`0` Overfull boxes, `0` undefined refs/cites, `0` BibTeX warnings).
   - Run `pdf_layout_audit.py` 3x bit-identical (`PASS`, `EDGE_BLEED 0`, `0.0pt` overfull).
   - Re-render all 150 dpi `preview_pngs/page-*.png` cleanly (delete any stale extra pages if page count changes).
   - Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes` on `paper.md` (`0 FAIL / 0 WARN`).
   - Run `aletheia audit-check --safety-scan --include-host-hygiene` on `paper.tex`, `paper.md`, `references.bib`, `METADATA.json`, `ERDOS23_NEIGHBORS_CERT.json` (`PASS`, `0` findings).
   - Verify 0 em/en dashes, 0 `/home/` paths, 0 internal ticket IDs, 0 model/vendor names across all 5 files + `probe_erdos23_neighbors.py`.
   - Update `METADATA.json` with the new SHA-256s of `paper.pdf`, `paper.tex`, `paper.md`, `references.bib`, `probe_erdos23_neighbors.py`, `ERDOS23_NEIGHBORS_CERT.json` and the new PR #310 commit SHA.
   - Write compact `<= 28`-line `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/alphaxiv_package/ALPHAXIV_PACKAGE_SUMMARY.md` listing the new PR #310 commit SHA, exact `\nu`, tamper count, all updated SHA-256s, checklist of all 8 resolved findings (5 from Report 1 + 3 from Report 2), and all gate results.
