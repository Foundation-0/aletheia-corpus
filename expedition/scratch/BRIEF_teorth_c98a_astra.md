# Teorth Record Strike T4 — C98a (Ordered Interval-Box Subdivision + Exact Rational Density Mass Reweighting)

You are executing a pure-mathematics record strike targeting **constant `98a`** in `teorth/optimizationproblems` (`main` pinned at `965c866653906f1a4bf5373ff30e21528bca0b3c`), guided by `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/TEORTH_OPT_PORTAL_CONVERGENCE.md` (Section 2, Strike #5).

## Live Frontier to Beat (Check Fresh via `gh` First!)
- `teorth/optimizationproblems` `constants/98a.md` on `main`: lower `1.56400215` (`1.5681120125276*`), upper `2`.
- Best open PRs at snapshot: `#1074` (`> 1.5681135342728`), `#1116` (`> 1.5681156341037`), `#1119` (`> 1.56811564231593*`, exact mass `1284600334185212250076625813103 / 819200000000000000000000000000`; `96x96` base, `194` squares, `107` symmetric groups, `G=32`, `2091` directional sweep boxes).
- First check `gh pr list --repo teorth/optimizationproblems --state open --search "98a"` to ensure no newer PR has raised the bar past `#1119`!

## Mathematical Strategy (Exact-Operator Transfer from Our Orgs)
1. Fetch `constants/98a.md` and `#1119` (and `#1116`) exact seed weights, squares, symmetric groups, directional sweep boxes, and verification scripts. Replay `#1119`'s exact mass, every box/mirror, transpose clock, residual nonnegativity, and exterior majorant completely first!
2. Apply our `Foundation-0/continuum#63` whole-box exact exclusion certificates + `Foundation-0/math0#170` sparse mass-preserving patch & exact rational optimization + `Foundation-0/incentre-lattices#135` ordered block constraints:
   - Identify the tightest active directional sweep boxes (min slack) and active base/square height constraints in `#1119`.
   - Adaptively subdivide the tightest directional sweep boxes (bisecting in $x$/$y$ or angle, tracking exact rational partition cover with zero uncovered cells!) to relax the tightest inequality slacks, then perform exact LP / coordinate-ascent reallocation of the integer excess heights (and test refining selected base squares or common mass scaling $s$) to push the exact certified mass $sM$ strictly above `1284600334185212250076625813103 / 819200000000000000000000000000` (aspirational target `>= 1.56811565` or higher!).
3. **Exact Certification & Kill Gates (Laws 3 & 4):**
   - ZERO uncovered parameter cells, ZERO negative residuals (including future differences), EVERY transpose clock and mirror checked, exact rational $\pi$ outward enclosures where needed, complete Prellberg Theorem 2 / exterior majorant hypotheses preserved unchanged!
   - Build an independent 0-shared-code exact-rational verifier (`int`/`Fraction`, `0` core floats, `0` bare `assert`s), run `>= 15` adversarial mutation kills, and pass `3/3` R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`).

## Deliverables & Strict `SOP-23` / `teorth` Human-Review Policy
- **DO NOT open any PR on `teorth/optimizationproblems` directly!**
- **If `RECORD_BEATEN=YES`:**
  1. Open a PR on `Foundation-0/math0` in strictly disjoint directory **`teorth_c98a/`** (branch `feat/teorth-c98a-record`, author `Ahraz Arifuddin <shahid@askaconsult.com>`, `apros` prose, `0` internal IDs/host paths/model names/Co-Authored-By).
  2. Push a clean fork branch `ahrazzle/optimizationproblems:98a-lower-bound-improvement` based on latest `teorth/optimizationproblems:main`.
  3. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/teorth_98a_pr/{diff.patch,body.md,VERIFICATION.md}` (`body.md` in crisp `apros` voice with concise AI disclosure per `CONTRIBUTING.md`, ZERO `"The asterisk stays..."` line, ZERO internal IDs/host paths/model names).
- **If `RECORD_BEATEN=NO`:**
  - Document exact verified best value vs `#1119` and structural barrier to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/teorth_98a_pr/VERIFICATION.md`.

## Required Receipts (Write BOTH Identically, `<=20` Lines!)
Write identical key=value receipts to BOTH:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/teorth_c98a_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/teorth_c98a_ext_receipt.txt`
Keys: `STATUS`, `RECORD_BEATEN` (`YES`/`NO`), `OLD_MAIN_BOUND`, `BEST_OPEN_PR`, `BEST_OPEN_PR_BOUND`, `NEW_BOUND`, `GAIN`, `MATH0_PR_URL`, `TEORTH_FORK_BRANCH`, `TEORTH_FORK_SHA`, `DIFF_PATH`, `BODY_PATH`, `VERIFICATION_PATH`, `INDEPENDENT_ORACLE`, `MUTANTS_KILLED`, `R4_PARITY`, `CORE_FLOATS`, `BARE_ASSERTS`, `PYCACHE`, `CLEANUP_OK`.
Clean up all temporary clones in `/tmp` via `shutil.rmtree` before exit.
