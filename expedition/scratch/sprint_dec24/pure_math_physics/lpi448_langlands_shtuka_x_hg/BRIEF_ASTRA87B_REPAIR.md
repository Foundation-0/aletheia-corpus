# Repair Task: Close P1-1 and P2-1..P2-6 on `lpi448_langlands_shtuka_x_hg`

You are repairing the sealed mathematical bundle in the current working directory (`verify_langlands_hg.py`, `independent_checks.py`, `mutate_langlands_hg.py`, `run_r4.py`, `MANUSCRIPT.md`, `STUDY_REPORT.md`, `langlands_hg_certificates.json`, `R4_RECEIPT.json`, `SHA256SUMS.txt`) after an independent blinded audit returned **`PASS_WITH_FIXES | P0:0 | P1:1 | P2:6`** (zero mathematical errors; 1 attribution P1 + 6 tightening P2s).

Read `AUDIT_ASTRA87_VERDICT.md` in this directory first so you have every exact finding and line reference. Do NOT touch `AUDIT_ASTRA87_VERDICT.md`, `build_snap_astra87.py`, `BRIEF_*.md`, or `*.log`, and do NOT include them in `SHA256SUMS.txt`.

## Mandatory Closures (Close ALL 7 Items Completely)

1. **`P1-1` — Prior Art Citation & Honest `N0` / `N1_prov` Split for Theorem D (Axis D):**
   - Cite **L. Hajdu and R. Tijdeman, *Algebraic aspects of discrete tomography*, J. reine angew. Math. 534 (2001), 119–128 (Theorem 1 and Remark 1)** in `MANUSCRIPT.md` Section 6, `STUDY_REPORT.md` (Novelty & Prior-Art section), and the References list.
   - Explicitly classify the unrestricted rectangular-grid line-sum kernel ideal (shifts of one product of binomials $\prod_d (1 - x^{a_d} y^{b_d})$ over $\mathbb{Z}$) and sharp-width mechanism (nonzero iff grid exceeds $\sum |a_d|$ and $\sum |b_d|$ for directions $(1,0),(0,1),(1,1),(1,-1),(s,1),(1,s)$) as **`N0` (established prior art: Hajdu–Tijdeman 2001)**.
   - Narrow **`N1_prov`** on Theorem D strictly to: (a) the symmetric refinement forcing the extra $(y-x)$ factor (exact +1 width shift), (b) the exact symmetric threshold rank formula, and (c) the tensor-calibrated loss projection equivalence mapping relative-position / jet-filtration ambiguity onto these discrete-tomography directions.
   - Update embedded templates and pinned digests in `independent_checks.py` accordingly, then re-seal cleanly.

2. **`P2-1` — Wording Precision in Axis A (`MANUSCRIPT.md`):**
   - Replace `"diagonal matrix units"` (around line 49) with `"matrix units inside the diagonal blocks"`, matching the general block-size argument cleanly.

3. **`P2-2` — Distinguish Inputs vs Independently Derived Fields & Add Exact Rank Computations:**
   - In BOTH `verify_langlands_hg.py` AND `independent_checks.py` (preserving **ZERO** shared arithmetic helper code between them, pure stdlib `int`/`Fraction`, zero floats):
     - Add an **exact over-$\mathbb{Q}$ rank-29 linear/Jacobian verification** proving that the 29 continuous readings achieve full rank 29 (and any 28 drop rank), rather than only returning `len(list)`.
     - Add an **exact representative facet-rank check** on the integral hull (confirming full affine/linear facet rank on representative facets from the ray set), alongside the symmetry/count derivation.
   - In `STUDY_REPORT.md` (and `langlands_hg_certificates.json` / `R4_RECEIPT.json`), explicitly separate **independently computed mathematical results** from **specification inputs / proof-backed structural constants** (`keep`, `linear`, `quad`, `asks`, `tests`, `parameters`, etc.), reporting both counts honestly.

4. **`P2-3` — Coordinated Edit Boundary + Bind Minimum-Subset Prose to Live Computation:**
   - In `STUDY_REPORT.md` (Verification & Integrity section), state plainly that embedded text digests catch **uncoordinated** prose edits only (a coordinated edit touching manuscript, embedded template, and pinned digest together can re-seal), and that tamper-evidence against coordinated re-sealing relies on publishing the `SHA256SUMS.txt` digest externally (e.g. in the pull request / release manifest outside the bundle).
   - Also bind the `"Four suffice"` / `140` four-subsets prose sentence in `MANUSCRIPT.md` and `STUDY_REPORT.md` directly to the live-computed minimum separating subset size (`min_subset_size = 4`, verified by checking 3-subsets give `0` separating subsets and 4-subsets give `140`) via the embedded template in `independent_checks.py` so changing `"Four"` to `"Five"` without modifying the computation fails!

5. **`P2-4` — Honest Mutation Category Split & Observed Zero Counters:**
   - Update `mutate_langlands_hg.py`, `R4_RECEIPT.json`, and `STUDY_REPORT.md` to report the **exact category breakdown** (`json_value_mutants`, `prose_mutants`, `math_code_mutants`, plus `fresh_write_refusal_probes`) explicitly beside the total.
   - Compute `survivors`, `misattributed`, and `exception_only` **from actual observed mutation outcomes** (never hardcoding literal `0`s), still failing closed if any counter is nonzero.

6. **`P2-5` — Traceable Bibliography & Public Source Identification:**
   - Add a complete **References** section in `MANUSCRIPT.md` (and reference pointer in `STUDY_REPORT.md`) citing standard published literature for:
     - L. Hajdu and R. Tijdeman, *Algebraic aspects of discrete tomography*, J. reine angew. Math. 534 (2001), 119–128 (Theorem 1, Remark 1);
     - H. S. M. Coxeter, *Integral Cayley numbers*, Duke Math. J. 13 (1946), 561–578; and J. H. Conway and D. A. Smith, *On Quaternions and Octonions* (A K Peters, 2003);
     - N. Jacobson, *Structure and Representations of Jordan Algebras*, AMS Colloq. Publ. 39 (1968); and T. A. Springer and F. D. Veldkamp, *Octonions, Jordan Algebras and Exceptional Groups* (Springer, 2000);
     - P. W. H. Lemmens and J. J. Seidel, *Equiangular lines*, J. Algebra 24 (1973), 494–512; and P. Delsarte, J. M. Goethals, and J. J. Seidel, *Spherical codes and designs*, Geom. Dedicata 6 (1977), 363–388;
     - Background jet-filtration / relative-position shtuka formalism (cited clearly without broken or private references).
   - Remove vague references to unnamed local reports ("an unnamed sealed study", "earlier frontier synthesis") — identify any public companion results cleanly by public repository title/PR (e.g., `Foundation-0/math0` PR #527 and PR #533, commit `231e13ac`, certificate digest `e948cdc87ccf`) or keep statements self-contained inside this study.

7. **`P2-6` — Read-Only Directory Compatibility for `run_r4.py --check`:**
   - Update `mutate_langlands_hg.py` (and `run_r4.py` wherever temporary directories/files are created during `--check`) to place ALL scratch/mutant workspaces in the **system temporary directory** (`tempfile.TemporaryDirectory()` with default `dir=None`), NEVER creating temp subdirectories inside the bundle directory!
   - Explicitly test `run_r4.py --check --jobs 2` against a **`chmod -R a-w` read-only copy** placed in `/tmp` (then clean up `/tmp` copy cleanly) and verify exit code `0` and zero modifications!

## Non-Negotiable Constraints
- **Pure stdlib exact arithmetic ONLY:** `int`, `fractions.Fraction`, `math.gcd`, `math.isqrt`. ZERO `float`, ZERO `complex`, ZERO true division `/`, ZERO bare `assert`, ZERO `eval`/`exec`, ZERO numpy/scipy/sympy.
- **Zero shared arithmetic code** between `verify_langlands_hg.py` and `independent_checks.py`.
- **Clean public prose & code:** ZERO internal tracking codes (`LPI-*`, `ASTRA-*`, `OPUS-*`, `SOP-*`, `Track S*`, `EXP-Q*`, `Door *`, `vibe_swarm*`, `CS-*`, `K-*`), ZERO host paths (`[REDACTED_SECRET:unix_home_path]`, `[REDACTED_SECRET:macos_users_path]`), ZERO AI/model/vendor/CLI names anywhere in the 8 sealed files (including folded AST string expressions!).
- **British or clear technical mathematical prose** (clean, direct, zero em/en dashes `—`/`–`, zero buzzword openings).
- **Zero `__pycache__` / `*.pyc`:** always invoke Python with `PYTHONDONTWRITEBYTECODE=1 python3 -I -B`.
- **Re-seal & Verify:**
  1. Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --write --jobs 2`.
  2. Run `sha256sum -c SHA256SUMS.txt` (all sealed files OK).
  3. Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2` directly AND on a `chmod -R a-w` read-only copy in `/tmp` (delete `/tmp` copy after).
  4. Verify `find . -name __pycache__ -o -name '*.pyc'` is empty.
- **Write Receipt:** Write a concise (`<= 35 lines`) repair receipt to `ASTRA87B_REPAIR_RECEIPT.md` in this directory (NOT listed in `SHA256SUMS.txt`) summarizing exact file:line closures for `P1-1` and `P2-1..P2-6`, exact `SHA256SUMS.txt` lines, exact mutation category counts, and the RO-directory `--check` proof.
