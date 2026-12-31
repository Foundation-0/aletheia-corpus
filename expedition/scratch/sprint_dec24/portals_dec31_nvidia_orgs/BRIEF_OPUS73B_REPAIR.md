# Targeted Pure-Mathematics & Verification Repair Brief: `OPUS-73B-REPAIR`

**Working Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_nvidia_orgs/opus73_spin3_chirality_homology`
**Audit Verdict Reference:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_nvidia_orgs/AUDIT_OPUS73_VERDICT.md`

An independent pure-mathematics review confirmed **`P0: 0`** — all 15 theorems (`Spin(3)` rational Wigner $D^\ell$, uniform Jacobian frame identity, degree `7`/`9` chirality lower bounds, `12/65` rational couplings, and color-code restriction homology / weight-1 outer-edge cycle distance drop) withstood independent exact verification with zero counterexamples and zero mathematical errors.

Two release/verification `P1` items and five precision/attribution/diagnostics `P2` items were identified and must ALL be closed cleanly before shipping to `Foundation-0/math0`.

**Hard Constraints:**
- **CPU ONLY** (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B`). Verify `PYCACHE=0` everywhere (`find . -name __pycache__ -o -name "*.pyc" | wc -l` == `0`).
- **Exact arithmetic ONLY:** Zero bare `assert`s, zero `float`/`complex` literals or calls, zero true division `/` in any Python script (`exact` `int` / `fractions.Fraction` arithmetic only).
- **Pure mathematics & clean-room hygiene:** Zero internal codenames, zero model/vendor/CLI names, zero `/home/<user>` or `/Users/<user>` paths, zero personal account names (NOT EVEN split into string fragments or blacklists inside distributed scripts!), zero em/en dashes (`—`, `–`) in public prose (`MANUSCRIPT.md`, `STUDY_REPORT.md`).
- **Clean working tree:** Keep the local repair receipt in the **parent directory** (`../OPUS73B_REPAIR_RECEIPT.md`) so the study folder holds ONLY the clean manifested files.

## Exact Items to Close (ALL 7 Required: `P1-1..2` & `P2-1..5`)

### P1-1 — Remove Split/Folded Private Exclusion Tokens from Distributed Scripts
- Read `run_r4.py:35-55,180-198`. It currently stores forbidden strings as split string fragments that constant-folding reconstructs into personal account names and internal labels.
- **Fix:** Remove ALL split private account names, project codenames, and vendor/model exclusion lists from `run_r4.py` and every other script in the study directory!
- Keep ONLY generic structural format checks inside `run_r4.py` (such as generic Unix/macOS home path regexes `r"/home/[A-Za-z0-9._-]+/"`, `r"/Users/[A-Za-z0-9._-]+/"`, Windows path regex `r"[A-Za-z]:\\\\Users\\\\"`, generic email pattern, and em/en dashes `\u2014`/`\u2013` in prose), AND include `R4_RECEIPT.json` in the text/format scan as well. Private account/internal-ID scans are performed strictly by an external release pipeline outside the distributed files.
- Verify with an AST constant-folding inspection that ZERO personal account tokens or internal workflow identifiers exist anywhere in any distributed file (plain OR folded!).

### P1-2 — Eliminate Reseal Gaps on False Theorem Statements & Weakened Verifier Checks
- Read `AUDIT_OPUS73_VERDICT.md` lines 14 and 218–247 carefully. Eleven of nineteen isolated perturbations passed fresh `--write` resealing (9 false prose edits such as changing Theorem 10 bounds `7->5` / `9->7`, Jacobian factor `4l(2l+1)->4l(2l+2)`, Theorem 15 cycle weight `1->3`, T5 `12->13` points; plus 2 weakened verifier checks: pre-filtering the odd-degree search by the expected lower bound, and replacing the first-odd comparison with a tautological self-comparison).
- **Fix:**
  1. **Bind EVERY key theorem statement, formula, numerical constant, and point count in `MANUSCRIPT.md` and `STUDY_REPORT.md`** to structured computed checks inside `verify_spin3_homology.py` (do NOT allow arbitrary untagged integers up to 20 to drift silently in theorem statements or formulas!). Specifically bind:
     - Theorem 10 lower bounds (`7` fixed-origin and `9` translation-invariant, attained at `4` points) in BOTH `MANUSCRIPT.md` and `STUDY_REPORT.md`.
     - The exact Jacobian frame identity `4l(2l+1)` / `4\ell(2\ell+1)` in BOTH `MANUSCRIPT.md` and `STUDY_REPORT.md`.
     - Theorem 15 restricted cycle weight `1` (and cocycle weights `2, 3, 4` for `d=3, 5, 7`) in BOTH `MANUSCRIPT.md` and `STUDY_REPORT.md`.
     - Theorem 8 T5 point count (`12` points) and `U - 3P` quartic factor (and HKL eq. 16 comparison `U - 4P`) in BOTH documents.
     - Update `STUDY_REPORT.md` opening paragraph honestly so it states accurately what the automated verifier rechecks (exact algebra, structured theorem claims/formulas, certificate data, and byte-level manifest integrity) and notes honestly that general all-degree written proofs remain subject to mathematical peer review.
  2. **Close the two weakened-verifier-check gaps** AND add explicit mutation cases covering ALL 11 previously-passing perturbations inside `mutate_spin3_homology.py` (testing not just baseline mismatch, but verifying that even a fresh verifier/write check rejects false theorem claims and weakened guards!). Specifically:
     - In `verify_spin3_homology.py`, ensure the odd-degree lower-bound loop unconditionally inspects EVERY odd degree from `1` up to the search cutoff and verifies zero dimension for every strictly smaller odd degree `1, 3, 5` (and `7` for centred), recording the exact checked degree tuple in the facts/certificate so pre-filtering or tautological self-comparison immediately triggers a hard failure!
     - Pin the **exact expected mutant count** in `run_r4.py` / `mutate_spin3_homology.py` (NOT just a `>= 80` floor!).
     - Ensure `verify_spin3_homology.py` rejects ALL 11 previously-surviving edits (both on standalone `verify_spin3_homology.py` AND under fresh `run_r4.py --write --jobs 2`!).

### P2-1 — Theorem 13 General Combinatorial Proof & Local Triangulated-Disc Checks
- Add the general combinatorial topology proof for Theorem 13 in `MANUSCRIPT.md` (and concise summary in `STUDY_REPORT.md`): for any properly 3-colored triangulated disc with triangular boundary and $F$ interior vertices, dual-graph color propagation proves interior star independence and $T = 2F + 1$ gives source $H_1$ dimension $1$; retained-edge connectivity and opposite-vertex propagation across retained interior edges give target $H_1$ dimension $1$ on $(T+1)/2 = F+1$ retained edges; the all-triangles cycle projects to the lone retained outer edge and pairs to $1$ with the all-edges cochain, proving the induced $H_1$ isomorphism in full generality (independent of the $d=3,5,7$ tables).
- In `verify_spin3_homology.py`, add explicit triangulated-disc local topology checks for each constructed $d=3,5,7$ complex: connectedness, triangle uniqueness, 1 or 2 incident triangles per edge, exactly 3 boundary edges, and connected vertex links that are cycles at interior vertices and paths at boundary vertices (alongside Euler characteristic `1`).

### P2-2 — Precision Qualifications on Theorems 6, 7, 10, and 12
- **Theorem 6:** Explicitly qualify the final sentence with `"homogeneous of odd degree"` (or `"odd under inversion"`), since an inhomogeneous polynomial of odd total degree can include a constant term.
- **Theorem 7:** Explicitly note that the statement concerns triple contractions.
- **Theorem 10:** Explicitly note the fixed origin in Theorem 10(a), clarify that the free-algebra dimensions in `STUDY_REPORT.md` are free-algebra dimensions (distinct from four-point coordinate dimensions), and distinguish explicitly between existence of a nonzero odd rotation-invariant polynomial and a universal chirality detector.
- **Theorem 12:** State clearly that there is a unique certificate *type* (exact cycle vs. cocycle obstruction), potentially realized by multiple witnesses.

### P2-3 — Honest Prior-Art Attribution on Theorem 8 (`Harris-Kamien-Lubensky`, `cond-mat/9901174`)
- Cite **Harris, Kamien, and Lubensky, *Molecular Chirality and Chiral Parameters* (`cond-mat/9901174`, eqs. 10–18)** in both `MANUSCRIPT.md` and `STUDY_REPORT.md`!
- Mark the known 4-point (`T4`, `234`, `abc V`), 12-point (`T5`, `346`), and two-tensor (`223`) mechanisms honestly as **`N0`** (established prior art), and cleanly separate the genuinely new verified contributions (`N1_prov`): the unified exact integer-coefficient ladder across `T1..T5`, exact rational normalizations, and the **explicit exact correction of the 12-point quartic factor from HKL eq. 16's $U - 4P$ to the verified $U - 3P$** (explicitly illustrated on `(1,2,3)` and `(1,2,4)` where $U-3P$ gives `-49, 21` vs. $U-4P$ giving `-98, -63`, showing it is a genuine algebraic correction rather than a normalization convention!).
- Verify the exact `U - 3P` vs `U - 4P` counter-witnesses in `verify_spin3_homology.py`.

### P2-4 — Harden `mutate_spin3_homology.py` Baseline-Failure Guard & `run_r4.py` Atomic Staging
- In `mutate_spin3_homology.py`, if the baseline run fails before populating `documents`, return a structured baseline-failure report cleanly BEFORE entering document-tracing logic (fixing `KeyError: 'documents'` at line ~319).
- In `run_r4.py`:
  1. Preserve separate child-process diagnostics when any interpreter mode fails JSON parsing, and compare actual parsed mode outputs (never print an unconditional mode-match message!).
  2. In `--write` mode, stage `R4_RECEIPT.json` and `SHA256SUMS.txt` into temporary files and atomically move them into place **ONLY** when EVERY check, mode parity comparison, hygiene check, and mutation gate passes with status `PASS`! On failure, keep existing seals untouched and write failure diagnostics separately (never seal a `FAIL` receipt into `SHA256SUMS.txt`!).

### P2-5 — Verification-Scope Precision Fixes in `verify_spin3_homology.py` & Prose
- Replace the squared-length check / inaccurate slope comments in the final angle test (`verify_spin3_homology.py:1232-1236`) with exact symbolic signed-derivative checks.
- Replace grid sampling in the Padé interval check (`verify_spin3_homology.py:1302-1305`) with an exact algebraic monotonicity / sign proof on the interval.
- Attribute canonical JSON serialization comparison to the standalone verifier and raw byte-level identity to `run_r4.py`.
- Replace any claim of distinct denominators among the seven rotations (`MANUSCRIPT.md:154`) with `"seven rational rotations"` (their reduced denominators are `1, 25, 25, 49, 81, 81, 25`).
- Clarify explicitly in `MANUSCRIPT.md` and `STUDY_REPORT.md` that the $d=3,5$ pair/cycle enumeration loops use the $X$-convention while the rank proof covers both $X$ and $Z$, and note explicitly that the cocycle weight formula `(d+1)/2` is verified at `d=3,5,7`.

## Final Verification & Receipt
1. Regenerate certificates/docs if needed, then run:
   ```bash
   CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --write --jobs 2
   CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2
   sha256sum -c SHA256SUMS.txt
   ```
2. Explicitly test in a disposable `/tmp` copy (and delete it afterwards!) that:
   - Changing Theorem 10 `7->5` in `MANUSCRIPT.md` FAILS even under fresh `run_r4.py --write --jobs 2` AND leaves the pre-existing `R4_RECEIPT.json` / `SHA256SUMS.txt` untouched!
   - Changing Jacobian `4l(2l+1)->4l(2l+2)` FAILS even under fresh `run_r4.py --write --jobs 2`!
   - Changing Theorem 15 cycle weight `1->3` FAILS even under fresh `run_r4.py --write --jobs 2`!
   - Changing T5 `12` points -> `13` FAILS even under fresh `run_r4.py --write --jobs 2`!
   - Triggering a baseline Jacobian failure in `mutate_spin3_homology.py` returns a clean structured failure with ZERO `KeyError`!
3. Run an AST constant-folding & raw scan confirming ZERO personal identifiers, ZERO `/home/` paths, ZERO em/en dashes in prose, ZERO bare `assert`s, ZERO float/complex literals, and `PYCACHE=0`.
4. Write the receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_nvidia_orgs/OPUS73B_REPAIR_RECEIPT.md` summarizing all 7 closures (`P1-1..2`, `P2-1..5`), exact R4 counts (checks, cases, facts, pinned exact mutant count), fresh-write negative test results, AST constant-folding cleanliness proof, `PYCACHE=0`, and full `SHA256SUMS.txt`.
