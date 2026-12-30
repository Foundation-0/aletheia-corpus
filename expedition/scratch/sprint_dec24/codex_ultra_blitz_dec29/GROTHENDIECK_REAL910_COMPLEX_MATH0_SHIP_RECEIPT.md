# Ship receipt: grothendieck-real-9-10-complex-radial -> Foundation-0/math0

Date: 30 December 2026. CPU only (`CUDA_VISIBLE_DEVICES=""`), zero Lean, zero GPU.

## PR

- URL: https://github.com/Foundation-0/math0/pull/504
- Branch: `feat/grothendieck-real-9-10-complex-radial` off `origin/main`
- Commit: `a7442e9629f8340921ca4c7d2d57e3cc67f7ce11` (OPEN at receipt time)
- Study path: `studies/grothendieck-real-9-10-complex-radial/` (20 files + SHA256SUMS)
- Source scratch files in `astra22_complex_grothendieck/` were not modified.

## F1-F7 repairs (all applied)

- F1 (major, scope): transferred Heilman-Jones-Malavolta Theorem 7.1
  (arXiv:2609.25462) column added to the findings tables in REPORT.md and
  README.md (n=2: 1.160778349648, n=3: 1.229010158722, n=4: 1.266782489288,
  n=5: 1.290830638180, n=6: 1.307503140526) and to the prior-work section.
  Complex orders 3-6 relabeled IMPROVES_SHIFTED_BELOW_HJM_TRANSFER. Real
  orders 9 and 10 headlined as the two genuine finite-rank improvements
  (1.645078777822548 vs critical cubic 1.6404747180257 / Gaussian transfer
  1.625708498; 1.657152619501032 vs 1.6526752105220 / 1.639133323),
  extending the Foundation-0/math0#502 orders 4-8 series. Section C4 now
  states the radial-method ceilings (1.219320120, 1.251721780, 1.271720860,
  1.285285390) lie strictly below the transferred Theorem 7.1 bounds, so
  single-radial-weight multipliers cannot match Theorem 7.1 at orders 3-6
  even with arbitrarily many harmonic levels.
- F2: `run_parity.sh` accepts an optional output directory
  (`OUT_DIR="${1:-.}"`); verified working with an external OUT_DIR.
  Complete `SHA256SUMS` shipped (20 entries, excludes itself).
- F3: `audit_mutations.py` classifies every kill by the check that fired:
  299 table/record consistency kills vs 87 mathematical-inequality kills,
  reported separately; fail-closed on unclassified messages. Added 22
  inequality probes that bypass every table and record comparison (barrier
  Bernstein, block Gram PSD, complex_data method gap, benchmark root
  orientation, swapped inverse/order-two brackets, negative polynomial,
  quadratic coefficient sign, Gaussian radius, grid vector norm, real dual
  parameters). Updated `audit_results.txt`.
- F4: power `**` results traced at runtime (142/142 sites, 4,612,681 exact
  integer or Fraction results); no float from negative variable exponents.
  Division trace unchanged: 124/124 sites, 256,781 exact Fractions.
- F5: section C4 states w >= 0 a.e. is automatic because radial functions
  of |z_1| are orthogonal to every charge-one level, forcing w >= |lambda|.
- F6: section E4 states dropping the j0 term in (6) uses
  2 - eps(D0 + Ybar) >= 0, trivially true since eps = 0.38 and
  D0 + Ybar <= 0.38.
- F7: failed comparisons relabeled BELOW_KNOWN (complex 2, both global
  rows); NEGATIVE_BARRIER wording kept only for the proved section C4
  method ceilings.

## Verification results

- 3x R4 parity (staged and fresh clone): `-I -B`, `-I -O -B`,
  `-I -B -W error` all exit 0, empty stderr, byte-identical stdout.
  SHA-256 of each r4 file:
  `a1622132e686243c7b1c4ea063327b762aab7ca010f84ef309e34eee5d8bf9ad`
  (identical to the pre-audit source run; verifier behavior unchanged).
- Mutation audit (staged and fresh clone, byte-identical transcripts):
  rejected=386, survivors=0; consistency kills=299, inequality kills=87
  (includes the 22 table-bypassing inequality probes).
- SHA256SUMS: file SHA-256
  `948344a271d75a3b9e8e4781a3d2a96ca043c9d6b57adeb5bce664da544b5efe`;
  `sha256sum -c SHA256SUMS` = 20/20 OK in both the staged tree and the
  fresh clone of the pushed branch.
- Fresh clone of the pushed branch: commit matches
  `a7442e9629f8340921ca4c7d2d57e3cc67f7ce11`; `git grep -n '/home/'`
  scoped to the study directory = 0 hits; PR diff adds 0 `/home/` lines
  (repo-wide hits are pre-existing on main, e.g. catalog.json);
  3x R4 byte-identical to the staged run; mutation audit reproduces the
  shipped `audit_results.txt` byte-for-byte.

## apros gate (--dupes --strict), all four texts 0 failures / 0 warnings

- `README.md`: PASS 0/0
- `REPORT.md`: PASS 0/0 (paragraphs reformatted to <= 420 chars; content
  verified preserved verbatim modulo whitespace and the table "n/a"
  placeholders)
- staged `PR_BODY.md`: PASS 0/0
- live PR body (re-fetched after `gh pr edit`): PASS 0/0
- PR body ends with: "Posted via an automated research workflow on behalf
  of ahrazzle."

## Hygiene

- Zero `/home/` paths in every committed file (study dir and PR diff).
- Zero internal IDs (ASTRA-22, ASTRA-17, OPUS-24, LPI-*, SOP-*, Track S*,
  EXP-*, CS-*, AUDIT-*); ASTRA-17 references replaced with "the prior
  finite-rank meridian proof (`Foundation-0/math0#502`)".
- Zero model/vendor/CLI names in committed files; no co-author trailer in
  the commit message.
- Zero bare `assert` statements in both `.py` files (AST scan).
- No `BRIEF_*`, `*.log`, `*.zip` or `__pycache__/` committed; only the 20
  clean study files plus SHA256SUMS.

## Cleanup

- Deleted `$HOME/.cache/pr_stage/math0_kg_real910_complex_ship/`.
- Deleted `$HOME/.cache/pr_stage/math0_kg_real910_fresh_verify/`.
- Both confirmed absent after deletion.
