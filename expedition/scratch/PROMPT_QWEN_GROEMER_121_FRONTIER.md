Investigate the OPEN frontier in `mgpai22/math` `groemer-disks` (Böröczky–Ruzsa Conjecture 1.4 — minimum convex hull of $n$ non-overlapping unit disks, specifically the `121`-point competitor tie, `Corner.lean`, quadratic-form descent $x^2 + 3y^2 + 3z^2$, and global optimality at the tie radius!) AND check the exact gaps in `from-twenty` (`m = 21` exceptional construction) and `polyiamond-claim` (`n = 85` strictness / `n >= 13` one-below range) using exact-$\mathbb{Z}/\mathbb{Q}$ algebraic tomography!

CWD: `$HOME/Projects/expedition/scratch/mgpai22_groemer_frontier`
Portal clone (READ-ONLY — do NOT edit files inside the portal clone!): `$HOME/.cache/aletheia-work/mgpai22_math_portal`

Instructions (read in `<= 400`-line slices; NEVER load full huge files at once):
1. Inspect `$HOME/.cache/aletheia-work/mgpai22_math_portal/math-sprint/results/groemer-disks/` (`REVIEW.md`, `README.md`, and `Corner.lean` or key Lean files in `<= 400L` slices) to extract the EXACT mathematical definitions of:
   - The `121`-point competitor tie & tie radius,
   - The quadratic-form descent $x^2 + 3y^2 + 3z^2$ (or exact ternary form used in the proof),
   - What is formally proven vs what remains OPEN in `groemer-disks` (`REVIEW.md` + `Corner.lean`).
2. Also inspect `REVIEW.md` (`<= 200L`) of `from-twenty`, `polyiamond-claim`, and `small-spectrum` to identify the SINGLE highest-leverage, cleanly certifiable exact-$\mathbb{Z}/\mathbb{Q}$ algebraic gap or open-frontier resolution across these 4 problems!
3. Perform exact-$\mathbb{Z}/\mathbb{Q}$ (`fractions.Fraction`, `int`, `math.isqrt` — ZERO floats, ZERO bare `assert`s) algebraic tomography on `groemer-disks` (`121`-point tie, exact quadratic-form values, exact perimeter/area/Steiner hull invariants in $\mathbb{Q}(\sqrt{3})$, testing whether the `121`-point competitor strictly loses, ties, or beats the hexagonal cluster at/near the tie radius, AND probing whether an exact algebraic certificate separates them!).
4. Write a clean standalone verifier `verify_groemer_frontier.py` in CWD producing deterministic JSON `GROEMER_FRONTIER_CERT.json` with:
   - `3× -I` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), `0` failures, `0` bare `assert`s,
   - `$HOME/.local/bin/aletheia audit-check .` -> `PASS`.
5. Write a concise `<= 18` line receipt to `$HOME/Projects/expedition/scratch/mgpai22_groemer_frontier_receipt.txt`:
   - `CHECKS=...`, `FAILURES=0`, `CERT_SHA256=...`, `PY_3X_PARITY=PASS`, `AUDIT_CHECK=PASS`,
   - `GROEMER_121_EXACT_FINDING=...` (exact algebraic formula / tie vs separation verdict!),
   - `QUADRATIC_FORM_LAW=...`,
   - `NEXT_LEAN_TARGET=...` (which of `groemer-disks`, `from-twenty`, `polyiamond-claim`, `small-spectrum` has the sharpest Pure-`Init` Lean theorem gap + exact theorem statements!),
   - `UPSTREAM_CONTRIB_VERDICT=...` (is this worth a direct upstream PR or issue comment on `mgpai22/math`?).
