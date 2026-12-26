# Cluster 3 Finisher — Complete `SOP27_WHY_PEEL_MAXWELL_CONTINUUM.md` & `RECEIPT_CLUSTER3.md`

The prior run hit the 900s wall clock mid-sentence at the end of Section 7 of `SOP27_WHY_PEEL_MAXWELL_CONTINUUM.md` after writing `verify_cluster3_maxwell_continuum.py` (27.5 KB) and 37.7 KB of `SOP27_WHY_PEEL_MAXWELL_CONTINUUM.md`.

Your fast, focused tasks (do NOT redo work that is already verified; finish cleanly within 240s):
1. Run `verify_cluster3_maxwell_continuum.py` under all three strict R4 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` — using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` if `scipy`/`sympy`/`numpy` are needed) and verify bit-identical stdout SHA-256 and zero bare `assert`s. Fix any minor bug if needed.
2. Read the tail of `SOP27_WHY_PEEL_MAXWELL_CONTINUUM.md` (from Section 7 onward) and cleanly complete the truncated sentence, finish the remaining Bridge 3 analysis (including the 5-charge $\mathbb{R}^3$ check / open obstructions / falsifiable unlock hypotheses), and add a crisp Verification & Provenance table citing exact SHA-256s and the 3-mode R4 hash. Keep `apros` hygiene clean: NO em dashes (`U+2014`) or en dashes (`U+2013`), NO `[REDACTED_SECRET:unix_home_path]` host paths, NO internal tracking IDs.
3. Write `RECEIPT_CLUSTER3.md` (`<=25` lines) summarizing:
   - Exact verdicts on Pilot #3 (simple-caustic lemma, convexity/inflection proofs, isosceles certified boxes & limits) and Bridge #3 (3D moment diagram `(E, F)` / $\det(3S-I) = 27 e_3 - 9 e_2 + 2$, regular tetrahedron $q$-family exact count `5 / 1 / 3`, 5-charge probe).
   - Exact SHA-256 hashes of `SOP27_WHY_PEEL_MAXWELL_CONTINUUM.md`, `verify_cluster3_maxwell_continuum.py`, and the 3-mode R4 stdout SHA-256.
   - Top surviving T4 bedrock theorem(s) and next PR target (`Foundation-0/point-charges` + `Foundation-0/continuum`).
4. Ensure zero `__pycache__` directories remain in the working directory.
