# Surgical Mathematical Audit: Rational Solubility of Cubic Surfaces & Affine Cubics (Inertia Descent, Third-Division Monodromy, Simultaneous Twists & Exact Verification)

## Authoritative Primary Sources (Read Carefully!)
1. Full manuscript under review (3,876 lines):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_kdv_shtuka_oame/t0_raw/elliotglazer_cubic_surfaces.txt`
2. Prior independent scoping notes (§5 "What Astra's cubic proof would establish" & §7 "From the 27 geometric lines to the Albert norm"):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_kdv_shtuka_oame/opus77_kdv_shtuka_cubics/OPUS77_KDV_SHTUKA_CUBICS_SYNTHESIS.md`
3. Existing exact-arithmetic verifier for the 27 lines / Albert norm / Laver bounds:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_kdv_shtuka_oame/opus77_kdv_shtuka_cubics/verify_kdv_shtuka_cubics.py`

## Mission
Perform a deep, rigorous, first-principles mathematical audit of the claimed proofs of Theorems I, II, and III in `elliotglazer_cubic_surfaces.txt`, focusing sharply on the load-bearing arithmetic-geometric steps flagged for priority review, AND construct an exact-arithmetic Python verification/counterexample script in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_kdv_shtuka_oame/opus112_glazer_cubic_audit/`

### Concrete Priority Targets (Work Through Every Single One Explicitly!)
1. **Pointed Sheet & Inertia Descent (Equations (17)–(19) and §2–§4, Propositions 2.1, 3.3–3.6, 4.3):**
   - Check every hypothesis and quantifier in the construction of the pointed lift through the two smoothings BEFORE any degree-divisible-by-three extension.
   - Verify whether local inertia descent at bad primes (including primes $p = 2, 3$ and primes of bad/wild reduction of the universal torsor or matching spaces) genuinely descends a pointed geometric sheet to a rational or prime-to-3 closed point without hidden ramification, unstated tameness, or circularity!
   - If you find a genuine obstruction or gap, construct the **smallest explicit concrete counterexample** (an explicit smooth cubic surface $X/\mathbb{Q}$ or explicit local/finite-field/number-field obstruction verified by exact integer/rational arithmetic) AND determine whether the step is **FATAL**, **REPAIRABLE** (give the exact repaired hypothesis/proof!), or **SOUND**!
2. **Joint Third-Division Monodromy & Simultaneous Twist for Three Selmer Groups (§§8–11, Equations (29), (33)–(39), Propositions 9.5, 9.6, 11.3):**
   - Check whether the joint monodromy over the third-division field / simultaneous cubic-twist construction genuinely controls all three Selmer groups simultaneously without hidden dependencies among the twist parameters, omitted finite primes, or non-independent Frobenius conditions.
   - Check all cited Sha / prime-to-three descent / Heath-Brown / Swinnerton-Dyer / Colliot-Thélène–Sansuc–Skorobogatov interfaces: are the cited theorems applied strictly within their published hypotheses (including 2-primary / 3-primary / real places / Cassels-Tate pairing parity)?
3. **Reduction from Theorem I to Theorem II (Appendices B–C) and Theorem III (Appendix D — Single Affine Cubic Decision Procedure):**
   - Check whether the singular / boundary / hyperplane-at-infinity / reducible / low-rank cases in Appendix D genuinely reduce every affine $f \in \mathbb{Q}[x_1,\dots,x_n]$ of degree $\le 3$ to Theorem I + Theorem II + effective subcases without omitting a subtle singular cubic locus or non-effective height/prime bound!
4. **Exact Structural Synthesis & Concrete Exact-Arithmetic Computations (`verify_cubic_descent_audit.py`):**
   - Write a standalone, 100% exact `int`/`Fraction` (zero float!) Python script `verify_cubic_descent_audit.py` inside `opus112_glazer_cubic_audit/` that tests explicit smooth cubic surfaces (e.g. Swinnerton-Dyer / Cassels-Guy $3x^3+4y^3+5z^3+6w^3=0$, diagonal cubics with nontrivial Brauer group, cubics with non-split 27-line Galois action, local $p$-adic / mod-$p^k$ Hensel lifts at $p=2,3,5,7$, universal torsor / secant-line / $W(E_6)$ orbit checks, AND any explicit counterexample or sharp witness you discover!).
   - Run `PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -B verify_cubic_descent_audit.py` (and `-O`, `-W error` 3-mode parity!) confirming exit 0, empty stderr, byte-identical stdout, and `PYCACHE=0`.

## Deliverables (Write to `opus112_glazer_cubic_audit/`)
1. `OPUS112_CUBIC_DESCENT_AUDIT_REPORT.md` — full theorem-by-theorem, equation-by-equation mathematical verdict (`SOUND` / `GAP_REPAIRABLE` / `COUNTEREXAMPLE_FOUND` / `UNPROVED_INTERFACE`) with exact line citations into `elliotglazer_cubic_surfaces.txt`, complete proofs of any counterexamples or repairs, and exact structural unlocks.
2. `verify_cubic_descent_audit.py` — 100% exact integer/rational verification script covering all explicit witnesses/counterexamples (3-mode parity verified, `PYCACHE=0`).
3. Concise `<= 25`-line executive receipt at:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_kdv_shtuka_oame/OPUS112_CUBIC_DESCENT_RECEIPT.md`
