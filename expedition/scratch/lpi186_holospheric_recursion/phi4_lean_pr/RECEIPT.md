# RECEIPT — Phi_4 Second Peak, CRT Lift, Phi_6 Braid & Henriksson Staging

- **Lean build:** `lake clean && lake build` RC=0, **10/10 jobs**, 0 warnings/errors (`-DwarningAsError=true`).
- **Public theorem count:** **34** (Phi4SecondPeak 14, AllRankCrtLift 11, CyclotomicBraidAndHenriksson 9).
- **Axiom audit:** 20/34 depend on no axioms; 14/34 use only standard Lean kernel axioms
  (5 `propext` only, 7 `Quot.sound` only, 2 both); 0 `sorryAx`, 0 custom axioms,
  0 `Classical.choice`, 0 `native_decide`, 0 `bv_decide`.
- **Kernel replay:** `leanchecker -v` (3 modules) RC=0; `leanchecker --fresh` per module 3/3 RC=0.
- **Independent verifier:** `verify_phi4_braid.py`, **12,638 exact checks, ALL PASS**
  (integer/`Fraction` only, zero floats, zero `math`, zero bare asserts).
  - Rank-2 Phi_4: generator m=2..30; exhaustive m=6 n=216..222 = 36,32,34,34,35,35,36
    (cliff 217..221 < 36; break 222 = 36).
  - All-rank CRT dichotomy: R=2..6, m=2..6, 1<=k<=R (100 cases); rank-3 table n=16..24 =
    8,7,6,7,8,7,8,8,8.
  - Phi_6: m=1..2000 identities and gcd=7 iff m==5 mod 7.
  - Henriksson: discriminant identity; Sturm counts on [-2,2] at 12 inside samples
    in [-1,25/23] all on-circle and 8 outside samples all rejected.
- **R4 parity:** `-I -B`, `-I -O -B`, `-I -B -W error`: all RC=0, empty stderr,
  byte-identical stdout; **SHA-256 `04a80cb7208c83691240bd780795067eb8e1cab08750c9fb5738597934011533`**.
- **AST hygiene:** floats=0, math_imports=0, bare_asserts=0, float_calls=0.
- **Staged repo:** `pr_stage/pr_math0_phi4_second_peak`, branch
  `feat/phi4-second-peak-crt-lift-and-cyclotomic-braid`, commit
  **`4cc6ebf3f59b379abaa473669e29b7013caebb85`** (15 files; zero `.lake`/`.olean` tracked).
- **Logs:** `logs/lean_build.log`, `logs/axioms.log`, `logs/leanchecker.log`, `logs/verify_r4.log`.
- **Scope:** Lean checks universal algebraic identities plus finite kernel-decided instances;
  broader finite ranges and Sturm samples are exact Python checks; no universal all-`m`/all-`R,k`/
  all-`t` Lean theorem is claimed.
