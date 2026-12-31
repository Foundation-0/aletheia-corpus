# ASTRA-96 · Frontier Pure-Math Strike: Closing the Minimal Binary Witt-Carry Length [8, 28], Global-Union Separation & Mod-p / 4-Anchor Obstruction Synthesis

## Pure Mathematical Context (Primary Sources on Disk)
Read the exact definitions, constructions, and proofs in:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra92_fallback_witt_mod4/ASTRA92_BATCH2_FULL_REPORT.md` (specifically the `v32`/`v34` Witt carry sections and `v31` Segre pencil section)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra92_fallback_witt_mod4/verify_fallback_batch2.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/vibe_swarm_hodge_grothendieck_r4/astra_pingpong/PROOFS.md` (Section 1A: 4-anchor spherical truncation, 6-label switching laws, and the 7-label projector-block next frontier)

## Open Frontier Problems (Go for Structural Breakthroughs, Not Incremental Tweaks!)
1. **Crush the Minimal Binary Witt-Carry Separating Length Window $L_2^* \in [8, 28]$:**
   - Prior verified theorems establish: (i) all 3-factor Witt carry classes vanish through length $L \le 7$ and whenever any mode has dimension $\le 2$; (ii) over $\mathbb{F}_2$, an explicit 28-term Fano witness in $3 \times 7 \times 7$ has tangent rank $146/147$ and dual pairing $1 \pmod 2$.
   - **Attack from BOTH ends:**
     - **Upper bound:** Can you construct a STRICTLY SHORTER nonzero 3-factor Witt carry witness over $\mathbb{F}_2$ (e.g. inside $3 \times 3 \times 3$, $3 \times 4 \times 4$, $3 \times 5 \times 5$, or $3 \times 6 \times 6$, reducing $28$ sharply toward the true threshold $L_2^*$)?
     - **Lower bound:** Can you raise the universal vanishing floor strictly above $7$ (e.g. $L \le 8, 9, \dots$) via an exact structural/linear-algebraic theorem (rank-deficiency / slice-dimension / Jacobian cokernel bound)?
2. **Resolve Global-Union Separation (Open After Converse Disproof):**
   - The 28-term binary Fano witness proved that a nonzero Witt carry class does NOT automatically imply distinct global unions (its two lifts have complementary affine fibers with identical union!).
   - **Settle the real structural question:** Does there EXIST a finite-field 3-factor tensor family with a nonzero Witt carry class whose two lifts genuinely separate global unions (give an explicit exact witness!), OR is there a structural theorem explaining exactly when global-union equality vs. strict separation occurs (e.g. fiber-complement / affine-translation obstruction criterion)?
3. **7-Label 4-Anchor Spherical Truncation (`1A` Frontier Check):**
   - Check the exact minimal 7-label projector-block extension of the 4-anchor spherical truncation from `astra_pingpong/PROOFS.md` (Section 1A): can 7 labels break the 6-label Outcome II switching-law barrier, or does an exact rational positivity / trace-identity obstruction persist?

## Hard Verification Discipline
- Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra96_witt_carry_frontier/`.
- Write:
  1. `ASTRA96_FULL_PROOFS.md` — rigorous theorems, proofs, minimal counterexamples, and exact structural criteria (distinguishing proved theorems vs. finite checks vs. open boundaries cleanly).
  2. `verify_astra96_frontier.py` — independent exact-arithmetic verifier (`int`, `fractions.Fraction`, `math.isqrt`, stdlib only; zero floats, zero bare `assert`s) certifying EVERY new witness, lower bound, global-separation check, and 7-label projector calculation.
- Run `verify_astra96_frontier.py` under all three `-I` modes with `PYTHONDONTWRITEBYTECODE=1`:
  - `python3 -I -B verify_astra96_frontier.py`
  - `python3 -I -O -B verify_astra96_frontier.py`
  - `python3 -I -B -W error verify_astra96_frontier.py`
  Confirm byte-identical stdout, empty stderr, and `PYCACHE=0`.
- Write a concise `<=25`-line executive receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/ASTRA96_WITT_CARRY_RECEIPT.md` summarizing the exact tightened window for $L_2^*$, global-union separation resolution, 7-label 4-anchor verdict, verifier & stdout SHA-256 hashes, and 3-mode replay status.
