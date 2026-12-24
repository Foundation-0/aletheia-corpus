# Strike 8 Round 2: Adversarial Audit & Boundary Sharpening (`Astra 6.3`, CPU-Only Exact-Q)
## Target: Semiring Gauge-Mixing Obstruction Functor (GB-1..GB-5)

You are Round 2 Adversarial Verifier & Obstruction Mapper in a 3-model Frontier Trio (`Neon` R1 -> `Astra 6.3` R2 -> `Opus 5.6` R3 Zero-Mathlib Lean 4).
Your job is to **attack, break, sharpen, and stress-test** every theorem, boundary hypothesis, counterexample, and novelty claim produced in Round 1 so that Round 3 (`Opus 5.6`) formalizes ONLY airtight, razor-sharp, publication-grade theorems in zero-Mathlib Lean 4!

## Primary Inputs (Read in Full)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike8_grand_braid/FINDINGS.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike8_grand_braid/GRAND_BRAID_OBJECT_AND_WHY_PEEL.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike8_grand_braid/TRIO_ROUND2_3_SPEC.md`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike8_grand_braid/verify_grand_braid_exact_q.py`

## Mandatory Adversarial Attack Agenda (Exact-Q, Zero Floats, Zero GPU)
Run and settle ALL SIX attacks from `TRIO_ROUND2_3_SPEC.md` with exact rational arithmetic (`fractions.Fraction`, `int`, stdlib only; ZERO bare `assert`s):

1. **Attack 1 — Sparse / Zero-Weight Boundary of `GB-1` ($\mathbb{Q} \cup \{-\infty\}$):**
   - Extend to $-\infty$ (zero entries in $\mathcal{S}_\times$). Test asymmetric support where one kernel has $0$ on an edge of $C$ while the other is positive.
   - Determine the EXACT minimal support hypothesis required for the finite-$q$ sandwich $2^{-k} q^{\Delta^{\max}_C} < R_C(q) < 2^k q^{\Delta^{\max}_C}$ and the exact tropical lift!
2. **Attack 2 — Coupled Intersecting Cycles on Non-Complete Graphs (`GB-2`):**
   - Test $K_4 - e$ (two triangles sharing an edge) and the 6-vertex domino (two 4-cycles sharing an edge).
   - Can two kernels satisfy `Compatible` on each individual cycle via DIFFERENT $S_k$ permutations while failing global reversibility, OR does the shared edge force a rigid sub-arrangement? Compute exact $\mathbb{Q}$-RREF dimensions and explicit witnesses/counterexamples!
3. **Attack 3 — CRITICAL SEPARATION: Classical Exact Entry-for-Entry Reversible Mixture Rank $\mathrm{rk}_{\text{rev}}(M)$ vs Tropical `GB-4` (`m = 2`):**
   - `GB-4` proved $m = 2$ symmetric kernels are 100% universal entry-for-entry in $\mathcal{S}_{\max}$.
   - **Attack:** Forbid row-constant shifts $+K$! Require EXACT entry-for-entry classical equality $M = \sum_{r=1}^m D_r^{-1} B^{(r)}$ with positive symmetric $B^{(r)} > 0$ (or nonnegative symmetric $B^{(r)} \ge 0$).
   - Test on $K_3$ and $K_4$ via exact-$\mathbb{Q}$ algebra / Farkas LP: can you prove an **EXPLICIT matrix $M \in \mathbb{Q}_{>0}^{N \times N}$** (or $N=3$ / $N=4$ witness) where $m = 2$ FAILS classical entry-for-entry representation (forcing $\mathrm{rk}_{\text{rev}}(M) \ge 3$) while $m = 2$ SUCCEEDS 100% in tropical $\mathcal{S}_{\max}$?! If true, give an exact polynomial/rational obstruction certificate verifiable in 10 lines of Lean 4!
4. **Attack 4 — Maximum Number of Chirality Flips (`GB-3` Sharpness):**
   - Construct an explicit $k = 5$ **triple-flip witness** (`3` positive roots / `3` chirality flips for $m = 2$ on a 5-cycle, verifying exact rational sign changes across 4 intervals!).
   - Test $m = 3$ symmetric kernels on a triangle ($k = 3$) along a 1D path $(1-s)A_1 + s A_2 + \dots$ (or quadratic/affine path in the 3-simplex of kernels): can $m = 3$ on a triangle beat `1` chirality flip? Prove exact maximum flips or construct explicit multi-flip witness!
5. **Attack 5 — Sharpness of the $2^k$ Factor & Failure of $q = 2$ at $\Delta = 1$ (`GB-1`):**
   - Construct an explicit integer $k = 3, \Delta^{\max}_C = +1$ witness where $R_C(q=2) < 1$ (or determine the exact sharp threshold $q_0(k, \Delta)$!), proving the $2^{-k}$ factor is genuinely needed and $q = 2$ does NOT always lift $\Delta = +1$!
   - Also check whether $2^{-k}$ can be sharpened to $(1 + q^{-\text{gap}})^{-k}$ or exact optimal constant for fixed $k$.
6. **Attack 6 — Honest Prior-Art & Scope Audit (Law 4, `N0`/`N1`/`N2`):**
   - Independently assess novelty of `GB-1`..`GB-5` + any NEW Attack 1-5 discoveries against Maslov/Litvinov dequantization, Viro patchworking, Kolmogorov cycle criterion, Butkovic max-plus algebra, McGarvey/Debord Condorcet theorems, and nonnegative matrix / symmetric-scaling decompositions.
   - Tag every single theorem honestly (`N0`, `N1`, `N2`), specify exact hypotheses for Round 3 (`Opus 5.6` zero-Mathlib Lean 4 formalization under `Foundation-0/quotient-lp-bounds`, folder `certificates/grand_braid_tropical_gauge/`), and flag anything that must be dropped or weakened!

## Mandatory Deliverables (ALL in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike8_grand_braid/round2_astra/`)
1. **`verify_strike8_round2_attacks.py`**: Exact-$\mathbb{Q}$ R4 verifier (`fractions.Fraction`, `int`, stdlib only; ZERO floats, ZERO bare `assert`s, explicit planted-fault self-checks). Run 3x R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) via `$HOME/.venvs/aletheia-gpu/bin/python3` with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1` and verify bit-identical stdout SHA-256!
2. **`ASTRA_ADVERSARIAL_REPORT.md`**: Full attack-by-attack verdicts (KILLED / SHARPENED / CONFIRMED / NEW THEOREM), exact rational witnesses, Law-4 novelty tags, and the exact hardened **Round 3 Lean 4 Specification** (pure math, ZERO ML/RL vocabulary, ready to hand straight to `Opus 5.6`).
3. **`SUMMARY_STRIKE8_ROUND2.md`** (`<= 35` lines): Exact verdicts on Attacks 1-6, new theorems/counterexamples discovered, R4 SHA-256, and final Round 3 theorem manifest.

## Hard Rules
- **CPU-ONLY!** NEVER touch GPU (`CUDA_VISIBLE_DEVICES=""`).
- ZERO em dashes (`—`), ZERO secrets, ZERO `/home/<user>` paths in prose, ZERO bare `assert`s.
- Do NOT open GitHub PRs in Round 2 (Round 3 will ship the complete verified Lean 4 package cleanly to `Foundation-0/quotient-lp-bounds`).
