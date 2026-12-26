# Wave 3R · Paired Cayley & Polar-Geodesic Model Merging on `M6`'s 40 Trained MHA+ReLU Models + Depth-$L$ Composition

You are working in `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3r-cayley-merge` (fresh local git repo; NO remotes, NO pushes, NO PRs, NO Lean/Lake builds, NO GPU, NO paid APIs). Keep peak RSS < 250 MiB and run strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`).

## Context (Direct Constructive Follow-Up to Wave 3N's `SOP-27` Peel of Moonshot 6!)
Inspect READ-ONLY:
- `[REDACTED_SECRET:unix_home_path]/Projects/astra-m6-gauge-merge` (`e9956979ee67`, `RESULTS.md`, `THEORY.md`)
- `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3n-why-bedrock` (`17efd0b6352a`, `WHY_PEEL_REPORT.md` Cluster E)

Moonshot 6 proved exact bilinear/ReLU midpoint barrier laws ($M_{1/2} - \bar M_{1/2} = -\frac{1}{4}\Delta L^\top \Delta R$; full-rank $GL$ path exact iff $(D-I)^2=0$) and cut independent-seed barriers `6.38×` vs Git Re-Basin (`0.4760 -> 0.0747` nats geometry; `0.8662 -> 0.3385` nats lookup) via linear chords after $S_d \times \mathbb{R}_{>0}^d \times O(d_k)$ alignment.
Then Wave 3N's `SOP-27` peel proved:
1. Depth-$L$ linear chord exactness sharply forces nilpotence $N_i^L = 0$, AND
2. **Paired Cayley paths** eliminated synthetic bilinear/ReLU midpoint MSE (`1/64`, `1/128` -> `0`) and CE barriers (`0.0983`, `0.0304` -> `0`) even when $(D-I)^2 \ne 0$!

## Scientific & Engineering Mission (Zero-Spin Empirical + Algebraic Shootout!)
1. **Exact Head-to-Head on Moonshot 6's Exact 40 Trained MHA + ReLU Models (`10` disjoint pairs/task × `11` $\alpha$ values, both Geometry & Lookup, `clean / PDO.5 / PDO2`):**
   - Compare **data-free `Joint + Linear`** (`0.0747 / 0.3385` nats) against:
     - **`Joint + Paired Cayley` ($Q/K$ and $V/O$ paired bilinear Cayley paths + geometric-mean/Cayley-scaled ReLU path)**,
     - **`Joint + Polar/SVD Geodesic` (orthogonal-factor Cayley/geodesic interpolation + symmetric positive-definite factor log-Euclidean/linear interpolation)**,
     - **`Joint + Exact Bilinear Rank-Matched Correction` (interpolating the invariant bilinear product $M_t = (1-t) M_A + t M_B$ directly and re-factoring into $(L_t, R_t)$ via balanced SVD!)**!
   - Measure exact midpoint CE barrier (nats), accuracy drop (pp), positive trapezoid area, peak barrier, AND **check explicitly whether any method cures Moonshot 6's single lookup outlier pair `6108/6109` (`0.541 -> 0.559`)!**
   - Be brutally honest (`Law 4`): report BOTH wins AND any regime where nonlinear/Cayley/SVD paths worsen or equal linear chords (including exact computational cost in C11 `-O3` ms/pair!).
2. **Depth-$L$ ($L = 2, 3, 4$) Multi-Layer MLP/Attention Composition Stress Test:**
   - Test `Raw`, `Perm` (Git Re-Basin), `Joint Linear`, `Joint Paired Cayley`, and `Joint Balanced-Product` on trained 3-layer & 4-layer ReLU/bilinear networks across `10` independent seed pairs + same-orbit `PDO2` transforms!
   - Verify exact preservation of `0/0/0/0` on same-orbit `PDO2` AND measure whether depth amplifies the gap between linear chords ($O(L^2)$ quadratic drift when $N_i^L \ne 0$) and Paired Cayley / Balanced-Product paths!
3. **Standalone C11 `-O3 -Wall -Wextra -Werror` + ASan/UBSan Engine:**
   - Implement the winning data-free `Joint + Cayley / Balanced-Product` merge kernel in C11 (`0` external deps), verify exact bitwise/tolerance parity vs Python across all pairs, and benchmark exact median ms/pair!

## Verification Rigor (Mandatory)
- Zero bare `assert`s in Python (`if not ...: raise ...`).
- `3x` isolated Python parity (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identical stdout!
- R5 mutation testing: `>= 25` mutants (wrong Cayley sign, non-orthogonal factor, broken $PDO2$ invariance, skipped SVD sign alignment, mismatched $\alpha=0,1$ endpoints) — `100%` killed!
- Include a crisp `SOP-27` Layer 1 → Bedrock "Why?" peel explaining *when* Paired Cayley / Balanced-Product paths strictly beat linear chords vs when rank/non-commutativity creates an irreducible geometric obstruction!
- Commit cleanly in `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3r-cayley-merge`, verify `sha256sum -c SHA256SUMS`, and write a crisp `<=35`-line executive receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W3R_CAYLEY_MERGE_DEC11.md`.
