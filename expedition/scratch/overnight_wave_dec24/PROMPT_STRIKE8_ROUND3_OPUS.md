ALETHEIA-SCOPE: pure-lean

# Pure Mathematics Lean 4 Formalization (Frontier Trio Round 3): Semiring Gauge-Mixing Obstructions, Sharp Tropicalization Threshold, Multi-Chirality Flips, and Free-Gauge vs Stochastic Convex Reversible Rank

You are Round 3 Formalizer (`claude-opus-5-6`) completing a 3-stage pure-mathematics pipeline. Round 1 discovered the unifying semiring gauge-mixing structure (`SimplexCurl` over $(\mathbb{Q}_{>0}, +, \times)$ and `QuotientDichotomy` over $(\mathbb{Q}, \max, +)$), and Round 2 ran an exhaustive adversarial exact-$\mathbb{Q}$ audit that killed loose claims, sharpened every threshold, and uncovered a brand-new separation theorem (`free-gauge reversible rank <= 2` vs `stochastic convex reversible rank = 3` on orders 3 and 4!).

## Primary Inputs (Read Both in Full First!)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike8_grand_braid/round2_astra/ASTRA_ADVERSARIAL_REPORT.md` (YOUR AUTHORITATIVE SPEC — follow every sharpening, drop every rejected claim in A6!)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike8_grand_braid/round2_astra/SUMMARY_STRIKE8_ROUND2.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike8_grand_braid/round2_astra/verify_strike8_round2_attacks.py`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike8_grand_braid/FINDINGS.md`

**STRICT SCOPE DISCIPLINE (from Attack 6):**
- Follow Attack 6's honesty rules completely: NO inflated categorical-functor hype, NO unrestricted rational logarithms, NO claims about rankings including self, honest `N0`/`N1` scope labels in README!
- 100% pure mathematics (positive rational matrices, max-plus matrices, finite cycles, rational polynomials, convex hulls). ZERO applied/systems jargon.

## Target Module Architecture (Lean 4.37.1, ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`, std-3 axioms ONLY)
Build under `certificates/grand_braid_tropical_gauge/` in a clean worktree of `Foundation-0/quotient-lp-bounds` off `origin/main` (branch `feat/grand-braid-tropical-gauge`, completely independent of PRs #19-#23 and `studies/scaled_credit_and_coupling/`!):
- `lakefile.lean`, `lean-toolchain` (`leanprover/lean4:v4.37.1`), `GrandBraid.lean` (root import), `README.md`, `SHA256SUMS`, `GrandBraid/Audit.lean`
- Core modules following the hardened Round 2 manifest (adjust filenames/splits cleanly as needed for modularity & fast parallel elaboration):
  1. **`CycleData.lean` & `TropicalMix.lean`:** Exact cycle discrepancy $\Delta^{\max}_C(M_\lambda) = \sum (\lambda + x_a)_+ - \sum (\lambda + y_a)_+$, inverse / potential / hinge piecewise-linear structure, exact symplectic area integral $\int_{-\infty}^\infty \Delta^{\max}_C(M_\lambda)\, d\lambda = \frac{1}{2}\sum (x_a^2 - y_a^2) = \oint_C \sigma\, d\alpha$, and two-sided union support masks.
  2. **`Tropicalization.lean` & `SharpBound.lean`:**
     - Exact finite-$q$ sandwich with $b$ shared edges: strict factors $2^{\pm b}$ when $b > 0$ and exact equality when $b = 0$!
     - **Sharp uniform sign threshold theorem:** For integer gap $d > 0$ on a $k$-cycle, $q^d \ge 2^{k-1} - 1$ guarantees $R_C(q) > 1$ (strictly positive orientation lift), proved in general + sharp counterexample at $k=3, d=1, q=2$ giving **`81/88 < 1`** vs **`196/183 > 1`** at $q=3$, proving $2^k$ unrestricted optimality AND base-2 sparse preference tie witness!
     - Explicit tropical preference cycle lift theorem to classical multiplicative preference cycles!
  3. **`Strata.lean`:**
     - Universal $k$-cycle compatibility arrangement: exact multiset equivalence $\mathcal{R}_k^{\max} = \bigcup_{\pi \in S_k} V_\pi$ (exact codim-$(k-1)$ subspaces, $k=3 \mapsto 6$ strata / $4$ orbits recovering `SimplexCurl`; $k=4 \mapsto 24$; $k=5 \mapsto 120$).
     - Intersecting-cycle coexistence & shared-edge rank theorems for diamond ($K_4 - e$: `20` maximal spaces, dims `5 x 32` and `6 x 4`) and domino (`360` maximal spaces, dims `7 x 540` and `8 x 36`), showing simultaneous balance on basis cycles forces global balance while distinct local permutations coexist!
  4. **`ChiralityFlip.lean`:**
     - $k=3$ zero-area chirality flip (`-1 -> 0 -> +1`, compact support on `(-4, 0)` vs Zariski-dense multiplicative `17/18, 18/17 != 1`, `24/25 -> 1 -> 25/24`).
     - $k=4$ double chirality flip (`+ -> - -> +`, rational square with roots `1/2, 2`).
     - $k=5$ triple chirality flip (`1/2, 1, 2`) + general $k-2$ flip lower bound for 2 kernels!
     - 3 kernels on a triangle attaining **3 affine flips** AND **6 quadratic flips** (exact rational sign-change certificates across every interval)!
  5. **`Universality.lean`, `ClassicalRank.lean`, & `Preferences.lean`:**
     - **Universal Tropical 2-Kernel Theorem (`GB-4`):** Every $M \in \mathbb{Q}_{\le 0}^{N \times N}$ ($M_{ii} = 0$) equals $\max(S^{(1)}_{ij} - \max_k S^{(1)}_{ik},\; S^{(2)}_{ij} - \max_k S^{(2)}_{ik})$ identically entry-for-entry for explicit symmetric $S^{(1)}, S^{(2)}$, AND exact naive 2-fiber max-quotient lift ($2N$-state upstairs reversible graph reproducing positive-cycle Farkas LP infeasibility, repaired by gauge-adjusted fiber-max)!
     - **Free-Gauge Rank $\le 2$ Theorem (Attack 3 surprise!):** Every positive rational matrix has exact shift-free free-gauge reversible rank $\le 2$ (and symmetric support is necessary & sufficient for nonnegative summands)!
     - **Stochastic Convex Reversible Rank $= 3$ Separation Theorem (Attack 3 BRAND-NEW THEOREM!):** Formalize the exact general two-term convex ceiling (`<= 1/2` on at least one edge of every directed 3-cycle!) AND the explicit positive stochastic matrices on orders `3` and `4` where every forward triangle difference is `5367/10000 > 1/2`, proving $\mathrm{rk}_{\text{stoch-rev}}(M) = 3$ (strictly separating classical convex reversible mixtures from BOTH tropical 2-kernel universality AND free-gauge rank $\le 2$)!
     - **Sharp $m=1 \to 2$ Condorcet Universality (`GB-5`):** Single reversible kernel admits zero off-diagonal preference cycles, while $m=2$ positive row-normalized symmetric kernels realize simultaneous 4-triangle Condorcet cycles on $K_4$ (explicit small-int witness) and 5-cycles on $K_5$!
  6. **`Audit.lean`:** Verify `#print axioms` on ALL main theorems (ONLY `propext`, `Classical.choice`, `Quot.sound`), and run a negative planted-fault check confirming planted `sorry`, `axiom`, and `native_decide` are rejected!

## Verification, Hygiene & PR Delivery
1. Clone `Foundation-0/quotient-lp-bounds` cleanly into `/tmp/wt_strike8_grand_braid` off `origin/main` (branch `feat/grand-braid-tropical-gauge`).
2. Wrap ALL `lake build` and `lake env leanchecker --fresh GrandBraid` invocations in `flock /tmp/aletheia_lean_build.lock ...`!
3. Confirm: `0 sorry`, `0 native_decide`, `0 custom axioms`, `leanchecker --fresh GrandBraid` exit `0`!
4. Write a crystal-clear **Dual-Layer `README.md`** (Plain-English First Principles first, then exact theorem index & honest `N0`/`N1` scope table, linking sibling PRs `#21` `SimplexCurl` & `#22` `QuotientDichotomy`!). Enforce `apros` strictly: **ZERO** em dashes (`—`), **ZERO** internal IDs (`LPI-*`, `SOP-*`, `KG-*`, `Strike *`, `Round *`, `Neon`, `Astra`, `Opus`, `A1..A6`), **ZERO** `/home/<user>` paths, **ZERO** secrets.
5. Generate `SHA256SUMS` (`sha256sum -c` verified!), push branch, open PR on `Foundation-0/quotient-lp-bounds` (verify `OPEN` + `MERGEABLE`), delete `/tmp/wt_strike8_grand_braid`, and write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike8_grand_braid/round3_opus/SUMMARY_STRIKE8_ROUND3.md` (`<= 30` lines: PR URL, commit SHA, theorem & decl counts, `leanchecker --fresh RC=0`, any corrections found, and SHA-256 manifest).
