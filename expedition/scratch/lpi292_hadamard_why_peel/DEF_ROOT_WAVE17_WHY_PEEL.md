# `@definition-root` Wave 17 Deep Structural Why-Peel (LPI-292: `incentre-lattices` -> `continuum` -> `LiftedConeDefect` -> Hadamard Emergence)

- **Date:** 2026-12-22
- **Scope & Discipline:** 5-layer `SOP-27` Recursive Why-Peel + hostile `T1-T4` False-Bedrock Sieve + `SOP-16` Bayt al-Hikma Exact-Operator Audit (`0` forced analogies, Law 5 zero label smuggling).
- **Grounded Upstream Anchors:** `[REDACTED_SECRET:private_org_ref]@0d19826a2ccb` (`IncentreFractal.lean`, `QuadRaySlide.lean`, `PluckerTransposeRigidity.lean`, `473/473` decls, `197/197` `S6Parent/` choice-free), `Foundation-0/continuum#96@dade02dedbae` (`TraceOneGram.Envelope`, `22` Pure-`Init` thms), `Foundation-0/bayt-al-hikma#35@d6629250` (`183/183 []` thms) & `HeritageExactOperators.lean` (`20/20` thms) & `studies/c1_c2_hurwitz_tusi` (`107/107 []` thms), Braid A (`a0656c2cbf41`), Braid B (`91835c9494e5`), Wave 15 (`8ed13403ae9c`), Wave 16 (`16c1f5459d10`, `CHECKS=5933 FAILURES=0`).
- **Honest Scope:** `0/6` open target conjectures proved; strict `0700/0600` local air-gap intact (zero private probe specifics here).

---

## 1. Five-Layer Recursive "Why?" Peel (Stripping Every Domain Label to Certified Bedrock)

### Why #1: Why do `incentre-lattices` (`IncentreSq`, `tau = -1`) and Braid A's heptagon cone (`tau = +1`) land on exact polar antipodes of `continuum`'s 3D trace-one Gram envelope, with `Q_rect(a)` in the interior and `K_{1,4}` at the apex?

Let `S` be any `3 x 3` real symmetric positive semidefinite matrix with `tr(S) = 1` and ordered eigenvalues `s_1 >= s_2 >= s_3 >= 0`. Put `E = e_2(S) = (1 - tr(S^2))/2`, `F = e_3(S) = det(S)`, `K = 3 S - I` (`tr(K) = 0`), `D = det(K) = 27 F - 9 E + 2`, and `r = sqrt(1 - 3 E) >= 0` (`2 r^2 = (s_1 - s_2)^2 + (s_2 - s_3)^2 + (s_3 - s_1)^2`). The characteristic polynomial of `K` is `det(lambda I - K) = lambda^3 - 3 r^2 lambda - D`, whose cubic discriminant satisfies (`continuum#96`, `TraceOneGram.Envelope`):
$$4 r^6 - D^2 = 27 \bigl((s_1 - s_2)(s_2 - s_3)(s_3 - s_1)\bigr)^2 \ge 0 \implies \tau(S) := \frac{D}{2 r^3} \in [-1, +1] \quad (r > 0).$$
Equality `|tau| = 1` holds **if and only if** `S` has a repeated eigenvalue (`O(2)` axial symmetry): `s = (s, s, 1 - 2s)`, where `D = -2(3s - 1)^3` flips sign across the isotropic apex `s = 1/3` (`r = 0`).

Now map all five verified families onto the exact same `(E, F, D)` phase space:

| Family / Object | Exact Spectrum `(s_1, s_2, s_3)` | `(E, F, D)` | `tau` / Locus | 4-Point Curvature `Delta_4 = 2(s_2 - s_3)` |
|---|---|---|---|---|
| `K_{1,4}` star tree | `(1/3, 1/3, 1/3)` | `(1/3, 1/27, 0)` | Apex (`r = 0`) | `0` (exact tree) |
| `incentre-lattices` (`IncentreSq` RG limit) | `(3/8, 3/8, 1/4)` | `(21/64, 9/256, -1/256)` | **Lower oblate arc `tau = -1`** (`s_1 = s_2 > s_3`) | `1/4` (max `2r` for `r = 1/8`) |
| Braid B `52`-orbit `G_B = V_B V_B^T` | `(4/9, 1/3, 2/9)` | `(26/81, 8/243, 0)` | **Exact singular segment `F = (9E - 2)/27`** (`tau = 0`) | `2/9` (balanced interior) |
| `QuadRaySlide` rectangle `Q_rect(a)` (`a > 1`) | distinct `s_1 > s_2 > s_3` | `D > 0`, `|D| < 2 r^3` | **Strict interior** (`0 < tau < +1`) | `2(a^2 - 1)/(a^4 + 4a^2 + 1)` |
| Braid A heptagon cone (`all-omega >= 3`) | `(1/2, 1/4, 1/4)` | `(5/16, 1/32, +1/32)` | **Upper prolate arc `tau = +1`** (`s_1 > s_2 = s_3`) | `0` (tree-like single-axis cone) |

**Why the antipodal split occurs geometrically:**
1. **`incentre-lattices` (`IncentreSq`, `tau = -1`):** Starting from a doubly bisected square, `D_4` rotational symmetry equates the two adjacent-edge Walsh-Hadamard cuts (`s_1 = s_2`) while iterated Kleetope Schur-complement RG preserves strict non-tree resistance (`R_opp(k)/R_adj(k) = (6 S_k + 4)/(5 S_k + 3) > 6/5`, `IncentreFractal.lean:square_non_tree_ratio_gt_six_fifths`), suppressing the diagonal cut `s_3 < s_1 = s_2`. Two equal heavy modes plus one light mode is **by definition** the oblate boundary `tau = -1`, maximizing four-point non-tree curvature `Delta_4 = 2(s_2 - s_3) = 2r` for fixed spread `r`. Breaking `D_4` to a rectangle `Q_rect(a)` (`a > 1`, `QuadRaySlide.lean`) splits `s_1 > s_2 > s_3` into the strict `D > 0` interior; collapsing to `K_{1,4}` restores `s_1 = s_2 = s_3 = 1/3` at the apex.
2. **Braid A heptagon cone (`tau = +1`):** Maximizing nonnegative edge/clique quadratic weight in `R^3` concentrates rays around a single polar mean axis `e_3` (`s_1 = 1/2`) while distributing equatorial rays with `C_7` rotational invariance (`s_2 = s_3 = 1/4`). One heavy axial mode plus two equal equatorial modes is **by definition** the prolate boundary `tau = +1`, maximizing `sum_{i,j} G_{ij} = ||sum v_i||^2` while setting `s_2 - s_3 = 0`.

### Why #2: Why does degree-2 moment pushforward (`S = sum w_i u_i u_i^T`, `G = V V^T`) create systematic blind spots, and what does the diagonal pullback `Delta^*(G otimes G) = G o G` actually do?

Every quadratic moment map `V -> G = V V^T` (and its `3 x 3` compression `S = V^T V / tr(V^T V)`) discards higher-order joint incidence structure:
- Braid A §5 proves explicitly that two strictly acute 7-point frames with identical `S = (1/2) e e^T + (1/4)(I - e e^T)` yield opposite `Gamma_w > 0` support-gap verdicts.
- On `C2` (`w3_n9_nonobtuse_sharp`), the linear copositive witness `W = 2 J - 3 A in COP_9` is blind at degree 1 (`<W, G> = +669,790 > 0`) because pooling linear inner products hides the `DNN_9 \ CP_9` factorization defect.
- In linear neural layers `x -> W x`, compositions remain linear (`rank <= d`), unable to represent quadratic interactions without an elementwise nonlinearity.

Pulling back the tensor square along the diagonal `Delta : X -> X x X` produces the **Hadamard square** `Delta^*(G otimes G) = G o G = (V^{\odot 2})(V^{\odot 2})^T` (and in neural networks, the gated Hadamard product `u o v = Delta^*(u otimes v)`). Geometrically, `v_i -> v_i otimes v_i` is the **degree-2 Veronese embedding** `R^r -> Sym^2(R^r)` (`dim = r(r + 1)/2`, lifting rank `3 -> 6` in `R^3`), achieved at `O(n^2)` (or `O(d)` for vectors) entrywise cost instead of full tensor-product dimension `r^2` (`d^2`).

### Why #3: Why is Hadamard squaring provably TWO-SIDED (non-monotone) on `DNN \ CP`? (Exact Correlation-Contraction Theorem!)

This is the sharpest structural insight of Wave 17. On `G in DNN_n \ CP_n`, Hadamard powering `G -> G^{\circ k}` drives **two opposing forces simultaneously**:
1. **Veronese feature-rank lift (`3 -> 6` at `k = 2`):** expands the span of quadratic forms visible to a fixed dual copositive witness `W in COP_n`, enabling exposure of degree-1-blind `DNN \ CP` defects.
2. **Entrywise correlation contraction toward the CP diagonal-dominance interior:** normalize by positive diagonal scaling `D^{-1/2} G D^{-1/2} =: R(G)` (which preserves `DNN_n`, `CP_n`, and Hadamard powers!). For every non-collinear pair `i != j`, `0 <= R_{ij} < 1`, so `R_{ij}^k -> 0` exponentially as `k -> infinity`.

**Exact Finite-`k` CP Healing Criterion.** Whenever `R_{ij}^2 < 1` for all `i != j` (no duplicate rays), let `k_{dd}(G)` be the smallest even integer `k = 2m` such that every scaled off-diagonal row sum satisfies `\sum_{j \neq i} (R_{ij}^2)^m \le 1`. Then for EVERY even `k >= k_{dd}(G)`, `R(G)^{\circ k}` is symmetric, entrywise nonnegative, and diagonally dominant, hence **`G^{\circ k} \in CP_n` unconditionally** (via `M = \sum_i (M_{ii} - \sum_{j \neq i} M_{ij}) e_i e_i^T + \sum_{i < j} M_{ij} (e_i + e_j)(e_i + e_j)^T`).

Evaluating this exact criterion on BOTH real witnesses explains the two-sided polarity cleanly:
- **Braid B `G_B` (`52`-orbit, `5 x 5` rank-3, `S_B` on singular segment `D = 0, tau = 0`):**
  `max_{i != j} R_{ij}^2 = 1/2`, and the five scaled `k = 2` off-diagonal row sums are **`(5/6, 2/3, 5/6, 3/4, 3/4)`**, with **`max = 5/6 < 1`**! Thus **`k_{dd}(G_B) = 2`**: Hadamard squaring snaps `G_B o G_B` straight into the diagonally-dominant interior of `CP_5` at the very first square (`<H_horn, G_B> = -1` exposed at `k = 1`, healed to `CP_5` at `k = 2` with `<H_horn, G_B o G_B> = +9`)!
- **`C2` / Braid A (`w3_n9_nonobtuse_sharp`, `9 x 9` rank-3, prolate side `D > 0`):**
  Prolate ray clustering drives **`max_{i != j} R_{ij}^2 = 458893791889 / 458955505692 ≈ 0.999866`**, giving scaled `k = 2` max row sum **`≈ 3.778 >> 1`** and pushing diagonal-dominance healing all the way out to **`k_{dd}(G_{C2}) = 120`**! That huge delay (`k_{dd} = 120` vs `2`) opens a **transient low-degree exposing window** at `k = 2` (`<2J - 3A, G> = +669,790` -> `<2J - 3A, G o G> = -261,387,886 = -(D - 3 L)`, sign pattern `[+1, -1, +1, +1, +1]`), BEFORE asymptotic correlation contraction heals `G^{\circ k}` back into `CP_9`!

### Why #4: Why does sector conditioning BEFORE squaring strictly beat unconditioned degree-2 lifts?

In Euclidean/Loewner order, pooling across sectors `a` before squaring strictly loses variance by the operator Jensen identity:
$$\sum_a p_a (v_a v_a^T) - \Bigl(\sum_a p_a v_a\Bigr)\Bigl(\sum_a p_a v_a\Bigr)^T = \sum_a p_a (v_a - \bar{v})(v_a - \bar{v})^T \succeq 0.$$
Equivalently, isolating a sector `S` BEFORE applying a nonlinear degree-2 or power lift prevents opposite-sign or dominant-sector mass from masking the defect:
- **Braid B (`2K_2`-conditioned Clebsch cut):** conditioning on `2K_2` breaks the pooled Clebsch barrier `3/64 -> 1/32` (`0.046684 <= R_6 < 0.046684212`).
- **`[REDACTED_SECRET:private_org_ref]` PR #12 (`S_sel^2` selector):** conditioning onto the single unit residue arm `k == 1 mod p` before applying the quadratic/power factor `H` suppresses all non-selected arms `k != 1 mod p` by `>= 2q` (or `(p+1)q`), refuting `e_eff(F) >= e_eff(A) + m q` at `m = 4, b = 1` (`+3q < +4q`) and even `3 b q` at saturation `m = 3, b = p` (`+(3p-1)q < +3pq`).
- **Neural networks (MoE routing / sparse gating before SwiGLU):** routing tokens into a sector before `u o v` avoids cross-regime cancellation in a single pooled bilinear projection.

### Why #5 (Certified Algebraic Bedrock, and Explicitly Where It Stops!)

After stripping every domain name, there is **NO** mystical grand unified functor that collapses all four fields into one theorem. What genuinely survives at certified bedrock is **ONE clean typed algebraic architecture with an explicit `Sym^2 / Alt^2` fork**:

```
                        (-)^{\otimes 2}  (char != 2)
                       /                            \
         Sym^2 summand                               Alt^2 summand
      (Additive / Conic)                       (Multiplicative / Tensor)
              |                                            |
  Factorizable Cone C_fact                   Crossing vs Planar Tensor Rank
       |   (embed)                           A_m vs B_m (and A_m^{x2} vs B_m^{x2})
       v                                                   |
  Moment Shadow Cone C                       Universal Transpose Rigidity:
       |   \Pi_S^* (optional sector gate)    rank(SWAP_M - P x Q^T) >= dim Alt^2(K^M) = C(M,2)
       v                                     m=2: C(2,2)=1 (Plucker), C(4,2)=6<=9 (Plucker^2)
  Diagonal Pullback \Delta^*                 m>=3: C(m,2)>=3>1 (N=1), m^4-5m^2-2>=34>0 (N=2)
  G -> G o G  (or u o v)
       |
  Two-Sided Window (k < k_dd vs k >= k_dd)
  + Dual Witness W in C_fact^* \ C^*
```

**Where this bedrock STOPS:**
1. It does **NOT** unify `DNN \ CP` (real-order conic positivity) with `PluckerTransposeRigidity` (field-characteristic-only `char != 2` alternating rank) into one proof; they sit on the **`Sym^2` vs `Alt^2` opposite summands** of `(-)^{\otimes 2}`!
2. It does **NOT** make `F_p` Witt jets (`PR #12`) into a positivity cone; `S_sel^2` transfers the *sector-conditioning + power-amplification* operator pattern, NOT `DNN / CP` positivity.
3. It does **NOT** reduce `softmax` attention or non-convex SGD in neural networks to finite-degree Veronese cones (only the bilinear/gated Hadamard layer `u o v = Delta^*(u otimes v)` is an exact operator identity; `softmax` breaks polynomiality and weight matrices have arbitrary signs).

---

## 2. Hostile `T1-T4` False-Bedrock Sieve (Attempting to Kill the Unification!)

| Sieve Gate | Hostile Attack / Falsifier | Exact Verdict (Survives vs Killed) |
|---|---|---|
| **T1 (Selection-Bias / Low-Degree Inevitability)** | ANY `3 x 3` trace-1 PSD matrix lives on the unique 2D region `4(1 - 3E)^3 >= D^2`, and ANY `O(2)`/axial family MUST land on `tau = +-1` (`s_1 = s_2 > s_3` or `s_1 > s_2 = s_3`). Isn't the antipodal placement of `IncentreSq` vs Braid A merely forced by low-degree algebra? | **PARTIALLY KILLED (Honest T1 Pruning!):** The *shape* of the envelope and the fact that axial families hit `tau = +-1` ARE universal low-degree algebra (not a mysterious cosmic coincidence). What **SURVIVES T1** is non-trivial: (a) why `IncentreSq`'s Schur-RG flow stays bounded away from the `K_{1,4}` apex (`R_opp/R_adj > 6/5 -> s = (3/8, 3/8, 1/4)`), (b) why Braid B's `52`-orbit `G_B` hits the exact singular segment `D = 0` (`s = (4/9, 1/3, 2/9)`) with `k_{dd} = 2`, and (c) why `C2`'s `w3_n9` prolate clustering delays `k_{dd}` to `120` to open the `-261,387,886` exposing window! |
| **T2 (Basis / Metric / Representation Swap)** | Swap Euclidean basis `G -> U G U^T`, or swap `R` -> `F_p` / `softmax`. What breaks? | **EXACT SPLIT:** (1) `S` eigenvalues (`E, F, D, tau`) are invariant under ambient orthogonal change `V -> V Q`, whereas Hadamard squaring `G o G` is **NOT** invariant under vertex/neuron basis rotation `G -> U G U^T`! That non-invariance is a **feature**, explaining why Walsh-Hadamard rotation (`H_d` in `SiliQuant` / `QuaRot`) alters outlier cones before elementwise quantization/gating. (2) Swapping `R -> F_p` kills `DNN/CP` positivity while preserving `Alt^2` transpose rigidity (`F_3, F_5`) and residue-sector conditioning (`S_sel`). (3) Swapping polynomial `u o v` -> `softmax(QK^T)` breaks finite-degree Veronese closure. |
| **T3 (Dual / Quotient / Inversion Flip)** | Dualize primal compression (`CP -> DNN -> moments`) <-> dual witness separation (`quadratics -> COP -> Sym^2 duals`), and test whether `PluckerTransposeRigidity` is the same obstruction. | **HONEST DUAL SPLIT:** Primal/dual cone duality pairs `DNN \ CP` with `COP \ (PSD + N)`. By contrast, `rank(SWAP_M - P x Q^T) >= C(M, 2)` is a **multiplicative `Alt^2` tensor-contraction obstruction** valid over any field of `char != 2` with zero positivity cone. Treating them as one theorem is KILLED by T3; their exact link is `V^{\otimes 2} = Sym^2(V) \oplus Alt^2(V)`. |
| **T4 (True-Bedrock Certificate)** | What exact quantitative invariants survive T1-T3 with zero hand-waving? | **CERTIFIED BEDROCK:** (1) `4 r^6 - D^2 = 27 prod(s_i - s_j)^2` (`continuum#96`), (2) `k_{dd}(G_B) = 2` (`max row sum = 5/6 < 1`, `D = 0`) vs `k_{dd}(G_{C2}) = 120` (`max R_{ij}^2 = 458893791889/458955505692`, `<2J - 3A, G o G> = -261,387,886`), (3) `rank(SWAP_M - P x Q^T) >= C(M, 2)` (`PluckerTransposeRigidity.lean`, `m^4 - 5m^2 - 2 >= 34 > 0` for `m >= 3`), (4) `S_sel` PR #12 refutations (`m = 4, b = 1` & `m = 3, b = p`) + `m = 3` invariant `k_0*slope - cross = k_0/2 != 0`. |

---

## 3. `SOP-16` Bayt al-Hikma Exact-Operator Audit (`0` Forced Analogies!)

Auditing all verified `Foundation-0/bayt-al-hikma` exact-operator suites against this cubic-cone / diagonal-pullback mechanism yields **two exact typed polynomial/operator identities** and **explicit Law-5 rejections** of everything else:

### Exact Typed Operator Matches (`PASS`)
1. **Sharaf al-Din al-Tusi Cubic Master & Margin (`Foundation-0/bayt-al-hikma#35@d6629250`, `183/183 []` Lean: `tusi_master`, `tusi_upper_bound`, `tusi_margin`) + Omar al-Khayyam Depressed Cubic Tangency Cusp (`HeritageExactOperators.lean:khayyam_cubic_discriminant_cusp`):**
   - **Tusi margin = axial trace-one Gram envelope:** For `f(x) = x^2(a - x)` on `[0, a]`, Sharaf al-Din al-Tusi's exact critical-point margin is `4 a^3 / 27 - x^2(a - x) = (x - 2a/3)^2 (x + a/3) >= 0`. Setting `a = 1/2` and `x = s` for ANY axial trace-one Gram matrix `S = diag(s, s, 1 - 2s)` gives `F(s) = det(S) = 2 s^2(1/2 - s)` and the **exact algebraic identity**:
     $$\frac{1}{27} - F(s) = 2\Bigl(s - \frac{1}{3}\Bigr)^2\Bigl(s + \frac{1}{6}\Bigr) \ge 0.$$
     The single Tusi critical point `s = 1/3` (`K_{1,4}` apex, margin `0`) splits the exact same polynomial margin into the prolate upper arc `s < 1/3` (Braid A `s = 1/4`, exact margin `5/864`) and the oblate lower arc `s > 1/3` (`IncentreSq` `s = 3/8`, exact margin `13/6912`)!
   - **Khayyam cusp = envelope boundary:** Substituting `a = -3 r^2, b = -D` from `det(lambda I - (3 S - I)) = lambda^3 - 3 r^2 lambda - D` into Khayyam's depressed cubic discriminant `Delta = -4 a^3 - 27 b^2` yields the **exact identity** `Delta = 27(4 r^6 - D^2) >= 0`, so the trace-one boundary `|tau| = 1` IS literally Khayyam's conic-tangency cusp `Delta = 0`.
2. **Nasir al-Din al-Tusi Planar Couple (`tusi_matrix_curl_annihilation`, `c2_tusi_rotation_adjoint`) & `studies/c1_c2_hurwitz_tusi` Walsh-Hadamard `H_4` (`107/107 []` Lean):**
   - Averaging `(M(a, b) + M(a, -b))/2 = (M + M^T)/2 = diag(a, a)` is literally the `Sym^2` orthogonal projection annihilating the `Alt^2` skew component (`char != 2`).
   - `C2Bridge.lean`'s `4 x 4` Sylvester Walsh-Hadamard transform `H_4` is the exact `Z_2^2` character transform mapping `incentre-lattices` / `QuadRaySlide` four-point pair sums `(p_1, p_2, p_3)` to cut eigenvalues `(s_1, s_2, s_3)` (`p_3 - p_2 = 2(s_2 - s_3)`).

### Honest Law-5 Rejections (`LAW5_NO_FORCED_BRIDGE`)
- **Al-Kashi's `sin(1°)` contraction / chord rationalization, Ibn al-Haytham's Faulhaber quartic paraboloid wall & Alhazen reflection quartic, Al-Biruni's dip-angle Laurent pole, Thabit ibn Qurra's amicable pairs, Al-Khazini's alloy buoyancy, Ibn al-Nafis's septal rerouting, and classical Euclidean triangle angle-bisectors:** NONE of these share a typed operator isomorphism with `DNN \ CP` Hadamard-squaring polarity (`k_{dd}`) or `SWAP_M - P x Q^T` transpose rigidity. Explicitly rejected to keep zero vocabulary smuggling.

---

## 4. Single Concrete Next Door Unlocked in `[REDACTED_SECRET:private_org_ref]`

Evaluating the three candidate next doors in `[REDACTED_SECRET:private_org_ref]`:
- **Issue #1** is a high-level note quoting Alpoge's unification statement across `abc`/Vojta/Zilber-Pink/ERH/Artin/Dedekind, NOT a single isolated formal target.
- **`N >= 3` multi-Kronecker rigidity** (`min rank(SWAP_M - sum_{a=1}^R P_a x Q_a^T)` for `R > 1`) is a strong **secondary** algebraic target (`Alt^2` summand) for asymptotic `New.Seed` separation, but currently lacks a clean `R > 1` lower-bound induction template.
- **THE SINGLE HIGHEST-LEVERAGE CONCRETE NEXT DOOR: Proving the Surviving `m`-Free `3 b q` Lifting Floor for `1 <= b < p` in PR #12 (`orda-aska`):**
  1. **Why this door is uniquely unlocked RIGHT NOW:** Wave 16 ALREADY disproved both the original `e_eff(F) >= e_eff(A) + m q` (`m = 4, b = 1`) and saturated `3 b q` (`m = 3, b = p`), and proved in pure-`Init` Lean 4 (`PluckerTransposeRigidity.lean` Theorem 7, `[]` zero axioms) that the **`m`-free below-saturation floor `e_eff(F) >= e_eff(A) + 3 b q` (`1 <= b < p`) is arithmetically SUFFICIENT** to close the `5(v_0 + v_1) <= 4 d + 2 e_eff` induction across the entire large-prime `abc-lean` regime (`p > M >= b`)!
  2. **Exact attack unlocked by Wave 16-17's residue-conditioned determinant invariant:**
     - Restrict to any maximizing residue class `k == k_0 (mod p)` of `A = [x_m^b] F` (`L_{k_0}(A) = L_eff(A)`).
     - Lift the exact `m = 3` shift-`2q` determinant invariant `k_0 * slope_t[z_0^{2 p^2}] - [z_0^{p^2} z_1^p] == k_0 / 2 != 0 (mod p)` (already verified for ALL `k_0 in F_p^x`, `p = 5, 7, 11`, bridging the exceptional zero-slope point `k_0 = 1/2 mod p`) to arbitrary `1 <= b < p` and `m >= 3`: taking the `b`-th finite difference `\Delta_t^b` along `k = k_0 + t p^{m-2}` stays nonzero precisely because `b! != 0 (mod p)` for `1 <= b < p` (explaining algebraically WHY our Refutation 2 broke at `b = p`, where `p! == 0 mod p` kills `\Delta_t^p`!).
  3. **Concrete kill gate for Wave 18:** Test `\Delta_t^b` on `u_m(k_0 + t p^{m-2})^b` for `m = 3, 4`, `1 <= b < p`, `p = 5, 7`, and attempt a general multi-term counterexample search below saturation (`1 <= b < p`). If no counterexample survives and the `b! != 0 (mod p)` Vandermonde/Wronskian invariant generalizes to arbitrary lower-coordinate cross-terms, formalize the `1 <= b < p` theorem in pure-`Init` Lean 4 and resolve PR #12's `(0.328, 1/3)` window cleanly with `orda-aska`!
