# Multi-Door Mathematical Object Convergence: `LiftedConeDefect` and the Universal Rank-2 to Rank-3 Phase Transition

## 1. Executive Verdict and Stage-1 Kill-Gate Status

- **Candidate multi-door mathematical object:** **`LiftedConeDefect`**, the 5-tuple `(C, C_fact, Sym^2, W, mu_3)` joining a commutative ordered positivity semiring `(C, +, o)` and its factorizable/tree subsemiring `C_fact` with a degree-2 semiring lift `Sym^2(x) = x o x`, an explicit dual pricing witness `W in C_fact^* \ C^*`, and the rank-3 trace-1 cubic Gram moment map `mu_3(S) = (E(S), F(S))` with discriminant `D_3(S) = det(3 S - I_3) = 27 F - 9 E + 2` and four-point curvature gap `Delta_4(S) = 2(s_2 - s_3)`.
- **Stage-1 exact-`Q` kill-gate verdict:** **PARTIAL-SURVIVED WITH SHARP BOUNDARIES (4 Doors Connected by Exact Operators; 1 Door Refuted Inside Cone).**
  - Executed verifier: `scratch/lpi291_push_and_braids/verify_lpi291_cubic_cone_killgate.py` (`CHECKS=295 FAILURES=0`, zero floats, zero bare asserts, 3-mode R4 bit-identical stdout `58674ccd3e7e1d50`, empty stderr `e3b0c44298fc1c14`, script SHA-256 `09e16b9486a01cff`).
  - **What SURVIVED with exact equations:**
    1. **Brand-new `New.Seed` rank-2 to rank-3 phase transition (`KG3`):** On 4-leg crossing wires `A = EPR_{02}^{(m)} x EPR_{13}^{(m)}` vs planar direct sum `B = (EPR_{01}^{(m)} x EPR_{23}^{(m)}) (+) (EPR_{03}^{(m)} x EPR_{12}^{(m)})`, every bipartite cut and star-tree quantum functional gives `A < B`. At `m = 2`, `A <= B` actually SUCCEEDS over `Z` via the exact Plucker identity (`6 = |GL_2(F_2)|` solutions, `dim Alt^2(K^2) = 1`). At `m >= 3`, transpose rigidity (`dim Alt^2(K^3) = 3`, all `167` non-identity `M in GL_3(F_2)` giving `rank(M x M - I_9) >= 4`) proves `A` CANNOT restrict from `B` (`min rank_{03|12}(A - A_1) >= 2` over `F_2`, exact `>= 3` in char `!= 2`).
    2. **Exact polar opposition on `C3`'s cubic Gram cone (`KG1` + `KG2`):** All `5/5` sharp `n >= 10` `C2` (`DNN \ CP`) witnesses hug the **upper axial cubic boundary** `27 F = 1 - 3 r^2 + 2 r^3` (`sgn = +1, tau^2 = 0.953..0.999996`, `s_1 > s_2 = s_3`), whereas the `IncentreFractal` iterated square flows monotonically along the **exact lower cubic boundary** `27 F = 1 - 3 r^2 - 2 r^3` (`sgn = -1, tau^2 = 1` identically, `D_3 -> -1/256`, `Delta_4 = 2(s_2 - s_3) -> 1/4`), and `QuadRaySlide`'s `Q_rect(a)` sweeps the strict `D_3 > 0` interior with exact `Delta_4(a) = 2(a^2 - 1)/(a^4 + 4 a^2 + 1) > 0`, anchored at the tree apex `K_{1,4}` (`a = 1`, `D_3 = 0, Delta_4 = 0`).
    3. **Non-monotone degree-2 `Sym^2` dual pricing window (`KG4A` + `KG4B`):** On `w3_n9_nonobtuse_sharp` (`K_4`-free, `min G_{ij} = 54 > 0`), the single explicit Motzkin-Straus copositive witness `W = 2 J - 3 A in COP_9` is BLIND at degree 1 (`<W, G> = +669,790 > 0`), EXPOSES the ghost at degree 2 (`<W, G o G> = -261,387,886 < 0`), and flips back to `> 0` for `k = 3, 4, 5` (sign window `[+1, -1, +1, +1, +1]`). The Clebsch `3/64` ghost (`C1`) displays the exact same degree-1-blind / degree-2-exposed signature (`mean = 3/2`, `Var = 3/4 > 0`).
  - **What DIED cleanly (Zero Numerology / Zero Smuggling):**
    1. **`PiBase` / `log_pi` inside the algebraic cone (`KG5`):** **KILLED.** `S = G / tr(G)` is 100% invariant under every positive scale `kappa > 0`; `pi` enters only externally at the archimedean completion boundary `Gamma_R(s) = 2 / omega_{s-1}`.
    2. **Direct Witt `Q_3` closure (`KG5`):** `Q_3`'s Gram matrix satisfies `F = det(S) = 0`, merely restating linear dependence `4 v_1 - 3 v_2 - v_3 = 0`. It does NOT by itself prove general-`F` `e_eff(F) >= e_eff(A) + m q` (left open on PR #12 `#7943755930`).
- **Honest scope:** `0/6` open `Issue #1` target conjectures proved; strict `0700/0600` air-gap intact.

---

## 2. Retrodictive Future-Back Inversion and Recursive Why-Peel

**Future-Back question:** Standing in a future where the root object behind `Issue #1` (`AdelicModel`) needs zero circuit-diagonalization black boxes (`New.Seed`), zero blind linear-relaxation ghosts (`C1`, `C2`), and zero brute-force primal enumeration (`C4`), what single structural phenomenon sits at the root of all five walls?

### Layer 1: Why did every primal linear relaxation admit a symmetric ghost?

Because first-order positivity (`DNN`, linear cut constraints, star-tree wire sums `theta_p + theta_q`, and single-degree Witt box cuts) only fixes linear moments (`e_1`), leaving quadratic variance (`e_2`), cubic skewness (`e_3`), and global positive factorization (`CP` vs `DNN`) unconstrained.

*Assumption peeled:* That adding more first-order linear inequalities (ball rows in `C1`, affine vs homogeneous linear cuts in `Op1`, or higher-degree linear cuts without factorization) can expel symmetric ghosts.

### Layer 2: Why does EVERY domain fracture sharply between rank/dimension 2 and rank/dimension 3?

In dimension 2, local positivity equals global factorization (`DNN_2 = CP_2`), the 2D caustic disk has zero inflections (`s_3 = 0`), `m = 2` Witt binomial partitions have zero syzygies (`p_{<= 2}(L) = rank(2, L)`), and 4-leg crossing wires restrict from planar direct sums via the 1-dimensional Plucker form `dim Alt^2(K^2) = 1`. At rank 3, four algebraic obstructions turn on simultaneously: `DNN_3 \ CP_3 != empty`, `D_3(S) = det(3 S - I_3)` opens its full cubic moment envelope, `dim Alt^2(K^3) = 3 > 1` blocks planar restriction of crossing wires, and `m = 3` opens `Q_3`.

*Assumption peeled:* That `m = 2` intuition (or 2D convexity / Plucker reduction) extends smoothly to `m >= 3`, or that `New.Seed`'s crossing obstruction already holds at `m = 2`.

### Layer 3: Why did our first guess (`C2` witnesses sit in `D_3 < 0`) fail `KG1`, and what deeper geometry replaced it?

`KG1` proved `11/13` `C2` witnesses sit in `D_3 > 0`, with all `5/5` sharp `n >= 10` witnesses hugging the **upper** axial cubic boundary (`tau^2 -> 1`, `s_1 > s_2 = s_3`), while `IncentreFractal` sits on the **lower** boundary (`tau = -1`, `s_1 = s_2 > s_3`). The true geometry is **polar duality on the same cubic moment envelope**: acute circular cones breaking `CP_n` concentrate onto one dominant axis (`tau -> +1`), whereas 4-terminal non-tree Schur resistances maximize `Delta_4 = 2(s_2 - s_3)` by depressing one unique crossing eigenvalue (`tau = -1`).

*Assumption peeled:* That all rank-3 non-trivial objects occupy the same sign chamber of `D_3(S)`.

### Mandatory T1 to T4 False-Bedrock Sieve

- **T1 (Bug/capacity split):** PASS. `295/295` exact rational/`F_2`/`F_3`/`F_5` checks (`0` failures, 3-mode R4 bit-identical `58674ccd3e7e`), directly replaying all `13` Cluster-2 witnesses, `256` `m = 2` `F_2` subtractions, and all `168` matrices in `GL_3(F_2)`.
- **T2 (Basis/metric/representation swap):** PASS. All invariants (`E`, `F`, `D_3`, `Delta_4`, `<W, G^{\circ k}>`, `dim Alt^2`) are orthogonal/similarity/scaling-invariant. `KG5` explicitly tested and killed base-`pi` rescaling (`kappa > 0`).
- **T3 (Dual/quotient inversion):** PASS. Dualizing `CP_9` produced the 1-line integer pricing witness `W = 2 J - 3 A` exposing `G o G` at degree 2; dualizing 4-terminal Laplacians via Walsh-Hadamard produced the exact curvature identity `Delta_4(S) = 2(s_2 - s_3)`; inverting `A <= B` at `m = 2` exposed the exact Plucker identity and its exact failure at `m = 3`.
- **T4 (True bedrock vs open boundaries):**
  - **Certified algebraic bedrock:** (i) Walsh-Hadamard `Delta_4(S) = 2(s_2 - s_3)` + exact lower-boundary flow of `IncentreFractal` (`tau = -1`) vs upper-boundary concentration of `C2` (`tau -> +1`); (ii) exact `m = 2` Plucker decomposition vs `m >= 3` transpose-rigidity obstruction for crossing wires `A` vs planar sum `B`; (iii) non-monotone Hadamard sign window `[+1, -1, +1, +1, +1]` on `w3_n9_nonobtuse_sharp`.
  - **Tagged `FALSE_BEDROCK_SUSPECT` / Open Boundaries:** (1) upgrading the finite `m = 3` crossing obstruction `A \not\le B` to an **asymptotic** (`N -> infty`) explicit Strassen spectral point replacing `New.Seed` (must survive tensor powers `A^{otimes N}` vs `B^{otimes N}`!); (2) proving general-`F` `e_eff(F) >= e_eff(A) + m q` for `[REDACTED_SECRET:private_org_ref]` PR #12 (`#7943755930`).

---

## 3. Exact Typed Definition and Functorial Specialization Map

**Definition (`LiftedConeDefect`).** A `LiftedConeDefect` structure is a 5-tuple `(C, C_fact, Sym^2, W, mu_3)` where:
1. `(C, +, o)` is a commutative ordered semiring with factorizable subsemiring `C_fact subseteq C`;
2. `Sym^2 : C -> C`, `x |-> x o x`, is the degree-2 semiring squaring endomorphism preserving both `C` and `C_fact`;
3. `W : C -> Q` is an additive dual pricing functional with `W(C_fact) >= 0` and witness defect `W(x) >= 0 > W(Sym^2(x))` (degree-2 exposure);
4. `mu_3 : S_+^3 -> {(E, F) : max(0, 1 - 3r^2 - 2r^3) <= 27 F <= 1 - 3r^2 + 2r^3}` maps normalized rank-3 Gram/Laplacian states `S` to `(e_2(S), e_3(S))` with cubic discriminant `D_3(S) = 27 F - 9 E + 2` and 4-point curvature `Delta_4(S) = 2(s_2 - s_3)`.

| Target Door | Semiring `(C, +, o)` & `C_fact` | Degree-2 Lift & Dual Pricing `W` | `mu_3(S)` / Rank-2->3 Signature | Exact Status |
|---|---|---|---|---|
| **Door 1: `C2` Spectral Turan (`DNN \ CP`)** | `(DNN_n, +, o)` vs `(CP_n, +, o)` | `G |-> G o G`; `W = 2 J - 3 A in COP_9` (`<W, G> = +669790`, `<W, G o G> = -261387886`) | `DNN_2 = CP_2` -> `DNN_3 \ CP_3`; sharp `n >= 10` hug upper boundary `tau -> +1` | **VERIFIED (`KG1`, `KG4A`)** |
| **Door 2: `C3` Maxwell 3D & `Incentre`/`QuadRay`** | Trace-1 3D PSD moments & 4-terminal Schur Laplacians vs `K_{1,4}` star trees | Schur complement `L_eff^+ / tr(L_eff^+)` in Walsh-Hadamard cut basis `(v_A, v_B, v_C)` | `Delta_4(S) = 2(s_2 - s_3)`: `K_{1,4}` at apex (`D_3 = 0`), `IncentreSq` on lower boundary (`tau = -1, Delta_4 -> 1/4`), `Q_rect(a)` in `D_3 > 0` interior | **VERIFIED (`KG2`)** |
| **Door 3: `New.Seed` (`AdelicModel` Dir. 1)** | `(TensorClass(Fin 4), (+), (x))` vs planar/tree-metric tensors | Crossing `A = EPR_02 x EPR_13` vs planar `B = (EPR_01 x EPR_23) (+) (EPR_03 x EPR_12)` | `m = 2`: Plucker (`dim Alt^2 = 1`, `A <= B` holds); `m >= 3`: transpose rigidity (`dim Alt^2 >= 3`, `A \not\le B`) | **VERIFIED FINITE (`KG3`); ASYMPTOTIC OPEN** |
| **Door 4: `C1` Odd Girth & `C4` Union-Closed** | Cut mixtures `(M_+, +, x)` & fibre polytopes vs pure extremal cuts / rays | `Var(mono_deg) = 3/4 > 0` kills Clebsch `3/64`; `C4` pricing oracle collapses `808,154 -> 3` rays | First-order linear cuts blind to Clebsch mixture; 2nd-moment variance + extreme-ray pricing separates | **VERIFIED (`KG4B` + `C4`)** |
| **Honest Kill / Boundary: `PiBase` & Witt `Q_3`** | Scale `kappa > 0` & `Q_3` binomial syzygy span | `S = G / tr(G)` kills `kappa`; `Q_3` has `det(S) = 0` | `PiBase` killed inside algebraic cone; `Q_3` boundary does not prove general-`F` `e_eff(F) >= e_eff(A) + m q` | **KILLED / OPEN (`KG5`)** |

---

## 4. Immediate High-EV Next Strikes (Falsifiable Kill Gates)

1. **Strike 1 (Highest Value for `Issue #1` / `New.Seed` Direction 1): Asymptotic Tensor-Power Test of `m = 3` Transpose Rigidity (`A^{otimes N}` vs `B^{otimes N}`).**
   - Test at `N = 2` (`m = 3`) whether the crossing tensor `A^{otimes 2}` (`9`-dim wires) still resists restriction from `B^{otimes 2}` (sum of 4 mixed-cut blocks: `(01|23)^2`, `2 x (01|23)(03|12)`, `(03|12)^2`), and formalize our `m = 2` Plucker vs `m >= 3` transpose-rigidity theorem in pure-`Init` Lean 4 inside `[REDACTED_SECRET:private_org_ref]/lean/Definition/S6Parent/`.
   - *Kill gate:* If `A^{otimes 2} <= B^{otimes 2}` via a higher-power Plucker-like identity, then single-shot transpose rigidity does not survive tensor regularization; if the minimum cut-sum rank grows exponentially in `N`, it supplies a **constructive algebraic lower bound** directly targeting `New.Seed`'s diagonalization oracle!
2. **Strike 2 (Direct Answer to `orda-aska` PR #12 `#7943755930`): General-`F` Lifting Bound `e_eff(F) >= e_eff(A) + m q` via Dual Pricing on the `k`-Profile Shift Cone.**
   - Apply `C4`'s dual extreme-ray pricing framework directly to the Wave 13/14 `k`-shift cone `L^{(k)}(b) = sum min(r, k) b_r` (`m = 3, 4, 5` pinned at `1/4`) to either prove `L_eff(F) >= (3/4) L_raw(F)` for arbitrary non-monomial `F` or produce a concrete `m >= 6` counterexample breaking `1/4`.
3. **Strike 3 (Lean 4 Formalization of `LiftedConeDefect` Core Identities):**
   - Formalize (a) the exact Walsh-Hadamard identity `Delta_4(S) = 2(s_2 - s_3)` and exact lower-boundary flow of `IncentreFractal` (`tau = -1, D_3 -> -1/256`), (b) the `m = 2` Plucker vs `m >= 3` `Alt^2` dimension phase transition, and (c) the Motzkin-Straus degree-2 `Sym^2` copositive separation witness (`<2J - 3A, G> > 0 > <2J - 3A, G o G>`) in pure-`Init` Lean 4.
