# SUMMARY_LPI151 — Spine Explanation & Why-Peel
Repo: `repo/` @ `6b1a33c` · 2025-12-18 · Citations `file:line` rel. to `repo/`.
## Path corrections (7 of 17 prompt paths wrong)
`Seed/Geodesic/Main`→`Model/Geodesic/Main`; `Seed/NormedPlane/Minimal`→`Model/Geodesic/NormedPlane/Minimal`; `Seed/Rank/Edge`→`Model/Gaussian/Rank/Edge`; `Seed/Adelic/Main`→`Model/Adelic/Main`; `New/Lib/CatZero/Basic`→`Lib/CatZero/Basic`; `New/Lib/Circuit/Shellsort`→`Lib/Circuit/Shellsort`; `New/WittVanishing/Gibbs`→`New/Vojta/AuxiliaryPolynomial/Gibbs`.
## Part I — Forensic verdicts
- S1.1 "28-theorem": **INVERTED_FALSE**. `Check.lean` has **287** wrappers, axioms `[propext, Classical.choice, Quot.sound]`. 4-pt inequality `HasNonTreeFunctional` (`N/Seed/Tensor/Functional.lean:355`, proved `N/Seed/Main.lean:116`) + one diagonalization (`NoVertexReduction.lean`) real but not sole hinge.
- S1.2 "resolves once bounded": **INVERTED_FALSE**. 4-pt violation is existence **witness**, then **magnified** (`Model/Geodesic/NormedPlane/Minimal.lean:86`). 287 theorems are downstream consumers.
- S2.1 "traces to Haar bound": **CONFLATED**. 4-pt in tensor world (`Functional.lean:355`); Haar `logInner` in digit-profile world (`N/ModP/DigitProfile/Integral.lean:35`). Two inner products, two spaces.
- S2.2 "CAT(0) rather than Euclidean": **PARTIALLY_TRUE_SLOPPY**. Spine uses **both**: positive curvature upstream (`ν(t,1)=1+t²+o(t²)`) and CAT(0) downstream (`L/CatZero/Basic.lean:89`).
- S3.1 "4-pt→curved norm→Gaussian": **VERIFIED_TRUE**. `Functional.lean:355`→`ThinCycles.lean:75`→`NormedPlane/Minimal.lean:86`→`Gaussian/Rank/Edge.lean:325` (`(s−t)²/2`).
- S3.2 "entropy unlocks Gibbs-Legendre+order-class+syzygy": **CONFLATED**. `‖𝓘(Z)‖²=H(Z)` VERIFIED_LEAN (`N/ModP/Family/Entropy.lean:91`); Legendre, `#977`, syzygy all **PAPER_DERIVATION**.
- S3.3 "audits+braids confirm closure": **PARTIALLY_TRUE_SLOPPY**. 287 axiom-clean ≠ non-vacuous; S1 tiers 69P/140F/78W semantic not kernel; S5 braids speculative. Matrix-mul transfer obstruction **VERIFIED_TRUE**.
- S4.1 "noncrossing resolves mult-vs-subadd": **INVERTED_FALSE (double)**. (a) Noncrossing **blocks** Strassen transfer (Seed witness is crossing). (b) `map_add_eq_mul'` (`Functional.lean:114–117`) vs SSA is **separate** obstruction (S2 §4.2).
- S4.2 "complete convergence": **INVERTED_FALSE**. S6B: "0 genuine convergences, 1 interface theorem, 2 obstructions, 1 semantic confusion."
## Three inner products
(1) `logInner` Haar `dμ/μ` — `N/ModP/DigitProfile/Integral.lean:35`. (2) CAT(0) `⟪·,·⟫` — `L/CatZero/Basic.lean:89`. (3) Bridge `HasFullNorm.inner_digitPoint_info` — `N/Lift/DigitPoint/Basic.lean:279`. S6 eq.(A): `⟨ζ_{b_s},ζ_{b_z}⟩ = logInner(b_s,b_z) = (log 2)·E(min(s,z))` — Brownian covariance kernel (PAPER w/ checked core `s6_stack`). Continuous Haar vs discrete Gibbs (`N/Vojta/AuxiliaryPolynomial/Gibbs.lean`): **exact destructive-interference obstruction** (S6B Seam 2).
## Part II — TRUE spine (4 arrows)
1. Seed→ThinCycles: `hasNonTreeFunctional` (`N/Seed/Main.lean:116`) by contradiction; 4-pt used once (`ThinCycles.lean:75`); Cantor `+1/4 mod 1` + Pratt Shellsort (`L/Circuit/Shellsort.lean`).
2. →Minimal→Edge: Magnification→`κ>0`→minimal+homogeneous (`Minimal.lean:86`)→`ν(t,1)=1+t²+o(t²)`→Liouville (`Geodesic/Main.lean:133`)→Gaussian `(s−t)²/2` (`Edge.lean:325`).
3. Adelic+CAT(0)+HasFullNorm: `AdelicModel.nonempty` (`Model/Adelic/Main.lean:83`)→`CatZeroCone` (`L/CatZero/Basic.lean:70`)→`logInner` (`Integral.lean:35`)→`ζ a V` (`Lift/DigitPoint/Basic.lean:69`)→`HasFullNorm` (`DigitFiltration.lean:328`)→bridge (`Basic.lean:279`).
4. Bifurcation: A(Zeta): `exists_castelnuovoSeveri` (`N/Zeta/CastelnuovoSeveri.lean:111`)→RH/GRH/Artin. B(Witt→Vojta→Abc): Gibbs (`Gibbs.lean`)+Legendre `89→84→74→72` (PAPER)+`#977` eq.(G) (PAPER)+Belyi-syzygy (PAPER).
## Part III — 6-layer why-peel
- L1: Operator = uncrossing failure⇒non-flat metric⇒uniform convexity⇒`κ>0`. Shellsort load-bearing (replaceable by any `O(t²)` network). k-point: **exact obstruction**.
- L2: Exponent `2` forced (first non-vanishing Taylor term). CAT(0) needed for superadditive inner product→height subadditivity (replaces Hodge index).
- L3: `min(s,z)` = Brownian covariance; deficit `E(z)=E[(z−U)₊]` is integrated CDF; overlap of deficit-profile lifts = deficit at `min`. Unified operator: `ofCount`+`HasFullNorm`+`digitPoint`.
- L4a: Surviving invariant = catalytic separation (`SeedCatalytic.lean`) in 0–1-image universe; NOT Strassen transfer. L4b: `F→−log F` gives exact additivity; entropy only subadditive. **No** Rényi/submodular inequality emerges — monoid structures differ. Obstruction exact.
- L5: `log₂ m=D/512+O(1)`: `βp^m=log 2/512` is rounding fixed point; Legendre shows optimality. `#977` breaks exponent-2 via `ord_p(a)|m`→`o(n)` (eq.F), `(rad V)²|V·S₁(V)`→non-Wieferich (eq.G).
- L6 bedrock: Two primitives: Strassen duality (`rel_of_forall_lt`) + Cantor diagonalization. Everything else is consumption.
## Top 5 realizations (kill gates)
- R1: Gram matrix = Brownian covariance `(log 2)·E(min(s,z))`. Kill: exhibit deviation from eq.(A).
- R2: Catalytic crossing separation complete in 0–1 universe. Kill: crossing config not separated.
- R3: `512` unique rounding fixed point. Kill: `β'` with same margin at smaller `D`.
- R4: Order-class→non-Wieferich producer (eq.G). Kill: `a,n` with simple-prime sum `o(n log a)`.
- R5: Exactly two logical primitives. Kill: proof of `hasNonTreeFunctional` avoiding both.
**Tiers:** VERIFIED_LEAN = compiled, `[propext, Classical.choice, Quot.sound]`. PAPER_DERIVATION = `89→84→74→72`, eq.(A), `#977` eq.(F)–(G), `four_uniform`, Belyi-syzygy.
