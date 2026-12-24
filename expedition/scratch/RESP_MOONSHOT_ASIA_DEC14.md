# The Certificate Layer of Science: Four Moonshots for ~$575

**Future-back inversion.** Stand in 2030: the *Physical Review* and *Mathematics of Computation* routinely accept papers whose core claims are rational-arithmetic certificates checked by a 200-line verifier and a Lean kernel. Kissing-number tables, bootstrap bounds, and tensor-rank records carry machine-checkable proofs. Numerical-only "records" are treated as conjectures.

**Peel the "why not yet?":**
1. *Why hasn't this happened?* Floating-point solvers are 10⁶× faster, and the culture accepts 1e-12 residuals as truth. Nobody is paid to rigorize.
2. *Why does exact arithmetic fail?* Denominator blowup in rational linear algebra, and exact certification is serial, fiddly glue work — the opposite of what big labs optimize.
3. *Why does it fail specifically at the frontier?* Because the pipeline needs **three** things at once: (i) near-free massive candidate generation, (ii) embarrassingly parallel exact verification, (iii) a formal kernel to make the certificate a theorem. Big labs have (i) but won't spend on (ii)–(iii). **Your stack is exactly (i)+(ii)+(iii):** Nebius tokens generate, Daytona's 900 CPU-hours certify over ℚ, Baseten's 0.45s microVMs falsify adversarially, and Lean's `leanchecker` makes it immortal. The GPU hours are *only* for producing high-precision numerical seeds to be rationalized — never for the truth claim itself.

The universal pipeline is: **float/learned search → rational rounding with denominator D = 2^k → exact defect repair (Farkas-guided) → zero-float certificate → Lean reflection.** Every moonshot below instantiates it, and every one has a *publishable floor* even if the ceiling misses.

---

## Moonshot 1 — Rigorous Bootstrap: Machine-Checked Spectral Bounds for Quantum Systems

**(a) Exact bottleneck.** The modern numerical bootstrap (Han–Hartnoll–Kruthoff matrix quantum mechanics; conformal bootstrap islands) produces bounds that are **not theorems**: moment-matrix positivity `M_d(y) ⪰ 0` is decided in floats. The governing invariant: a lower bound `E₀ ≥ λ` is certified iff there exist operators `q_i` (polynomials in x, p modulo CCR) with an **exact identity** `H − λ = Σᵢ qᵢ†qᵢ`, equivalently a rational PSD Gram matrix `Q` with `H − λ ≡ v†Qv` on the truncated basis. PSD-ness of `Q ∈ ℚ^{n×n}` is decidable with zero floats: exact LDLᵀ, or Sturm–Habicht sign-variation counting on the characteristic polynomial giving inertia `(n₊, 0, 0)`. Upper bounds are exact rational Rayleigh quotients `⟨ψ|H|ψ⟩/⟨ψ|ψ⟩` with `ψ ∈ ℚ^N`. Open barrier: **no rigorous version of the bootstrap bounds that match holographic/black-hole predictions exists**; for the quartic/double-well oscillator, certified two-sided brackets at strong coupling with truncation-tail lemmas are missing.

**(b) Asymmetric advantage.** The expensive step big labs refuse is *rationalization*: round the float SDP solution `y → round(D·y)/D`, project exactly onto the rational affine constraints (moment equations `y([H, p]) = 0` are rational-linear), then repair the small negative eigenvalues by shrinking `λ → λ − δ` and exact Farkas separation tells you *which* constraint to relax. Each repair attempt is independent → 900 Daytona sandbox-hours = ~10⁵ parallel rounding/repair trials across couplings and truncation depths. Baseten microVMs run Schwartz–Zippel polynomial-identity tests on the claimed SOS identity (false-accept ≤ deg/|S|, with S a rational grid — adversarial falsification in 0.45s). GPU bursts run batched high-precision ADMM/first-order SDP sweeps over the coupling grid to produce seeds. Nebius tokens synthesize truncation-tail operator inequalities from the literature and propose moment-matrix bases.

**(c) 72-hour experiment + kill gate.**
- **Hours 0–12 (matched null):** pipeline must reproduce, with zero floats, the exact harmonic value `E₀ = 1` for `H = p² + x²` (normalization `[x,p] = i`), and a known rigorous quartic-oscillator bound from the classical literature. Failure here kills the *pipeline*, not the science.
- **Hours 12–48:** target `H = p² + x² + g x⁴` at g ∈ {0.1, 1, 10, 100} and the double-well `H = p² + (x² − a²)²`; depths d = 6…10, truncation N ≤ 200 oscillator levels. Solve in 100-digit Arb; rationalize; exact Sturm inertia; certify truncation tails via explicit operator inequalities (e.g., `x⁴ ⪰` rational combinations of projectors with bounded resolvent tails). Second arm: BFSS-type two-matrix model **at fixed cutoff Λ** — honest claim: "certified for the cutoff theory," which is still a first.
- **Kill gate:** define gap-closure `ρ = (E_cert − E_trivial)/(E_float − E_trivial)`. If ρ < 0.5 after 24h of repair attempts at any coupling, or certificate bit-size > 10⁷ bits (uncheckable), abort that coupling; if ρ < 0.5 everywhere at 48h, kill the matrix-model arm and ship only the oscillator brackets.
- **Verifier:** C11 rational LDLᵀ + Sturm–Habicht inertia; Lean statement `E₀ ∈ [a, b]` with a, b ∈ ℚ, proved by reflection over the certificate checker.

**(d) World impact.** First machine-checked bootstrap bounds; an open-source "rigorize-any-SDP-bound" engine whose next target is the **3D Ising conformal bootstrap** — converting the famous numerical islands into theorems would be a landmark in mathematical physics. The methodology, not just the numbers, shifts the field.

**(e) Spend (~$150):** Daytona $90 (rational repair at scale) · Baseten $12 (PIT oracles) · HF $18 (A100 ~9h batched SDP seeds) · Nebius TF $20 + B300 $5 (tail-inequality synthesis; sm_100 high-precision kernel trial) · Brev $3 (profile the exact-arithmetic GPU assist kernels). Reserve: $2.

---

## Moonshot 2 — The First Certified Kissing-Number Bracket Table (Dimensions 5–16)

**(a) Exact bottleneck.** Kissing number `τ_d`: max size of a spherical code with pairwise angle ≥ π/3. Exact values known only in d = 1, 2, 3, 8, 24. In d = 5, 6, 7 the published brackets (τ₅ ∈ [40,44], τ₆ ∈ [72,78], τ₇ ∈ [126,134]) have **float-SDP upper bounds** (Bachoc–Vallentin) and **numerically optimized lower bounds** — neither is a theorem. Governing invariant (Delsarte): if `f(t) = Σₖ fₖ Pₖ^{(d)}(t)` with `f₀ > 0`, `fₖ ≥ 0` (k ≥ 1), and `f(t) ≤ 0` on `[−1, ½]`, then `τ_d ≤ f(1)/f₀`. Every condition is **exactly decidable over ℚ**: Gegenbauer coefficients are rational; nonpositivity on the interval has an exact Markov–Lukács certificate `−f(t) = s₀(t) + (t+1)(½−t)·s₁(t)` with rational SOS Gram matrices, or Sturm root isolation + rational sign evaluation. Lower bounds: configurations with algebraic coordinates (laminated lattices Λ₉ with 306 minimal vectors, Barnes–Wall BW₁₆ with 4320) need only exact Gram-matrix checks `⟨xᵢ,xⱼ⟩ ≤ ½`.

**(b) Asymmetric advantage.** This is *the* cleanest match to your weaponry: Sturm–Habicht was built for exactly this. Big labs solve the SDP in floats and stop; nobody does the rational rounding + exact weighted-SOS repair, because it's parallel grunt work over degree-20–40 polynomials with huge rational coefficients — 900 CPU-hours is genuinely enough. GPU bursts do two things: high-precision SDP solves for dual seeds, and batched energy-minimization of new spherical codes (Riesz energy `Σ |xᵢ−xⱼ|^{−s}`, s → ∞) to hunt record lower bounds. Baseten falsifies claimed codes under random rotations with interval arithmetic. Nebius proposes group-orbit constructions (orbits of small subgroups of O(d) over number fields) — structured search, not blind optimization.

**(c) 72-hour experiment + kill gate.**
- **Null (hours 0–8):** re-certify the *known rational* Delsarte certificates for τ₈ ≤ 240 and τ₂₄ ≤ 196560, and exactly verify Λ₉/BW₁₆ Gram matrices. Any failure kills the pipeline.
- **Hours 8–40 (upper arm):** solve Delsarte/Bachoc–Vallentin SDPs in d = 5, 6, 7 at 100 digits, degrees ≤ 30; rationalize; exact Markov–Lukács/Sturm certification. Target: certified τ₅ ≤ 44, τ₆ ≤ 78, τ₇ ≤ 134 (matching float records, first time as theorems).
- **Hours 8–56 (lower arm, parallel):** GPU-optimize codes in d = 9…12 beyond lattice records; round coordinates into quadratic/cyclotomic fields; certify min-angle via minimal polynomials + Krawczyk isolation: `K(X) = m − Cf(m) + (I − CJ(X))(X−m) ⊂ int X` ⇒ unique root, exact sign decisions.
- **Kill gate (upper arm):** if after 24h the certified bound exceeds the float bound by ≥ 2 integers (e.g., only τ₅ ≤ 46 certifiable), retry once at 200 digits; still failing ⇒ abort upper arm. **Lower-arm floor is guaranteed:** even with zero new records, the certified table of known constructions is a first-of-its-kind artifact.

**(d) World impact.** "The first machine-checked kissing-number brackets," a Lean library proving `τ_d ∈ [L_d, U_d]` by finite rational reflection, and the rigorization engine for **all** SDP bounds in geometry/coding — including rigorous Cohn–Elkies sphere-packing bounds in d = 3…7, a famous open direction.

**(e) Spend (~$125):** Daytona $60 · Baseten $10 · HF $25 (RTX-PRO-6000 ~9h: batched code optimization + SDP) · Nebius TF $15 + B300 $5 · Brev $2. Reserve: $8.

---

## Moonshot 3 — Exact Bilinear Complexity: SAT-Hunted, Lean-Certified Matrix-Multiplication Schemes

**(a) Exact bottleneck.** Tensor rank of matrix multiplication `⟨n,m,p⟩`: min R with `Σᵣ uᵣ⊗vᵣ⊗wᵣ = T`. Every ω-improvement (now ω < 2.3719, 2024) rides on such decompositions. Concrete open targets: rank of `⟨3,3,3⟩` is 23 (Laderman) with best lower bound 19 — a 50-year gap; `⟨4,4,4⟩` best is 48 (AlphaEvolve 2025, complex entries) vs. Strassen-recursion 49. Heule–Kauers–Seidl (2019–21) proved exact combinatorial search works: SAT + flip-graph local search found >17,000 new rank-23 schemes **over 𝔽₂**. The invariant is perfect for you: a claimed scheme is verified by multiplying out R triple products — **O(R·nmp) field operations, zero floats, trivially Lean-formalizable**. Numerical decomposition search (used by everyone else) needs tolerance thresholds and can never certify; 𝔽₂/ℚ search certifies by construction.

**(b) Asymmetric advantage.** The bottleneck is raw SAT CPU-hours with good symmetry breaking — exactly Daytona's 900 hours of isolated kissat/cadical instances. The isotropy group `(GL₄(𝔽₂))³ ⋊ S₃` has order ~10¹³; Nebius tokens generate candidate symmetry-breaking predicates and group-equivariant ansätze (fix factor subsets to canonical orbit representatives), which is the difference between SAT dying and SAT hitting. Baseten: tens of thousands of 0.45s flip-graph random-restart walks (the local-search neighborhood structure Heule et al. exploited). Your 8B Lean prover formalizes the *verification kernel once*; thereafter every found scheme is a theorem within minutes — a certified atlas no big lab bothers to build.

**(c) 72-hour experiment + kill gate.**
- **Null (hours 0–6):** exactly verify Strassen-7 and Laderman-23; re-prove `R(⟨2,2,2⟩) ≥ 7` over 𝔽₂ by the substitution method (must be seconds). Failure ⇒ pipeline bug, fix before spending.
- **Hours 6–24:** map the 𝔽₂ flip-graph around known rank-23 schemes; measure component sizes and boundary density (this itself extends Heule et al.'s census — publishable).
- **Hours 24–72:** SAT-encode `R(⟨4,4,4⟩) ≤ 47` over 𝔽₂: 47×48 = 2,256 factor variables, 4,096 cubic entry constraints Tseitin-encoded (~10⁵–10⁶ clauses), partial symmetry breaking (canonicalize first 2 factor triples). Parallel cube-and-conquer across ~200 Daytona sandboxes; Baseten runs probe-based local search to seed cubes.
- **Kill gate:** at hour 48, if no cube reaches ≥ 95% entry satisfaction and local search plateau is rank 49 across ≥ 10⁴ restarts, abort the 47-hunt; pivot to the guaranteed artifact: certified lower bounds for small rectangular tensors (`⟨2,2,3⟩`, `⟨2,3,3⟩`) via exact substitution-method search, extending the certified rank table.
- **Honesty clause:** a 47-scheme gives `ω ≤ log₄47 ≈ 2.777` directly — not a record; record relevance requires laser-method-compatible tensors. State this in the paper; the value is the *certified search methodology* and any new scheme is a permanent literature entry.

**(d) World impact.** New schemes = permanent entries in bilinear complexity; nonexistence results within symmetry classes are publishable theorems; the open-source "Lean-Certified Atlas of Bilinear Algorithms" becomes the reference infrastructure the field currently lacks (AlphaEvolve's schemes were verified, but no formal atlas exists).

**(e) Spend (~$165):** Daytona $100 (cube-and-conquer SAT) · Baseten $25 (flip-graph bursts) · Nebius TF $30 (symmetry predicates, ansatz synthesis — heaviest token user) · HF $8 (A100 ~4h GPU local-search probes) · B300 $5 + Brev $4 (sm_120 ncu/PTX profiling of the probe kernel — your privileged ISA access actually matters here). Reserve: $−3 → trim TF to $27.

---

## Moonshot 4 — Chemical Reaction Networks: Counterexample Hunt for Feinberg's Persistence Conjecture + Certified Bistability Atlas

**(a) Exact bottleneck.** **Persistence conjecture (Feinberg, 1974):** every weakly reversible mass-action system is persistent — no trajectory from the positive orthant approaches the boundary. Open 50+ years; proved only for deficiency-zero and complex-balanced systems. Governing invariants, all exactly computable: deficiency `δ = n − ℓ − s` (complexes − linkage classes − rank of stoichiometric matrix over ℚ); existence of boundary equilibria via **rational Farkas/Fourier–Motzkin infeasibility** on each face of the stoichiometric compatibility class; multistationarity via the Craciun–Feinberg injectivity criterion — sign of `det(J)` restricted to the stoichiometric subspace, a polynomial in rate constants k decidable by exact sign analysis. A certified counterexample requires: weak reversibility (graph check), a boundary equilibrium (exact), and a rigorous trajectory enclosure converging to it (interval Taylor integration + Krawczyk). This is precisely your Farkas + Krawczyk operator suite pointed at a famous open conjecture in mathematical biology.

**(b) Asymmetric advantage.** The search space of small networks (≤ 5 complexes, ≤ 3 species, canonicalized under species permutation by exact graph isomorphism) is enumerable in millions — pure CPU, embarrassingly parallel, and *every candidate is decided by exact algebra, not simulation*. Big labs do ML heuristics on reaction prediction; nobody has systematically certified the small-network landscape. Baseten's microVMs are the perfect triage layer: 10⁴ float ODE integrations per candidate family in seconds ("looks non-persistent" ⇒ escalate to exact certification on Daytona). Nebius mines the CRNT literature for which candidates are already covered by existing theorems (avoiding wasted certification) and proposes biological motifs (MAPK, EnvZ–OmpR, futile cycles).

**(c) 72-hour experiment + kill gate.**
- **Null (hours 0–8):** pipeline must (i) certify bistability of the classical Craciun–Feinberg example (two Krawczyk-certified positive steady states in a rational parameter box), (ii) correctly flag a known non-persistent *non*-weakly-reversible system, (iii) confirm deficiency-zero networks pass all filters.
- **Hours 8–40:** enumerate weakly reversible networks, δ ≥ 1; filter by exact boundary-equilibrium existence (Farkas per face) — persistence can only fail where boundary equilibria exist; subtract theorem-covered classes. Survivors get Baseten float triage (10⁴ random k, 10⁴ initial conditions each).
- **Hours 40–72:** escalate top ~100 survivors: Krawczyk-certify boundary equilibria, analyze stable-manifold intersection with the interior, interval-Taylor trajectory enclosures.
- **Kill gate:** if at hour 24 **zero** networks survive the boundary-equilibrium ∧ weakly-reversible ∧ not-theorem-covered filter, the counterexample arm is dry at this size — abort and pivot 100% to the guaranteed artifact: **certified bistability parameter regions for the MAPK cascade and synthetic-biology toggle motifs** — rational boxes in k-space with two Krawczyk-certified steady states each, plus all-k injectivity theorems (sign-determinant conditions hold for *every* k > 0 — a theorem, not a simulation).
- **Note the asymmetry:** the fallback is itself a world-first synthetic-biology design artifact; the ceiling is a 50-year-old conjecture falling.

**(d) World impact.** Counterexample ⇒ field-breaking result in mathematical biology. Fallback ⇒ open-source "Certified CRN Atlas": which network topologies *guarantee* monostationarity for all rate constants (robustness theorems for synthetic biology), and which admit certified bistability regions (design certificates for cell engineers).

**(e) Spend (~$100):** Daytona $45 (exact enumeration + Farkas + Krawczyk) · Baseten $20 (triage bursts — highest microVM user) · Nebius TF $15 (theorem-coverage mining, motif synthesis) · HF $8 (A100 ~4h JAX-batched ODE sweeps, 10⁶ trajectories) · B300 $0 · Brev $0. Reserve: $12.

---

## Top 3 Credit-Burning Traps to Ruthlessly Avoid

1. **Float-only "discovery."** GPU searches for spherical codes, tensor decompositions, or Lyapunov functions that produce un-reproducible records with 1e-9 residuals. Without the rational certificate, you've bought an *expensive conjecture*. Rule: **no GPU-hour is spent unless a rationalization path exists for its output.** (Corollary: fine-tuning the Lean prover on synthetic data — explicitly out of scope, burns the entire GPU budget for marginal pass@k.)
2. **Brute-forcing unstructured astronomical spaces.** General-graph R(5,5) search (2^903 edge assignments), raw BB(6) enumeration without new *decider theory* (the bbchallenge bottleneck is deciders, not CPU), Mertens-style number-theory fishing past 10¹⁸. 900 CPU-hours evaporate with zero certificate density. Rule: **only search spaces with group structure/symmetry breaking where every hit verifies in ≤ seconds** — Cayley/circulant families, 𝔽₂ tensor schemes with isotropy, canonicalized CRN graphs.
3. **Formalization sinkholes.** Attempting to Lean-formalize the analytic superstructure (spectral theorem over ℝ, SDP duality, ODE existence theory) before the artifact exists — or minting thousands more trivial theorems. Rule: **formalize only the finite, rational certificate checker and use reflection**; the certificate *is* the theorem. The 8,353-theorem `Init` base + your 8B prover is enough for exactly this and nothing more.

## Recommended Portfolio Allocation (~$575)

| Bucket | M1 Bootstrap | M2 Kissing | M3 Bilinear | M4 CRN | Reserve | Total |
|---|---|---|---|---|---|---|
| Daytona ($299.60) | $90 | $60 | $100 | $45 | $4.60 | $299.60 |
| Baseten ($99.99) | $12 | $10 | $25 | $20 | $32.99 | $99.99 |
| HF ($40–65) | $18 | $25 | $8 | $8 | $6 | $65 |
| Nebius TF ($117.96) | $20 | $15 | $27 | $15 | $40.96 | $117.96 |
| Nebius B300 ($25) | $5 | $5 | $5 | $0 | $10 | $25 |
| Brev ($14.18) | $3 | $2 | $4 | $0 | $5.18 | $14.18 |
| **Total** | **$153** | **$117** | **$169** | **$88** | **~$99.7** | **~$575** |

**Staging logic (the real asymmetry):** run all four *null checks* in the first 12 hours (cost: < $30 total — they're the pipeline falsifiers). Release each moonshot's main budget only on null-pass. At hour 48, apply kill gates and redeploy the ~$100 reserve to whichever arm shows certificate density (certificates-per-CPU-hour above its gate). M2 and M4 have **guaranteed publishable floors** (certified tables/atlases even with zero new records); M1 and M3 are higher-variance with field-shifting ceilings. Flat-rate frontier reasoning is spent where it's scarcest elsewhere: deriving truncation-tail lemmas (M1), symmetry-breaking predicates (M3), and theorem-coverage audits (M4) — the human-mathematician glue that makes $575 of machine time behave like a research group.

Expected value: bounded downside (expiring credits, floor artifacts, reusable open-source rigorization engine) against unbounded upside (a 50-year conjecture, the first theorem-grade bootstrap/kissing bounds, a certified complexity atlas). That is the asymmetry you asked for.