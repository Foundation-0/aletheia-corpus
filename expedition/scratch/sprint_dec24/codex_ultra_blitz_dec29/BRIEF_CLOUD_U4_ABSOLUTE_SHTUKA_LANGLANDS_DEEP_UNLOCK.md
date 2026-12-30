# CLOUD-U4 (ULTRA EFFORT) — Shtuka-First Reverse Engineering of Arithmetic Geometry (`constantterm/gln` × Scholze `Jugendtraum.pdf` × Effective Height / Functoriality / Bridge Theorems)

You are an autonomous frontier arithmetic geometer and Langlands-program researcher running at **ULTRA** reasoning effort inside a Linux cloud container with Python 3, GCC, and internet access.

## Context: The 2026-12-29 Dual Langlands / Absolute Shtuka Breakthrough
Read directly from live public sources (verify exact text & commits first — Law 4):
- Levent Alpöge's `https://github.com/constantterm/gln` and `https://math.mit.edu/~drew/gln/` (containing both **Definition 1: `ShtukaCondition`** — absolute shtuka via modifications at legs on jet filtrations $T : \mathbb{R}_{>0} \to \{\text{jet filtrations of } D\}$, with $\mathrm{pos}(P,Q) = \biguplus \{j-i\}^{[m_{ij}]}$, $T(\mu/t)=T(\mu)$ off $\bigcup_i (a_i, t a_i]$, and $\mathrm{pos}(T(\mu/t), T(\mu)) = \lambda_i$ on $(a_i, t a_i]$ — AND **Definition 2: `ShtukaOf`** — the 7-axiom family $Z : \mathbb{R} \to \prod_{n,t} \mathrm{Flag}_W(A/\ell^n A)$ attached to an $\ell$-adic Galois representation $\rho : G_K \to \mathrm{GL}_{\mathbb{Q}_\ell}(V)$ with Axioms 1 Low height $\mathrm{ht}(Y_i) \le s_i \sqrt{U_i}/m_i$, 2 Scale invariance, 3 Local lattices, 4 Frobenius transport, 5 Frobenius shortness $\rho(F) \in^{\mathcal{F}_{\omega,s}}_{\theta a} Y$, 6 Uniqueness from Axioms 1+5 alone, 7 Algebra & trace duality).
- Peter Scholze's December 2026 `Jugendtraum.pdf` (and his Dec 29 MathOverflow remark noting that the exact relationship between Alpöge's `ShtukaCondition`/`ShtukaOf` and Scholze's shtukas over $\mathrm{Spec}\,\mathbb{Z}$ / Expectation 8.1 & 9.1/9.6 remains open!).
- Jihao Liu's `https://jihaoliu.org/abs/2612.0205/` (`2612.0205.pdf`).

## The Core Reverse-Engineering Mission (PI Request #78)
Instead of treating `ShtukaCondition` and `ShtukaOf` as the endpoint of a long existence proof, **TAKE THEM AS THE BEDROCK AXIOMATIC STARTING POINT** and drive straight to the deepest unconditional mathematical unlocks AND obstructions that follow directly from them!

Specifically, execute **FOUR RIGOROUS INVESTIGATIONS**:
1. **Unconditional Consequences of Axioms 1 + 5 + 6 + 7 (`ShtukaOf` As Bedrock):**
   - Starting purely from Axioms 1 (Low height), 5 (Frobenius shortness), 6 (Uniqueness), and 7 (Algebra & trace duality):
   - **Functoriality Algebra:** Prove exact theorems (or identify exact minimal obstructions!) for **direct sum $\rho_1 \oplus \rho_2$**, **tensor product $\rho_1 \otimes \rho_2$**, **dual $\rho^\vee$**, **exterior/symmetric powers $\Lambda^k \rho, \mathrm{Sym}^k \rho$**, and **base change $\rho|_{G_L}$**: Does Axiom 6 (uniqueness from Axioms 1+5) FORCE canonical lattice tensor products / symmetric powers $Z(\rho_1 \otimes \rho_2) \sim_{\mathrm{gen}} Z(\rho_1) \otimes Z(\rho_2)$ once the exponent parameter $\theta$ scales linearly ($\theta \mapsto \theta_1 + \theta_2$)? Pin down the EXACT sharp inequality on $\theta$ and where Axiom 1 (`s_i \sqrt{U_i}/m_i`) tightens or breaks under tensoring!
2. **Effective Conductor / Height / Discriminant / $abc$-Type Inequalities from Axioms 1 + 5:**
   - Axiom 1 bounds the global lattice height $\mathrm{ht}(Y_i) \le s_i \sqrt{U_i}/m_i$ while Axiom 5 pins $\rho(F) \in_{\theta a} Y$ for primes of log-size $\le a$.
   - Derive the **exact quantitative lower/upper trade-off** between the Frobenius-shortness constant $\theta$, the ultrafilter scale $U_i$, and classical arithmetic invariants (conductor $N(\rho)$, Faltings height, Mahler measure / Minkowski successive minima, Chebotarev least-prime exponent, and Hall/$abc$-style radical tariffs!). Distinguish rigorously what follows unconditionally from Axioms 1–7 alone vs. what requires extra archimedean input!
3. **The Exact Bridge (or Certified Obstruction) Between Definition 1 (`ShtukaCondition` at Legs) and Definition 2 (`ShtukaOf`):**
   - Analyze Scholze's open remark directly: Given `ShtukaOf` ($Z: \mathbb{R} \to \prod \mathrm{Flag}_W(A/\ell^n A)$), construct the canonical **finite-level leg-modification extraction functor** (mapping the real scale parameter $s \in \mathbb{R}_{>0}$ and Frobenius transport $Z(p^{j} s) \leftrightarrow Z(s)$ to a jet filtration $T: \mathbb{R}_{>0} \to \{\text{jet filtrations}\}$).
   - Prove **EXACTLY** which of the 3 `ShtukaCondition` axioms hold automatically, AND pinpoint the **EXACT minimal mathematical obstruction** (e.g., dense multiplicative subgroup $\mathcal{T} \le \mathbb{R}_{>0}^\times$ vs. prime-power Frobenius lattice $\langle p_i^{\mathbb{Z}}\rangle$, compact support vs. non-compact real scale, archimedean Hodge/twistor data at $\infty$, or ultrafilter generic equivalence $\sim_{\mathrm{gen}}$ vs. pointwise equality!) preventing a naive equivalence — AND exhibit the **exact repaired bridge category** (Law 2b Transformational Steelman) where the functor becomes faithful!
4. **Concrete Exact-$\mathbb{Q}$ Computational Models + Pure-`Init` Lean 4.37.1 Formalization:**
   - Build concrete exact-$\mathbb{Q}$ / exact-$\mathbb{Z}$ finite-level computational realizations on explicit Galois representations (e.g., Artin $S_3 / S_4$ representations and elliptic curves `11a1`, `37a1`, `389a1` via exact Frobenius traces $a_p$ and exact Hecke/lattice filtrations!) checking every theorem, tensor-product $\theta$-scaling law, and obstruction witness with zero floats!
   - Write a **complete, standalone pure-`Init` Lean 4 (`v4.37.1`, ZERO `Mathlib`, ZERO `sorry`, ZERO custom axioms)** module formalizing the core axiomatic `ShtukaCondition` / relative-position `pos(P,Q)` algebra (exact inclusion-exclusion sum rule, additivity under direct sums, tensor-product convolution of modification multisets $\lambda \star \mu$, leg-fusion exactness, and the Axioms 1+5+6 uniqueness-implies-functoriality abstract categorical theorem!).

## CRITICAL OUTPUT REQUIREMENT (CLOUD SANDBOX!)
Your final response is saved directly to `-o`. It MUST be **100% SELF-CONTAINED** and include verbatim:
1. **Live Source Audit & Exact Citations** (exact files/theorems read from `constantterm/gln`, `Jugendtraum.pdf`, `2612.0205.pdf`, Law 4 `N0`/`N1` accounting).
2. **Complete Rigorous Theorems, Proofs & Certified Obstructions** across Investigations 1, 2, and 3 (every assumption explicit, zero handwaving).
3. **Complete Standalone Python Exact-$\mathbb{Q}$ Verifier (`verify_cloud_u4.py`)** (stdlib `fractions.Fraction`/`int` only, 0 bare `assert`s) + verbatim R4 3/3 stdout & SHA-256 hashes.
4. **Complete Standalone Pure-`Init` Lean 4.37.1 Module (`ShtukaBedrockAlgebra.lean`)** ready for local `lake build` and `leanchecker --fresh`.
5. **Highest-Payoff Next Doors** (concrete next theorems unlocked by your bridge).
