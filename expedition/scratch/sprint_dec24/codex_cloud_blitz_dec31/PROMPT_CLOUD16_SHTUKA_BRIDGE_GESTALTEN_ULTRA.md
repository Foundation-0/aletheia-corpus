# Frontier Pure-Mathematics Challenge: Exact Bridge Between `ShtukaCondition` (Moving-Leg Jet Filtrations) and `ShtukaOf` (Axioms 1–7 Height-Flag Shtukas) via Finite-Model Arithmetic Tensor Geometry

You are running on Codex Cloud with Python available. Use 100% exact stdlib arithmetic (`int`, `fractions.Fraction`) — ZERO floats, ZERO bare `assert`s (use explicit `if not cond: raise RuntimeError(...)` so `-O` passes!).

## Exact Mathematical Context (Two Distinct Definitions in Recent Integral/Absolute Shtuka Work)
Two distinct definitions of an "absolute shtuka" have recently appeared:
1. **Definition 1 (`ShtukaCondition` — Geometric Moving-Leg Jet Filtrations):**
   - Fix a characteristic-0 field $k$, $D = (k^n)^\vee$, a dense multiplicative subgroup $\mathcal{T} \le \mathbb{R}_{>0}^\times$, legs $0 < a_1 < \dots < a_m$, and nonzero modification types $\lambda_i$ (multisets of $n$ integers via relative position $\operatorname{pos}(P, Q) = \biguplus_{i,j \ge 0} \{j-i\}^{[m_{ij}]}$, $d_{ij} = \dim(P^i \cap Q^j)$, $m_{ij} = d_{ij} - d_{i+1,j} - d_{i,j+1} + d_{i+1,j+1}$).
   - A map $T : \mathbb{R}_{>0} \to \{\text{jet filtrations of } D\}$ satisfies `ShtukaCondition` iff (1) $T$ is trivial outside a compact interval, (2) $T$ is locally constant from the left, and (3) $\exists \varepsilon > 0$ such that for every $t \in \mathcal{T} \cap (1, 1+\varepsilon)$, $T(\mu/t) = T(\mu)$ outside $\bigcup_i (a_i, t a_i]$ and $\operatorname{pos}(T(\mu/t), T(\mu)) = \lambda_i$ on $(a_i, t a_i]$.
2. **Definition 2 (`ShtukaOf` — Galois-Attached Height-Flag Shtuka, Axioms 1–7):**
   - Given $\rho : G_K \to \mathrm{GL}_{\mathbb{Q}_\ell}(V)$, $A = \mathbb{Z}_\ell[\rho(G_K)]$, heightened place system $W$, real $\theta$, trace functional $\tau : A \to \mathbb{Z}_\ell$, a family $Z : \mathbb{R} \to \prod_{n,t\in\mathbb{N}} \mathrm{Flag}_W(A/\ell^n A)$ of real-indexed filtrations in Gaussian-tensor ranked lattices satisfies 7 axioms along ultrafilter scale systems $(I, \mathcal{U}, U)$ with $Y_i = Z(s_i)$:
     - **Ax 1 (Low height):** $\mathrm{ht}(Y_i) \le s_i \sqrt{U_i}/m_i$ for $\log m_i = o_{\mathcal{U}}(U_i)$.
     - **Ax 2 (Scale invariance):** $Z(m_i s_i) \sim_{\mathrm{gen}} Z(s_i)$.
     - **Ax 3 (Local lattices):** $Y$ is a lattice in each local fibre $\mathcal{F}_{\omega, \Delta}$.
     - **Ax 4 (Frobenius transport):** $Z(p_i^{j_i} s_i) \rightleftarrows Z(s_i)$ via $\mathrm{Ad}\,\rho(F_i^{\pm j_i})$, bounded at exponent $0$, with NO growth restriction on $j_i$.
     - **Ax 5 (Frobenius shortness):** $\rho(F) \in_{\theta a}^{\mathcal{F}_{\omega,s}} Y$ for primes of log size $\le a$.
     - **Ax 6 (Uniqueness):** Every other family $B$ satisfying Ax 1 + Ax 5 is generically equivalent to $Y$!
     - **Ax 7 (Algebra & trace duality):** $1 \in_0^\phi Y$, $x \in_b^\phi Y, y \in_c^\phi Y \implies xy \in_{b+c}^\phi Y$, and $x \in_b^\phi Y \iff (z \mapsto \tau(zx)) : Y \to \beta$ is bounded at exponent $b$.

## Your Frontier Mission (Exact Structural Bridge, Obstructions & Finite Arithmetic Tensor Models!)
The precise mathematical relationship between Definition 1 (`ShtukaCondition`), Definition 2 (`ShtukaOf`), and Scholze's Gestalten / integral spectral geometry remains wide open. Attack it cleanly with ZERO vocabulary smuggling (strictly prove what transfers and prove explicit obstructions where they DO NOT!):

1. **Exact Functorial / Structural Comparison (`ShtukaCondition` $\leftrightarrow$ `ShtukaOf`):**
   - Identify the EXACT shared bare operator (dilation/scale-shift equivariance of real-indexed filtrations vs Frobenius transport!) AND the EXACT structural obstructions separating Definition 1 from Definition 2:
     - Compact support + discrete leg failure (`ShtukaCondition`) vs global scale invariance + unbounded $p_i^{j_i}$ Frobenius transport (`ShtukaOf` Ax 2 & Ax 4).
     - Exact additive/multiplicative balancing condition on legs: prove the exact conservation law on $\sum_i \lambda_i$ for any `ShtukaCondition` map (and whether non-commuting filtration jumps in $\dim D \ge 2$ allow leg-type obstructions invisible to $\sum_i \sum \lambda_i = 0$ — test Jordan–Hölder / Bruhat / Littlewood–Richardson / Hall–Littlewood relative-position constraints!).
2. **Exact Finite-Model Realization of Axioms 1–7 (Zero-Ultrafilter Prototype!):**
   - Construct an **explicit, finite-dimensional, 100% exact rational/integer model** of the Axiom 1–7 lattice/filtration system (over a finite Frobenius-acting matrix algebra $A \subset M_r(\mathbb{Z}/\ell^n\mathbb{Z})$ with non-degenerate trace $\tau$, explicit norm/height function, and explicit Gaussian-tensor / Minkowski-lattice filtration)!
   - Test **Axiom 6 (Low Height + Frobenius Shortness $\implies$ Uniqueness)** directly in this exact finite model:
     - When do Ax 1 + Ax 5 FORCEDLY pin down the lattice uniquely (and automatically imply Ax 4 transport + Ax 7 multiplicativity & self-duality)?
     - Exhibit an EXPLICIT minimal counterexample where dropping EITHER the low-height bound OR Frobenius shortness OR trace non-degeneracy BREAKS Axiom 6 uniqueness (giving two distinct valid lattices $Y \neq B$)!
3. **Exact Arithmetic Tensor Complexity Lower Bound Connecting Both:**
   - Analyze how a rank-$R$ tensor / bilinear multiplication map on the algebra $A$ constrains the minimum height / filtration jump in `ShtukaOf` and the minimum leg complexity in `ShtukaCondition`! Prove a sharp, exact inequality (and check exact equality/tightness on explicit finite algebras $\mathbb{Z}/\ell^n[x]/(f)$, $M_2(\mathbb{Z}/\ell^n)$, and group rings $\mathbb{Z}/\ell^n[G]$!).
4. **Honest `N0`/`N1`/`N2` Executive Verdict Table + Concise Verified Script:**
   - Label every claim honestly (`N0` known/routine, `N1` exact new finite-model theorem/obstruction/bridge, `N2` open infinite/ultrafilter gap).
   - **CRITICAL OUTPUT SIZE LIMIT:** Keep your final Markdown report + embedded standalone Python verifier (`int`/`Fraction` ONLY, zero floats, zero `assert`s) concise (`<= 28 KiB` total, <= 340 lines of Python) so the cloud stream finishes cleanly with zero timeout!
