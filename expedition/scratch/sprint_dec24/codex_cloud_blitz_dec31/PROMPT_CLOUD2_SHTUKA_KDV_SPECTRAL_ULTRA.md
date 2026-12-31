# Frontier Pure-Mathematics Challenge (Exact Arithmetic ONLY): Integral Spectral Geometry & Exact Finite-Ring KdV–Frobenius–Shtuka Model

You are running on Codex Cloud with Python available. Use 100% exact stdlib integer/rational arithmetic (`int`, `fractions.Fraction`) — ZERO floating-point arithmetic anywhere.

## Mathematical Context (Exact Definitions)
1. **Jet Filtrations & Relative Position (`ShtukaCondition`):**
   - Let $D = (k^n)^\vee$. A decreasing jet filtration is $D = P^0 \supseteq P^1 \supseteq P^2 \supseteq \cdots$ with $P^j = 0$ for $j \gg 0$.
   - Given two filtrations $P, Q$, define $d_{ij} = \dim(P^i \cap Q^j)$ and $m_{ij} = d_{ij} - d_{i+1,j} - d_{i,j+1} + d_{i+1,j+1}$.
   - Their relative position is the multiset of $n$ integers $\operatorname{pos}(P, Q) = \biguplus_{i,j \ge 0} \{j - i\}^{[m_{ij}]}$.
   - A map $T: \mathbb{R}_{>0} \to \{\text{jet filtrations of } D\}$ satisfies the **shtuka condition** for a dense multiplicative subgroup $\mathcal{T} \le \mathbb{R}_{>0}^\times$, legs $0 < a_1 < \dots < a_m$, and modification types $\lambda_i$ if $T$ is trivial outside a compact interval, left-locally-constant, and for small $t \in \mathcal{T}$ ($1 < t < 1 + \varepsilon$), $T(\mu/t) = T(\mu)$ outside $\bigcup_i (a_i, t a_i]$ while $\operatorname{pos}(T(\mu/t), T(\mu)) = \lambda_i$ on $(a_i, t a_i]$.
2. **Absolute Shtuka for Galois Representations (`ShtukaOf`, Axioms 1–7):**
   - For $\rho: G_K \to \mathrm{GL}_{\mathbb{Q}_\ell}(V)$ and $A = \mathbb{Z}_\ell[\rho(G_K)]$, flags $Z: \mathbb{R} \to \prod_{n,t} \operatorname{Flag}_W(A/\ell^n A)$ satisfy (1) Low height $\mathrm{ht}(Y_i) \le s_i \sqrt{U_i}/m_i$, (2) Scale invariance, (3) Local lattices, (4) Frobenius transport $Z(p_i^{j_i} s_i) \leftrightarrow Z(s_i)$ via $\operatorname{Ad}\rho(F_i^{\pm j_i})$, (5) Frobenius shortness $\rho(F) \in_{\theta a} Y$, (6) **Uniqueness** (Axioms 1+5 uniquely determine $Y$ up to generic equivalence!), (7) Algebra & trace duality.
3. **Krichever–Drinfeld KdV Origin of Shtukas:**
   - Shtukas originate from the Krichever dictionary between sheaves on curves and commutative subalgebras of $\mathbb{C}[[t]][d/dt]$ (KdV stationary flows), replacing $d/dt$ by Frobenius $\tau$!
   - In discrete/finite-ring arithmetic, we recently established exact chain-ring Frobenius rank-defect laws for matrices $M \in \mathrm{GL}_n(\mathbb{Z}/p^k\mathbb{Z})$ and discrete KdV cusp-kernel operators.

## Your Frontier Mission (Constructive Exact-Algebraic Breakthrough!)
Formulate and PROVE sharp, non-trivial, 100%-verifiable theorems in an **exact finite-ring / discrete-lattice Integral Spectral Geometry model** bridging these three objects (ZERO hand-waving or vocabulary smuggling!):
1. **Exact Conservation & Realizability Laws for Moving-Leg Relative Positions `pos(P, Q)`:**
   - Prove the exact algebraic constraints on the sequence of leg modification multisets $(\lambda_1, \dots, \lambda_m)$ for any `ShtukaCondition` map (starting and ending at the trivial filtration!). Specifically: exact sum law $\sum_i \sum \lambda_i = 0$, exact Schur-Horn / majorization / Littlewood-Richardson / Bruhat-order obstructions for $n = 2, 3, 4$, and exact minimal leg count / rank-defect formulas when filtration depths are bounded by $r$!
   - Check explicitly whether non-commutative leg-collision (merging two nearby legs $a_i, a_{i+1}$) obeys a sharp Hall-polynomial / affine-Grassmannian fusion law in exact integer combinatorics!
2. **Exact Finite-Ring Toy Theorem for Axiom 6 (Low-Height + Frobenius-Shortness Uniqueness):**
   - Over finite-dimensional algebras $A_n = \mathbb{Z}/\ell^n\mathbb{Z}[F]$ (and non-commutative matrix algebras $M_d(\mathbb{Z}/\ell^n\mathbb{Z})$ with Frobenius operator $F$), construct the exact discrete analogue of a **height-bounded, Frobenius-short lattice flag $Y$** and prove an **EXACT SHARP UNIQUENESS vs. NON-UNIQUENESS THRESHOLD** on the height/shortness parameters $(\theta, \mathrm{ht})$! Show explicitly where Axiom 6 holds uniquely and exhibit the exact minimal counterexample where relaxing the height or shortness bound breaks uniqueness!
3. **Exact Discrete KdV–Frobenius Singularity Bridge (Cusp / Holonomy Resolution):**
   - Construct an exact discrete algebraic analogue of the Krichever–Drinfeld dictionary ($\partial_t \leftrightarrow \tau - \mathrm{id}$ over $\mathbb{Z}/p^k\mathbb{Z}$ / $\mathbb{F}_p[t]$): map discrete KdV singular solutions (rational cusp / Burchnall-Chaundy spectral curve $y^2 = x^{2g+1}$) to finite-rank chain-ring Frobenius defects $(M^{\pi(p)} - I) / p$ and prove an **exact isomorphism or exact defect-preservation identity** between the spectral-curve cusp conductor and the chain-ring Witt/Frobenius defect!

## Strict Output Requirements
- Execute all computations and counterexample checks in Python inside your cloud container (100% exact `int`/`Fraction` arithmetic, ZERO floats).
- Return in your final response:
  1. **Executive Verdict Table** of every theorem, sharp threshold, and counterexample (PROVEN / FALSIFIED / SHARP OBSTRUCTION, honest novelty scope).
  2. **Complete, rigorous, self-contained mathematical proofs** of all theorems and exact minimal witnesses.
  3. **A complete, self-contained, zero-dependency Python 3 verification script** (`verify_cloud2_shtuka_kdv_spectral.py`) in a single fenced python code block runnable locally in `< 60s` to verify every identity, census, threshold, and counterexample with 100% exact arithmetic!
