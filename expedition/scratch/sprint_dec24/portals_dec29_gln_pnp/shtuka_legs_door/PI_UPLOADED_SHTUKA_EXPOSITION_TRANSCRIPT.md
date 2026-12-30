# Verbatim Mathematical Transcription of PI-Uploaded Exposition (Dec 29, 2026)
# Source: 5 user-uploaded screenshots (Alpöge's `constantterm/gln` exposition + Scholze Dec 29 MathOverflow note)

## 1. Absolute shtuka via modifications at legs (`ShtukaCondition`)
- Let $k$ be a field of characteristic zero, and put $D = (k^n)^\vee$.
- A **jet filtration** is a decreasing filtration $D = P^0 \supseteq P^1 \supseteq P^2 \supseteq \cdots$ with $P^j = 0$ for all sufficiently large $j$.
- Given two jet filtrations $P, Q$, their **relative position** is the multiset of $n$ integers:
  $$\operatorname{pos}(P, Q) = \biguplus_{i, j \ge 0} \{j - i\}^{[m_{ij}]}, \quad d_{ij} = \dim(P^i \cap Q^j), \quad m_{ij} = d_{ij} - d_{i+1,j} - d_{i,j+1} + d_{i+1,j+1}.$$
- **Definition (`ShtukaCondition`):** Fix a dense multiplicative subgroup $\mathcal{T} \le \mathbb{R}_{>0}^\times$, legs $0 < a_1 < \dots < a_m$, and nonzero modification types $\lambda_i$, each a multiset of $n$ integers. A map $T : \mathbb{R}_{>0} \to \{\text{jet filtrations of } D\}$ satisfies the shtuka condition if:
  1. $T$ is trivial outside a compact interval.
  2. $T$ is locally constant from the left.
  3. There exists $\varepsilon > 0$ such that for every $t \in \mathcal{T}$ with $1 < t < 1 + \varepsilon$:
     - $T(\mu/t) = T(\mu)$ for $\mu \notin \bigcup_i (a_i, t a_i]$,
     - $\operatorname{pos}(T(\mu/t), T(\mu)) = \lambda_i$ for $a_i < \mu \le t a_i$.
  ("Thus dilation plays the role of Frobenius, and the failure of invariance is concentrated at prescribed legs.")
- **Simplest example:** Fix $0 < b < a$ and nonzero $\alpha \in D$. Set $T(\mu)^1 = k\alpha$ for $b < \mu \le a$ and $0$ otherwise ($T(\mu)^j = 0$ for $j \ge 2$). Two legs with $\lambda_b = (1, 0, \dots, 0)$ and $\lambda_a = (-1, 0, \dots, 0)$.

## 2. The absolute shtuka attached to a Galois representation (`ShtukaOf`)
- Let $\rho : G_K \to \mathrm{GL}_{\mathbb{Q}_\ell}(V)$ be an $\ell$-adic representation of a number field $K$, and put $A = \mathbb{Z}_\ell[\rho(G_K)] \subseteq \mathrm{End}_{\mathbb{Q}_\ell}(V)$.
- Fix the ambient heighted place system $W$, a real number $\theta$, and a trace functional $\tau : A \to \mathbb{Z}_\ell$.
- The shtuka consists of a family:
  $$Z : \mathbb{R} \longrightarrow \prod_{n, t \in \mathbb{N}} \mathrm{Flag}_W(A / \ell^n A)$$
  where flags are real-indexed filtrations in the ranked lattices supplied by the Gaussian tensor geometry of $W$.
- For every ultrafilter index system $(I, \mathcal{U}, U)$ with $U_i \to \infty$, and every positive scale sequence $s_i$, write $Y_i = Z(s_i)$. **Seven axioms:**
  1. **Low height:** $Y$ is a generic lattice admitting representatives of height $\operatorname{ht}(Y_i) \le \frac{s_i \sqrt{U_i}}{m_i}$ for every positive multiplier sequence satisfying $\log m_i = o_{\mathcal{U}}(U_i)$. Representatives may depend on the multiplier and truncation.
  2. **Scale invariance:** $Z(m_i s_i) \sim_{\mathrm{gen}} Z(s_i)$ for every such multiplier sequence, at every admissible truncation.
  3. **Local lattices:** At every admissible Frobenius pair $(\omega, F)$ and every reduction scale $\Delta$, the family $Y$ is a lattice in the local fibre $\mathcal{F}_{\omega, \Delta}$.
  4. **Frobenius transport:** Put $p_i = \operatorname{char}(\omega_i)$. For every sequence $j_i \in \mathbb{N}$ (no growth restriction on $j_i$), conjugation induces mutually inverse maps bounded at exponent zero:
     $$Z(p_i^{j_i} s_i) \underset{\mathrm{Ad}\,\rho(F_i^{-j_i})}{\overset{\mathrm{Ad}\,\rho(F_i^{j_i})}{\rightleftarrows}} Z(s_i) \quad \text{in } \mathcal{F}_{\omega, s}.$$
  5. **Frobenius shortness:** For primes of logarithmic size at most $a$, outside exceptional sets of places of vanishing measure, $\rho(F) \in^{\mathcal{F}_{\omega, s}}_{\theta a} Y$ (bounded-vector condition at exponent $b$).
  6. **Uniqueness:** Every other family $B$ satisfying axioms 1 and 5 is generically equivalent to $Y$. (Low height + Frobenius shortness uniquely characterizes the entire object; Frobenius transport, multiplicativity, and trace duality are additional properties of that uniquely characterized object!)
  7. **Algebra and trace duality:** In the local fibres, with the same exceptional-set convention:
     - $1 \in^\phi_0 Y$,
     - $x \in^\phi_b Y, y \in^\phi_c Y \implies xy \in^\phi_{b+c} Y$,
     - $x \in^\phi_b Y \iff (z \mapsto \tau(zx)) : Y \to \beta$ is bounded at exponent $b$, where $\beta$ is the canonical scalar lattice.

## Critical Scope Qualification (Bottom of Image 5)
- Author of `constantterm/gln`: **Alpöge** (Levent Alpöge).
- "One qualification is important. These are distinct definitions in Alpöge's repository. Their precise relationship to Scholze's proposed shtukas over $\operatorname{Spec}\mathbb{Z}$ remains unclear, as Scholze himself remarked in his December 29 update (mathoverflow.net)."
