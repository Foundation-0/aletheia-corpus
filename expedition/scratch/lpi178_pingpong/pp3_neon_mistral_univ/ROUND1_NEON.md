# Round 1 (Model A — Gemini Neon): Universal Curvature–Rigidity Master Theorem & Sharp Regime-Separation Obstructions (`LPI-178`)

## 1. Stage A $\to$ Stage B Bare-Form Extraction (Law-5 Zero-Smuggling Audit)

Stripping all domain labels from our formally verified `Foundation-0/math0` engines (`#231`, `#240`, `#241`, `#245`, `#248`, `#252`, `#258`, `#260`, `#262`, plus the sibling dyadic Schatten/block-Hankel study), every result reduces to **bare algebraic operators** over a commutative ring $R$ coupled with a **target gauge** into a totally ordered commutative semiring $\Gamma$:

| Source PR | Bare Ring-Algebraic Object | Curvature / Defect Operator | Rigidity Target $\Gamma$ | Exact Rigidity Law |
|---|---|---|---|---|
| `#231` (Curvature-Moment) | Symmetric bilinear $(M, B)$ over ordered domain $R$ | Gram defect $\mathcal{G}_B(u,v)=B(u,u)B(v,v)-B(u,v)^2$; 4-pt defect $B((a-b)+(c-d))$ | $\Gamma_{\mathrm{Arch}}(R)=(R_{\ge 0},+,\cdot,\le)$ | $\mathcal{G}_B\ge 0$; $=0 \iff B(u,u)v=B(u,v)u$ (anisotropic); box-energy $rB^2 T_2 \le Q(nrB^2-Q)$ |
| `#245` (+ dyadic equality) | Cyclic positive tracial $\ast$-algebroid $(\mathcal{A},\ast,\tau)$ over ordered domain $R$ | Polarization $2(\tau(A^\ast A)-\tau(A^2))=\tau((A-A^\ast)^\ast(A-A^\ast))$; Gram root $D=U-V$ | $\Gamma_{\mathrm{Arch}}(R)$ | $\tau(A_1\cdots A_{2^m})^{2^m}\le \prod_k S_{2^m}(A_k)$; power $= \iff A$ normal $\land (A^{2^m})^\ast=A^{2^m}$ |
| `#248` (+ block Hankel) | Bilinear $(M,B)$ + self-adjoint shift $T$ ($B(Tu,v)=B(u,Tv)$) | Hankel $H(v,w)=B(\kappa(v),\kappa(w))$; symmetric pencil $D(x)=xG-A$ | Pure ring $R$ (indefinite) / $\Gamma_{\mathrm{Arch}}(R)$ (definite) | Indefinite: exact pencil realization & pole orthogonality. Definite: $\ker H=\ker\kappa$ + rec. gen. + Stieltjes shift |
| `#258` (Floquet / Helicoid / Euler) | $\mathrm{SL}_2$ shear $H_{-s}AH_sB$; helicoid metric; prime phases $z_p$ | Binary orthant form $Q(u,v)=\alpha u^2+\beta uv+\gamma v^2$, $\Delta=4\alpha\gamma-\beta^2$; $D^2(E_a-E_0)=a^2(2wbD+a^2b^2)$; $r_p|1-z_p^n|^2$ | $\Gamma_{\mathrm{Arch}}(R)$ | $Q\ge 0$ on $R_{\ge 0}^2 \iff \alpha,\gamma\ge 0 \land (\beta\ge 0 \lor \Delta\ge 0)$; $N_{\mathrm{off}}=2\#\{j:T_j^2>4\}$; min Euler iff $z_p^n=1$ |
| `#240` (Belyi–Syzygy) | Ramification partitions $X_i$ of $D$, orders $m_i$ | Additive slack $E+(b-s)$; prime-power marginals $C_X(p^k)=\sum_{e\in X}\gcd(p^k,e)$ | $\Gamma_{\mathrm{Arch}}(\mathbb{Q})$ vs $\bigoplus_p \mathbb{Z}_{\ge 0}$ marginals | Slack $=0 \iff \forall e, e=m_i$; **obstruction**: $A=(2,3,3,10)$ vs $B=(1,5,6,6)$ agree at all $p^k$, reverse $Q_{\mathrm{syz}}>1$ at $m=6$ |
| `#231`/`#245`/`#262` ($p$-Adic Trees) | $F(x)=x+p^s f(x)$, fork $D_{(L,R)}(x)=D_L(x+D_R(x))-D_L(x)$, Vandermonde $M_d$ | Taylor curvature $D_L(x+h)-D_L(x)-hD_L'(x)$; binomial collision $\binom{p}{2}p^{2s}$ vs $p^{s+1}$; divided diff $D[u_0,\dots,u_d]$ | $\Gamma_{\mathrm{Trop}}=(\mathrm{Option}\;\mathbb{Z},\max,+,\le)$ (encoding $-v_p$) | Exact $v_p(\det M_d)=W_T+v_p(V)$ $\iff p\mid d \land (p>2 \lor s\ge 2)$; coset shifted isometry & unique Hensel lift |
| `#252`/`#260` (Bessel / Laguerre) | $B(x)=\Delta_{h_1}\cdots\Delta_{h_r}R_{a,b}(2x)$; $y_n[2u_1,\dots,2u_{d-1},2x]$ | Second-order term $2^{n+k}t\cdot U(2^k t+S)$; Lucas carry on $\binom{n+d}{2d}$ | $\Gamma_{\mathrm{Trop}}$ ($p=2$) | Exact 2-adic slope & unique Hensel lift $\iff 2\mid U$ (`#260`) / $d=2^m$ (`#252`) |
| `#241` (Möbius Case-4) | $\varphi_u(x)=(x+u)/(x+1)$ on $A_k=\{2^k,\dots,2^{2k}\}$, $u=2^{3k}$ | Involution-product identity $\varphi_u(a)\varphi_u(b)=u+\frac{(u-1)(u-ab)}{ab+1+a+b}$ | $\Gamma_{\mathrm{Trop}}$ ($p=2$) vs $\Gamma_{\mathrm{Arch}}(\mathbb{Q})$ | Single 2-adic place flattens: $|v_2(\varphi_u(A_k)^2)|=2k+1$; ordered $\mathbb{Q}$ expands quadratically: $|\varphi_u(A_k)^2|=\binom{k+2}{2}-\lfloor k/2\rfloor$ |

---

## 2. SOP-27 Recursive "Why?" Peeling to Bedrock (`L0 -> L5`)

- **L0 (Phenomenon):** Nine independently verified pure-math studies across spectral matrix theory, Hankel realization, Floquet/helicoid geometry, Belyi covers, Möbius expansion, and $p$-adic polynomial trees all exhibit sharp "zero-defect $\iff$ structural rigidity" laws with exact threshold dichotomies.
- **L1 (Why do both spectral/geometric and arithmetic/ultrametric sides exhibit exact rigidity laws?):** Every engine factors an observable into a principal/linear invariant plus a second-order curvature/commutator defect ($\mathcal{O}=\mathcal{L}+\mathcal{K}$), then measures that defect through a gauge $|\cdot| : A \to \Gamma$ into a totally ordered positively ordered commutative semiring $(\Gamma, \oplus, \odot, 0_\Gamma, 1_\Gamma, \preceq)$.
- **L2 (Why do the two families nevertheless obey completely incompatible rigidity mechanisms?):** In any multiplicatively cancellative `RigiditySemiring` with $0_\Gamma \prec 1_\Gamma$, the single element $1_\Gamma \oplus 1_\Gamma$ forces an **exact structural bifurcation**:
  - **Idempotent (`1 ⊕ 1 = 1`):** forces $a \oplus b = \max(a,b)$ identically $\implies$ **Sharp Dominance** ($|y| \prec |x| \implies |x+y| = |x|$). Sub-leading curvature is **completely absorbed with zero drift**, making **genuinely nonlinear** high-degree maps exact shifted isometries and powering constructive unique Hensel lifting!
  - **Additively Cancellative (`1 ≺ 1 ⊕ 1` and `a ⊕ c = b ⊕ c → a = b`):** forces **Conical Zero-Sum-Freeness** ($a \oplus b = 0 \implies a = b = 0$) and (for ring norms $|x|^2 = x^2$) **Quadratic Polarization** $(x-y)^2 = x^2 - 2xy + y^2$. This powers Cauchy–Schwarz, dyadic Schatten-$2^m$ cycle locks, Gram square-root uniqueness, definite Hankel kernels, and Floquet Bézoutian stability — **while making nonlinear shifted isometries algebraically impossible**!
- **L3 (Why can no single scalar invariant capture both regimes?):** Because idempotence and additive cancellation are **provably mutually exclusive** ($\neg((1\oplus 1 = 1) \land \text{AddCancellative})$: cancellation on $1\oplus 1 = 1 \oplus 0$ yields $1=0$, contradicting $0 \prec 1$).
- **L4 (Why does even splitting into "Archimedean" vs "all primes $\{v_p\}$" still fail to collapse?):**
  1. Inside an ordered ring, dropping **positivity** (Krein signature $(1,-1)$) breaks quadratic rigidity while keeping pure-ring Hankel pencil factorization (`#248`).
  2. Inside the family of all prime valuations $\{v_p\}$, prime-power marginals $C_X(p^k)$ lose **cross-prime correlation** on the divisibility lattice $\bigoplus_p \mathbb{Z}_{\ge 0}$, with minimal ambiguity at degree $D=18$ (`#240`).
  3. At any single ultrametric place ($p=2$), the **exact same sharp-dominance law** that creates $p$-adic tree/Hensel rigidity *flattens* Möbius expansion on dyadic annuli (`#241`), while ordered Vieta algebra yields exact quadratic expansion $\binom{k+2}{2}-\lfloor k/2\rfloor$!
- **L5 (Bedrock Stop Gate):** We have hit four provable algebraic bedrock walls: (1) Semiring Idempotence vs Additive Cancellation (Ostrowski algebraic bifurcation), (2) Definite vs Indefinite signature (isotropic cone), (3) Product-lattice marginals vs joint distribution ($\bigoplus_p \mathbb{Z}_{\ge 0}$), and (4) Single-place ultrametric flattening vs ordered-field Vieta expansion.

---

## 3. Proposed Formal Architecture: The Universal Curvature–Rigidity Master Theorem

We propose a **100% Pure-`Init` Lean 4.36.0** formalization (zero Mathlib, zero `Float`, zero `sorry`/custom `axiom`/`native_decide`, zero coordinates at the abstract layer) structured into **five clean modules**:

### Module 1: `RigiditySemiring.lean` — Unified Target, Uniform Bounds, and Exact Bifurcation
- Define `RigiditySemiring Γ`: totally ordered commutative semiring $(\Gamma, \oplus, \odot, 0, 1, \preceq)$ with $0 \preceq a$, $0 \prec 1$, monotone $\oplus, \odot$, and multiplicative cancellation for $c \succ 0$.
- **Exact Typed Instances:**
  - `ArchTarget R` for any `OrderedDomain R` (linearly ordered commutative integral domain, e.g. $\mathbb{Z}, \mathbb{Q}$): carrier `{x : R // 0 ≤ x}`, `(+, ·)`. Proved `AddCancellative` and `1 ≺ 1 ⊕ 1`.
  - `TropTarget`: carrier `Option Int` (`none = -∞ = 0_Γ`, `some k` encoding $p^k$ so $x \mapsto \mathrm{some}(-v_p(x))$), `⊕ = max`, `⊙ = +`. Proved `Idempotent` (`1 ⊕ 1 = 1`).
- **Uniform Theorems (holding across BOTH targets):**
  1. `semiring_bifurcation`: `(1 ⊕ 1 = 1 ↔ ∀ a b, a ⊕ b = max a b)` AND `(1 ≺ 1 ⊕ 1 ↔ ∀ a, 0 ≺ a → a ≺ a ⊕ a)`.
  2. `idempotent_not_addCancellative`: `¬(Idempotent Γ ∧ AddCancellative Γ)`.
  3. `gauged_perturbation_upper`: for any $\Gamma$-gauged additive group $(M, |\cdot|)$ and decomposition $F(x)-F(y)=L(x,y)+K(x,y)$ with $|L|\preceq\lambda\odot|x-y|$ and $|K|\preceq\kappa\odot|x-y|$, $|F(x)-F(y)|\preceq(\lambda\oplus\kappa)\odot|x-y|$.
  4. `gauged_composition_bound`: multiplicative composition bound across finite chains.
  5. `ultrametric_sharp_dominance`: in ANY idempotent `RigiditySemiring`, $|y|\prec|x| \implies |x+y|=|x|$!

### Module 2: `OrderedCurvatureRigidity.lean` — Regime I (Coordinate-Free Spectral / Geometric Rigidity)
Works over **any** linearly ordered integral domain `OrderedDomain R` (**no division required**, covering both $\mathbb{Z}$ and $\mathbb{Q}$!):
- **Universal `OrderedGramSpace R M`** (symmetric PSD bilinear form $B : M \times M \to R$):
  1. `gram_cauchy_schwarz`: $B(u,u)B(v,v) \ge B(u,v)^2$ via the division-free witness $w = -(B(v,v)+1)u + 2B(u,v)v$ when $B(u,u)=0$ (yielding $B(w,w) = -4 B(u,v)^2 \ge 0 \implies B(u,v)=0$) and $B(u,u)v - B(u,v)u$ when $B(u,u)>0$.
  2. `gram_radical_eq_isotropic`: $B(u,u)=0 \iff \forall v, B(u,v)=0$.
  3. `gram_anisotropic_equality_iff`: if $B(w,w)=0 \to w=0$ and $u \ne 0$, then $B(u,u)B(v,v)=B(u,v)^2 \iff B(u,u)\cdot v = B(u,v)\cdot u$.
  4. `cat0_four_point_defect` & `schoenberg_negative_type`: exact 4-point parallelogram defect $B(a-b)+B(b-c)+B(c-d)+B(d-a)-B(a-c)-B(b-d) = B((a-b)+(c-d)) \ge 0$ and zero-sum Schoenberg identity $-\sum w_i w_j B(u_i-u_j,u_i-u_j) = 2B(\sum w_i u_i, \sum w_i u_i) \ge 0$.
- **Coordinate-Free `StarAlgebroid R Obj Hom`** (typed cyclic positive tracial $\ast$-algebroid — subsuming ALL rectangular matrix dimensions simultaneously!):
  1. `dyadic_cycle_lock` (`#245` / `#231` completely coordinate-free!): for all $m \ge 1$ and closed cycles $(A_1,\dots,A_{2^m})$, $\tau(A_1\cdots A_{2^m})^{2^m} \le \prod_{k=1}^{2^m} S_{2^m}(A_k)$.
  2. `abstract_gram_root` & `abstract_dyadic_root`: in any anisotropic endomorphism fiber `Hom i i`, $U = X^\ast X$, $V = Z^\ast Z$, $U^{2^m} = V^{2^m} \implies U = V$ (zero division by 2!).
  3. `abstract_power_equality` & `abstract_pair_equality`: $\tau(A^{2^{m+1}}) = S_{2^{m+1}}(A) \iff A^\ast A = A A^\ast \land (A^{2^m})^\ast = A^{2^m}$, and for Gram $Y, W$, $2\tau((YW)^{2^m}) = \tau(Y^{2^{m+1}})+\tau(W^{2^{m+1}}) \iff Y = W$.
  4. Exact typed homomorphism `MatrixAlgebroid R` instantiating `StarAlgebroid` to rectangular $R$-matrices `Fin m → Fin n → R`.
- **Coordinate-Free `SelfAdjointShift`** (`#248` & Block Hankel):
  1. Pure-ring layer (arbitrary commutative ring, indefinite $B$): Hankel symmetry $H(v,w)=H(w,v)$, pole/eigenspace $B$-orthogonality, and affine pencil symmetry $D(x)_{ij} = (x-p_i)H_{a_i,a_j} - H_{a_i^+,a_j}$.
  2. Definite layer (`OrderedGramSpace`): $H(v,v) = B(\kappa(v),\kappa(v)) \ge 0$, anisotropic kernel law $H(v,v)=0 \iff \kappa(v)=0 \iff \forall w, H(v,w)=0$, recursive generation, Stieltjes shift.
- **Coordinate-Free Quadratic Cone, Floquet/Helicoid/Euler (`#258`), & Belyi Slack (`#240`):**
  1. `binary_cone_nonneg_iff`: over any linearly ordered field (and cleared-denominator domain), $(\forall u,v \ge 0,\; \alpha u^2 + \beta uv + \gamma v^2 \ge 0) \iff \alpha\ge 0 \land \gamma\ge 0 \land (\beta\ge 0 \lor 4\alpha\gamma \ge \beta^2)$.
  2. Exact typed morphisms to $\mathrm{SL}_2$ Floquet shear $M_s = H_{-s}AH_sB$, escaping pair census $N_{\mathrm{off}} = 2\#\{j : T_j^2 > 4\}$, warped-helicoid Fibonacci norm defect $D^2(E_a - F_{2m+1}) = a^2(2F_m b D + a^2 b^2)$, prime-phase Euler minimum $|1-r_p z|^2 - (1-r_p)^2 = r_p|1-z|^2 \ge 0$, and Belyi multipuncture slack $E + (b-s) = 0 \iff \forall e, e = m_i$.
- **Regime-I Sharp Wall (`archimedean_isometry_forces_affine`):**
  For ANY `OrderedDomain R`, ANY $c > 0$, and ANY function $f : R \to R$ (no polynomial assumption!):
  $$\bigl(\forall x, y \in R,\; (f(x)-f(y))^2 = c^2(x-y)^2\bigr) \implies \exists s \in \{1,-1\},\; \forall x \in R,\; f(x) = f(0) + s c x.$$
  (4-line quadratic-polarization proof: $g(x)=f(x)-f(0) \implies g(x)^2=c^2 x^2 \implies 2g(x)g(y)=2c^2 xy \implies g(x)g(1)=c^2 x$!)

### Module 3: `UltrametricCurvatureRigidity.lean` — Regime II (Ultrametric Dominance, Hensel Lifting, Trees, Laguerre, Bessel)
Works over $(\mathbb{Z}, v_p)$ mapped via the exact typed gauge $\gamma_p : \mathbb{Z} \to \Gamma_{\mathrm{Trop}}$ (`0 ↦ none`, `n ≠ 0 ↦ some (-v_p(n))`):
- **Exact Polynomial Divided-Difference & Generalized Vandermonde Engine (`newton_vandermonde_identity`):**
  Over ANY commutative ring $R$, $\det M_d(u_0,\dots,u_d; f) = V(u_0,\dots,u_d) \cdot f[u_0,\dots,u_d]$.
- **Abstract `UnitSlopeMap p W H` & `CurvatureDominant p W H`:**
  - Exact iff characterization of shifted $p$-adic isometry (`shifted_isometry_iff_unit_secant`):
    $v_p(H(x)-H(y)) = W + v_p(x-y)$ for all $x \ne y \iff \forall x \ne y,\; H(x)-H(y) = p^W (x-y) q$ with $p \nmid q$.
  - **Sufficient Curvature-Dominance Principle (from `ultrametric_sharp_dominance` in $\Gamma_{\mathrm{Trop}}$):**
    If $H(x+d)-H(x) = p^W d (u(x) + \kappa(x,d))$ with $p \nmid u(x)$ and $p \mid \kappa(x,d)$, then `UnitSlopeMap p W H` holds!
    - **Exact iff at $p = 2$** (`p2_curvature_dominance_iff`), because $\mathbb{F}_2^\times = \{1\}$!
    - **Strict sufficiency at $p \ge 3$** (`p3_unit_secant_not_curvature_dominant`), witnessed by $H(x) = x + x^3$ at $p = 3$ where $H[x,y] = 1 + x^2 + xy + y^2 \not\equiv 0 \pmod 3$ everywhere, yet $\kappa(0, 1) = 1 \not\equiv 0 \pmod 3$!
  - **Constructive Unique Hensel Lifting (`unit_slope_hensel_unique`):**
    For EVERY `UnitSlopeMap p W H` and EVERY $y \equiv H(0) \pmod{p^W}$ and depth $k \ge 0$, constructive digit-by-digit lift yields a **unique** $z_k \in \{0,\dots,p^k-1\}$ with $H(z_k) \equiv y \pmod{p^{W+k}}$.
- **Exact Typed Specializations of `UnitSlopeMap` / `CurvatureDominant`:**
  1. **Arbitrary-degree nonlinear global $p$-adic isometries (`nonlinear_padic_isometry`):** $G_{p,s,d}(x) = x + p^s x^d$ ($d \ge 2, s \ge 1$) is a `CurvatureDominant p 0` global $p$-adic isometry for EVERY prime $p \ge 2$!
  2. **Iteration Curvature-Collision Threshold & Tree-Fork Closure (`#231`/`#245`/`#262`):**
     - Exact iff $v_p(\binom{p}{2} p^{2s}) > s + 1 \iff (p > 2 \lor s \ge 2)$.
     - Tree-fork commutator $D_{(L,R)}(x) = D_L(x+D_R(x)) - D_L(x)$ preserves leading unit symbol and adds weights $W_{(L,R)} = W_L + W_R$; coset map $z \mapsto D_T(u + pz)$ is a typed instance of `CurvatureDominant p (W_T + 1)` $\implies$ inherits exact coset isometry, exact $(d+1)$-Vandermonde valuation, and constructive Hensel lifting!
  3. **Reversed Laguerre Mixed-Difference 2-Adic Dichotomy (`#260`):**
     For $B(x) = \Delta_{h_1}\cdots\Delta_{h_r} R_{a,b}(2x)$, exact congruence $B(x+2^k t)-B(x) \equiv 2^{n+k} t(1 + U(2^k t + S)) \pmod{2^{n+k+1}}$ $\implies$ `CurvatureDominant 2 n B` holds **iff $2 \mid U$**, with explicit failure witnesses at $d=1$ (even $S$) and $d=2$ (odd $S$) when $2 \nmid U$.
  4. **Bessel Divided-Difference Dyadic Dichotomy (`#252`):**
     Exact typed specialization showing $d = 2^m$ gives `CurvatureDominant` at scale $v_2(q)+1$ while non-dyadic $d$ fails at $n = 2b - d$.

### Module 4: `MinimalObstructionQuartet.lean` — Four Independent Sharp Obstruction Certificates
Proves that **no naive single-scalar collapse can succeed**, via four certified minimal obstructions:
1. **(O1) Archimedean vs. Ultrametric Semiring Exclusion:**
   - Abstract: `idempotent_not_addCancellative`.
   - Concrete dual witnesses: (a) `archimedean_isometry_forces_affine` vs `nonlinear_padic_isometry` ($x + p x^2$), (b) in any `OrderedDomain`, $\sum_{i=1}^p 1^2 = p > 1$, whereas in $\Gamma_{\mathrm{Trop}}$, $\gamma_p(p) \prec \gamma_p(1)$, and over $\mathbb{F}_2$, $A = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix} \ne 0$ satisfies $A^\top A = 0$ (shattering Gram anisotropy, Gram root uniqueness, and Schatten equality).
2. **(O2) Indefinite Signature Obstruction:**
   - Over $\mathbb{Z}$ itself, Krein signature $(1,-1)$ gives nonzero isotropic vector $(1,1)$ breaking Cauchy–Schwarz, Schoenberg negative type, and Hankel positivity, while pure-ring symmetric pencil realization (`#248`) still holds.
3. **(O3) Multi-Prime Cross-Coupling Obstruction (`#240` Degree 18):**
   - $A = (2,3,3,10)$ vs $B = (1,5,6,6)$ satisfy $C_A(m) - C_B(m) = 4(\mathbf{1}_{10\mid m} - \mathbf{1}_{6\mid m})$, so $C_A(p^k) = C_B(p^k)$ for EVERY prime $p$ and EVERY $k \ge 0$, yet $C_A(6) = 10 < 14 = C_B(6)$ flips $Q_{\mathrm{syz}}$ across $1$ ($54/53 > 1 > 54/55$); and $D=18$ is sharp minimal.
4. **(O4) Single-Place Ultrametric Flattening vs. Ordered Quadratic Expansion (`#241`):**
   - Exact Möbius-product identity $\varphi_u(a)\varphi_u(b) = u + \frac{(u-1)(u-ab)}{ab+1+a+b}$ (verified in Python for $k=1..19$!).
   - On $A_k = \{2^j : k \le j \le 2k\}$ with $u = 2^{3k}$ ($k \ge 1$):
     - By `ultrametric_sharp_dominance` in $\Gamma_{\mathrm{Trop}}$ ($p=2$), $v_2(\varphi_u(2^j)) = j$ and $|v_2(\varphi_u(A_k)\cdot\varphi_u(A_k))| = 2k + 1$ (zero expansion!).
     - Simultaneously, combining $v_2$-separation of $ab = 2^{i+j}$ with the Möbius-product identity + Vieta uniqueness off the involution fiber $i+j=3k$ proves the **EXACT quadratic count**
       $$|\varphi_u(A_k)\cdot\varphi_u(A_k)| = \binom{k+2}{2} - \left\lfloor\frac{k}{2}\right\rfloor \qquad (\forall k \ge 1)!$$

### Module 5: `CheckAxioms.lean` — Exhaustive Axiom Audit

---

## 4. Exact Python Exploratory Evidence (`scratch_r1/`)
Verified with exact `int`/`Fraction` arithmetic (zero floats):
- Möbius-product identity $\varphi_u(a)\varphi_u(b) = u + \frac{(u-1)(u-ab)}{ab+1+a+b}$ and exact quadratic count $|\varphi_u(A_k)^2| = \binom{k+2}{2} - \lfloor k/2 \rfloor$ vs $|v_2(\varphi_u(A_k)^2)| = 2k + 1$ verified for all $k \in \{1,\dots,19\}$ (catching the exact $\lfloor k/2 \rfloor$ involution collisions at $ab = u$!).
- Belyi degree-18 difference formula $C_A(m) - C_B(m) = 4(\mathbf{1}_{10\mid m} - \mathbf{1}_{6\mid m})$ verified for all $m \le 120$ and all prime powers $p^r$.
- Iteration curvature-collision iff $v_p(\binom{p}{2}p^{2s}) > s+1 \iff (p>2 \lor s\ge 2)$ verified across $p \in \{2,3,5,7,11\}, s \in \{1,2,3\}$.
- Global nonlinear $p$-adic isometry $x + p^s x^d$ verified for $p \in \{2,3,5\}, d \in \{2,3,4\}, s \in \{1,2\}$.
- Reversed Laguerre 2-adic curvature-dominance iff $2 \mid U$ verified across the test grid.

---

## 5. Five Sharp Falsifiable Pressure Points for Round 2 (`Vibe Mistral 5 Flash`)

Partner: **do NOT rubber-stamp this!** Attack these five points ruthlessly:

1. **Law-5 Anti-Smuggling Stress Test on `RigiditySemiring`:** Is our Module 1 (`RigiditySemiring` + `GaugedCurvature`) carrying enough genuine uniform mathematical weight, or is it still too thin a bridge over two separate branches? Can you propose a **stronger non-trivial theorem that holds uniformly over BOTH $\Gamma_{\mathrm{Arch}}$ and $\Gamma_{\mathrm{Trop}}$** (e.g., a uniform tree-contraction / Cayley–Schur / generalized Vandermonde / Ostrowski-style theorem), OR prove a sharper impossibility theorem explaining exactly what CAN and CANNOT hold uniformly before $1 \oplus 1$ bifurcates?
2. **Hidden Third Regime in `RigiditySemiring`:** Our `semiring_bifurcation` splits $1 \oplus 1 = 1$ vs $1 \prec 1 \oplus 1$, while `idempotent_not_addCancellative` opposes `Idempotent` against `AddCancellative`. What about a **non-idempotent, non-cancellative** `RigiditySemiring` (e.g., truncated/capped semirings with $1 \prec 1\oplus 1$ yet $a \oplus b = a$ for large $a$)? Does a multiplicatively cancellative `RigiditySemiring` even ADMIT such a third intermediate regime, or does multiplicative cancellation force a clean classification? Check with a concrete finite/infinite counterexample or proof!
3. **Rectangular Dyadic Schatten-$2^m$ Cycle Equality & Exact Scope of `StarAlgebroid`:** Over an arbitrary `OrderedDomain R` (e.g., $\mathbb{Z}$), our `StarAlgebroid` proves the rectangular dyadic cycle lock $\tau(A_1\cdots A_{2^m})^{2^m} \le \prod_k S_{2^m}(A_k)$ AND square `power_equality`/`pair_equality`/`gram_root`. Are there any subtle edge cases in:
   - the `StarAlgebroid` axioms (e.g., non-unital vs unital, scalar action vs $\mathbb{Z}$-module, whether $S_{2^m}(A) = 0 \implies A = 0$ holds in an anisotropic `StarAlgebroid`),
   - the exact iff condition for equality in a **general rectangular 4-cycle** $\tau(A_1 A_2 A_3 A_4)^4 = \prod_{k=1}^4 S_4(A_k)$? Can we upgrade the equality characterization beyond square powers, or find a sharp counterexample to naive generalizations?
4. **Tightness of `UnitSlopeMap` vs `CurvatureDominant` & Exact Specialization Scope for `#252`/`#260`/`#262`:**
   - Look closely at our `p3_unit_secant_not_curvature_dominant` catch ($x + x^3$ at $p=3$): does `UnitSlopeMap p W H` ALWAYS guarantee constructive unique Hensel lifting for **every** $p \ge 2$ without needing `CurvatureDominant` (WAIT — check!! In Hensel lifting of $H(z_k + p^k t) \equiv y \pmod{p^{W+k+1}}$, you only need $H(z_k + p^k t) - H(z_k) \equiv p^{W+k} c(z_k) t \pmod{p^{W+k+1}}$ with $p \nmid c(z_k)$ — i.e., **coset linearity mod $p$**! Does arbitrary `UnitSlopeMap` imply coset linearity mod $p$, OR can a non-polynomial `UnitSlopeMap : ℤ → ℤ` fail Hensel additivity mod $p$?! Test this!!)?
   - Check how tightly we should instantiate `#260` (Laguerre), `#252` (Bessel), and `#262` (Order-$d$ trees) in Lean so that every bridge is a genuine typed homomorphism rather than a restated toy case!
5. **Independence & Sharpness of the Obstruction Quartet `(O1)–(O4)`:**
   - Can you test whether `(O1)`, `(O2)`, `(O3)`, `(O4)` are pairwise independent (i.e., construct explicit models satisfying any 3 while failing the 4th), and check whether our exact Möbius count $\binom{k+2}{2} - \lfloor k/2 \rfloor$ holds for EVERY $k \ge 1$ (including $k=1$, any edge case with $a+1$ or $ab=u$)?
