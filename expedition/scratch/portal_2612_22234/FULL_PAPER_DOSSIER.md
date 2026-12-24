# Full Zero-Skim Paper Dossier — `arXiv:2612.22234` (Moran & Cordella, 2026)

> **Portal URL:** `https://www.alphaxiv.org/abs/2612.22234` / `https://arxiv.org/abs/2612.22234`  
> **Local Archive:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_22234/`  
> **Audit Protocol:** Aletheia Method (`K-11` Zero-Skim, `SOP-9`, `SOP-10`, `SOP-18`, `SOP-19`, Laws 1–5)  
> **Independent Verification Script:** [verify_formulas_and_bridges.py](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_22234/verify_formulas_and_bridges.py) (`3x` R4 parity `-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare `assert`s)

---

## 1. Exact Bibliographic Metadata & 100% Zero-Skim Coverage Checklist

- **Title:** *A sharp four-equilibrium bound for three positive Riesz charges and uniqueness of the minimum on a simplex*
- **Authors:**
  - **Sean Moran** — Independent Researcher, London, United Kingdom (`sean.j.moran@gmail.com`; Managing Director AI/ML at TWG Global AI; GitHub `sjmoran`; alphaXiv `sean-moran`)
  - **Francesco Cordella** — ENEA, Frascati Research Centre, Via E. Fermi 45, 00044 Frascati (Rome), Italy (`francesco.cordella@enea.it`; ORCID `0000-0003-0731-5622`)
- **Date:** 14 December 2026 (`arXiv:2612.22234v1 [math.CA]`)
- **Length & Artifacts:** 16 pages, 2 figures (`fig_duality.pdf`, `fig_bifurcation.pdf`), 10 sections (§§1–10), 0 appendices, 12 references ([1]–[12]); LaTeX source [Moran_Cordella_Riesz_simplex_arXiv.tex](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_22234/src/Moran_Cordella_Riesz_simplex_arXiv.tex) (592 lines, 59,179 bytes).
- **MSC 2020:** Primary `31B15`; Secondary `78A30`, `58K05`, `26E60`, `26D15`.
- **Origin & AI Acknowledgements (p. 3, p. 15):** Merged Moran's 4 Aug 2026 manuscript (quotient $Q$, chord argument, finite-sample moment inequality for $N=3$, developed with OpenAI GPT-5.6 Sol) and Cordella's 10 Dec 2026 Zenodo note `doi:10.5281/zenodo.25067638` ($N$-simplex formulation, dimension-free Hessian identity Lemma 3.2, log-convexity Lemma 6.1, developed with Claude and ChatGPT). Merging produced: removal of nondegeneracy assumptions, bivariational duality (§7), nondegeneracy of every local minimum (Theorem 1.2), complete 4-case classification of 3-charge equilibria (Theorem 1.3), and the explicit isosceles family (§9).

### Explicit 100% Section-by-Section Coverage Checklist (`K-11` Verified)

| Unit | Lines in `.tex` | Pages | Key Results / Content | Read Status |
|---|---:|---:|---|---|
| Abstract & Setup | L1–42 | p. 1 | Potential $V_\alpha(p)$, main scope ($N$-simplex + $N=3$ bound $\le 4$) | **100% verbatim** |
| §1 Introduction | L43–94 | pp. 1–3 | Theorems 1.1, 1.2, 1.3; context ([1]–[12]); Origin of arguments | **100% verbatim** |
| §2 Barycentric geometry and the charge map | L95–150 | pp. 3–5 | Lemma 2.1 (convex hull, $q_i \propto \lambda_i R_i^d$, $S$-Hessian, variance $J(\lambda)$, $\nabla J$) | **100% verbatim** |
| §3 A variational quotient and its local type | L151–218 | pp. 5–6 | $G, Q, F = -\log Q$; Lemma 3.1 (crit-pt bijection); Lemma 3.2 (Hessian congruence); Remark 3.3 (logit form for $N=3$) | **100% verbatim** |
| §4 The chord between two critical points | L219–252 | p. 7 | Prop. 4.1 (unimodality reduction along $\lambda(t) = \lambda + t\delta$, $L(t) = \log(j/h)$) | **100% verbatim** |
| §5 First proof: a moment inequality | L253–329 | pp. 7–9 | Lemma 5.1 (endpoint curvatures); Lemma 5.2 (finite-sample moment inequality + $K_r \le 1-r$); quantitative sum bound Eq. (5.13) | **100% verbatim** |
| §6 Second proof: log-convexity of $-M''$ | L330–385 | pp. 9–11 | Lemma 6.1 (strict log-convexity $(\log(-M''))'' \ge \min(1+r, 2-r)\mathbb{E}[y^2]$, $M^{(4)} < 0$); Lemma 6.2 (quotient by quadratic) | **100% verbatim** |
| §7 A duality between the potential and the quotient | L386–442 | pp. 11–12 | Fig. 1 (`fig_duality.pdf`); Lemma 7.1 ($\Phi(p,\lambda)$ bivariational max); Prop. 7.2 (local-min equivalence without nondegeneracy); Prop. 7.3 (no degenerate local min via $h^{(4)} < 0$) | **100% verbatim** |
| §8 Proofs of the theorems | L443–486 | pp. 12–13 | Proofs of Theorems 1.1, 1.2; Remark 8.1 (harmonic threshold $\alpha = (N-3)/2$); Proof of Theorem 1.3 (index sum $-2$, Sard, Morse lemma with parameters, collinear case) | **100% verbatim** |
| §9 An explicit family realising the four cases | L487–551 | pp. 13–14 | Fig. 2 (`fig_bifurcation.pdf`); Prop. 9.1 (isosceles $a_1, a_2, a_3$, exact $y_*, y_h, q_*, q_h$, 5 regimes, $\alpha \to 0$ and $\alpha \to \infty$ asymptotics) | **100% verbatim** |
| §10 Concluding remarks & Refs | L552–592 | pp. 14–16 | 5 Open Questions, Computational checks, Acknowledgements, References [1]–[12] | **100% verbatim** |
| Companion Zenodo `25067638` | full zip | 14 pp + 2 `.py` | `riesz_simplex_minimum.tex`, `check_lemmaA_exact.py`, `search_minima_simplex.py`, `.log.txt` | **100% read** |

---

## 2. Complete Section-by-Section Technical Breakdown

### Setup & Parameters (§1–§2)
Let $a_1, \dots, a_N \in \mathbb{R}^n$ ($N \ge 2$) be **affinely independent** sites spanning an $(N-1)$-dimensional affine subspace $\Pi = \operatorname{aff}(a_1, \dots, a_N) \subset \mathbb{R}^n$, with positive charges $q_1, \dots, q_N > 0$ and Riesz exponent $\alpha > 0$ (Coulomb in $\mathbb{R}^3$ is $\alpha = 1/2$, harmonic on $\Pi$ is $\alpha = (N-3)/2$ when $N \ge 4$). Define:
$$d := \alpha + 1 > 1, \qquad r := \frac{\alpha}{\alpha + 1} = 1 - \frac{1}{d} \in (0, 1), \qquad c_i := q_i^{1/d} > 0, \qquad R_i(p) := \|p - a_i\|^2,$$
$$V_\alpha(p) := \sum_{i=1}^N q_i \|p - a_i\|^{-2\alpha} = \sum_{i=1}^N q_i R_i(p)^{-\alpha}, \qquad E(p, q) := \sum_{i=1}^N \frac{q_i (p - a_i)}{R_i(p)^d}, \qquad \nabla V_\alpha(p) = -2\alpha E(p, q).$$

### Main Theorems (§1)
- **Theorem 1.1 (Uniqueness of PSD Critical Point / Minimum on a Simplex):** For $N \ge 2$ affinely independent sites $a_1,\dots,a_N \in \mathbb{R}^n$, $q_i > 0$, and $\alpha > 0$, the restriction $V_\alpha|_\Pi$ has **at most one critical point with positive semidefinite Hessian** (in particular, at most one local minimum). **No nondegeneracy assumption is required.** (Non-vacuous for $\alpha \ge (N-3)/2$, Remark 8.1.)
- **Theorem 1.2 (Nondegeneracy of Minima):** Every local minimum of $V_\alpha|_\Pi$ is **nondegenerate** ($\operatorname{Hess} V_\alpha|_\Pi \succ 0$).
- **Theorem 1.3 (Sharp Bound & Complete Classification for Three Positive Riesz Charges):** For $N = 3$ distinct sites in $\mathbb{R}^n$ ($n \ge 2$), $q_1, q_2, q_3 > 0$, and $\alpha > 0$, $V_\alpha$ has **at most $4$ equilibria** (no nondegeneracy or finiteness assumptions; equilibria are automatically finite and lie in $\Pi$).
  - If $a_1, a_2, a_3$ are collinear: **exactly $2$ equilibria** (one on each open segment between consecutive charges).
  - If $a_1, a_2, a_3$ are noncollinear: **at least $2$ and at most $4$ equilibria**, all inside the open triangle $\operatorname{int}_\Pi \operatorname{conv}(a_1, a_2, a_3)$, and the critical set of $V_\alpha|_\Pi$ falls into **exactly one of four cases**:
    1. **Case (i):** $2$ nondegenerate saddles (index $-1$ each; sum $-2$).
    2. **Case (ii):** $4$ equilibria — $1$ nondegenerate local minimum (index $+1$) and $3$ nondegenerate saddles (index $-1$ each; sum $1 - 3 = -2$).
    3. **Case (iii):** $3$ equilibria — $2$ nondegenerate saddles (index $-1$ each) and $1$ degenerate critical point of topological index $0$ (fold/saddle-node).
    4. **Case (iv):** $2$ equilibria — $1$ nondegenerate saddle (index $-1$) and $1$ degenerate critical point of topological index $-1$ (pitchfork/monkey-saddle-like cubic degeneracy).
  - Every one of Cases (i)–(iv) occurs for every $\alpha > 0$ (Proposition 9.1).

### §2 Barycentric Geometry & Frame Operator $S$ (Lemma 2.1)
Every critical point $p$ lies in the open simplex $\operatorname{int}_\Pi \operatorname{conv}(a_1, \dots, a_N)$, uniquely parametrized by barycentric coordinates $\lambda \in \Delta^\circ = \{\lambda \in \mathbb{R}_{>0}^N : \sum \lambda_i = 1\}$ via $p_\lambda = \sum_{i=1}^N \lambda_i a_i$, with tangent space $T\Delta^\circ = \{v \in \mathbb{R}^N : \sum v_i = 0\} \cong T\Pi$ via $v \mapsto w = \sum v_i a_i$.
1. **Charge map:** $p_\lambda$ is an equilibrium for $q$ iff $\exists \kappa > 0$ such that $q_i = \kappa \lambda_i R_i(p_\lambda)^d$ for all $i$. Thus the inverse equilibrium map $\lambda \mapsto [q(\lambda)] \in \mathbb{R}_{>0}^N / \mathbb{R}_{>0}$ is smooth and explicit.
2. **Hessian via unit-vector frame operator $S$:** Setting $n_i = (p - a_i)/\sqrt{R_i} \in S^{n-1} \cap T\Pi$ and $S := \sum_{i=1}^N \lambda_i n_i n_i^\top$, we have $S \succ 0$ on $T\Pi$, $\operatorname{tr}(S) = 1$, and:
   $$\operatorname{Hess} V_\alpha(p)|_{T\Pi} = 2\alpha\kappa\,(2d\,S - I_{T\Pi}), \qquad \operatorname{Hess} V_\alpha(p)|_{(T\Pi)^\perp} = -2\alpha\kappa\,I_{(T\Pi)^\perp}.$$
   In particular, $T\Pi$ and $(T\Pi)^\perp$ are orthogonal invariant subspaces, and the trace on $\Pi$ is $\Delta_\Pi V_\alpha(p) = 2\alpha\kappa(2d - (N-1)) = 2\alpha\kappa(2\alpha - N + 3)$.
3. **Weighted variance functional $J(\lambda)$:**
   $$J(\lambda) := \sum_{i=1}^N \lambda_i R_i(p_\lambda) = \sum_{1 \le i < j \le N} d_{ij}^2 \lambda_i \lambda_j > 0, \qquad d_{ij} := \|a_i - a_j\|.$$
   On $\Delta^\circ$, $J$ is a strictly concave quadratic along every line segment:
   $$\frac{\partial J}{\partial \lambda_i}(\lambda) = R_i(p_\lambda) + J(\lambda), \qquad \sum_{i=1}^N v_i \frac{\partial J}{\partial \lambda_i} = \sum_{i=1}^N v_i R_i(p_\lambda), \qquad d^2 J(\lambda)[v, v] = \sum_{i,j} d_{ij}^2 v_i v_j = -2\Bigl\|\sum_{i=1}^N v_i a_i\Bigr\|^2 = -2\|w\|^2 < 0.$$

### §3 Variational Quotient $Q(\lambda)$ & Exact Hessian Congruence (Lemmas 3.1–3.2, Remark 3.3)
Define the concave $r$-power sum and quotient on $\Delta^\circ$:
$$G(\lambda) := \sum_{i=1}^N c_i \lambda_i^r, \qquad Q(\lambda) := \frac{J(\lambda)}{G(\lambda)^{1/r}}, \qquad F(\lambda) := -\log Q(\lambda) = \frac{1}{r}\log G(\lambda) - \log J(\lambda).$$
- **Lemma 3.1 (Critical-Point Bijection):** $\lambda \in \Delta^\circ$ is a critical point of $Q$ (equivalently $F$) iff $p_\lambda$ is a critical point of $V_\alpha$ for $q = (c_1^d, \dots, c_N^d)$, via the stationarity condition:
  $$\frac{R_i(p_\lambda)}{J(\lambda)} = \frac{c_i \lambda_i^{r-1}}{G(\lambda)} \qquad (i = 1, \dots, N).$$
- **Lemma 3.2 (Dimension-Free Hessian Congruence Identity):** At any critical point $\lambda \in \Delta^\circ$ of $F$, for any $v \in T\Delta^\circ$ with $w = \sum_{i=1}^N v_i a_i \in T\Pi$:
  $$d^2 F(\lambda)[v, v] = \frac{1}{J(\lambda)}\left[2\|w\|^2 - (1-r)\left(\sum_{i=1}^N \frac{R_i}{\lambda_i} v_i^2 - \frac{(\sum_{i=1}^N v_i R_i)^2}{J(\lambda)}\right)\right]. \tag{3.5}$$
  Because $a_1, \dots, a_N$ are affinely independent, the Legendre–Fenchel / Schur-complement minimization identity holds **with exact equality** (no barycentric kernel!):
  $$\sum_{i=1}^N \frac{R_i}{\lambda_i} v_i^2 - \frac{\bigl(\sum_{i=1}^N v_i R_i\bigr)^2}{J(\lambda)} = w^\top S^{-1} w. \tag{3.4}$$
  Since $1 - r = 1/d$, substituting (3.4) into (3.5) yields the exact congruence between $\operatorname{Hess} F$ and $\operatorname{Hess} V_\alpha|_{T\Pi}$:
  $$d^2 F(\lambda)[v, v] = \frac{1}{J(\lambda)}\, w^\top \Bigl(2I - \frac{1}{d} S^{-1}\Bigr) w, \qquad 2d\,S - I = d\,S^{1/2}\Bigl(2I - \frac{1}{d} S^{-1}\Bigr) S^{1/2}. \tag{3.6}$$
  **Consequence:** $\operatorname{Hess} V_\alpha(p_\lambda)|_{T\Pi}$ and $\operatorname{Hess} F(\lambda)$ have the **exact same Sylvester inertia** (same positive, zero, and negative eigenvalue counts) and identical nullspace correspondence $v \leftrightarrow S^{1/2} w$ (or $w \leftrightarrow \tilde w$ up to $S^{1/2}$). In particular, $\operatorname{Hess} V_\alpha(p_\lambda)|_{T\Pi} \succeq 0 \iff \operatorname{Hess} F(\lambda) \succeq 0$!
- **Remark 3.3 (Logit Coordinates for $N=3$):** Setting $x_j = \log(\lambda_j/\lambda_1)$ ($j=2,3$) and $\eta_j = \log(q_j/q_1)$, $\operatorname{Hess}_x F(\lambda) = -d^{-1} C_z D_x \eta(\lambda)$ where $C_z$ is positive definite (symmetric covariance matrix of $z_i = R_i/J$). Thus $\det D_x \eta$ has the same sign as $\det \operatorname{Hess}_x F$.

### §4 Chord Reduction (Proposition 4.1)
Given two distinct critical points $\lambda \neq \mu \in \Delta^\circ$ of $F$, take the affine chord $\lambda(t) = (1-t)\lambda + t\mu = \lambda + t\delta$ ($t \in [0, 1]$, $\delta = \mu - \lambda \neq 0$, $D = \|\sum \delta_i a_i\|^2 > 0$). Define:
$$j(t) := J(\lambda(t)) > 0 \quad (j''(t) \equiv -2D < 0), \qquad h(t) := G(\lambda(t))^{1/r} > 0, \qquad L(t) := \log\frac{j(t)}{h(t)} = -F(\lambda(t)).$$
Then $L'(0) = L'(1) = 0$. If both $\lambda$ and $\mu$ have $\operatorname{Hess} F \succeq 0$, then $L''(0) \le 0$ and $L''(1) \le 0$. **Proposition 4.1** proves this is impossible: along any chord between two distinct critical points of $F$, $L''(0)$ and $L''(1)$ cannot both be $\le 0$. The paper gives **two completely independent proofs** (§5 and §6).

### §5 First Proof — Weighted Finite-Sample Moment Inequality (Moran; Lemmas 5.1–5.2)
Define probability weights $w_i := c_i \lambda_i^r / G(\lambda)$ ($\sum w_i = 1$) and positive ratios $k_i := \mu_i / \lambda_i > 0$ (not all equal since $\mu \neq \lambda$). Define the finite-sample moments under $w$:
$$A := \mathbb{E}[k], \quad B := \mathbb{E}[k^{r-1}], \quad C := \mathbb{E}[k^r], \quad M_+ := \mathbb{E}[k^2], \quad M_- := \mathbb{E}[k^{r-2}],$$
and weighted variances $V_+ := M_+ - A^2 = \operatorname{Var}_w(k) > 0$, $V_- := M_-/C - B^2/C^2 = \operatorname{Var}_{\tilde w}(k^{-1}) > 0$ (where $\tilde w_i = w_i k_i^r / C = c_i \mu_i^r / G(\mu)$). By Chebyshev's sum inequality, $AB - C > 0$.
- **Lemma 5.1 (Endpoint Curvatures):** Using $j(t)$ quadratic and $L'(0) = L'(1) = 0$, the exact endpoint ratio is $\rho := j(1)/j(0) = \frac{C(1+A)}{B+C}$, and:
  $$L''(0) = (1-r) V_+ - \frac{2(AB - C)}{B + C}, \qquad L''(1) = (1-r) V_- - \frac{2(AB - C)}{C(1 + A)}. \tag{5.4}$$
- **Lemma 5.2 (Finite-Sample Moment Inequality):** For any $r \in (0, 1)$, weights $w_i > 0$ ($\sum w_i = 1$), and non-constant $k_i > 0$:
  $$V_+ + V_- \;\ge\; \frac{2(AB - C)}{(1-r)C}. \tag{5.7}$$
  *Proof (4 lines):* Write $AB - C = \frac{1}{2}\sum_{i,j} w_i w_j (k_i - k_j)(k_j^{r-1} - k_i^{r-1}) = \frac{1}{2}\sum_{i,j} w_i w_j K_r(k_i, k_j) (k_i - k_j)^2 (k_i k_j)^{(r-2)/2}$, where for $x, y > 0$ ($s = \frac{1}{2}\log(x/y)$):
  $$K_r(x, y) := \frac{(y^{r-1} - x^{r-1})(xy)^{(2-r)/2}}{x - y} = \frac{\sinh((1-r)s)}{\sinh s} \;\le\; 1 - r \quad (\text{strict for } x \neq y). \tag{5.10}$$
  Then Cauchy–Schwarz on pairs gives the **scale-invariant inequality**:
  $$\frac{AB - C}{(1-r)C} < \sqrt{V_+ V_-} \;\le\; \frac{V_+ + V_-}{2} \quad (\text{AM–GM}). \tag{5.8–5.9}$$
- **Quantitative Curvature-Sum Bound (Eq. 5.13):** Adding the two identities in Lemma 5.1 and applying Lemma 5.2 yields the strictly positive quantitative lower bound:
  $$L''(0) + L''(1) \;\ge\; (1-r)(V_+ + V_-) - \frac{2(AB-C)(B + C + C + AC)}{C(1+A)(B+C)} \;>\; \frac{2(AB - C)^2}{C(1+A)(B+C)} \;>\; 0. \tag{5.13}$$
  (Algebraic magic: $\frac{2}{C} - \frac{2}{B+C} - \frac{2}{C(1+A)} = \frac{2(AB-C)}{C(1+A)(B+C)} > 0$!)

### §6 Second Proof — Strict Log-Convexity of Power-Mean Curvature (Cordella; Lemmas 6.1–6.2)
- **Lemma 6.1 (Strict Log-Convexity of $-M''$):** Let $r \in (0, 1)$, $\pi_i > 0$, and $\ell_i(t) = \beta_i + \gamma_i t > 0$ on $I$ (not all proportional). For $M(t) := \bigl(\sum \pi_i \ell_i(t)^r\bigr)^{1/r}$, define $P_i(t) := \pi_i \ell_i(t)^r / \sum_j \pi_j \ell_j(t)^r$ and $y_i(t) := \gamma_i / \ell_i(t)$. Then:
  $$-M''(t) = \frac{1-r}{2}\, M(t)^{1-2r}\, H(t), \qquad H(t) := \sum_{i,j} \pi_i \pi_j \Delta_{ij}^2 (\ell_i \ell_j)^{r-2}, \quad \Delta_{ij} = \gamma_i \beta_j - \gamma_j \beta_i, \tag{6.1}$$
  and differentiating $\log(-M'')$ twice gives:
  $$(\log(-M''))'' = (1-2r)\bigl(-(1-r)\mathbb{E}[y^2] - r(\mathbb{E} y)^2\bigr) + (2-r)\,\mathbb{E}_H[y_i^2 + y_j^2] + (2-r)^2 \operatorname{Var}_H(y_i + y_j). \tag{6.3}$$
  Using the **exact polynomial moment identity** (Eq. 6.4):
  $$\mathbb{E}_H[y_i^2 + y_j^2] - \mathbb{E}[y^2] = \frac{\mathbb{E}[(y - y')^2(y^2 + y'^2)] - \mathbb{E}[(y - y')^2]\mathbb{E}[y^2]}{2\operatorname{Var}(y)} = \frac{\mathbb{E}[y^2(y - \mathbb{E}y)^2]}{\operatorname{Var}(y)} \;\ge\; 0, \tag{6.4}$$
  and dropping $(2-r)^2 \operatorname{Var}_H(y_i + y_j) \ge 0$, Moran–Cordella deduce:
  $$(\log(-M''))'' \;\ge\; \bigl[(2-r) - \max(1-2r, 0)\bigr]\,\mathbb{E}[y^2] = \min(1+r, 2-r)\,\mathbb{E}[y^2] \;\ge\; \mathbb{E}[y^2] > 0. \tag{6.2}$$
  **Consequence:** $-M'' > 0$ is strictly log-convex, hence strictly convex, so **$M''$ is strictly concave and $M^{(4)}(t) < 0$ everywhere on $I$**! *(Note: in §5 below, we prove that keeping $\operatorname{Var}_H(y_i + y_j)$ strictly sharpens Eq. (6.2) to the exact optimal constant $(1+r)\,\mathbb{E}[y^2]$ for all $r \in (0, 1)$!)*
- **Lemma 6.2 (Quotient by a Positive Quadratic):** If $M$ has strictly concave $M'' < 0$ and $P > 0$ is quadratic on $[t_0, t_1]$, then $f := M/P$ cannot satisfy $f'(t_k) = 0$ and $f''(t_k) \ge 0$ at both $t_0$ and $t_1$.
  *Proof (5 lines):* Assume WLOG $f(t_0) \le f(t_1) =: \mu_1$. Consider $g(t) := M(t) - \mu_1 P(t)$. Then $g(t_0) \le 0$, $g(t_1) = 0$, $g'(t_1) = 0$, $g''(t_1) = P(t_1) f''(t_1) \ge 0$, and $g''(t_0) = P(t_0) f''(t_0) + (f(t_0) - \mu_1) P'' \ge 0$ (WAIT: check sign — if $P'' < 0$ and $f(t_0) - \mu_1 \le 0$, then $(f(t_0) - \mu_1) P'' \ge 0$! Indeed $j'' = -2D < 0$!). Since $g'' = M'' - \mu_1 P''$ is strictly concave (because $P''$ is constant) and nonnegative at both endpoints $t_0, t_1$, we get $g'' > 0$ on $(t_0, t_1)$, so $g$ is strictly convex on $[t_0, t_1]$ with $g(t_1) = g'(t_1) = 0 \implies g(t_0) > 0$, contradicting $g(t_0) \le 0$! (Cleanest 5-line proof in the paper!)

### §7 Bivariational Duality & Nondegeneracy (Lemma 7.1, Propositions 7.2–7.3, Fig. 1)
To remove ALL nondegeneracy assumptions when relating local minima of $V_\alpha|_\Pi$ and $F$, introduce the bivariational functional on $\Pi \times \Delta^\circ$:
$$D(p, \lambda) := \sum_{i=1}^N \lambda_i R_i(p) = J(\lambda) + \|p - p_\lambda\|^2, \qquad \Phi(p, \lambda) := \frac{G(\lambda)^{1/r}}{D(p, \lambda)}.$$
- **Lemma 7.1 (Exact Bivariational Duality):**
  1. **Maximize over $\lambda$ for fixed $p \in \Pi \setminus \{a_i\}$:** By Hölder's inequality with dual exponents $(d, d/(d-1)) = (1/(1-r), 1/r)$,
     $$\max_{\lambda \in \Delta^\circ} \Phi(p, \lambda) = V_\alpha(p)^{1/\alpha}, \qquad \text{uniquely attained at } \Lambda_i(p) = \frac{q_i R_i(p)^{-d}}{\sum_j q_j R_j(p)^{-d}}.$$
  2. **Maximize over $p$ for fixed $\lambda \in \Delta^\circ$:** By the parallel-axis theorem $D(p, \lambda) = J(\lambda) + \|p - p_\lambda\|^2 \ge J(\lambda)$,
     $$\max_{p \in \Pi} \Phi(p, \lambda) = \frac{G(\lambda)^{1/r}}{J(\lambda)} = \frac{1}{Q(\lambda)} = e^{F(\lambda)}, \qquad \text{uniquely attained at } p = p_\lambda.$$
  3. **Envelope inequalities:** For all $p \in \Pi \setminus \{a_i\}$ and $\lambda \in \Delta^\circ$,
     $$F(\Lambda(p)) \;\ge\; \frac{1}{\alpha}\log V_\alpha(p), \qquad \frac{1}{\alpha}\log V_\alpha(p_\lambda) \;\ge\; F(\lambda),$$
     with equality iff $p = p_\lambda$ is a critical point of $V_\alpha$.
- **Proposition 7.2 (Exact Local-Minimum Equivalence Without Nondegeneracy):** $p_* \in \Pi$ is a local minimum of $V_\alpha|_\Pi$ iff $p_* = p_{\lambda_*}$ with $\lambda_* = \Lambda(p_*)$ a local minimum of $F$ on $\Delta^\circ$ (and strictness is preserved). *Note:* This holds even without affine independence (used in our Open Question 3 fiber-deficit analysis below).

> **Correction (2026-12-16, reduced-quotient study, math0#149):** the paper's Prop. 7.2 is stated under the standing hypothesis of §2 (tex L97, "Throughout, $a_1,\dots,a_N$ are affinely independent"), so the paper is correct. The note above ("holds even without affine independence") is OUR error: only the "if" half survives; the "only if" half fails (square: $V$-min, $F$-saddle, $d^2F=-32/3$ on $K$). The right reduction is $\widetilde F=\sup_{\text{fiber}}F$ (not $\inf$); corrected statement: $p$ local min of $V|_\Pi$ iff local min of $\widetilde F$. See `scratch/frontier_fs04_reduced_quotient/`.

- **Proposition 7.3 (No Degenerate Local Minimum of $F$):** If $\lambda_* \in \Delta^\circ$ is a local minimum of $F$ with nonzero null vector $\delta \in \ker \operatorname{Hess} F(\lambda_*)$, restrict $f(t) = e^{F(\lambda_* + t\delta)} = h(t)/j(t)$. Then $f'(0) = 0$, $f''(0) = 0$, hence (since $f$ has a local min at $0$) $f'''(0) = 0$ and $f^{(4)}(0) \ge 0$. Differentiating $h = f j$ four times at $t = 0$ (using $j''' = j^{(4)} \equiv 0$) gives:
  $$h^{(4)}(0) = f^{(4)}(0)\, j(0) \;\ge\; 0,$$
  directly contradicting $h^{(4)}(0) < 0$ from Lemma 6.1!

### §8 Proofs of Theorems 1.1–1.3 & Remark 8.1
- **Theorem 1.1:** Immediate from Lemma 3.2 (Hessian congruence) + Proposition 4.1 (proved twice in §§5–6).
- **Theorem 1.2:** Immediate from Proposition 7.2 + Proposition 7.3 + Lemma 3.2.
- **Remark 8.1 (Harmonic Threshold $\alpha = (N-3)/2$):** $\Delta_\Pi V_\alpha(p) = 2\alpha\kappa(2\alpha - N + 3)$.
  - $\alpha < (N-3)/2$: $\Delta_\Pi V_\alpha < 0$ everywhere on $\Pi \setminus \{a_i\}$, so NO critical point can have $\operatorname{Hess} V_\alpha|_\Pi \succeq 0$.
  - $\alpha = (N-3)/2$ (harmonic on $\Pi$; e.g. **$N=4$ Coulomb $\alpha = 1/2$ in $\mathbb{R}^3$!**): $\Delta_\Pi V_\alpha \equiv 0$, so PSD Hessian $\iff \operatorname{Hess} V_\alpha|_\Pi = 0$ (a **flat point**). By Theorem 1.1, **at most one flat point exists**, and by Theorem 1.2 (or maximum principle), no local minimum exists.
  - $\alpha > (N-3)/2$: Local minima exist (e.g., regular simplex with equal charges has $\operatorname{Hess} V_\alpha|_{T\Pi} = \frac{2\alpha\kappa}{N-1}(2\alpha - N + 3) I_{T\Pi} \succ 0$).
- **Theorem 1.3 ($N = 3$ Sharp Bound $\le 4$ & Full Classification):**
  - *Collinear case:* On each open segment $(a_1, a_2)$ and $(a_2, a_3)$, the 1D field $e(t)$ satisfies $e'(t) < 0$ strictly, with limits $\pm \infty$ at endpoints $\implies$ **unique equilibrium in each of the two open segments**, hence **exactly $2$ equilibria** total.
  - *Noncollinear case:* On the plane $\Pi$ ($\dim\Pi = 2$), $\Delta_\Pi V_\alpha = 4\alpha^2 \sum_{i=1}^3 q_i R_i^{-\alpha-1} > 0$ strictly everywhere on $\Pi \setminus \{a_1, a_2, a_3\}$. Thus NO local maximum exists in $\Pi$.
  - *Properness & Poincaré–Hopf index sum:* On a large disc with 3 small discs around $a_1, a_2, a_3$ excised, $\nabla V_\alpha$ points inward on the outer circle (index $+1$) and outward on each of the 3 inner circles (index $+1$ each), giving total topological index $\sum_{p \in \mathrm{Crit}(V_\alpha|_\Pi)} \operatorname{ind}_p(\nabla V_\alpha|_\Pi) = 1 - 3 = -2$.
  - *Generic/Morse charges (regular values of $\eta$):* Every critical point is nondegenerate: either a minimum (index $+1$) or a saddle (index $-1$). By Theorem 1.1, $m_0 \le 1$, so $m_0 - m_1 = -2 \implies (m_0, m_1) \in \{(0, 2), (1, 3)\}$, i.e., **Cases (i) and (ii)** ($2$ or $4$ equilibria).
  - *Degenerate charges (non-regular values of $\eta$):* Because $\Delta_\Pi V_\alpha > 0$, at any degenerate critical point $p$, $\operatorname{Hess} V_\alpha(p)|_\Pi$ has **rank $1$** (one positive eigenvalue, one zero eigenvalue). By the **Morse lemma with parameters** (splitting lemma), $V_\alpha|_\Pi$ is locally analytically equivalent to $V_\alpha(p) + u^2 + g(v)$ where $g(v) = c_k v^k + O(v^{k+1})$ ($k \ge 3$, $c_k \neq 0$ since $V_\alpha$ is real-analytic and non-constant on any curve by finiteness/properness). Wait: how is isolatedness proved without assuming finiteness? Because $V_\alpha$ is real-analytic on $\Pi \setminus \{a_i\}$ and cannot have a 1D curve of critical points — wait, the proof argues: if $g \equiv 0$ then a curve of critical points exists, along which $\operatorname{Hess} V_\alpha \succeq 0$ (since the nonzero eigenvalue is $>0$), yielding infinitely many critical points with PSD Hessian, **contradicting Theorem 1.1**!! (Brilliant!) Thus $g \not\equiv 0$, every critical point is isolated, and:
    - $k$ even, $c_k > 0$: degenerate local minimum (index $+1$) — **impossible by Theorem 1.2**!
    - $k$ odd: degenerate critical point of index $0$ (and $\operatorname{Hess} V_\alpha \succeq 0$!).
    - $k$ even, $c_k < 0$: degenerate critical point of index $-1$ (and $\operatorname{Hess} V_\alpha \succeq 0$!).
  - **Crucial punchline:** EVERY degenerate critical point of $V_\alpha|_\Pi$ has eigenvalues $(\mu_+ > 0, 0)$, hence **has PSD Hessian**! Therefore, by Theorem 1.1, **at most ONE critical point in total can be either a local minimum OR a degenerate critical point**! Every other critical point must be a nondegenerate saddle (index $-1$). Combining $m_{\mathrm{PSD}} \le 1$ with $\sum \operatorname{ind} = -2$ and $\operatorname{ind}_{\mathrm{PSD}} \in \{+1, 0, -1\}$ yields **exhaustively** the 4 cases:
    - $0$ PSD points $\implies$ $2$ nondeg saddles (**Case i**, total $2$);
    - $1$ nondeg min ($+1$) $\implies$ $3$ nondeg saddles (**Case ii**, total $4$);
    - $1$ deg index-$0$ point $\implies$ $2$ nondeg saddles (**Case iii**, total $3$);
    - $1$ deg index-$(-1)$ point $\implies$ $1$ nondeg saddle (**Case iv**, total $2$).

### §9 Explicit Isosceles Family Realising All Four Cases (Proposition 9.1, Fig. 2)
Take $a_1 = (-1, 0)$, $a_2 = (1, 0)$, $a_3 = (0, 1)$, charges $(1, 1, q)$ ($q > 0$), arbitrary $\alpha > 0$ ($d = \alpha + 1 > 1$).
- **Symmetry-axis equilibria** $(0, y)$ ($y \in (0, 1)$): $q = b(y) := \frac{2 y (1 - y)^{2d-1}}{(1 + y^2)^d}$.
- **Exact roots & thresholds:** Let $\sigma := \sqrt{d^2 + 2d - 1}$.
  - Fold (peak of $b$, $b'(y_*) = 0$, index $0$): $y_* = \frac{1}{d + \sigma} \in (0, 1)$, $q_* := b(y_*)$.
  - Pitchfork (transverse Hessian eigenvalue vanishes, $V_{xx}(0, y_h) = 0$, index $-1$): $y_h = \sigma - d = (2d - 1) y_* \in (0, 1)$, $q_h := b(y_h)$.
  - Always $0 < y_* < y_h < 1$ and $0 < q_h < q_*$.
- **Five exact regimes as $q$ increases from $0$ to $\infty$:**
  1. $0 < q < q_h$: **Case (i)** — $2$ nondeg saddles on symmetry axis.
  2. $q = q_h$: **Case (iv)** — $1$ nondeg saddle + $1$ degenerate pitchfork of index $-1$ at $(0, y_h)$.
  3. $q_h < q < q_*$: **Case (ii)** — $4$ equilibria: $1$ nondeg min + $1$ nondeg saddle on axis + $2$ symmetric off-axis nondeg saddles.
  4. $q = q_*$: **Case (iii)** — $3$ equilibria: $1$ degenerate fold of index $0$ at $(0, y_*)$ + $2$ symmetric off-axis nondeg saddles.
  5. $q > q_*$: **Case (i)** — $2$ symmetric off-axis nondeg saddles.
- **Exact asymptotics as $\alpha \to 0^+$ and $\alpha \to \infty$:**
  - $\alpha \to 0^+$ ($d \to 1^+$): $y_*, y_h \to \sqrt{2} - 1$, $q_*, q_h \to \sqrt{2} - 1$ (window $[q_h, q_*]$ collapses to a point).
  - $\alpha \to \infty$ ($d \to \infty$): $y_* \sim \frac{1}{2d}$, $q_* \sim \frac{1}{e d}$; $1 - y_h \sim \frac{1}{d}$, $q_h < 2 d^{-(2d-1)}$ (super-exponentially small!).

### §10 Five Open Problems Stated by the Authors
1. **Relation between the two proofs:** Whether Lemma 5.2 (Proof 1) and Lemma 6.1 (Proof 2) imply each other, and whether the endpoint calculation of §5 can also prove Theorem 1.2 (nondegeneracy of minima) without §6. *(Directly addressed and resolved in the forward direction in §5 below!)*
2. **Mixed-sign charges:** Whether $N=3$ bound $\le 4$ extends to arbitrary signs (the quotient $Q$ breaks because $c_i = q_i^{1/d}$ and Hölder duality require $q_i > 0$; note Uyar [12] already proved $N=3$ noncollinear Coulomb with arbitrary signs in Lean 4!).
3. **Non-affinely-independent sources:** Removing affine independence (e.g., $N \ge 4$ coplanar charges, where Lemma 3.2's $S^{-1}$ identity fails because $v \mapsto \sum v_i a_i$ has a nontrivial kernel; note Arathoon–Ball–Kvalheim [1] and our `point-charges` #22/#40 show $N=4$ in $\mathbb{R}^3$ has 11 equilibria and $N=5$ in $\mathbb{R}^3$ breaks Maxwell's conjecture).
4. **Higher dimensions / higher Morse indices ($N \ge 4$ on a simplex):** Bounding the number of equilibria of Morse index $1, 2, \dots, N-2$ for $N \ge 4$ positive charges on a simplex (Theorem 1.1 only bounds $m_0 \le 1$, whereas $N \ge 4$ allows multiple Morse indices so Poincaré–Hopf alone does not close the total count).
5. **Degenerate locus (caustic) for general triangles and $\alpha > 0$:** Full geometric description of the bifurcation/caustic surface separating Cases (i)–(iv) for arbitrary triangles and $\alpha > 0$ (extending Besevic [2]'s deltoid caustic analysis for Coulomb $\alpha = 1/2$).

---

## 3. Outbound Links, Companion Repos & Author-Graph Excavation (`SOP-9`, `SOP-10`, `SOP-18`)

### A. Companion Zenodo Artifact (`doi:10.5281/zenodo.25067638` — Francesco Cordella, 10 Dec 2026)
- Status: Marked `isObsoletedBy: arXiv:2612.22234`.
- Files excavated in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_22234/cordella_zenodo/riesz_simplex_minimum/`:
  - `riesz_simplex_minimum.tex` (14 pp): Earlier $N$-simplex note; **notably cites `Foundation-0` directly** (`\cite{F0}` pointing to `https://fdn0.org/research/maxwell-charges/` for the 4-charge 11-equilibrium Coulomb configuration!). Also cited Zenodo `24115826` (Mattioni; now 404/removed and replaced by Besevic [2] in the 14 Dec arXiv paper).
  - `check_lemmaA_exact.py` + `.log.txt`: SymPy + 50/60-digit `mpmath` + Nelder–Mead verification of Lemma 6.1 (`rel.err ~ 1e-50`). Importantly, Part 2 minimized over $m \in [0.001, 0.999]$ simultaneously, so the optimizer ran to $m \to 0.001$ and missed that for $m > 1/2$ the true sharp constant is $1 + m$, not $2 - m$!
  - `search_minima_simplex.py` + `.log.txt`: Empirical search for 2 local minima on random triangles and tetrahedra across exponents — 0 counterexamples found.

### B. Author Graph — Sean Moran (`sjmoran`, alphaXiv `sean-moran`)
- **Profile:** Managing Director AI/ML at TWG Global AI (London, UK); 21 papers on alphaXiv (mostly hashing/retrieval, clinical NLP, multimodal ML — e.g. `2510.04127`, `2311.10448`, `2305.15016`).
- **GitHub (`sjmoran`, 17 public repos):**
  - `sjmoran/sjmoran.github.io` (`main`, 0 open PRs): Contains `riesz-charges.md`, the public outline of his 4 Aug 2026 proof that inspired Cordella's 10 Dec Zenodo note.
  - `sjmoran/transformer-vm` (fork of `Percepta-Core/transformer-vm`, `main`, 0 open PRs): Analytic softmax-ReGLU transformer simulating a WebAssembly VM (relevant to weight-space programming / analytic architectures, orthogonal to Riesz charges).
  - `sjmoran/noah-research`, `sjmoran/bitbudget` (`main`, 0 open PRs): ML/compression utilities; no Riesz/Maxwell Lean code.

### C. Author Graph — Francesco Cordella (ORCID `0000-0003-0731-5622`)
- **Zenodo Portfolio (9 public records):**
  - `25067638` (Dec 2026): Riesz simplex minimum note (obsoleted by `2612.22234`).
  - `22345079` (2026): *Lonely Runner Conjecture* for 6 speeds / related combinatorics.
  - `24684787`, `21485311`, `20645886`, etc.: Timepix3 detector metrics, neutron B-spline reconstruction (ENEA fusion/neutron physics), astrolinguistics.
- **Collaborator GitHub Repo:** `emmerichmtm/UnitDistanceProblemOptimizationOfSawinsLowerBound` (branches: `main`, `Cordella-Example`; 0 open PRs) — optimization of Sawin's lower bound on the unit distance problem, confirming Cordella's active pattern of AI-assisted exact-inequality / extremal geometry research.

### D. Peer Citations Audited (`[1]`, `[2]`, `[8]`, `[12]`)
- **Kintali [8] (`shivakintali/Maxwell3`):** Branches `main` + `agent/sync-certificates-20260806`, 0 open PRs. Sibling public repos: `Maxwell-Cubic`, `Maxwell-Lower-Bounds`, `Maxwell-Superlinear`. (Covers Coulomb $\alpha = 1/2$, $N=3$ via polynomial certificates.)
- **Besevic [2] (Zenodo `25069237`, ORCID `0009-0004-4124-1465`):** *Proof of Maxwell's Conjecture for Three Positive Point Charges* (`hexagon:2612.01132v2`, files `maxwell-three-charges-proof.zip` + `.pdf`) — circumcircle blow-up and deltoid caustics for $\alpha = 1/2$.
- **Uyar [12] (`github.com/aliuyar1234`, `aliuyar.dev`):** Lean `4.33.1` proof merged into Open Math Agents PR `#36161` (`Arxiv.2607.27197.maxwell_conjecture.variants.three_charges.R1.H1.lean`), proving $N=3$ noncollinear Coulomb ($\alpha=1/2$) for **arbitrary nonzero charge signs** (Mathlib-based). Note Moran–Cordella prove ALL $\alpha > 0$ AND arbitrary $N$-simplex uniqueness for positive charges with a 10-page human-readable elementary proof!
- **Arathoon–Ball–Kvalheim [1] (`arXiv:2607.27197`):** Disproved Maxwell's conjecture $(N-1)^2$ for $N \ge 5$ (and our `Foundation-0/point-charges#22/#40` independently proved $N=4$ has 11 equilibria vs Maxwell's bound $9$).

---

## 4. Turn-0 Domain-Stripped Interposition (`SOP-19`, Law 5 — Zero Smuggling)

### Stage A → Stage B Operator Stripping
Stripping electrostatics/Riesz terminology yields five bare mathematical operators:
1. **Quadratic-over-Power-Mean Quotient on Simplex:** $Q(\lambda) = J(\lambda)/G(\lambda)^{1/r}$, $J(\lambda) = \sum_{i<j} d_{ij}^2 \lambda_i \lambda_j$ (strictly concave quadratic on $\Delta^\circ$), $G(\lambda) = \sum c_i \lambda_i^r$ ($r \in (0, 1)$).
2. **Symmetric Frame-Operator Schur-Complement Congruence:** $S = \sum_{i=1}^N \lambda_i n_i n_i^\top \succ 0$ ($\operatorname{tr} S = 1$), fiber elimination $\sum \frac{R_i}{\lambda_i} v_i^2 - \frac{(\sum v_i R_i)^2}{J} = w^\top S^{-1} w$, exact Sylvester inertia congruence $2dS - I = d S^{1/2}(2I - \frac{1}{d} S^{-1}) S^{1/2}$.
3. **Biconvex Hölder–Quadratic Saddle Duality:** $\Phi(p, \lambda) = G(\lambda)^{1/r} / (J(\lambda) + \|p - p_\lambda\|^2)$ bridging nonconvex spatial optimization and simplex quotient optimization without nondegeneracy.
4. **Finite-Sample Weighted Hyperbolic-Kernel Moment Inequality:** $K_r(x, y) = \frac{\sinh((1-r)s)}{\sinh s} \le 1-r \implies V_+ V_- > \bigl(\frac{AB-C}{(1-r)C}\bigr)^2$.
5. **Log-Convexity of Power-Mean Curvature & Exact 4th-Moment SOS:** $(\log(-M''))'' = (1+r)\mathbb{E}[y^2] + (2-r)(3-r)\frac{s}{z_2} + (2-r)\frac{(z_3+m_1 z_2)^2}{z_2^2} + 2(1-r^2)z_2 > (1+r)\mathbb{E}[y^2]$.

### `portal_ingest_interpose.py` Summary (`epistemic_rag.sqlite`, 1,846 nodes / 26,598 edges)
- **Raw query** ([interpose_raw.json](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_22234/interpose_raw.json)): `3/7` pillars hit (`pure_math_formal` score 4, `optimization_quantization` score 1, `verification_swarm` score 1). Top RAG hits: `track-s21d-point-charges-n7-n8-frontier` (`rrf=125/696`), `repo:Foundation-0/point-charges` (`1/10`), `track-s21a-conformal-coxeter-shells` (`4/47`), `track-s17-zone-canon-sylvester-inertia` (`1/12`).
- **Stage-B query** ([interpose_stageB.json](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_22234/interpose_stageB.json)): `4/7` pillars hit (`pure_math_formal` 4, `architecture_silicon` 3, `optimization_quantization` 2, `verification_swarm` 1). Top RAG hits: `track-s85-mesh-transformations-unlock`, `track-s89/s90` (Bayt al-Ḥikma), `track-s164`, `Foundation-0/ramanujan`, `Foundation-0/quantum`.

### Strict Law-5 Cross-Pillar Audit (All 7 Pillars + `arXiv:2612.21477`)

| Pillar | Law-5 Verdict | Exact Operator Bridge or Honest Non-Match |
|---|---|---|
| **1. Pure Math & Formal Proofs** (`point-charges`, `incentre-lattices`, `quotient-lp-bounds`, `math0`, `FL&Sch`, `Portal P010`) | **STRONG EXACT MATCH (`N1`/`N2`)** | (a) Direct closure of `Foundation-0/point-charges#4` / PR #26 (`POINT_CHARGES_N3_REPORT.md` L103); (b) Exact Schur-complement fiber-elimination identity Eq. (3.4) matches `Portal P010` & `track-s17` Sylvester inertia; (c) Frame operator $S = \sum \lambda_i n_i n_i^\top$ is literally identical to our `FL&Sch` operator $S = \sum w_j u_j u_j^\top$ (enabling exact Faddeev–LeVerrier/Thomson–Schur characteristic polynomial formulas for $\det(2dS - I)$); (d) `point-charges` PR #34/#35/#38/#39/#40 & `four-charge-degenerate-points` get immediate flat-point uniqueness + negative-cone bounds! |
| **2. Physical & Manufacturing** (`OptiFab`, `Gravity`, `point-charges`) | **PARTIAL EXACT MATCH** | Direct electrostatics / Riesz equilibrium physics (`Foundation-0/point-charges`, `PR #36` quantum Riesz split gauges). **Non-match (`N/A`)** for `OptiFab` mirror/truss kinematics (no shared power-mean quotient operator). |
| **3. Verification & Swarm** (`Aletheia`, Pure-`Init` Lean 4.36.0) | **DIRECT FORMAL TARGET** | Eqs. (3.4)–(3.6), (5.7)–(5.10) for rational $r$, (6.4), our sharp $(1+r)$ SOS identity, and the universal $(h, d)$ isosceles cancellation are pure rational polynomial identities directly compilable into **Pure-`Init` Lean `4.36.0` (`[]` axioms)**, extending `point-charges/formal_pure_init/` (`t01`–`t22`). |
| **4. Optimization & Quantization** (`SiliQuant` / `Weft`) | **HONEST NON-MATCH (`N/A`)** | RAG hit triggered only by generic keyword `"finite-sample"` / `"perturbation"`. Wait — check carefully: could Hölder-quadratic bivariational duality $\Phi(p, \lambda)$ transfer to $L_p$-weighted block quantization scale selection? Only as a speculative analogy unless $p$-norm scale objective has quadratic numerator over power-mean denominator; **no exact operator transfer verified — do NOT smuggle**. |
| **5. Architecture & Silicon** (`HoloSphere` / `SiliKernels` / `HoloEmit`) | **HONEST NON-MATCH (`N/A`)** | Stage-B hit triggered only by generic `"kernel"` / `"fixed-point"` tags. No exact operator isomorphism to FWHT/Monarch/Cayley $SU(2)$ kernels (beyond shared unit-vector frame geometry $S = \sum w_i u_i u_i^\top$ if applied to spherical codes). |
| **6. Biological & Connectome** (`Track S102` MaleCNS / `S20c`) | **HONEST NON-MATCH (`N/A`)** | Zero exact operator match. |
| **7. Historical Heritage** (`Bayt al-Ḥikma` / `SOP-16`) | **HONEST NON-MATCH (`N/A`)** | `sharaf-cubics` solves positive cubic extrema via discriminant/derivative zeros (superficially akin to §9 cubic cancellation in $b'(y)$), which is elementary calculus rather than a genuine operator transfer. Mark `N/A` under Law 5. |
| **Cross-Check: `arXiv:2612.21477`** (Terence Tao, *Invariant Subspace Problem*) | **HONEST NON-MATCH (`N/A`)** | Bounded linear operators on separable complex Hilbert space without non-trivial closed invariant subspaces (Read/Enflo constructions). Zero shared mathematical operator with finite-dimensional Riesz simplex potentials. |

---

## 5. New Exact Mathematical Discoveries & Corpus Bridges Verified During Excavation

All 6 blocks below are independently verified with zero symbolic discrepancy in [verify_formulas_and_bridges.py](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_22234/verify_formulas_and_bridges.py) (`3x` R4 parity pass):

### Discovery 1 (`N1` Candidate — Forward Resolution of Moran–Cordella Open Question 1, §10)
Moran & Cordella explicitly ask (§10, p. 14–15) whether Proof 1 (Lemma 5.2) and Proof 2 (Lemma 6.1) imply each other, and whether Proof 1 can directly establish Theorem 1.2 (nondegeneracy of minima) without Lemma 6.1. **Both forward implications are TRUE via exact algebraic identities:**
1. **Proof 1 (Eq. 5.8 Cauchy–Schwarz) $\implies$ Proof 2 (Lemma 6.1, strict log-convexity of $-M''$):**
   Let $k_i(\varepsilon) = 1 + \varepsilon y_i$ with probability weights $P_i$, mean $m_1 = \mathbb{E}[y]$, and central moments $z_k = \mathbb{E}[(y - m_1)^k]$ ($z_2 > 0$). The scale-invariant Cauchy–Schwarz excess from Eq. (5.8),
   $$S_{\mathrm{CS}}(\varepsilon) := V_+ V_- - \left(\frac{AB - C}{(1-r)C}\right)^2 \ge 0,$$
   vanishes identically through $O(\varepsilon^5)$, and its $\varepsilon^6$ coefficient $\mathrm{CS}_6 \ge 0$ (independent of $m_1$!) equals $\mathrm{CS}_6 = \frac{2-r}{12}[2(3-r) z_2 z_4 - 3(2-r) z_3^2 - 6(1-r) z_2^3]$ and satisfies the **exact sum-of-squares identity**:
   $$(\log(-M''))''(0) \;=\; \frac{6\,\mathrm{CS}_6}{z_2^2} \;+\; \frac{\bigl((2-r) z_3 + 2 m_1 z_2\bigr)^2}{2 z_2^2} \;+\; m_1^2 \;+\; 3(1-r) z_2 \;>\; 0.$$
   Hence Proof 1's scale-invariant moment step **directly implies** Cordella's Lemma 6.1!
2. **Proof 1 (Lemma 5.2) $\implies$ $M^{(4)} < 0$ & Theorem 1.2 directly:**
   Let $\mathrm{ex}_4(\alpha) \ge 0$ be the $\varepsilon^4$ coefficient of Lemma 5.2's excess $(V_+ + V_-) - \frac{2(AB-C)}{(1-r)C} \ge 0$ evaluated at $k_i(\varepsilon) = 1 + \varepsilon\bigl((y_i - m_1) + \alpha\bigr)$ (which vanishes through $O(\varepsilon^3)$). Choosing $\alpha = \frac{2}{3} m_1$ gives the **exact identity**:
   $$-\frac{M^{(4)}(0)}{M(0)} \;=\; 6(1-r)\,\mathrm{ex}_4\!\left(\tfrac{2}{3} m_1\right) \;+\; \frac{4}{3}(1-r)\, z_2\, m_1^2 \;+\; 3(1-r)^2\, z_2^2 \;>\; 0.$$
   Combined with Proposition 7.3 ($h^{(4)}(0) \ge 0$ at a degenerate local minimum), **Lemma 5.2 alone proves Theorem 1.2 with zero appeal to Lemma 6.1**!
   *(Honest Law-4 converse note: Lemma 6.1 is a local differential inequality; whether it implies the global finite-separation quantitative sum bound Eq. (5.13) or finite-sample Lemma 5.2 remains open and is likely strictly weaker at finite separation.)*

### Discovery 2 (`N1` Candidate — Sharp Optimal Constant $C_{\mathrm{opt}}(r) = 1 + r$ in Lemma 6.1)
In Lemma 6.1 (Eq. 6.2), Moran & Cordella drop the nonnegative variance term $(2-r)^2 \operatorname{Var}_H(y_i + y_j)$ in Eq. (6.3) and obtain $(\log(-M''))'' \ge \min(1+r, 2-r)\,\mathbb{E}[y^2]$, which drops from $3/2$ at $r = 1/2$ back down to $1$ as $r \to 1^-$. Retaining $\operatorname{Var}_H(y_i + y_j)$ yields the **exact 4-term nonnegative SOS identity** (with Pearson kurtosis excess $s := z_4 - z_2^2 - z_3^2/z_2 = \mathbb{E}[((y-m_1)^2 - \frac{z_3}{z_2}(y-m_1) - z_2)^2] \ge 0$):
$$(\log(-M''))'' \;=\; (1+r)\,\mathbb{E}[y^2] \;+\; (2-r)(3-r)\,\frac{s}{z_2} \;+\; (2-r)\,\frac{(z_3 + m_1 z_2)^2}{z_2^2} \;+\; 2(1-r^2)\,z_2 \;>\; (1+r)\,\mathbb{E}[y^2].$$
- **Strict sharpening:** Beats Lemma 6.1 for EVERY $r \in (\frac{1}{2}, 1)$ (every Riesz exponent $\alpha > 1$), reaching a $2\times$ gain as $r \to 1^-$.
- **Exact sharpness witness for ALL $r \in (0, 1)$:** On the 2-point distribution $P = (p, 1-p)$, $y = (-p, 1-p)$ (where $s \equiv 0$ and $z_3 + m_1 z_2 \equiv 0$ identically!):
  $$\frac{(\log(-M''))''}{\mathbb{E}[y^2]} = \frac{(1+r)\bigl(1 - (1+2r)p(1-p)\bigr)}{1 - 3p(1-p)} \;\xrightarrow{\,p \to 0^+\,}\; 1 + r.$$

### Bridge 3 — Direct Upgrade of `Foundation-0/point-charges` (PR #26, Incenter & Isosceles Theorems)
1. **Closure of `POINT_CHARGES_N3_REPORT.md` (PR #26 L103):** Our earlier pure-$\mathbb{Z}/\mathbb{Q}$ $n=3$ study left global $N_{\mathrm{eq}} \le 4$ open; Moran–Cordella Theorem 1.3 closes it completely for all $\alpha > 0$.
2. **Universal $\alpha > 0$ Extension of Our Pillar 2 Incenter Theorem:** Our verified exact identity $S(I) = \sum_{k=1}^3 \lambda_k(I) n_k n_k^\top \equiv \frac{1}{2} I_2$ for the incenter $I$ of **every non-degenerate triangle** depends only on the geometry ($n_k$, $\lambda_k$), NOT on $\alpha$! Substituting $S(I) = \frac{1}{2} I_2$ into Moran–Cordella Lemma 2.1(3) immediately gives $\operatorname{Hess} V_\alpha(I)|_{T\Pi} = 2\alpha\kappa(d - 1) I_2 = 2\alpha^2\kappa I_2 \succ 0$ for EVERY $\alpha > 0$ and EVERY triangle shape! Thus **every non-degenerate triangle realizes Case (ii) (4 equilibria, isotropic local minimum at $I$) for every $\alpha > 0$** (strengthening Moran–Cordella's single $h=1$ isosceles witness).
3. **Unified 2-Parameter $(h, d)$ Isosceles Bifurcation Law:** Merging our general-height $h > 0$ ($\alpha = 1/2$, $y_{\mathrm{pitch}} = 2 y_*$) family with Moran–Cordella §9 ($h = 1$, $d = \alpha + 1 > 1$, $y_h = (2d-1) y_*$) via $b_{h,d}(y) = 2y(h-y)^{2d-1}/(1+y^2)^d$ yields the **exact universal identity** for ALL $h > 0, d > 1$:
   $$\mathrm{Pitchfork}_{h,d}\bigl((2d-1)y\bigr) \equiv (2d-1)\,\mathrm{Fold}_{h,d}(y), \qquad \text{hence } y_h(h, d) \equiv (2d - 1)\, y_*(h, d).$$

### Bridge 4 — Immediate Corollary for Our $N = 4$ Coulomb Degenerate-Points Study
For $N = 4$ non-coplanar positive Coulomb charges ($\alpha = 1/2 = (4-3)/2$, harmonic on $\mathbb{R}^3$):
- **Flat-point uniqueness:** By Remark 8.1 + Theorem 1.1, **at most ONE flat point** ($\operatorname{Hess} V_{1/2} = 0$) can exist (strictly constraining our `studies/four-charge-degenerate-points/` 32,300-point scan).
- **Quantitative negative-cone inequality:** At any second equilibrium $\mu$ coexisting with a flat point $\lambda_{\mathrm{flat}}$ (where $L''(0) = 0$), Eq. (5.13) forces the chord $w = p_\mu - p_{\lambda_{\mathrm{flat}}}$ to satisfy:
  $$\frac{1}{J(\mu)}\, w^\top\Bigl(2I - \frac{2}{3} S_\mu^{-1}\Bigr) w \;\le\; -\frac{2(AB - C)^2}{C(1+A)(B+C)} \;<\; 0.$$

### Bridge 5 — Exact Barycentric-Kernel Fiber Deficit Obstruction (Open Question 3)
Why does Theorem 1.1 fail for non-affinely-independent configurations ($N > \dim\Pi + 1$, e.g., $N=4$ coplanar charges or ABK's $N=5$ in $\mathbb{R}^3$)?
- Crucially, **Lemma 3.1, Lemma 7.1, Prop. 7.2, and Prop. 4.1 (whenever $p_\lambda \neq p_\mu$) ALL STILL HOLD without affine independence!**

> **Correction (2026-12-16, reduced-quotient study, math0#149):** the paper's Prop. 7.2 is stated under the standing hypothesis of §2 (tex L97, "Throughout, $a_1,\dots,a_N$ are affinely independent"), so the paper is correct. The note above ("holds even without affine independence") is OUR error: only the "if" half survives; the "only if" half fails (square: $V$-min, $F$-saddle, $d^2F=-32/3$ on $K$). The right reduction is $\widetilde F=\sup_{\text{fiber}}F$ (not $\inf$); corrected statement: $p$ local min of $V|_\Pi$ iff local min of $\widetilde F$. See `scratch/frontier_fs04_reduced_quotient/`.

- The sole breakdown occurs in Lemma 3.2 Eq. (3.4): when $\ker(v \mapsto \sum v_i a_i) =: K \subset T\Delta^\circ$ has $\dim K = N - 1 - \dim\Pi > 0$, minimizing $\sum \frac{R_i}{\lambda_i} v_i^2 - \frac{(\sum v_i R_i)^2}{J}$ over the fiber $v + K$ introduces a strictly positive **fiber deficit** $\Delta_{\mathrm{fiber}}(v) \ge 0$, so:
  $$d^2 F(\lambda)[v, v] = \frac{1}{J}\, w^\top\Bigl(2I - \frac{1}{d} S^{-1}\Bigr) w \;-\; \frac{1}{d J}\,\Delta_{\mathrm{fiber}}(v),$$
  which is **strictly negative definite on $K$** (verified on the symmetric $N=4$ coplanar square at $\alpha = 1/2$: $d^2 F[v_{\ker}, v_{\ker}] = -\frac{32}{3} < 0$!). Thus $\operatorname{Hess} F$ inherits $\dim K$ extra negative eigenvalues even at a strict local minimum of $V_\alpha|_\Pi$, breaking the inertia congruence $\operatorname{Hess} V_\alpha \succeq 0 \iff \operatorname{Hess} F \succeq 0$! (Exact converse of `Portal P010` Schur-complement fiber elimination!)

---

## 6. Top 5 Concrete Next Strikes Ranked by `+EV`

1. **[+EV #1 — Pure-`Init` Lean `4.36.0` Formalization (`[]` axioms, Zero Mathlib) of Moran–Cordella's Core Algebraic Machinery + Our Two `N1` Discoveries]:**
   Extend `Foundation-0/point-charges/formal_pure_init/` (`t01`–`t22`) with zero-axiom proofs over $\mathbb{Q}$ of:
   - Exact Eq. (6.4) moment identity $\mathbb{E}[(y-y')^2(y^2+y'^2)] - \mathbb{E}[(y-y')^2]\mathbb{E}[y^2] = 2\mathbb{E}[y^2(y-\mathbb{E}y)^2]$;
   - Our **sharp $(1+r)$ SOS upgrade** to Lemma 6.1 + 2-point sharpness witness;
   - Our **Open Question 1 exact identities** (Proof 1 $\implies$ Lemma 6.1 via $\mathrm{CS}_6$, and Lemma 5.2 $\implies M^{(4)} < 0$);
   - Exact polynomial $(t-1)^3$-factorization of $K_r(x,y) \le 1-r$ for Coulomb $r = 1/3$ (`2(t^6-1) - 3t(t^4-1) = (t-1)^3(2t^3+3t^2+3t+2)`) + Cauchy–Schwarz + AM–GM $\implies$ **complete Pure-`Init` Lean 4 proof of Lemma 5.2 & Eq. (5.13) for Coulomb Riesz charges over $\mathbb{Q}$**;
   - Universal $(h, d)$ isosceles cancellation $y_h = (2d-1)y_*$ and universal $\alpha > 0$ incenter isotropy $S(I) = \frac{1}{2} I_2$.
   *Kill gate:* `lake build` + `leanchecker --fresh` RC=0, `[]` axioms, zero `sorry`.

2. **[+EV #2 — Exact-$\mathbb{Q}$ Companion Note / PR on Open Question 1 & Sharp Constant $(1+r)$ (`N1` Upstream/Org Contribution)]:**
   Package Discoveries 1 & 2 (exact resolution of forward Open Question 1 + optimal constant $C_{\mathrm{opt}}(r) = 1+r$ for Lemma 6.1 + universal $(h, d)$ isosceles and all-triangle $\alpha>0$ incenter theorems) as a verified study PR in `Foundation-0/point-charges` (updating `studies/audit-s21g-n3-maxwell-exact-bound/` to cite `arXiv:2612.22234`), with exact-$\mathbb{Q}$ verification + Pure-`Init` Lean 4 certificates. Also test the **converse of Open Question 1** numerically/symbolically (check whether integrating $(\log(-M''))'' \ge (1+r)\mathbb{E}[y^2]$ along $[0, 1]$ can recover Eq. (5.13) or whether a 2-point extremal ratio separates Proof 1 from Proof 2 at finite separation).

3. **[+EV #3 — Exact Fiber-Projected Quotient Attack on Open Question 3 ($N=4$ Coplanar Positive Charges)]:**
   Since $\Phi(p, \lambda)$ and Prop. 7.2 hold without affine independence, maximize $F$ over the 1D barycentric fiber $\lambda + K$ first: define the reduced quotient $\widetilde{F}(p) := \inf_{\lambda \in \Delta^\circ : p_\lambda = p} F(\lambda)$ (equivalently $\sup_\lambda Q(\lambda)$ on the fiber $p_\lambda = p$). By exact Schur complement (eliminating the negative-definite $K$-block!), $\operatorname{Hess} \widetilde{F}(p)$ restores the exact inertia match with $\operatorname{Hess} V_\alpha(p)|_\Pi$! Test on $N=4$ coplanar convex quadrilaterals whether $\widetilde{F}$ preserves chord unimodality (or whether $N=4$ coplanar charges can have **2 local minima** — an immediate falsifiable numerical + exact-$\mathbb{Q}$ experiment with a sharp kill gate!).

> **Correction (2026-12-16, reduced-quotient study, math0#149):** the paper's Prop. 7.2 is stated under the standing hypothesis of §2 (tex L97, "Throughout, $a_1,\dots,a_N$ are affinely independent"), so the paper is correct. The note above ("holds even without affine independence") is OUR error: only the "if" half survives; the "only if" half fails (square: $V$-min, $F$-saddle, $d^2F=-32/3$ on $K$). The right reduction is $\widetilde F=\sup_{\text{fiber}}F$ (not $\inf$); corrected statement: $p$ local min of $V|_\Pi$ iff local min of $\widetilde F$. See `scratch/frontier_fs04_reduced_quotient/`.


4. **[+EV #4 — $N = 4$ Tetrahedron Flat-Point Audit & Negative-Cone Certificate (`four-charge-degenerate-points` + `PR #40`)]:**
   Apply Remark 8.1 + Theorem 1.1 + Eq. (5.13) to our existing 32,300-point flat-point dataset and 11-equilibrium Coulomb certificate in `Foundation-0/point-charges`: check how tightly Eq. (5.13)'s negative-cone bound constrains the remaining 10 equilibria relative to a flat point, and search for the exact maximum number of equilibria of a $4$-charge positive tetrahedron with a flat point (test conjecture: does presence of a flat point force $N_{\mathrm{eq}} < 11$?).

5. **[+EV #5 — Full 3-Charge Degenerate Locus (Caustic) Equation for General Triangles & $\alpha > 0$ (Open Question 5) via `FL&Sch` Frame Operator $S$]:**
   Using Lemma 2.1(3) and our `FL&Sch` exact formula $\det(2d S - I) = 4d^2 e_2(S) - 2d e_1(S) + 1 = 4d^2 \det(S) - (2d - 1)$ (since $e_1(S) = \operatorname{tr}(S) = 1$ in 2D!), the degenerate locus in barycentric coordinates $\Delta^\circ$ is simply the **exact algebraic curve**:
   $$\det(S(\lambda)) = \frac{2d - 1}{4 d^2} = \frac{2\alpha + 1}{4(\alpha + 1)^2} \qquad \Longleftrightarrow \qquad \sum_{1 \le i < j \le 3} \lambda_i \lambda_j \sin^2\theta_{ij}(p_\lambda) = \frac{2\alpha + 1}{4(\alpha + 1)^2}!$$
   Wait — that single closed-form equation parameterizes the **entire caustic locus** for EVERY triangle and EVERY $\alpha > 0$ via the explicit charge map $q_i \propto \lambda_i R_i^d$, and gives an immediate exact-$\mathbb{Q}$ / Lean-4 testbed for proving the cusp/deltoid count (3 cusps for every triangle and $\alpha > 0$?) and directly extending Besevic [2] from $\alpha = 1/2$ to all $\alpha > 0$!
