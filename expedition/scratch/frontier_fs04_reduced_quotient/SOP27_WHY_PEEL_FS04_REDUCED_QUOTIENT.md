# SOP-27 why-peel · FS-04 · reduced quotient $\widetilde F$ and exact Sylvester inertia match

Builds on 4M Shot B (`../corpus_recursion_4m/REPORT_4M_CORPUS_RECURSION.md` §Shot B). Public package:
[math0#149](https://github.com/Foundation-0/math0/pull/149), `studies/reduced-quotient-inertia-equivalence/`
(full proofs in `pkg/THEOREMS_AND_PEEL.md`). Verifier `verify_fs04_reduced_quotient.py` (byte-identical to the
shipped `verify_reduced_quotient.py`), cert `FS04_REDUCED_QUOTIENT_CERT.json`
SHA-256 `fff84e5ebaf95b6d0ba16ee2bcf543ed9656080d199682147a3c81a721950289`, 116,821 exact checks, 2,164 equilibria.

Notation: paper's $d=\alpha+1$; span dimension $m$; fiber dimension $k=N-1-m$ (the brief's "$N-d-1$").

## Step 1 · Prop. 7.2 diagnosis (Law 4, exact citations from disk)

| Source | Location | Content | Verdict |
|---|---|---|---|
| `portal_2612_22234/src/Moran_Cordella_Riesz_simplex_arXiv.tex` | L97, §2 opening | "Throughout, $a_1,\dots,a_N\in\R^n$ are affinely independent, $\Pi$ is their affine span, of dimension $N-1$" | standing hypothesis |
| same | L417–427, Prop. 7.2 (`prop:minmin`) | "$p$ is a local minimum of $V_\alpha|_\Pi$ if and only if $\lambda$ is a local minimum of $F$ … No nondegeneracy is assumed." Proof inverts $\Lambda$ by IFT on $T\Pi$ | **correct** under L97 |
| same | L558, §10 | "for sources that are not affinely independent … minima of the potential no longer correspond to maxima of a function on a simplex" | paper flags the limitation itself |
| `alphaxiv_fulltext.txt` | L217, L2129, L2994 | same three passages in the rendered v1 (14 Dec 2026) | transcription agrees |
| `FULL_PAPER_DOSSIER.md` | L129, L281 | "This holds even without affine independence"; "Prop. 7.2 … ALL STILL HOLD without affine independence" | **OUR error** (only the "if" half survives) |
| `FULL_PAPER_DOSSIER.md` | L303 | $\widetilde F:=\inf_{\text{fiber}}F$ | **OUR error** (wrong sign; must be sup) |
| `SOP27_WHY_PEEL_RIESZ_SIMPLEX.md` | L50 (L0), L54 (L4) | "$\widetilde F_{\sup}(p)=\frac1\alpha\log V_\alpha(p)$", "attained at … $\Lambda(p)$" | **OUR error** (true only at equilibria) |
| `REPORT_4M_CORPUS_RECURSION.md` | L320 | `F~ = inf_{lambda: p_lambda = p} F` | **OUR error** (sign) |

Correction blockquotes were appended under each of the five private lines (no hashes depend on them).
**Upstream erratum: NONE** (the paper is right). `THIRD_PARTY_PRS=0`.

Prior shipped work (`math0#134/#138/#145`):

| PR | State | Reliance on unqualified Prop. 7.2 | Status |
|---|---|---|---|
| #134 | merged | none: `OPENQ3_Q5_REPORT.md:26` states "Equivalence of minima between F and the physical potential therefore does not extend to affinely dependent sites"; README L49 takes the sup; `verify_riesz_simplex_unlocks.py:248–302` `Hsup = (2|w|^2 - w^T S^-1 w/d)/J` is exactly Theorem 2(3), and its `D_fib` is the Theorem 2(2) residual | **INTACT** |
| #138 | merged | docs / credit only | **INTACT** |
| #145 | open | works on $V$ directly (Krawczyk boxes, Hessian blocks); no quotient | **INTACT** |

## Step 2 · Kill gate and the general theorem

**Kill gate (4M):** "any $N=4$ convex quadrilateral whose exact $\operatorname{Hess}\widetilde F$ has two negative eigenvalues while $\operatorname{Hess}V$ is PD." **NOT triggered, and cannot be**: Theorem 2(4) gives $\operatorname{In}\operatorname{Hess}\widetilde F=\operatorname{In}\operatorname{Hess}V|_\Pi$ always. Exact: 336 grid equilibria on the scalene quadrilateral and 336 on the square (4 exponents), plus degenerate witnesses.

Sign check requested by the brief: $F$ is **maximised** on the fiber (projectively strictly concave). $V$ is **not** $\pm\widetilde F$ or a monotone transform: $\widetilde F(x)=\max_{K_x}\log\Phi(x,\cdot)\le\max_{\Delta^\circ}\log\Phi(x,\cdot)=\alpha^{-1}\log V_\alpha(x)$, strict off equilibria, touching at equilibria with second-order gap $\frac1{dJ}S^{-1}(2dS-I)^2\succeq0$. Orientation: minima of $V$ ↔ minima of $\widetilde F$ (same direction as the paper's $F=-\log Q$).

Proved (all $N\ge2$, all $m$, all $\alpha>0$, degenerate included):

1. **Theorem 1.** Unique, nondegenerate fiber maximiser; $\widetilde F$ real-analytic on the open hull minus sites; $d^2F|_K=-\frac1{dJ}\sum\frac{R_i}{\lambda_i}(v_i-\lambda_i\tau)^2<0$.
2. **Theorem 2.** Bijection of critical points $V|_\Pi\leftrightarrow\widetilde F\leftrightarrow F$; split $d^2F[v,v]=\operatorname{Hess}\widetilde F[w,w]-\frac1{dJ}\sum\frac{R_i}{\lambda_i}(u_i-u_i^*)^2$; $\operatorname{Hess}\widetilde F=\frac1J(2I-S^{-1}/d)$; $\operatorname{In}(d^2F|_{T_\Delta})=(n_+,n_-+k,n_0)$; gap identity.
3. **Theorem 3 (corrected Prop. 7.2).** $p$ local min of $V|_\Pi$ ⇔ local min of $\widetilde F$ (strictness preserved), via $\Theta(y)=p_{\Lambda(y)}$, $D\Theta(p)=2dS$. For $k\ge1$, $\lambda$ is a saddle of Morse index $n_-+k\ge k$. The unqualified statement holds iff $k=0$ or no local min; fails for every $N\ge m+2$, $\alpha>(m-2)/2$.

Square witness: $d^2F[(1,-1,1,-1)]=-16/d=-32/3$ at $\alpha=1/2$; $\operatorname{Hess}V=2I$ at $\kappa=4$; $\operatorname{Hess}\widetilde F=\tfrac43I$; inertias $(2,1,0)$ vs $(2,0,0)$.
Degenerate witness (new): quadrilateral $(0,0),(5,0),(4,3),(1,4)$, $\lambda=(1/3,1/12,1/3,1/4)$, $\alpha=1/2$: $S$ has eigenvalue $1/3=1/(2d)$; $\operatorname{In}V=\operatorname{In}\widetilde F=(1,0,1)$, $\operatorname{In}F=(1,1,1)$.

## Step 3 · Why-peel L0 → L5

| Level | Why? | Answer | Tag |
|---|---|---|---|
| L0 | What was seen? | Square: $V$-min with $F$-saddle, $-32/3$ vs $2$ | N1 (4M Shot B) |
| L1 | Why a saddle? | $J$ affine and $G$ strictly concave on fibers ⇒ $F=\frac1r\log G\circ\pi_x$ projectively strictly concave ⇒ $k$ negative directions at every critical point | N1 local |
| L2 | Why does max-reduction repair it? | Eliminate the negative-definite $K$-block. Schur complement = fiber max, and by Gauss–Markov ($\min\{u^TWu:Bu=w\}=w^T(BW^{-1}B^T)^{-1}w$, $W=\operatorname{diag}(R_i/\lambda_i)$, $BW^{-1}B^T=S$) it equals $\frac1J(2I-S^{-1}/d)$ | N0 vs #134 (u* formula already at `OPENQ3_Q5_REPORT.md:26`); N1 as a theorem with residual |
| L3 | Why the physical inertia? | Haynsworth $\operatorname{In}M=\operatorname{In}M_{KK}+\operatorname{In}(M/M_{KK})$, then Sylvester via $2dS-I=dS^{1/2}(2I-S^{-1}/d)S^{1/2}$ | N0 technique |
| L4 | Why do minima match without nondegeneracy? | Two envelopes of one Hölder pairing $\Phi$ (fiber-restricted vs unrestricted) touching at equilibria; $D\Theta=2dS$ invertible for any site rank | N1 |
| L5 | Bedrock | Strict concavity of power sums; second-order envelope theorem; Haynsworth inertia additivity; Gauss–Markov least-norm identity | **BEDROCK** |

`BEDROCK_MARKER: YES`.

**Law 5 Stage A → B (Schur pillar C1+C2+C8, `KC1-B1` in `SUBQ_4M_BUNDLE_DEC15.md:2081`).** Stage A: strip charges, exponent and geometry down to (i) a symmetric form $M=d^2F$ on $T_\Delta$, (ii) a subspace $K$ on which $M$ is definite, (iii) a weighted least-norm problem $\min u^TWu$ s.t. $Bu=w$. Stage B: $\operatorname{In}(M)=\operatorname{In}(M_{KK})+\operatorname{In}(M/M_{KK})$ and $M/M_{KK}$ = Gauss–Markov form. Transfer verdict to the Kirchhoff/Thomson DtN $\Lambda_2=L_{BB}-L_{BI}L_{II}^{-1}L_{IB}$: **STRUCTURAL ISOMORPHISM at the linear-algebra level** ($-d^2F$ with $K$ as interior nodes; $S^{-1}$ as effective resistance of conductances $\lambda_i/R_i$ along $a_i-p$). No physical equivalence claimed. Negative control: the paper's own $k=0$ case (triangle) has nothing to eliminate; the verifier shows $\operatorname{In}F=\operatorname{In}V$ there (220 cases).

## Step 3 · Neighbour excavation U-1..U-5

| Lens | Result | Evidence |
|---|---|---|
| U-1 dimension | shift is $k=N-1-m$ for every $m$; on a line every equilibrium is a min on the line and an $F$-saddle of index $N-2$ | sweep: $m=1$ ($k=1,2$), $m=2$ ($k=1,2,3,5$), $m=3$ ($k=1,2$) |
| U-2 dual / minimax | $\widetilde F$ = fiber-restricted Hölder envelope, $\alpha^{-1}\log V$ = unrestricted; ordered, touching at equilibria; exact gap $\frac1{dJ}S^{-1}(2dS-I)^2$, kernel = $\ker\operatorname{Hess}V$ (sharpens Lemma 3.2 even for $k=0$) | gap identity checked on all 2,164 cases; float check: strict gap off $p$ |
| U-3 vanishing charge | $\lambda_4=\varepsilon\to0$ at fixed $p$: $\varepsilon\,d^2F|_K\to-R_4/(dJ)$ (fiber curvature $\to-\infty$) while $\operatorname{Hess}\widetilde F\to$ triangle's at rate $O(\varepsilon)$; full inertia jumps, reduced inertia does not. The 4M risk "$\widetilde F$ may fail $C^2$ at collisions" is void on the open hull minus sites (real-analytic) | `vanishing_charge` section, $\varepsilon=10^{-1}..10^{-6}$ |
| U-4 cross-pillar Schur | Haynsworth + Gauss–Markov = Thomson/DtN elimination (above) | Schur and $\Psi$-Schur $=S^{-1}$ checked on all cases |
| U-5 minimal counterexamples | $N=m+2$ suffices for each $m$: 3 collinear points, the square, 5 sites in $\mathbb R^3$ (certified $S=\operatorname{diag}(5/13,5/13,3/13)$, min iff $\alpha>7/6$; Theorem 3(3) all $\alpha>1/2$). All $N\ge m+2$, $\alpha>(m-2)/2$ by perturbing a regular simplex; vacuous for $\alpha\le(m-2)/2$ (trace $2d-m\le0$, harmonic at equality) | `minimal_family` incl. octagon $k=5$ |

## Verification

- `3x -I` byte-identical (`-I -B`, `-I -O -B`, `-I -B -W error`), cert `fff84e5e…0289`, scratch cert == shipped cert.
- Internal mutation section: 6/6 wrong claims rejected. Source mutants (`mutants/`, see `MUTATIONS.txt`): 7/7 FAIL.
- 0 bare asserts, 0 pycache, 0 host paths in the verifier.

## Novelty accounting (Law 4)

No literature search beyond the paper and our own record; no priority claim. N0: the qualitative sup-reduction with physical inertia (#134 README L49) and the $u^*$ minimiser (#134 `OPENQ3_Q5_REPORT.md:26`). N1 relative to the paper and our record: exact residual split as a theorem, the gap identity, the corrected Prop. 7.2 with $D\Theta=2dS$, the exact characterisation of when the unqualified statement holds, the all-$N$ failure family, strict $\widetilde F<\alpha^{-1}\log V$ off equilibria, and the rational degenerate Coulomb witness. `LAKE_BUILDS=0`.
