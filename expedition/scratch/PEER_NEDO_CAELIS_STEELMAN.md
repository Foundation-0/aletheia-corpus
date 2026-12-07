# Steelman Review Request: `Caelis-NeDO` $SO(3)$-Equivariant SPD Preconditioner & Pure-`Init` Lean `4.36.0` Proof Plan

Please review and adversarially steelman the following operator design and Pure-`Init` Lean `4.36.0` proof architecture for **`EXP-NEDO-CAELIS-SO3-EQ-PRECOND`** (combining NeDO's shared-$r_k$ secant invariance + 1-hop graph smoothing with Caelis $SO(3)$ spherical-frame & 3-body Cayley triangle invariant gating).

## 1. Proposed Clean-Room Operator (`CaelisSO3Preconditioner`)
Given a 3D elastodynamic / funicular mesh $G = (V, E, T)$ with vertex positions $X \in \mathbb{R}^{N \times 3}$, pin mask $\mathcal{P} \subset V$, connected components $\{C_c\}$ on free vertices, positive vertex inertia $m_i > 0$, edge unit vectors $u_{ij} = (x_j - x_i) / \|x_j - x_i\|_2 \in \mathbb{S}^2$:
1. **3-Body `Caelis` Cayley Triangle Invariants:** For triangles/wedges $(u_1, u_2, u_3) \in (\mathbb{S}^2)^3$,
   $$g_{ab} = \langle u_a, u_b \rangle, \quad p_{123} = g_{12} g_{23} g_{31}, \quad \det G_{123} = 1 + 2 p_{123} - g_{12}^2 - g_{23}^2 - g_{31}^2 \ge 0.$$
   For each edge $(i, j) \in E$, define strictly positive $SO(3)$-invariant axial/transverse weights $\alpha_{ij}, \beta_{ij} \ge 0$ modulated by the incident triangle invariants $(\det G_{ijk}, g_{ab})$ (so $\alpha_{ij}(RX) = \alpha_{ij}(X)$, $\beta_{ij}(RX) = \beta_{ij}(X)$ identically).
2. **Exact $SO(3)$-Equivariant 1-Hop SPD Block Operator:**
   - Edge PSD $3 \times 3$ block: $B_{ij}(X) = \alpha_{ij} u_{ij} u_{ij}^T + \beta_{ij} (I_3 - u_{ij} u_{ij}^T) \succeq 0$.
   - Vertex $3 \times 3$ SPD diagonal block: $D_i(X) = m_i I_3 + \sum_{j \in \mathcal{N}(i)} B_{ij}(X) \succ 0$ (for free $i \notin \mathcal{P}$; pinned rows/cols zeroed by free-mask projection $P_{\mathrm{free}}$).
   - Symmetric 1-hop off-diagonal coupling: $(A_{\mathrm{eq}})_{ij} = B_{ij}(X)$ for free edges $(i,j) \in E$.
   - **1-Hop Symmetric Neumann Preconditioner:** for $\omega \in [0, 1]$,
     $$M_{\mathrm{1hop}}(X) = D(X)^{-1} \bigl(D(X) + \omega A_{\mathrm{eq}}(X)\bigr) D(X)^{-1} = D^{-1} + \omega D^{-1} A_{\mathrm{eq}} D^{-1}.$$
   - **Edge Sum-of-Squares SPD Proof:** For any $w = D^{-1} u$:
     $$w^T (D + \omega A_{\mathrm{eq}}) w = \sum_i m_i \|w_i\|^2 + \sum_{(i,j)\in E} \Bigl[(1-\omega)(w_i^T B_{ij} w_i + w_j^T B_{ij} w_j) + \omega (w_i + w_j)^T B_{ij} (w_i + w_j)\Bigr] > 0$$
     whenever $u \neq 0$ (on free vertices) and $\omega \in [0, 1]$!
3. **Per-Component Shared-$r_k$ Secant Calibration (Closing `NEDO-C4` + Exact $10^{12}\times$ Homogeneity):**
   For each connected component $C_c$, divide BOTH $g_c^{(k)}$ and $g_c^{(k-1)}$ by the same $r_{k,c} = \mathrm{RMS}_{\text{free}, c}(g_c^{(k)})$. Calibrate positive scalar $\sigma_c = \frac{\langle \hat{s}_c, \Delta \hat{g}_c \rangle}{\langle \Delta \hat{g}_c, M_c \Delta \hat{g}_c \rangle} \cdot \frac{s_{\mathrm{scale}, c}}{r_{k,c}}$ so $\sigma_c M_c g_c^{(k)}$ is 0-homogeneous under $(H_c, b_c) \mapsto (\alpha H_c, \alpha b_c)$, exact $SO(3)$-equivariant, strictly SPD ($\sigma_c > 0$), and has `0.0` cross-component leakage under a $10^4\times$ spike on another component.
4. **Radial `Caelis` Soft-Clip (Nonlinear Mode) & Damped/Pinned Elastodynamics (`NEDO-C2/C3/C5/C6`):**
   $\sigma_{\mathrm{rad}}(v) = c \tanh(\|v\|/c) \frac{v}{\|v\|}$ ($\sigma_{\mathrm{rad}}(0)=0$), exponential damping $e^{-\gamma \Delta t} v$, exact pin constraint preservation $x_i = x_i^{\mathrm{pin}}$, and deterministic fixed-point (`int64` `2^32`) component norm reduction (`DetReduce`).

## 2. Specific Adversarial Questions (Please Be Concise & Concrete, <= 60 lines)
1. **Spectral / Conditioning Pitfalls:** When does $M_{\mathrm{1hop}} = D^{-1}(D + \omega A_{\mathrm{eq}}) D^{-1}$ fail to beat Jacobi or unpreconditioned CG? Specifically, check:
   - Near-singular / rank-1 axial trusses ($k^\perp \approx 0$ vs $k^\perp > 0$) where $H$ has stiff axial + soft bending modes;
   - Choosing $\omega \in (0, 1]$ (e.g., $\omega = 0.85$ vs $\omega = 1.0$) and how $D_i = m_i I_3 + \sum_j B_{ij}$ interacts with pinned edges (pinned neighbor $j \in \mathcal{P}$ contributes $B_{ij}$ to $D_i$ ONLY, NOT to off-diagonal $A_{\mathrm{eq}}$ — verify this STILL keeps $D + \omega A_{\mathrm{eq}} \succ 0$!).
   - What matched-null control best tests whether the 1-hop graph + Cayley geometry actually helps vs shuffled topology?
2. **Exact Algebraic Lean `4.36.0` Formulation (Pure-`Init`, `0` Mathlib, `[]` Axioms):**
   To prove ALL FOUR properties over $\mathbb{Z}$ (cleared denominators, zero `Real`/axioms) cleanly without `sorry`/`propext`/`Quot.sound`:
   - Scaled integer orthogonal $3\times 3$ matrices ($R^T R = s^2 I_3$, e.g. Euler–Rodrigues integer quaternions $q = (a,b,c,d) \in \mathbb{Z}^4$ with $s = a^2+b^2+c^2+d^2$!): check that $R(q)^T R(q) = s^2 I_3$ and $\det R(q) = s^3$ holds for ALL $a,b,c,d \in \mathbb{Z}$, giving an infinite parametric family covering dense $SO(3)$ with exact polynomial algebra!
   - Check our exact quadratic-form equivariance identity $(R u)^T M(R X) (R u) = s^k \cdot u^T M(X) u$ and SPD strict positivity $u^T (D + \omega A_{\mathrm{eq}}) u > 0$ via the edge-sum-of-squares formula!
   - Point out any hidden algebraic sign/scaling subtlety in the integer-cleared formulation (e.g. for $B_{ij} = \alpha u_{ij} u_{ij}^T + \beta (\|u_{ij}\|^2 I_3 - u_{ij} u_{ij}^T)$ when $u_{ij}$ is unnormalized integer vector, $\|R u_{ij}\|^2 = s^2 \|u_{ij}\|^2$, so every term scales uniformly by $s^2$!).
3. **Any Subtle Flaws:** Flag any subtle flaw in the secant homogeneity formula, pin-edge handling, or Cayley triangle gating before we implement.
