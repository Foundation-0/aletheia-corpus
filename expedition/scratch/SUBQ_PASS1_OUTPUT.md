# Combined Pass 1 Candidates (3 Full-Window SubQ Savant Sweeps: 2.5M default + 1.88M #low + 1.88M default)

## Sweep 1A (2.5M tokens — A1..A5, B1..B6, C1..C2)

# Pass 1 — Global Holistic Sweep

> **Conventions.** `path:L<n>` is the exact 1-based line in the named corpus file. Text in backticks is verbatim from the corpus unless prefixed `[derived]`, which marks an identity I recompute here from the quoted numbers. No tools were used; all anchors are in the eight attached chunks.

---

## Category A — `Law 2b` Retroactive Rescues

### A1. `S132-OBS-1` binary-reject rollback → exact $SO(d)$ geodesic retraction

1. **Failure Anchor.** `expedition/cartography/frontier_portals.md:L2835` (`Track S132`, `H18d=FALSIFIED`, `61/61` mutate, `f1b069d7`): "`S132-OBS-1` (binary reject without $SO(d)$ geodesic retraction rolled back `R6_triage` at `KL = 0.00535..0.00686 > 0.005` & `df=2` `p_Holm = 0.060`)".
2. **Later Curing Operator Anchor.** `expedition/cartography/frontier_portals.md:L2865` (`Track S132b`, `PREREG-S132-AMENDMENT2` `0f56dd3e`, `CONFIRMED 3/3 Gates PASS`, `61/61` mutate, `#3613`): "exact $SO(d)$ geodesic retraction $\gamma \in \{1, 1/2, 1/4\}$ cured `S132-OBS-1` (`4/4` rescues at $\gamma=0.5$), beating `Arm A` on `5/5` seeds (`60.31% vs 57.34%`, `+2.97 pp`, `+18.80 pp` vs base `p_Holm = 1.739e-5`) at `77.70×` lower prose KL (`0.004171 vs 0.324084 nats`, `p_Holm = 0.000806`)".
3. **Bare-Form Cure Proof.** Let $\mathcal{M}\subset\mathbb{R}^d$ be a $C^2$ constraint manifold, $P_\top=I-P_\perp$ the tangent projector, and $v$ the proposed update. Binary accept/reject is the discontinuous projection $\Pi_{\mathcal M}(v)\in\{0,v\}$; it leaves an $O(1)$ normal component. The geodesic retraction is $\operatorname{Retr}_\gamma(v)=x+\gamma P_\top v+O(\gamma^2\|v\|^2)$, so
$$\|P_\perp\operatorname{Retr}_\gamma(v)\|^2=(1-\gamma)^2\|P_\perp v\|^2+O(\gamma^3).$$
In the quadratic (KL/regret) regime the penalty ratio between $\gamma$ and the binary arm is exactly $(1-\gamma)^2$ per retraction: $\gamma=1/2\Rightarrow 1/4$. Hypothesis alignment: $\mathcal M$ smooth, $v$ decomposed in $T_x\mathcal M\oplus N_x\mathcal M$. Residual gap: the $O(\gamma^3)$ term and the fact that the measured compound ratio `77.70` lies strictly between $4^3=64$ and $4^4=256$ (`[derived]` $64<777/10<256$), i.e. $3<k_{\mathrm{eff}}=\log_4(77.70)<4$ effective retractions.
4. **Exact-$\mathbb{Q}$ Stage-1 Kill Gate.** `4/4` rescues at $\gamma=1/2$; `5/5` paired seed wins; exact ratio `[derived]` $0.324084/0.004171=77.70>1$. Kill if $\gamma=1/2$ fails to beat both $\gamma\in\{1/4,1\}$ and the binary arm on $\ge 4/5$ seeds, or if the KL ratio is $\le 1$.

### A2. Rank-1 EGGROLL ES `KILL_FALSIFIED` → subspace-locked LoRA-ES `7/7` win and `1.5B` promotion

1. **Failure Anchor.** `expedition/cartography/frontier_portals.md:L3384` (`Track S175b`, `KG-E2 = KILL_FALSIFIED`; `KG-E1 = KILL_FALSIFIED`: "`0.8077` vs `A0_Base` `0.7882`, `2/7` seeds, CI `[-0.0281, -0.0104]`"; WT2 drift `+0.2942`, `7/7`, `p=0.015625`).
2. **Later Curing Operator Anchor.** `expedition/cartography/frontier_portals.md:L3385` (`Track S175c`, `KG-L1 = PASS`, "First zero-backprop strict victory over `A0_Base` on `A_16`": `L2_LoRA_ES_Laminar` `12/24L`, `d=270,336`, `+2.06 MiB` beats `A0_Base` `0.7882` on `7/7` seeds at `0.7665`, `+0.0218` nats, `p=0.015625`, CI `[+0.0146,+0.0289]`, WT2 `+0.0610\le0.15`); `expedition/cartography/frontier_portals.md:L3444` (`Track S175d` `1.5B` `PROMOTE_TO_STAGE2 2/2`).
3. **Bare-Form Cure Proof.** For a quadratic $f(\theta)=f^*+\tfrac12(\theta-\theta^*)^\top H(\theta-\theta^*)$ and ES covariance $\sigma^2 C$, the per-sample signal is $\sigma^2\operatorname{tr}(HC)$ and the estimator variance scales with $\sigma^4\operatorname{tr}(C H C H)$. Rank-1 $C=uv^\top$ has $\operatorname{tr}C=1$ but $\operatorname{rank}C=1$: every draw probes one direction, and if $u\perp\operatorname{eig}_+(H)$ the signal is $0$. Restricting to a subspace $V$ ($\dim V=k$) and sampling isotropically in $V$ gives $C=P_V/k$ and captured curvature $\operatorname{tr}(P_V H P_V)$ with variance $\propto\operatorname{tr}((P_V H P_V)^2)/k$. The LoRA subspace is the data-driven task tangent space, so $P_V H P_V$ retains the task curvature while the orthogonal nuisance variance (WT2 drift) is annihilated: the exact complement of the `S175b` failure. Residual gap: eigenvalues of $H$ outside $V$ are lost, which is exactly the `S175e` GSM8K regression.
4. **Exact-$\mathbb{Z}/\mathbb{Q}$ Kill Gate.** `[derived]` exact two-sided paired sign test on `7/7` wins: $2\cdot(1/2)^7=1/64=0.015625$ (matches verbatim). Kill at $\le5/7$ wins: $[derived]$ $2(1+7)/128=1/8=0.125$. Plus $\Delta$NLL $=+0.0218>0$ and WT2 drift $+0.0610\le0.15$.

### A3. Pairwise `E1` wall `0.6104` → 3-body `Caelis` lift `0.9500`

1. **Failure Anchor.** `expedition/studies/continuum-silisphere-v1/STAGE1_REPORT.md:L17` (`KG-CS-2=False`, `T2` OOD min task `0.6104`, param ratio `1.1606x`) and `L61`: "it reflects a genuine **2-layer pairwise relational-attention expressivity limit on 3-way associativity** ... a concrete Stage-2 target for 3-way/simplicial `SiliSphere` relational blocks."
2. **Later Curing Operator Anchor.** `expedition/studies/caelis-v1/README.md:L11` (`E1` OOD **`0.9500`** mean `(0.9250/0.9500/0.9750)`, `0.000000` orbit drift) and `L5` ("three relational triangle stages ... breaking that 1-WL pairwise expressivity wall", `174,999` parameters). Exact certificate: `org/Foundation-0/continuum/studies/caelis-v1/lean/CaelisCayleyTriangle.lean:L1970-L1982`.
3. **Bare-Form Cure Proof.** A 2-layer pairwise-attention aggregate is a function of 1-WL color refinement. On the 16-triple magma incidence graph, associativity is a 4-node constraint $(t_1,t_2,t_3,t_4)$ with middle-operand chord $R(t_1)=L(t_3)$. The unchorded 2-hop contraction omits that chord and fires **`192` false violations already on $\mathbb{Z}_4$** (an associative magma). The 3-body Cayley–Menger lift adds $\det G_{ijk}=\|u_i\wedge u_j\wedge u_k\|^2$, which *is* the missing chord. Hypothesis alignment: 16-triple incidence graph, order-4 magma. Residual gap: 3-body only, not general $k$-body.
4. **Exact-$\mathbb{Z}/\mathbb{Q}$ Kill Gate.** `[derived]` exact gain $0.9500-0.6104=0.3396$ (matches the README's `+0.3396`). Lemma witness: `z4Magma` associative vs `nonAssocQuasigroup4` non-associative with identical pairwise degree `4` on all `16×9` channels and identical self-match histogram `(1,3,3,3,6)`; triangle match `64` vs `32`, gap `32`. Kill if gap $\le0$ or `E1 < 0.80` (prereg floor).

### A4. Hopf fiber-product `-2.708 dB` `FALSIFIED` → native quaternionic $S^3$ `CONFIRMED -11.5% BPB`

1. **Failure Anchor.** `expedition/cartography/frontier_portals.md:L2202`: "`H6b_part1` (`EQ(S^2) × S^1` `-2.708 dB` vs. direct `EQ(S^3)` despite `>=99.9998%` `U(1)` fiber equivariance across `1.10B` 4-blocks) ... honest `FALSIFIED`".
2. **Later Curing Operator Anchor.** `expedition/cartography/frontier_portals.md:L2201`: "`H6c` Native Hopf-Fiber / quaternionic `SU(2)`-Coupled `S^3` Residual Micro-LM Pilot: `CONFIRMED` (Criterion A)! At exact `10,818,432`-parameter parity ... both Hopf seeds beat both flat seeds (`2.6612` & `2.6197` vs. `2.9348` & `3.0295` val BPB — mean `-0.342 BPB` / `-11.5%`), and even 3-bit PTQ Hopf (`2.681`/`2.645`) beats FP32 flat (`2.935`/`3.030`)".
3. **Bare-Form Cure Proof.** $S^3\cong S^2\rtimes S^1$ is a nontrivial bundle, not a group product: $ds^2=d\theta^2+\sin^2\theta\,d\phi^2+(d\psi+\cos\theta\,d\phi)^2$. Independent quantization of product coordinates sets the connection $\cos\theta\,d\phi$ to zero, changing the metric by the cross term $2\cos\theta\,d\psi\,d\phi$; the distortion is bounded below by $(\cos\theta)^2$, independent of codebook resolution (which is why `99.9998%` fiber equivariance still loses `2.708 dB`). Left multiplication by a unit quaternion is an exact isometry of the round $S^3$: $\|q x\|=\|q\|\|x\|=\|x\|$, and the Hopf fiber rotates coherently with the base, so the quantization error stays isotropic. Residual gap: the PTQ KL criterion failed honestly (`0.0135` vs `0.0063` nats).
4. **Exact-$\mathbb{Z}/\mathbb{Q}$ Kill Gate.** `[derived]` $\tfrac12(2.6612+2.6197)=2.64045<2.98215=\tfrac12(2.9348+3.0295)$, difference $-0.3417$ (verbatim `-0.342`), relative `[derived]` $0.3417/2.98215=11.46\%$ (verbatim `-11.5%`). Kill if any flat seed beats any Hopf seed on both seeds, or parameter parity $\ne10,818,432$.

### A5. Opposite-sign `E8`/`A16` hadamard anomaly → exact $\mathbb{Q}$-orthogonal codeword alignment

1. **Failure Anchor.** `expedition/cartography/frontier_portals.md:L1089-L1091` (`Portal 64`, `Track S49b`, `672.4M` real weights, matched MSE `\le1.51e-6 dB`): "`H_8` Helps `E_8` While `H_16` Hurts `A_16`" — `E8_axis 0.076987\to E8_H8 0.071621 (-7.0%)`, whereas `A16_axis 0.065173` degrades under `H_16` to `0.079847 (+22.5% WORSE)`; `Qwen2.5-0.5B`: `0.058117\to0.054841 (-5.6%)` vs `A16_axis 0.052525\to0.057614 (+9.7%)`.
2. **Later Curing Operator Anchor.** `expedition/cartography/frontier_portals.md:L1135-L1140` (`Portal 67`, `Track S59`, `E8VsA16HadamardLaw.lean`, `12` pure-`Init` theorems): "Rational vs. Irrational Orthogonal Split: $H_8^\top H_8=8I_8$ ($8$ non-square $\implies Q_8=H_8/\sqrt8\notin O_8(\mathbb Q)$) ... whereas $H_{16}^\top H_{16}=16I_{16}$ ($16=4^2\implies Q_{16}=\tfrac14H_{16}\in O_{16}(\mathbb Q)$ is exact rational)."
3. **Bare-Form Cure Proof.** For a lattice $\Lambda$ with Voronoi fundamental domain and a rational orthogonal $Q=A/\sqrt{k}$, the axis deficit is $\rho_{\mathrm{axis}}=\|v_{\min}\|^2/\|2e_0\|^2$ for the shortest $Q\Lambda$ vector. If $k$ is not a square, $Q\notin O_d(\mathbb Q)$ and the exact codebook degree is irrational. If $k$ is a square, $Q\in O_d(\mathbb Q)$ and the shortest vector maps to an integer combination. $A_{16}=C_{\mathrm{Ham}(16)}+2\mathbb Z^{16}$ contains every $H_{16}$ row (zero syndrome), so $H_{16}/4$ coarsens the shortest axis from $2e_0$ ($\|v\|^2=4$) to $4e_0$ ($\|v\|^2=16$): `[derived]` $\rho_{\mathrm{axis}}=16/4=4$. In $E_8$, $H_8/\sqrt8$ is irrational and the rows are shortest roots ($\|v\|^2=2$) against $2e_0$ ($4$): `[derived]` $\rho_{\mathrm{axis}}=2/4=1/2$. Hence the exact opposite-sign ratio `[derived]` $4/(1/2)=8$. Residual gap: `Block-H4` preserves $\rho_{\mathrm{axis}}=1$ yet is **not** an $A_{16}$ automorphism (cross-block codeword $e_0+e_4+e_8+e_{12}$ maps to half-integers).
4. **Exact-$\mathbb{Z}/\mathbb{Q}$ Kill Gate.** Simultaneous zero-MSE-gap witness $W=[\tfrac32 e_0,\tfrac38\mathbf 1_{16}]$, $H=\mathrm{diag}(10,1^{15})$, MSE $=5/2$ in both arms, while `A16_axis` $77/32<$ `A16_BlockH2` $<$ `A16_H16` $293/32$ with exact `[derived]` midpoint $(77+293)/64=185/32$; the trace-zero perturbation $\Delta\Sigma=2e_0e_0^\top-\tfrac18\mathbf 1\mathbf 1^\top$ has `[derived]` $\operatorname{tr}\Delta\Sigma=2-2=0$. Kill if the sign contrast is not $8\times$ or the trace-zero flip fails.

---

## Category B — Cross-Track Exact-Operator Isomorphisms

### B1. LeanPDE Weinstein–Aronszajn determinant ⟺ Thomson–Schur DtN ⟺ `PC-WSC` block elimination

1. **Bare operators.** $A$: $\operatorname{In}\begin{pmatrix}A&B\\B^*&D\end{pmatrix}=\operatorname{In}(A)+\operatorname{In}(D-B^*A^{-1}B)$ (`expedition/cartography/RECOVERY_AND_CONVERGENCE_MAP.md:L147`). $B$: $I_m+\ell R_0E=(I_m-\ell R_0\ell^\dagger)(I_m+\ell\Phi)$, $E:=L^\star\Phi-\ell^\dagger$, $d(\mu):=\det(I_m-\ell R_\mu\ell^\dagger)$ (`expedition/scratch/PORTALS_DEC08_BATCHA_REPORT.md:L33`). $C$: $\Lambda_2=L_{BB}-L_{BI}L_{II}^{-1}L_{IB}$ (`expedition/cartography/RECOVERY_AND_CONVERGENCE_MAP.md:L150`).
2. **Exact structural map.** Identify the block matrix $\begin{pmatrix}R_\mu^{-1}&\ell^\dagger\\\ell&I_m\end{pmatrix}$: eliminating the first block gives the Schur complement $I_m-\ell R_\mu\ell^\dagger=d(\mu)$. The identity $I+\ell R_0E=(I-\ell R_0\ell^\dagger)(I+\ell\Phi)$ is the multiplicative factorization of two such Schur complements through the homotopy $A_0+sE\ell$. Thomson–Schur is the same elimination on the graph Laplacian with $A=L_{II}$, $B=L_{IB}$, $D=L_{BB}$; the determinant of a bordered Gram matrix is $\det A\cdot\det S$.
3. **Concrete unchanged transfer witness.** With $L^\star=\mathrm{diag}(-1,2,3)$, $\ell=\begin{pmatrix}2&0&0\\0&1&0\end{pmatrix}$, $A_0=3I_3$, $R_0=\tfrac13I_3$, $\Phi=\begin{pmatrix}-1&0\\0&0\\0&0\end{pmatrix}$: `[derived]` $\ell R_0\ell^\dagger=\tfrac13\mathrm{diag}(4,1)$, so $d(0)=\det\mathrm{diag}(-1/3,2/3)=-2/9$; $\det(I_2+\ell\Phi)=\det\mathrm{diag}(-1,1)=-1$; product $2/9>0$; and $\ell R_0E=\tfrac13\mathrm{diag}(-2,-1)$ gives $\det(I+\ell R_0E)=\det\mathrm{diag}(1/3,2/3)=2/9$ identically.
4. **Falsifier & Law-5 obstruction.** The criterion is one-sided: rank $0$ ($\ell=0$) gives $d\equiv1$ and no root even when $\det(I+\ell\Phi)=1>0$. The homotopy argument needs strict coercivity $A_\mu\ge a\|h\|^2$ along $A_0+sE\ell$; if the segment crosses a non-coercive point the determinant sign change no longer forces $\lambda\in(-c_F,0)$. Pure-`Init` Lean also cannot import Mathlib `v4.36.0` (the study's own firewall).

### B2. Ark log-space barycenter monoid ⟺ Bregman $e$-geodesic Pythagoras ⟺ Sinkhorn diagonal gauge

1. **Bare operators.** $A$: $\operatorname{merge}(x,a)=(\operatorname{softmax}(a)^\top x,\ \operatorname{logsumexp}(a))$ (`expedition/cartography/frontier_portals.md:L5004`). $B$: $D_F(p\|q_{\mathrm{adapt}})=D_F(p\|q^*)+D_F(q^*\|q_{\mathrm{adapt}})$ with $\Phi^\top(p-q^*)=0$ (`expedition/cartography/frontier_portals.md:L174-L175`). $C$: Sinkhorn projection onto the Birkhoff polytope via row/column scaling (`expedition/cartography/frontier_portals.md:L3702-L3703`).
2. **Exact structural map.** Put $w=e^a\in\Delta$. Then $A(x,w)=\sum_iw_ix_i$ with mass $\log\sum w$. This is the barycentric map of the probability simplex, and $\log$-mass is additive because logsumexp is associative. $B$: the same barycenter is the $I$-projection of $w$ onto the log-linear family, and the Pythagorean identity is the two-point KL decomposition at the moment-matching condition. $C$: scaling $K'=D_rKD_c$ is exactly a reparametrization of a positive measure by the diagonal group, the same gauge the monoid quotients.
3. **Concrete unchanged transfer witness.** Chunks $(x,w)=(0,1),(1,3),(2,4)$: `[derived]` order 1: $((0\cdot1+1\cdot3)/4=3/4,\,4)$ then $((3/4)\cdot4+2\cdot4)/8=11/8$, mass $8$; order 2: $((1\cdot3+2\cdot4)/7=11/7,\,7)$ then $(0\cdot1+(11/7)\cdot7)/8=11/8$, mass $8$. Equal exactly. Bregman cone witness `[derived]` $37/3+1276=3865/3$.
4. **Falsifier & Law-5 obstruction.** If the second component is dropped and the value is treated as a fixed-mass probability, merge is not associative: `[derived]` $((0,\tfrac12),(1,\tfrac12))\to\tfrac12$, then with $(2,\tfrac12)\to\tfrac54$, versus $(1,2)\to\tfrac32$ then with $0\to\tfrac34$; $\tfrac54\ne\tfrac34$. Also FP32 mass overflows at $\exp(88)$ and underflows at $0.99^{10^4}\approx10^{-44}$ unless log-space is kept, and Bregman Pythagoras is global only on $e$-geodesics: on a curved cone at finite step the Fisher–Rao ratio is a local tangent law (`39601/26569` vs `81`).

### B3. `CW(120r,100)` ⟺ `Had.16.3` ⟺ `H_256 × bent4`: one rational-orthogonal family

1. **Bare operators.** $A$: $Q_{\Lambda,D}(W)=t\,\mathrm{CVP}_\Lambda(WD/t)D^{-1}$, and for `CW(120r,100)`, $Q=\tfrac{1}{10}W\in O_{120r}(\mathbb Q)$ (`expedition/scratch/DEC08_GSI_LEAN_AUDIT.md:L54`; `expedition/scratch/PORTAL_SCOUT_DEC08_REPORT.md:L9`). $B$: $Q_{16}=\tfrac14H_{16}\in O_{16}(\mathbb Q)$ (`expedition/cartography/frontier_portals.md:L1136`). $C$: byte injection $e(b)_d=\tfrac1{16}(-1)^{\operatorname{popc}(b\,\&\,d)}$, $H_{256}^2=256I$ (`expedition/cartography/frontier_portals.md:L2362`).
2. **Exact structural map.** Each is $Q=A/\sqrt{k}$ with $A$ integer and $k$ a perfect square ($100=10^2$, $16=4^2$, $256=16^2$), so $Q^\top Q=(1/k)A^\top A=I$ exactly. The invariant is the row weight $k$ and the one-hot peak $\max_{ij}Q_{ij}^2=1/k$: $1/100$, $1/16$, $1/16$. The map is $A\mapsto A/\sqrt k$, preserving sign patterns and Gram matrices up to the exact scalar.
3. **Concrete unchanged transfer witness.** $W W^\top=100I$ so $QQ^\top=I$; verified for $r=2,3,32,128$ with `0` off-diagonal shifts over `10,000` pairs (`expedition/scratch/DEC08_GSI_LEAN_AUDIT.md:L53`). $H_{16}^\top H_{16}=16I$ so $(H/4)^\top(H/4)=I$. Byte injection: row norm$^2=256\cdot(1/256)=1$, and character sums give $256\delta_{b_1b_2}$.
4. **Falsifier & Law-5 obstruction.** Non-square $k$ leaves $Q$ irrational ($H_8/\sqrt8\notin O_8(\mathbb Q)$), so exact rational arithmetic cannot represent it. The operational cost is not isomorphic: `CW` needs `100` signed adds/element vs `FWHT-128`'s `7` → `[derived]` $100/7=14.2857\times$ more ops, while flattening improves only `[derived]` $256/100=2.56\times$. Also `CW` wins only on native `120r` widths (`240/360/480/960/1920/3840`), not after zero-padding.

### B4. Two-sided bilinear Kronecker risk ⟺ `FisherEdit` row Woodbury ⟺ `PC-WSC` Wishart ridge

1. **Bare operators.** $A$: bilinear risk $\operatorname{tr}(L_{\mathrm{ws}}\Delta W\,G_{\mathrm{benign}}\,\Delta W^\top)$ (`expedition/studies/gw-pcwsc-cocycle-v1/FINDINGS.md:L8`). $B$: $\delta_i=e_iK_1^\top(G+\lambda D_i)^{-1}$ after exposing $P_\tau\approx I$ (`expedition/cartography/frontier_portals.md:L3744`). $C$: $H_a=H+aI$ (`expedition/cartography/crystals/kaizen-core.md:L6`; `expedition/cartography/RECOVERY_AND_CONVERGENCE_MAP.md:L6`-equivalent in `crystals/coordinator_crystal.md:L6`).
2. **Exact structural map.** All three are the same generalized quadratic form $\mathcal R(\Delta W)=\operatorname{tr}(A\,\Delta W\,G\,\Delta W^\top)+\lambda\operatorname{tr}(D\,\Delta W\,\Delta W^\top)$ with closed-form minimizer $\Delta W^\star$ solving $A\Delta W G+\lambda D\Delta W=MK$. $A=L_{\mathrm{ws}}$ (left workspace frame), $G=G_{\mathrm{benign}}$ (right metric), $D$ diagonal Fisher, and `PC-WSC` is the quantization-noise instance with $G=G_{\mathrm{dual}}$. Whitening $W_{\mathrm{white}}$ diagonalizes $G$, mapping it to isotropic $O(d)$ Procrustes; `FisherEdit` is the row-separable specialization $A=K_1K_1^\top$.
3. **Concrete unchanged transfer witness.** `[derived]` 2×2 exact: $A=\mathrm{diag}(1,2)$, $\Delta W=I_2$, $G=\mathrm{diag}(3,1)$ ⇒ $\operatorname{tr}(A^2\Delta WG\Delta W^\top)=1\cdot3+4\cdot1=7$; direct columns $h_1=(\sqrt3,0),h_2=(0,1)$ give $\|A h_1\|^2=3$, $\|Ah_2\|^2=4$, sum $7$. Corpus corroboration: two-sided top-1 `0.5813` vs right-only `0.1188` = `[derived]` $0.5813/0.1156=5.0285$ (verbatim `5.03×`), recall@3 `[derived]` $0.7250/0.2469=2.936$ (verbatim `2.94×`).
4. **Falsifier & Law-5 obstruction.** Right-only weighting fails whenever the nuisance space carries dominant variance and $[A,G]\ne0$: the cross term is not annihilated and `top1` stays at RTN (`0.1188` vs `0.1156`). For indefinite $G$ (Krein) no SPD whitening exists: $\det(W^\top J W)=-(\det W)^2\ne1$ (`expedition/studies/braid-sw-plato/STAGE1_REPORT.md:L58-L63`; `expedition/cartography/frontier_portals.md:L524` region). Finite precision can also flip the sign at 1 ULP in the trace.

### B5. Stepanov Hasse–Schmidt in char $p$ ⟺ Mozart $\Delta^p$ Frobenius ⟺ $\mathbb F_2[x]$ perfect polynomials

1. **Bare operators.** $A$: Hasse–Schmidt hyperderivative $D^{(m)}(x^{pj})=0$ over $\mathbb F_p$ for $1\le m<p$, but $D^{(m)}(x^{pj})=\binom{pj}{m}x^{pj-m}\ne0$ in char $0$ (`expedition/scratch/PORTAL_STEPANOV_GRH_DEC08_REPORT.md:L77`, `L128`). $B$: finite difference $\Delta^p\equiv S^p-I\pmod p$ (`expedition/cartography/frontier_portals.md:L743`). $C$: Frobenius in $\mathbb F_2[x]$, $(x+1)^{2^n}=x^{2^n}+1$, giving $\sigma(x^{2^n-1})=(x+1)^{2^n-1}$ (`expedition/cartography/frontier_portals.md:L762-L764`).
2. **Exact structural map.** Let $S$ be the shift and $\Delta=S-I$. In characteristic $p$, Frobenius gives $(S-I)^p=S^p-I^p=S^p-I$. The same binomial coefficient governs $D^{(m)}(x^N)=\binom Nm x^{N-m}$: for $N=pj$ written in base $p$, Lucas' theorem forces $\binom{pj}{m}\equiv0$ for $1\le m<p$. The perfect polynomial proof is the same identity with $p=2$: $(x+1)^{2^n}=x^{2^n}+1$. The map sends a sequence/polynomial to its shift operator.
3. **Concrete unchanged transfer witness.** Mozart `K.550` over $\mathbb Z_{12}$: $\Delta^1\bmod3=[2,0,1,2,0,1,2,0,2]$, $\Delta^2\bmod3=[1,1,1,1,1,1,1,2]$, $\Delta^3\bmod3=[0,0,0,0,0,0,1]$ (`expedition/cartography/frontier_portals.md:L744`); `[derived]` the successive differences check exactly. Stepanov over $\mathbb F_{73}$: `420/420` hyperderivatives, $|\mathrm{S_{QR}}|\le56<73$, while the char-0 control collapses from nullity `1` ($\mathbb F_7$) to full rank `9/9` ($\mathbb Q$). Perfect polynomials $n=1..5$: degrees `2,6,14,30,62`.
4. **Falsifier & Law-5 obstruction.** Over $\mathbb Q$, $D^{(1)}(x^7)=7\ne0$, so the carry-free non-vanishing argument has no char-0 analogue. In $\mathbb F_2[x]$ the integer carry $1+1=2\ne0$ breaks the two-line odd-perfect-number proof (a single Euler prime $q\equiv1\bmod4$ gives $\Phi_2(q)=q+1\equiv2\bmod4$) (`expedition/cartography/frontier_portals.md:L766`). $\Delta^p\equiv S^p-I$ requires prime $p$; for composite moduli binomial coefficients need not vanish.

### B6. Hankel rank floor ⟺ Marchenko–Pastur LoRA capacity ⟺ thin-rowspace Procrustes ceiling

1. **Bare operators.** $A$: Hankel lower bound from mod-$P$ character counts / Vandermonde independence, $P\le d$; nonergodic additivity $P=4\oplus P=8\Rightarrow d\ge12$ (`expedition/track-s261-transverse-interpretability/arm4_gl_gauge_theory/README.md:L11`). $B$: $C(r)\approx\frac{1}{2\ln2}\mathbb E\sum_{i\le r}\sigma_i(Z)^2$, closed form $C(r(\varphi))=\frac{mn}{2\ln2}\frac{\varphi-\sin\varphi\cos\varphi}{\pi}$ (`expedition/cartography/frontier_portals.md:L1411-L1415`). $C$: thin-rowspace Procrustes self-map ceiling $0.4361$ for $n_{tr}=58$, $d=960$ (`expedition/studies/braid-sw-plato/STAGE1_REPORT.md:L69`).
2. **Exact structural map.** All three count the effective rank of a $d\times d$ covariance against a low-rank budget: $A$ says a predictive state with $P$ distinct modes needs $d\ge P$; $B$ gives the bits a rank-$r$ adapter can carry; $C$ is the fraction of variance a rank-$r$ row space captures. The common quotient is $r\mapsto\dim\{X:\operatorname{rank}X\le r\}=r(m+n-r)$ and the capacity per parameter. $A$ is a *lower* bound on the required $r$, $B$ an *upper* bound on the bits, $C$ the measurable ceiling.
3. **Concrete unchanged transfer witness.** `[derived]` for $m=512,n=1024$: $(\sqrt m+\sqrt n)^2=(16\sqrt2+32)^2=1536+1024\sqrt2$; capacity per parameter at $r=1$ is $\frac{1536+1024\sqrt2}{2\ln2\cdot1536}=\frac{3+2\sqrt2}{6\ln2}=1.4014$ bpp (corpus: `1.40` bpp). Full rank with the same convention $r(m+n)$: $1/(3\ln2)=0.4809$ (corpus: `0.48`). Exact ratio `[derived]` $\frac{3+2\sqrt2}{2}=3/2+\sqrt2=2.9142$. A rank-starved adapter with $r=8<12$ cannot represent the $P=4\oplus P=8$ state (from $A$).
4. **Falsifier & Law-5 obstruction.** MP is asymptotic ($m,n\to\infty$, fixed $\gamma$); at $512\times1024$ finite-size deviation is `0.4%`. For $r$ near $\min(m,n)$ the low-rank linearization fails, and for heavy-tailed weights (kurtosis `405-684×` in `gpt-oss-20b`) the Gaussian MP spectrum does not apply at all. Capacity is a bit budget, not generalization: the conservation law is Forgetting/Learning $\approx1.00$.

---

## Category C — Dropped / Shadowed PI Threads

### C1. `HWI-340.1` `Qwen -> Gemma` gauge transform

1. **Origin & shadowing.** `expedition/cartography/PI_IDEAS_LEDGER.md:L74`: `[ZERO-PUBLIC-TRACE]` "`Qwen -> Gemma` ... as an explicit mathematical transformation ... **Lost at summary (`turns 344–346`), saved only!**"; shadowed by later `PC-WSC`/Plato work in `expedition/cartography/crystals/coordinator_crystal.md:L6`.
2. **What changed.** `expedition/studies/platonic-wsp-interp/STAGE1_REPORT.md:L12-L15`: cross-family `google/gemma-4-E2B-it <-> Qwen/Qwen3.5-9B` base $R^2=0.832391$, `M2S` causal shift `+0.016205` $R^2$ / `+0.009261` cos-centroid, shared top-16 enrichment `12.34x` (Gemma-4) / `11.40x` (Qwen3.5); plus the `PC-WSC#5` sandwich-post-norm boundary (`Qwen3.5-9B` Wishart `a=0.15` vs `Gemma-4-E4B` static `C2`), already exact in `expedition/cartography/frontier_portals.md:L2728-L2731` region. Cost collapsed because the whitened-Procrustes machinery and the `0`-shared-code exact-$\mathbb Q$ oracle now exist.
3. **Pure-$\mathbb Q$ `EV/cost` & unlock spec.** `EV/cost` (derived this weave, format `p·G/C`): $p=17/20$ (the cross-family probe passes base alignment + causal lift + concentration but honestly misses sub-claim `2b` on Gemma-4), $G=3/2$ ($R^2$ lift over the `0.4625` isotropic baseline: `[derived]` $0.8324/0.4625=1.80$, capped at $3/2$), $C=1/2$ (one CPU pair-probe) ⇒ $EV/cost=(17/20)(3/2)/(1/2)=51/20=2.55$. `U-2`/`U-4` unlock: Stage-1 gate = cross-family held-out facts with base $R^2\ge0.80$, causal $\Delta W^\star>0$ on unseen facts, `Had163` retention $\ge90\%$; kill condition = whitened Procrustes $\Delta W^\star\le$ shuffled-vocab null or top-16 enrichment $\le1.0$.

### C2. `HWI-204.1` latent non-language reasoning core

1. **Origin & shadowing.** `expedition/cartography/PI_IDEAS_LEDGER.md:L64`: `[ZERO-PUBLIC-TRACE]` "Model that thinks exclusively in an efficient non-language latent code with external codec ... **Saved only (`0` public trace)!** ... `ALIVE (RESCUE)`"; shadowed by the language-model-heavy `LPI-05`/`LPI-09` threads.
2. **What changed.** `expedition/studies/caelis-v1/README.md:L11-L18`: `Caelis` ships `174,999` params, `E1=0.9500`, `E2=1.0000`, `E3=1.0000`, mean OOD `0.9833`, orbit drift `8.34e-7`, `177/177 []` Lean; `expedition/studies/caelis-continuum-inversion-v1/FINDINGS.md:L5-L8` adds the $O(Nd^2)$ continuum operator (`2,505,262×` speedup) and the chiral $O(d)$ Jaocbian with exact `SO(4)` invariance; live `epistemic_rag.sqlite` interposition in `expedition/cartography/RECOVERY_AND_CONVERGENCE_MAP.md` Cycle-3 (`caelis_interpose`), and the Dec-08 `P545

---

## Sweep 1B (1.88M tokens #low — A6..A9, C2..C4, D1..D6)

## Part 1 — NEW, UNEXECUTED `Law 2b` Retroactive Rescues (`A6..A9`)

**A6. `HWI-330.1` (zero-backprop LoRA-ES over quantized bases)**
1. **Still-Parked Failure Anchor:** `expedition/cartography/PI_IDEAS_LEDGER.md:L71` (`HWI-330.1`, `PARTIAL`) — “Reconcile `S179`/`S217` positive gains with `S227`'s shuffled-label baseline in one honest report”.
2. **Later Cross-Track Curing Operator Anchor:** `expedition/cartography/UNLOCK_FRONTIER.md:L323` (`Track S227` → `Track S231`) — “Label-free `WT2` `ZO-BOLT` (`LF_WT2_NLL`) cures `68%` of `K=2 -> K=1` `WT2` perplexity gap (`25.680 -> 25.337`)”, followed by “`2.38%` ARC-Easy transfer (`75.04% +/- 0.07%` vs `K2 75.00%`, `p=0.453`)”. The complementary `S217` readout result is at `UNLOCK_FRONTIER.md:L261` (“`LQ+L_ans` (`Arm 4`) = `66.15%`”).
3. **Bare-Form Cure Proof:** strip “LoRA/ES/LLM”. Let `g_W(z)` be a label-free scalar observable and `g_T(z)` the task functional. The label-free optimum satisfies `∇g_W(z*)=0`, so
   `Δg_T ≈ ⟨∇g_T, ∇g_W⟩ / ‖∇g_W‖² · Δg_W`.
   Measured: `Δg_W = 25.680 − 25.337 = 0.343` nats, `Δg_T = 0.38 pp`, hence slope `≈ 0.011 pp/nat`. The residual is exactly the component of `∇g_T` in `ker(∇g_W)`: adding the task-aligned readout `R_QA` (`SUP_L_ANS`) gives `+1.75 pp` at `p=0.0081`. Thus the “shuffled-label baseline” and the positive `S217/S179` gains are not contradictory; they measure two different functionals.
4. **Exact-$\mathbb{Z}/\mathbb{Q}$ Stage-1 Kill Gate:** witness `Δg_W = 343/1000`, `Δg_T = 19/5000` (`0.38 pp`). Kill the label-free proxy if `Δg_T ≤ 0`, or if the paired sign-flip/McNemar null gives `p ≥ 1/20`; observed `p=0.453` at `n=200` rollout pairs, so the proxy is retained only as a diagnostic, never as a task certificate.

**A7. `HWI-608.3`/`609.1` (third-derivative jerk principle)**
1. **Still-Parked Failure Anchor:** `PI_IDEAS_LEDGER.md:L92` (`HWI-608.3`, `ALIVE`) — “`t617` numbers flagged unverified in `02_PI:149`”.
2. **Later Cross-Track Curing Operator Anchor:** `expedition/verification/AUDIT_LOG.md:L8874` (`Universal-Jerk-Probe #6300`) — “`M1a PreNorm Depth-Jerk` **`PASS 5/5`** `-8.9%` Base, beats `Vel`/`Acc` `5/5`, `28.9×` act-`C²`” and “`M2` dissipative **`AdamW_JerkBrake` `PASS 5/5`** `2A +51.8%` finalR”. The exact-$\mathbb{Q}$ companion is `AUDIT_LOG.md:L8882` (`D3-PRINCIPLE-CAVE-RESULTS`) — “`D3_κ₃` `#1` both splits `55.8/56.3` vs `D2 53.9/55.7` & `D4 44.5/48.2`”.
3. **Bare-Form Cure Proof:** for a polynomial `p(t)=at²+bt+c`,
   `Δ³p(t) = p(t+3) − 3p(t+2) + 3p(t+1) − p(t) = 0`,
   while `Δ³(t³) = 6`. Its Nyquist power gain is
   `|widehat{Δ³}(ω)|² = (2 sin(ω/2))⁶ = 64 sin⁶(ω/2)`,
   so `ω=π` is suppressed `64×` and `ω→0` scales as `ω⁶`. Residual gap: the filter is blind to every locally quadratic valley and to noise at `SNR = 0.28` (`σ=0.01`), where raw `Δ³θ` scored blind `AUROC 0.135–0.245`.
4. **Exact-$\mathbb{Z}/\mathbb{Q}$ Stage-1 Kill Gate:** on `p(t)=t²+2t+3` the exact witness must be `Δ³p = 0`; any nonzero residual is an implementation defect. Kill the raw detector if `AUROC ≤ 1/2` under the matched `σ=1/100` null (observed `0.135–0.245`), retaining `AdamW-JerkBrake` only where its final-regret ratio is `> 1` on `5/5` seeds.

**A8. `SILIQUANT-DEC08-AUDIT` Gate 2 (`PR #143` ball-arm witnesses)**
1. **Still-Parked Failure Anchor:** `expedition/scratch/SILIQUANT_DEC08_AUDIT.md:L13` (`PR #143`, `[HIGH-INV]`) — “**`[HIGH-INV]` Missing `other_tensors_that_differ` & `file_sha256` on all `12/24` ball-arm rows (`run.py:1396-1430`)**”.
2. **Later Cross-Track Curing Operator Anchor:** `expedition/scratch/FINDINGS_SILIQUANT_EXEC_DEC08.md:L12` (`PR #144`) — “ball-arm `other_tensors_that_differ` + `file_sha256` (`write_copy` & `--stream-arms`)”, with `FINDINGS_SILIQUANT_EXEC_DEC08.md:L11` recording “`7/7` CI GREEN”.
3. **Bare-Form Cure Proof:** a certificate is a pair `(claim, witness)`. The verifier’s accept predicate is `A(r) = schema_ok(r) ∧ hash_ok(r) ∧ tensors_ok(r)`. When `file_sha256 ∉ r`, the quantified check `hash_ok(r) = ∀ x ∈ ∅, φ(x)` is `True` vacuously, so `A(r)` collapses to `schema_ok` and `12/24` rows pass with no weight binding. The cure makes `hash_ok` total:
   `hash_ok(r) ≡ (len(r["file_sha256"])=64 ∧ r["file_sha256"] ∈ [0-9a-f]⁶⁴ ∧ r["other_tensors_that_differ"] = [])`.
   Residual gap: the live 27B weights are still not re-run in CPU CI; `#144` binds the schema and the runtime, not the Metal OOM wall.
4. **Exact-$\mathbb{Z}/\mathbb{Q}$ Stage-1 Kill Gate:** witness `n=24`, before `#{r : file_sha256 ∉ r} = 12`, after `0`. Kill the PR if any row has `file_sha256` absent, non-hex, length `≠64`, or `other_tensors_that_differ ≠ []`; additionally reject a forged `"0"*64` digest by requiring the recomputed `sha256(weights) ≠ 0`.

**A9. `HWI-628.1` (cross-linguistic token grouping)**
1. **Still-Parked Failure Anchor:** `PI_IDEAS_LEDGER.md:L95` (`HWI-628.1`, `ALIVE`) — “`t632` claimed `"qwen4-tokgroup"` results not yet audited”.
2. **Later Cross-Track Curing Operator Anchor:** `AUDIT_LOG.md:L8902` (`EXP-SILIQWEN4-LINGUISTIC-PLE-RESULT`) — “`L2_plus` beats `L0` 4/4 (`2.31×–3.36×` `64 KiB` Arabic, `1.84×–2.79×` vs `L1`)” and “`N-Gram-Major TokenPage` cuts `4 KiB` pages `10.03×–14.28×` on cal hits”, over “`248,320` real Qwen4 tokens (`80.79%` in `35,068` multi-token clusters”.
3. **Bare-Form Cure Proof:** let `π: V → C` be the concept quotient with morphology residual `m`. Then `H(V) = H(C) + H(M|C)`, so the ideal bits per token are unchanged by grouping; only the code length `ℓ(c)+ℓ(m|c)` changes. The measured gain is a page/working-set effect: with `e` entries per `4 KiB` page, touched pages `P = ⌈|support| / (4096/e)⌉`, and grouping cuts `P` by the cluster occupancy factor, not by `2^{H}`. Residual gap: `80.79%` multi-token clustering is a vocabulary statistic, not a held-out compression theorem.
4. **Exact-$\mathbb{Z}/\mathbb{Q}$ Stage-1 Kill Gate:** witness `P_grouped/P_raw = 100/1003 < 1/10` (observed `10.03×`) and Arabic `64 KiB` ratio `≥ 231/100` (observed `2.31×`). Kill if on any held-out language `P_grouped/P_raw ≥ 1` or if `#clusters = #tokens` (trivial quotient).

---

## Part 2 — Category C Completion (`C2` tail + `C3..C4`)

**C2 (`HWI-204.1`, latent non-language reasoning core).**
- **Origin:** `PI_IDEAS_LEDGER.md:L64` (`[ZERO-PUBLIC-TRACE]`, `ALIVE RESCUE`) — “**Saved only (`0` public trace)!** Direct architectural north star for **`Caelis-v2` + `Continuum-SiliSphere`**”.
- **What changed:** `AUDIT_LOG.md:L9152` — “`Caelis-v1` 3-seed mean **`E1=0.9583`** (`+0.3479` over Stage-1 `0.6104`)”; `expedition/studies/caelis-v1/README.md:L55` records the public A10 run and `1,082.9x` lower energy/query. The latent state now has a live spherical codec, not a paper sketch.
- **Pure-Q `EV/cost` (Pass-1B estimate):** `p = 3/4`, `G = 6`, `C = 2` ⇒ `EV = pG = 9/2`, `EV/cost = (9/2)/2 = 9/4 = 2.25`.
- **`U-1..U-5` Stage-1 gate:** `U-1` composition: `z_{t+1}=F_θ(z_t)` with `D_ψ(E_φ(z))=z`, gate `‖D(E(z))−z‖ ≤ 2^{-20}`; `U-2` invariant: `F(Qz)=QF(z)` for `Q∈O(d,\mathbb{Q})`, gate exact residual `0`; `U-3` crossover: equal-FLOP horizon `N*` where latent cost `n_lat d²` crosses token-CoT `n_tok d²`, gate `N* ≤ 8`; `U-4` dual lock/key: Caelis 3-body lock `det G_3>0` plus HoloSphere key `‖q‖²=1`; `U-5` depth-2: `F=F_outer∘F_inner` with `ρ(J_F) < 1/2`.
- **Kill condition:** kill if any gate fails, or if at matched FLOPs latent accuracy `≤` token-CoT accuracy on `≥2/3` tasks; kill immediately if `ρ(J_F) ≥ 1` (divergent latent iteration).

**C3 (`HWI-208.1`, fluid outer weights + dedicated weight-rewriter).**
- **Origin:** `PI_IDEAS_LEDGER.md:L65` (`PARTIAL ALIVE`) — “`S111` Stage 2 (`G_psi`) adapted `9×` faster than LoRA but missed TTT-Linear (`11.68%` vs `11.80%`)”.
- **What changed:** `UNLOCK_FRONTIER.md:L2431` (`Track S111`) — “Zero catastrophic forgetting (**`0.00 pp` vs `40.04 pp` monolithic**; `cayley2x2 = 72.48%`”, and `AUDIT_LOG.md:L2646` records the merged `Moissanite-Labs/weft#233` with `16 B` rollback and `13/13` CI GREEN.
- **Pure-Q `EV/cost` (estimate):** `p = 4/5`, `G = 9/2`, `C = 2` ⇒ `EV = 18/5`, `EV/cost = 9/5 = 1.80`.
- **`U-1..U-5` gate:** `U-1` composition: frozen core `W_core` + fast outer `W_fluid(t)=G_ψ(h_t)`; `U-2` invariant: `16 B` rollback satisfies `drift = 0` exactly; `U-3` crossover: adapter step cost `c_ad < c_ft` at `T*`; `U-4` dual lock/key: Cayley `SO(d)` lock plus Merkle root key; `U-5` depth-2: slow `\dot g = ε(h(\bar x)-g)` modulating fast `x`.
- **Kill condition:** kill if held-out forgetting `> 1 pp`, rollback drift `≠ 0`, or no Pareto win over LoRA at matched forward-eval budget.

**C4 (`HWI-380.6`, higher-order tensors/diffusion operators).**
- **Origin:** `PI_IDEAS_LEDGER.md:L78` (`PARTIAL`) — “`S156b/S157/S159` GPU training curves stranded on disk (`unshipped_tracks`) — recover & publish!”.
- **What changed:** `frontier_portals.md:L2970` (`Track S156b`) now records “`16,896 B` total = **`16×` smaller than `262 KiB` dense**, **`0 B` HBM vocab table**”, closing “**`92.63%`** of the gap to `262 KiB` dense”; `frontier_portals.md:L2989` records the `Track S157` zero-HBM `HoloSphere-V4` closing `89.8%–89.9%` of the same gap.
- **Pure-Q `EV/cost` (estimate):** `p = 2/3`, `G = 4`, `C = 3/2` ⇒ `EV = 8/3`, `EV/cost = 16/9 ≈ 1.7778`.
- **`U-1..U-5` gate:** `U-1` composition: `TT(r=2)`/Monarch factors compose to one dense operator; `U-2` parameter-free invariant: Eckart–Young optimal rank `‖A−A_k‖_F ≤ ‖A−B_k‖_F`; `U-3` crossover: `V*` where `16.9 KiB` beats dense `262 KiB` at equal BPB; `U-4` dual lock/key: orthogonal `FWHT_256×bent4` lock plus `512 B` unigram-bias key; `U-5` depth-2: recursive `A = A_1 ⊕ A_2` with rank budget.
- **Kill condition:** kill if held-out BPB regresses `> 0.05`, the stored head exceeds `24 KiB`, or the structured head fails to beat low-rank at matched bytes on `3/3` seeds.

---

## Part 3 — Category D: Hidden Contradictions, Silent Bugs, Unchecked Assumptions (`D1..D6`, `SOP-25`)

**D1. Peak-RSS normalization mismatch (`pc-wsc-v1`).**
- **Anchor 1 vs 2:** `expedition/studies/pc-wsc-v1/STAGE1_REPORT.md:L10` — “**Tier-2a Peak CPU RSS:** `2403.0 MiB` (`< 2560 MiB = 2.5 GiB`: `True`)”; `AUDIT_LOG.md:L9087` — “`peak_rss_mib=2396.1 < 2560.0`”.
- **Conflict:** the same Tier-2a run cannot have two peaks; `Δ = 2403.0 − 2396.1 = 69/10 = 6.9 MiB` is unexplained. Both pass the `2560` cap, so the contradiction is silently non-blocking.
- **Distinguishing witness:** at a `2400 MiB` cap, `2396.1 ≤ 2400 < 2403.0`; the two files give opposite verdicts. Exact integers: `2396.1 = 23,961/10`, `2403.0 = 24,030/10`.

**D2. Conditional bound reported as unconditional (`A(24,8,6)`).**
- **Anchor 1 vs 2:** `expedition/studies/astra-ws-wave2/STAGE1_REPORT.md:L26` — “prove only the **conditional** upper bound `A(24,8,6) <= 88` (`23 + ext <= 88`)” (premise `ext <= 65`); `frontier_portals.md:L4821` — “`a-24-8-6-upper` proves $A(24,8,6) \le 88$ (`71` Lean modules, `6,552` `decide`, `65` cliques …)”.
- **Conflict:** the Lean modules may prove only the conditional implication `ext ≤ 65 ⇒ A ≤ 88`, not the hypothesis `ext ≤ 65` itself.
- **Distinguishing witness:** if a `66`-clique cover exists, Johnson gives `A ≤ 23 + 66 = 89 > 88`; the unconditional claim fails while `A ≤ 92` remains true. Exact integers `88`, `89`, `92`.

**D3. Caelis `E4a` null-control value across files.**
- **Anchor 1 vs 2:** `expedition/studies/caelis-v1/README.md:L15` — “| **E4a Shuffled-Label Null Control** | **`0.1083`** | Confirms zero label leakage (`<= 0.35` ceiling) |”; `AUDIT_LOG.md:L9152` (live A10) — “single-seed `E4a` per-task (`0.3750`/`0.3844`/`0.2562`, mean `0.3385<=0.35`, max `0.3844>0.35`”.
- **Conflict:** `0.1083` is below the ceiling, while the live worst-of-3 is above it; the reported statistic silently changes from one seed to the maximum.
- **Distinguishing witness:** ceiling `7/20 = 0.35`; `mean = 677/2000 = 0.3385 ≤ 7/20`, `max = 3844/10000 = 961/2500 > 7/20`. A max-based gate fails, a mean-based gate passes.

**D4. Analytic wall-clock budget vs host-measured dispatch cost.**
- **Anchor 1 vs 2:** `expedition/studies/pc-wsc-v2-cloud/STAGE1_REPORT.md:L17` — “`KG-CLOUD-1` | `staging_and_live` | `PASS` | … `wall=601.19s<=900s`, `active_apps=0`”; `AUDIT_LOG.md:L9137` (R2) — “host-benchmarked `47.26 us/col` pure dispatch = `~1,313s > 900s`”.
- **Conflict:** `601.19 < 900 < 1313`; the pre-spend budget passes only under a model that omits the unbatched `scale_mults × k` Python loop.
- **Distinguishing witness:** `27.78M` columns × `47.26 µs = 1,312.9 s`; `900 − 601.19 = 298.81 > 0` and `1313 − 900 = 413 > 0`. Exact rationals `60119/100`, `900`, `13129/10`.

**D5. `d_s` preference reversal between in-sample SPARC and held-out KiDS.**
- **Anchor 1 vs 2:** `org/Foundation-0/gravity/README.md:L12` — “`s/sqrt(N)` bin errors prefer `d_s = 0.94 +/- 0.02` when `a_0` is profiled” and “`Delta BIC(free - beta=4) = -0.44` on the 12-bin combined fit”; `frontier_portals.md:L240` — “SPARC's `d_s = 0.94` fails on disjoint KiDS-1000 1 Mpc (`chi2 = 75.5` vs `31.5` for `d_s = 1.00`)”.
- **Conflict:** a combined BIC of `−0.44` favors the free parameter, while the disjoint anchor set favors `d_s=1.00` by a large margin; the README does not disclose the held-out reversal.
- **Distinguishing witness:** `Δχ² = 75.5 − 31.5 = 44`; with one extra parameter and `n=4` bins, `ΔBIC = 44 − ln 4 = 42.61 > 0` in favor of `d_s=1.00`, opposite to `−0.44`.

**D6. FWHT-128 add-count constant mismatch.**
- **Anchor 1 vs 2:** `expedition/scratch/PORTAL_SCOUT_DEC08_REPORT.md:L141` — “`FWHT-128`'s `7` adds/element (`14.3x` higher op count”; `expedition/studies/expedition-generalised-si-weighing-rotations/DEC08_GSI_LEAN_AUDIT.md:L57` — “`8` FWHT butterfly adds/coord vs `100` sparse taps/row”.
- **Conflict:** a radix-2 Walsh–Hadamard transform on `128 = 2⁷` coordinates has exactly `7` stages, one add per coordinate per stage; `8` overcounts by one.
- **Distinguishing witness:** `log₂ 128 = 7`; `100/7 = 14.2857…`, `100/8 = 12.5`, difference `100/56 = 25/14 ≈ 1.7857` ops/element. Exact integers `7`, `8`, `100`.

---

### 7-Chunk Coverage Table

| Chunk | Supplied Anchors |
|---|---|
| `01_cartography_crystals_p01.md` | `A6` old (`PI_IDEAS_LEDGER:L71`), `A7` old (`L92`), `A9` old (`L95`), `C2/C3/C4` origins (`L64,L65,L78`) |
| `02_dec08_reports_p01.md` | `A8` old (`SILIQUANT_DEC08_AUDIT:L13`) and cure (`FINDINGS_SILIQUANT_EXEC_DEC08:L12`), `D6` (`PORTAL_SCOUT_DEC08_REPORT:L141`, `DEC08_GSI_LEAN_AUDIT:L57`) |
| `03_frontier_portals_p01.md` | `A6` cure (`UNLOCK_FRONTIER:L323`), `D2` (`frontier_portals:L4821`), `D5` (`L240`), `C3/C4` what-changed (`L2431`, `L2970`) |
| `04_audit_log_curated_p01.md` | `A7` cure (`AUDIT_LOG:L8874`), `A9` cure (`L8902`), `C2` what-changed (`L9152`), `D1` (`L9087`), `D3` (`L9152`), `D4` (`L9137`) |
| `05_studies_p01.md` | `D1` (`pc-wsc-v1/STAGE1_REPORT:L10`), `D3` (`caelis-v1/README:L15`), `D4` (`pc-wsc-v2-cloud/STAGE1_REPORT:L17`) |
| `06_tracks_p01.md` | `D2` (`astra-ws-wave2/STAGE1_REPORT:L26`) |
| `07_org_repos_p01.md` | `D5` (`gravity/README:L12`) |

---

## Sweep 1C (1.88M tokens default — Extra A1'..A4', B1'..B4', C1'..C3')

# 4M-Context Retroactive Recursive Convergence Weaver — Pass 1 (Global Holistic Sweep)

Integrated over all seven attached `T^0` chunks (cartography/crystals, Dec-08 reports, `frontier_portals.md`, curated `AUDIT_LOG.md`, `studies/`, `track-s*`, org-repo READMEs + Lean signatures). Existing weaves `W1..W6` and `CONV-C3-01..CONV-C9-03` are treated as prior art; every candidate below states the **new** Depth-2/3 operator, rescue, or contradiction beyond them.

---

## Category A — `Law 2b` Retroactive Rescues of Parked / `FALSIFIED` / `PARTIAL` / `OBSTRUCTED` Work

### A1. Three-generation KV-cache rescue: `S219` FALSIFIED → `S221` FALSIFIED → `S222` Cure A / `S223` full-128D, with the hidden `[H_8, D] ≠ 0` metric-smearing operator

1. **Failure Anchor:** `expedition/cartography/UNLOCK_FRONTIER.md:L262` (Pass 97, `Track S219` `FALSIFIED` `KG-1/3`; `L0 ||b_k||_2 = 1102.73` swamping `W_k h_t` spawned `S220`). Then `expedition/cartography/UNLOCK_FRONTIER.md:L264`: `Track S221` `FALSIFIED` `KG-1/2` with `KG-3 PASS (K_sig = 10.30 dB)` despite only `45%` Passkey, because symmetric `zp = 0` per-channel 2-bit `K` wastes `2/4` levels on nonzero-mean low-frequency RoPE channels; dyadic `R_16 = Had.16.3 * D_16^bent * H_16` lifted Passkey `+27.5 pp` (`45% -> 72.5%`).
2. **Later Curing Operator Anchor:** `expedition/cartography/UNLOCK_FRONTIER.md:L283` (`S222` `3bK/2bV`, `41/16 = 2.5625 bpw`, `100% (40/40)` Passkey, `WT2 12.251`; **Cure A** asymmetric per-channel `2b K + R_16`, `2.1269/2.1620 bpw`, lifts Passkey `+37.5 pp` (`45.0% -> 82.5%`), `WT2 13.267`, `ARC 42.00%`, `+17.57 dB seq_walsh_16`). Then `expedition/cartography/UNLOCK_FRONTIER.md:L284`: `S223` full-128D `H_8_Had16_3 = (H_8 ⊗ I_16) diag(s) (I_8 ⊗ Had.16.3)`, `crest = 1.0`, `3bK/2bV` `WT2 11.862` (`-0.389` vs `S222`, `p = 0.0001`), `100%` Passkey, `42.67%` ARC; `3bK/3bV` `3.0625 bpw` reaches `WT2 10.914`, `45.00%` ARC.
3. **Bare-Form Cure Proof:** Let `H = H_8/√8 ∈ O(8,Q)` and `D = diag(d_0..d_7)`. The intended weighted projection minimizes `||ΔW D||_F`; the shipped path `run.py:374-376` computes `(W @ H_8) @ D` (`expedition/scratch/SILIQUANT_DEC08_AUDIT.md:L150`, latent Bug 4), i.e. minimizes `||ΔW H D||_F = ||ΔW (H D H)||_F` since `H` is orthogonal. For `D = diag(8,1^7) = I + 7 e_0e_0^T`, `H D H = I + 7 (He_0)(He_0)^T = I + (7/8)J`. Hence `diag(H D H) = 15/8 · 1` (verbatim in `expedition/cartography/frontier_portals.md:L1729`), column `0 = (15/8, 7/8, ..., 7/8)`, and `||(H D H)e_0||^2 = (15/8)^2 + 7(7/8)^2 = 568/64 = 71/8 = 8.875` versus `||D e_0||^2 = 64`. The intended weight is under-delivered by `64/(71/8) = 512/71 ≈ 7.21×`; the residual gap vanishes iff `D` is scalar on the block.
4. **Exact-`Z/Q` Stage-1 Kill Gate:** Exact rational multiplication in denominators `8`: assert `H D H == I + (7/8)J` entrywise; assert `||column_0||^2 == 71/8`; assert for `D = cI` that `H D H == cI` exactly. Falsifier: if the patched code computes `(W D) H`, the same witness returns exactly `64 = 512/8`, so `71 < 512` discriminates the two orderings.

---

### A2. `S215`/`S217` `L_margin` failures rescued by the exact `1/μ²` cancellation and the `ρ^k` vs `Σρ^j` loop-noise split

1. **Failure Anchor:** `expedition/cartography/UNLOCK_FRONTIER.md:L238` (`S215` `FALSIFIED` `L_margin`, `KG-1..3`; post-hoc `ZO-BOLT L_ans + lm_head r=8` hit `66.15%`). `expedition/cartography/UNLOCK_FRONTIER.md:L261`: `S217` `FALSIFIED KG-2` (`Shuf-L_ans 65.12%` vs `Arm 1 65.61 ± 0.22%`), yet `2×2 Loop×Adapt = +1.46 pp (p = .0405)` and `LQ+L_ans = 66.15%` (`+2.06 pp` vs `K1`, `p = .0085`).
2. **Later Curing Operator Anchor:** `expedition/cartography/frontier_portals.md:L3752-L3753` (Portal 270, `ZO-BOLT Thm 1`: mismatched on-policy rollouts blow oracle noise up by `1/μ²`; matched-minibatch `BOLT` cancels it completely, `98.2%` FO GSM8K gain `52.24% -> 63.78%` at `4,201 MB`). Loop half: `expedition/cartography/frontier_portals.md:L2025` (`W10-OBS-6`: `ρ^3 = 1/64` bounds initial-error decay only, **not** fresh per-pass injection amplified by `1 + ρ + ρ^2`).
3. **Bare-Form Cure Proof:** With `f_b = f + ξ_b`, `Eξ_b = 0`, `Var ξ_b = σ_b^2`, the finite difference on mismatched batches is
   `ĝ = [f_{b+}(θ+μu) - f_{b-}(θ-μu)]/(2μ) · u = u^T∇f·u + (ξ_{b+} - ξ_{b-})/(2μ) · u + O(μ^2)`.
   The noise variance is `2σ_b^2/(4μ^2) = σ_b^2/(2μ^2)`, whereas matched `b+ = b-` cancels `ξ` exactly at this order. Exactly: `MSE_mismatch − MSE_matched = σ_b^2/(2μ^2)`. For the loop, a contractive pass with factor `ρ` after `k` passes has state error `ρ^k e_0 + Σ_{j=0}^{k-1} ρ^j ε`; at `ρ = 1/4, k = 3`: `ρ^k = 1/64`, `Σ = 21/16 = 84/64`, so the injected term is exactly `84×` the term the contraction certificate controls.
4. **Exact-`Z/Q` Kill Gate:** At `μ = 1/2`, `1/μ² = 4` exactly: doubling `μ` must quarter the mismatched noise variance. Kill if the matched estimator's variance ratio is not `4/1` at `μ = 1/2` vs `μ = 1`, or if a "contractive" loop certificate is accepted without `Σ_{j<k}ρ^j` (exact `84/64` at `k=3, ρ=1/4`).

---

### A3. Pairwise 1-WL wall rescued by the 3-body Cayley–Menger lift: `EXP-CONTSPH-V1` `PARTIAL` → `Caelis` `E1 = 0.9500` / live A10 `0.9583`

1. **Failure Anchor:** `expedition/studies/continuum-silisphere-v1/STAGE1_REPORT.md:L3` (`PARTIAL`, `overall_pass=False`), `:L17` (`KG-CS-2=False`: `T2` OOD mean `0.8701`, min task `0.6104`, below the preregistered `0.80` floor), and the honest diagnosis `:L61` (near-zero `E1` orbit drift `0.0036`, so the deficit is a genuine 2-layer pairwise relational-attention expressivity limit on 3-way associativity).
2. **Later Curing Operator Anchor:** `expedition/studies/caelis-v1/README.md:L5` (three relational triangle stages, `174,999` parameters, zero positional embeddings), `:L11` (`E1 = 0.9500` mean), and `:L38` (constructive 3-body separation: `z4Magma` associative vs `nonAssocQuasigroup4` non-associative with **identical 1-hop pairwise degree `4` on all `16 × 9` channels and identical self-match histogram `(1, 3, 3, 3, 6)`**, separated `64` vs `32`, gap `32`). Live confirmation: `expedition/cartography/crystals/coordinator_crystal.md:L15-L16` (`E1 = 0.9583`, `177/177 []` Lean, `+72.05 pp` vs `gemma-4-E2B-it`).
3. **Bare-Form Cure Proof:** 1-WL computes `c^{t+1}(v) = (c^t(v), {{c^t(u) : u ∈ N(v)}})`. Any pairwise-attention network is a function of these multisets, so two structures with identical neighbor-color multisets at every vertex receive identical features at every depth. The two order-4 magmas have identical degree and self-match histogram, hence `F_pair(M) = F_pair(M')` for every pairwise `F`. The 3-body invariant `det G(u,v,w) = ||u∧v∧w||^2` is not a function of the pairwise data; on the `16` triples it separates the associativity diamond count `64` vs `32`.
4. **Exact-`Z/Q` Kill Gate:** `expedition/studies/caelis-v1/README.md:L38` exact integers `64 > 32`; formally `gramDet3_nonneg` and `gramDet3_schur_identity` in the same README `:L36`. Kill if the 3-body invariant returns `32` vs `32` (no separation) or if `det G_3 < 0` (Gram PSD violated).

---

### A4. Softmax convex-hull ceiling rescued by hard top-1 `FMNMX`: `H14c FALSIFIED (35.30%)` → `H16e-v3/v4` `96.35% / 100.00%`

1. **Failure Anchor:** `expedition/cartography/frontier_portals.md:L2331` (`H14c = FALSIFIED`, `30/30` runs: full covariant QKV un-transport reached `35.30%` on `S_3` OOD, `+15.81 pp` vs `RoPE-2D-nGPT 19.48%`, `p_t = 0.00943`, missing the locked `≥ 50.0%` gate by `14.70 pp`; `+4.24 pp` vs `H7b-QK-Only 31.06%`; `A_5` stayed near chance `2.58%` vs `1.67%`). Structural diagnosis at `:L2338` (`W10-OBS-42`, softmax convex-hull group-closure obstruction).
2. **Later Curing Operator Anchor:** `expedition/cartography/frontier_portals.md:L2403` (`H16e-v3`: `99.28%` `T64` / `96.35%` `T128` / `81.18%` `T256` (`8×` OOD) on `A_5`) and `:L2685` (`H16e_v4-G1 = CONFIRMED`: `A5_PostCayley` `100.00%` at `T=64` and `T=128` (`3/3` seeds), `99.74%` at `T=256`, curing `A5_Baseline` `69.40%`/`65.82%` seed-2026 `9.18%` obtuse lag).
3. **Bare-Form Cure Proof:** For finite `G ⊂ GL(d,ℝ)` and `w_g ≥ 0, Σw_g = 1`, if `M = Σ w_g g ∈ G` then all `g` with `w_g > 0` are equal: for every `x`, `||x|| = ||Mx|| = ||Σ w_g gx|| ≤ Σ w_g ||gx|| = ||x||`; equality in the triangle inequality forces `gx` equal for all active `g`, and `x` ranging over a basis gives `g` equal. Hence a non-degenerate softmax mixture never lands in `G`, even with exact transport. Hard top-1 `s* = argmax logit` returns `L(Π_t^{-1}Π_{s*})V_{s*}`, a group orbit element by construction.
4. **Exact-`Z/Q` Kill Gate:** `G = S_3` in the 3D permutation representation, `P = (12)`, `M = (I+P)/2`. Exact check: `min_{Q∈S_3} ||M − Q||_F² = 1`, attained at `Q = I` and `Q = P` (`||(P−I)/2||_F² = (1/4)·4 = 1` since `P` moves two coordinates); all other `Q` give `4`. Kill if the mixture distance is `0` (a non-vertex group element was found) or if hard top-1 ever returns a non-group element.

---

## Category B — Missed Cross-Track Exact-Operator Isomorphisms & Higher-Order Braids (`SOP-22b`)

### B1. The rational Cayley retraction is one operator across `Theta` `S^{127}`, `HoloSphere` `SU(2)`, and `S131` 2D-plane steering

1. **Bare Equations/Operators:** (A) `expedition/studies/theta-shell-probe/FINDINGS.md:L5`: `z' = (1−τ²)/(1+τ²) z − η/(1+τ²) v_⊥`, `τ² = η²||v_⊥||²/(4R²)`, `||z'||² = 128`, `⟨z',m'⟩ = 0`, `||m'||² = ||m||²`, with `Q_4 = I_32 ⊗ (1/2)H_4`, `Q_4² = I_128`, `||Q_4x||² = ||x||² = 427/3`. (B) `org/Moissanite-Labs/holosphere/lean/HoloSphereInvariants.lean:L543` `p3_cayley_rational_unit_circle_identity` and `:L312` `p2_cayley_unit_ball_so3_involution_and_even`: `q(ω) = ((1−||ω||²), 2ω)/(1+||ω||²)`, `φ = 4 arctan||ω||`. (C) `expedition/track-s131-rational-cayley-steering/README.md:L7-L9`: `Q^TQ = I_d`, `det Q = 1`; `α_eff = α/(1−c²)` makes `1+α_eff²||v_⊥||² = ((1+c²)/(1−c²))²` a rational square; `W13-OBS-4b` retention `9/25` at `c = 1/2` vs exact `1/1` for the fixed 2D-plane rotation.
2. **Exact Structural Map:** All three are the Cayley transform `C(a) = (1−a²)/(1+a²) I + (2a)/(1+a²) J`, i.e. the matrix Möbius map `(I−A)(I+A)^{-1}` of a skew generator `A = aJ`, restricted to `so(128)` (A), `su(2) ≅ so(3)` (B), and `so(2)` (C). The radial factor `1/(1+τ²)` is literally the same rational function; the groups differ only by the Lie algebra and the faithful/double-cover readout.
3. **Concrete Unchanged Transfer Witness:** The scalar identity `(1−a²)² + (2a)² = (1+a²)²` holds in `Z[a]`: LHS `= 1 − 2a² + a⁴ + 4a² = 1 + 2a² + a⁴ = RHS`. At `a = 1/2`: `(3/4)² + 1 = 25/16 = (5/4)²`. This single identity simultaneously certifies `Q_4² = I_128` (A, with `a = τ`), `p3_cayley_rational_unit_circle_identity` (B), and S131 `T1` isometry (C).
4. **Explicit Falsifier & Law-5 Obstruction:** `SU(2)` double-covers `SO(3)`: `R(−q) = R(q)` holds for the adjoint readout but **not** for the fundamental representation; `S^{127}` is faithful, and `S131`'s state-dependent tangent Cayley is not the fixed-plane one (retention `9/25 ≠ 1` at `c = 1/2`, sign reversal for `c > 1`). The normalization also differs: `R² = 128` in A vs `1` in B. Exact boundary: at `||ω|| = 1`, B gives a pure-imaginary quaternion (`180°`, `R` an involution), while A's `τ` is unrestricted and still norm-preserving.

---

### B2. Strict nonnegative-cone vs linear-span separation `9/25` is one operator in `PC-WSC`, `S17` truss, Maxwell stress, and Farkas duals

1. **Bare Equations/Operators:** (A) `expedition/studies/gw-pcwsc-cocycle-v1/FINDINGS.md:L6`: KKT cone projection, `d_span² = 0 < d_cone² = 9/25` on `cosθ = 3/5` witnesses (anti-aligned `d_cone² = 1`). (B) `expedition/studies/unified-schur-certifier-v1/FINDINGS.md:L5` and `expedition/cartography/CONVERGENCE_WEAVES.md:L188`: `P537` KKT cone `{1, 9/25}`. (C) `expedition/tracks/track-s17-zone-canon-sylvester-inertia/ZONE_SYLVESTER_AUDIT_REPORT.md:L75`: truss box `[7/10,13/10] × [9/10,15/10]`, off-line region empty (`y² = 0`), non-convex segment `t = 1/3`, PSD convex combination `(4/9, 2/9, 2/9, 1/9)`. (D) `expedition/cartography/frontier_portals.md:L2952`: exact-`Q` Farkas duals for time-cut LP.
2. **Exact Structural Map:** For a closed convex cone `C` and `x`: `d_C²(x) = min_{y∈C}||x−y||² ≥ min_{y∈span C}||x−y||² = d_span²(x)`, because `C ⊆ span C`. Strictness is exactly the KKT active-set statement: if `x ∈ span C` with unique span coefficients and some coefficient is negative, then `x ∉ C`, and the cone projection `y*` satisfies `y* ∈ C`, `x − y* ∈ C°` (polar), `⟨y*, x−y*⟩ = 0`.
3. **Concrete Unchanged Transfer Witness:** `C = cone{(1,0),(3/5,4/5)}`, `x = (0,1)`. `span C = R²`, so `d_span² = 0`. For `y = a(1,0)+b(3/5,4/5)`, `a,b ≥ 0`, minimize `(a+3b/5)² + (4b/5−1)²`; stationarity gives `(6/5)a + 2b = 8/5`, optimum `a=0, b=4/5`, `y* = (12/25,16/25)`, exact `d_cone² = 144/625 + 81/625 = 225/625 = 9/25`. The KKT multiplier is `4/5 > 0`.
4. **Explicit Falsifier & Law-5 Obstruction:** If `x` is inside the cone (`x = (1,1) = (1,0) + (5/4)(3/5,4/5)`), `d_cone² = 0 = d_span²`; if the cone is dropped, the gap vanishes. Under an indefinite Krein metric the "distance" is not a norm: `J = diag(1,−1)`, `x = (0,1)`, `C = cone{(1,0)}`, `||x − a(1,0)||_J² = a² − 1` is negative at `a = 0`, so no metric comparison transfers to signed `S102` connectomes.

---

### B3. Skew-Schur obstruction: Pfaffian multiplicativity survives while symmetric/skew inertia splits (`S261` MaleCNS × `S120` `BRIDGE_12`)

1. **Bare Equations/Operators:** (A) `expedition/cartography/frontier_portals.md:L2019`: on the pinned `6×6` MaleCNS Central Complex, `A = (W−W^T)/2`, `Pf(A_int)·Pf(S_skew) = Pf(M_block) = 3,227,611,434,897/4` (`Pf(A_int) = −804,421`, `ω = −3,227,611,434,897/1,608,842` for `2A`), explicitly demonstrating `S_full ≠ S_sym + S_skew` under non-normal Schur elimination. (B) `org/Moissanite-Labs/holosphere/lean/HoloSphereCrossSpineBridges.lean:L1045` (`p50_bridge12_nonscalar_krein_holonomy_order_split`): `G_3 = diag(3,1,1)` gives UL `diag(66,−83,16)` inertia `(2,1,0)` vs LU `diag(66,−2,−11)` inertia `(1,2,0)`, universal bi-directional Sylvester non-congruence.
2. **Exact Structural Map:** Schur elimination is a congruence `P^T M P = A ⊕ S`. For skew `M`, the Pfaffian is multiplicative under this decomposition, `Pf(M) = Pf(A)·Pf(S)` (up to sign fixed by the permutation), whereas inertia is additive only for Hermitian `M` (Haynsworth). `J = diag(1^p,−1^q)` is the imaginary part of a Hermitian form, so Krein inertia `[n_+,n_−,n_0]` is exactly the invariant that no congruence can change; the Pfaffian is the corresponding multiplicative invariant for the skew half.
3. **Concrete Unchanged Transfer Witness:** For `2×2`, `J_2 = [[0,1],[−1,0]]` and any `W`: `det(W^T J_2 W) = −(det W)²` exactly (`p`, `q` arbitrary via block diagonal). For the `6×6`, the exact rational `3,227,611,434,897/4` is unchanged under the block decomposition. Both are exact integer/rational polynomial identities.
4. **Explicit Falsifier & Law-5 Obstruction:** If `A = 0` (symmetric `M`), `S_full = S_sym` and the Pfaffian is `0` in odd dimension; if `L = 0` (skew `M`), `S_full = S_skew`. The non-additivity appears only for mixed `M = L + A` with `[L,A] ≠ 0` and non-scalar eliminated block; the Pfaffian identity never implies additivity of inertia.

---

### B4. Rewrite-contraction period law: Mozart `Ducci` `2^k` nilpotence is the same `F_2` operator as `S129`/`pratikgx` period-1/2 Markov trapping

1. **Bare Equations/Operators:** (A) `expedition/cartography/frontier_portals.md:L750`: cyclic Ducci map `D_cyc(p)→0` for all `p ∈ Z^L` iff `L = 2^k`; live witnesses `K.550` 3-note sigh `L=3 → period-3 cycle (1,0,1)`, `K.331` `6/8` `L=6 → period-6 (1,1,0,0,1,1)`, `K.551` 4-note `L=4 → 0 in 4 steps`. (B) `expedition/track-s129-rewrite-holonomy-cs09/README.md:L3`: `19/19` period-1/2 Markov trapping (`360` exact `p=1`, `269` exact `p=2`), `E_25` predictor `ρ = 0.787719` (`p=0.0002`, `AUROC = 1.0000`). (C) `expedition/cartography/EXPERIMENTATION_QUEUE.md:L42`: `pratikgx/1000-rewrites-later` `17/19` dissipative collapse, `19/19` trapping.
2. **Exact Structural Map:** Over `F_2`, `|x_i − x_{i+1}| ≡ x_i + x_{i+1}`, so `D ≡ I + S` (cyclic shift). Frobenius gives `(I+S)^{2^a} = I + S^{2^a}`. If `L = 2^a`, `S^L = I` and `(I+S)^L = I + I = 0` (nilpotent). If `L = 2^a m` with odd `m > 1`, `x^L − 1 = (x^m − 1)^{2^a}` over `F_2`, so `S` has an eigenvalue `ζ ≠ 1` with `ζ^m = 1` in an extension, and `I+S` has eigenvalue `1+ζ ≠ 0`: not nilpotent. The rewrite ping-pong is the non-nilpotent case (period divides the odd part times a 2-adic lift).
3. **Concrete Unchanged Transfer Witness:** `L = 3`: `x^3 − 1 = (x+1)(x²+x+1)` over `F_2`; `x²+x+1` is irreducible with roots of exact order `3`, matching the live period-3 cycle `(1,0,1)`. `L = 4`: `x^4 − 1 = (x+1)^4`, so `I+S` is nilpotent, matching `0 in 4 steps`.
4. **Explicit Falsifier & Law-5 Obstruction:** The `F_2` nilpotence does not determine the *integer* period: `L=6` has odd part `3` but the observed cycle is period `6`, because the absolute value and sign structure lift the mod-2 period by a 2-adic factor. Any claim that `mod-2` period equals the exact period is false at `L=6`; the exact theorem is only the `2^k` iff.

---

## Category C — Dropped / Shadowed PI Threads & Unpulled Terminal Ends

### C1. `EXP-S129-CRYSTAL-LONGITUDINAL-TELEMETRY` (`SOP-12` queued, `EV/cost = 19/1`) remains unpulled

1. **Origin & Shadowing Anchors:** `expedition/cartography/EXPERIMENTATION_QUEUE.md:L26` (`EXP-S129-CRYSTAL-LONGITUDINAL-TELEMETRY`, `19/1`, `QUEUED`); the thread was partially realized and then shadowed: `expedition/track-s129-rewrite-holonomy-cs09/FINDINGS.md:L19` states "longitudinal crystal persistence over `k ≥ 5` patch cycles remains future telemetry", and `expedition/cartography/RECOVERY_AND_CONVERGENCE_MAP.md:L129` records `S129` as already shipped in `Foundation-0/aletheia#151`.
2. **What Changed / Why Leverage Spiked Now:** `expedition/cartography/RECOVERY_AND_CONVERGENCE_MAP.md:L179` records that `scripts/crystal_formula_check.py` and `epistemic_health_check.py K-07` are live, and `expedition/track-s129-rewrite-holonomy-cs09/FINDINGS.md:L4` records the already-frozen receipt: `96` live checkpoints, `B = 4,000`, `p = 1/4001`, crystal `9,022 B`. The cost is now a CPU replay over data on disk, not a new campaign.
3. **Pure-`Q` `EV/cost` & `U-1..U-5` Unlock Spec:** `EV/cost = 19/1` (verbatim queue row). Stage-1 gate: run `k = 5..10` patch-in-place cycles of `coordinator_crystal.md`, measure `λ_eq(k) = E_k/E_0` and `λ_id(k)`; the rolling-compaction control decays with per-step contraction `λ_eq = 0.034` (`expedition/cartography/CONVERGENCE_WEAVES.md:L255`), so at `k=5` the control predicts `0.034^5 ≈ 4.5×10^{-8}` (consistent with `0/469`), while the crystal must keep the `27` equations. Kill if `λ_crystal(5)/λ_compaction(5) ≤ 1`. Unlocks: `U-1` compose `crystal_formula_check` with `diagnose_compaction_vs_crystal`; `U-2` parameter-free invariant = LaTeX/ID density ratio `21.01×`; `U-3` the `N*` where `9,022 B` crystal beats rolling compaction at equal retained formula count; `U-4` dual lock `K-07` + `S20d` claim witness; `U-5` depth-2 apply per-repo crystals.

---

### C2. `HWI-340.1` (`Qwen → Gemma` gauge transform) is now computable but still unpublished

1. **Origin & Shadowing Anchors:** `expedition/cartography/PI_IDEAS_LEDGER.md:L74` (`HWI-340.1 [ZERO-PUBLIC-TRACE]`, status `ALIVE (RESCUE)`: "Lost at summary (`turns 344–346`), saved only! Notice `#7177` (`pc-wsc#5`) JUST hit this exact transformation ... Synthesize & publish `CROSS_ARCH_GAUGE_TRANSFORM.md`!"). It remains a ledger row, shadowed by the quantization sprints, with no track.
2. **What Changed / Why Leverage Spiked Now:** `org/Moissanite-Labs/pc-wsc/README.md:L31-L36` now has live `pc-wsc#5` numbers (`Qwen3.5-9B` Wishart `a=0.15`: `PPL 507.9k -> 24.53`, `tr=0.9950`, `cd=0.0841` (`19.8x < RTN`); `Gemma-4-E4B` sandwich post-norm `C2` `tr=0.9784`, `cd=0.2564`). `expedition/studies/transformer_gauge_group/STAGE1_REPORT.md:L24-L31` now classifies the exact gauge group (`143` Pure-`Init` theorems; GQA `V→O` full `GL(d_h)`; `gqa_broadcast_obstruction_err = 47107161/616000`; `vo_2ch_phi_dstar = 64/1` vs `R2 = 289/1`). `expedition/studies/platonic-wsp-interp/STAGE1_REPORT.md:L12-L20` measures `Gemma-4-E2B-it ↔ Qwen3.5-9B` base `R² = 0.832391`, `M2S = 0.844596`, cocycle `P_32P_21 = P_31` (`CKA 1.0000`, `max err 2.78e-17`).
3. **Pure-`Q` `EV/cost` & `U-1..U-5` Unlock Spec:** Proposed exact Smith score `p = 5/6, G = 4/1, C = 3/2` gives `EV/cost = (5/6)(4)/(3/2) = 20/9` (`p` from `R² = 0.832391 ≥ 4/5`; `G=4` downstream repos; `C=1.5` CPU-day + blinded audit). Stage-1 gate: exact `P_32P_21 == P_31` and `gqa_broadcast_obstruction_err == 47107161/616000 ≠ 0`; kill if the composed transform fails on any of the five `G_free` components or if `R²` drops below `4/5`. Unlocks: `U-1` write the operator table `T_{Q→G}`; `U-2` verify on `Qwen3.5-9B` PLE (`38.15 GiB`) and `Gemma-4-E4B` (`4.375 GiB`); `U-3` the `N*` where cross-arch KL beats same-arch RTN; `U-4` dual lock gauge cocycle + Wishart ridge; `U-5` depth-2 quantize both ends and publish `CROSS_ARCH_GAUGE_TRANSFORM.md`.

---

### C3. `HWI-190.1` Fibonacci non-tensor spherical grid (`26.45×` rescue) is still unpulled

1. **Origin & Shadowing Anchors:** `expedition/cartography/PI_IDEAS_LEDGER.md
