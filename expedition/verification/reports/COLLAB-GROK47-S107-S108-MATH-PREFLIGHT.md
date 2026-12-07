# COLLAB-GROK47-S107-S108-MATH-PREFLIGHT — Differential Geometry, $SU(2)$ BCH, Kronecker Scale-Gauge, & Byte-Patching Equivalence Audit (`PREREG-S107` & `PREREG-S108`)

- **Report ID:** `COLLAB-GROK47-S107-S108-MATH-PREFLIGHT`
- **Date:** 2026-11-25
- **External Collaborator Provenance:** xAI Grok 4.7 (`grok-4.7` read/analysis + `grok-4.7-build-fast` `--reasoning-effort low` synthesis on shared read-only session `01a21290-5189-7662-a434-80d64a7ad2d9` via Grok CLI `1.0.92`, zero-model-pollution clean-room prompt per `SOP-11`)
- **Targets Audited:**
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/notes/sphere_pi_forces_2026_11_25/PREREG_S107_NATIVE_HYPERSPHERE_TRANSFORMER.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/notes/sphere_pi_forces_2026_11_25/PREREG_S108_TOKENIZER_CROSS_POLLINATION_INKLING_LOOP.md`
- **Verdict:** **`NEEDS_THEORY_AMENDMENT`** (headline geometry claims in `H7a` "intrinsic $S^3$ curvature", `H7b` "non-Abelian relative Hopf RoPE", and `H8b` "geodesic curvature router" are **`OBSTRUCTED`** as written)

---

# COLLAB-S107-S108-MATH-PREFLIGHT

**Verdict: `NEEDS_THEORY_AMENDMENT`.** The width-schedule and embedding-bypass experiments can still be run. The geometric claims that would interpret a win as an $S^3$ invariant, a non-Abelian Hopf coupling, or a new patch signal are false as written. One sub-claim is blocked outright: fixed-axis left $SU(2)$ is Abelian tied RoPE, and layerwise right phase $\tau_\ell$ cancels in QK logits.

---

## 1. `H7a` — latitude area versus round curvature

The latitude leaf $\psi=\mathrm{const}$ has area $4\pi\sin^2\psi$. That identity is what line 17 calls the equatorial volume profile.

**Metric.** On the unit sphere $S^3\subset\mathbb{R}^4$, geodesic distance $\psi\in(0,\pi)$ from a chosen pole has the round metric
$$ds^2=d\psi^2+\sin^2\psi\,d\Omega_{S^2}^2,\qquad d\Omega_{S^2}^2=d\theta^2+\sin^2\theta\,d\phi^2.$$
The factor $\sin^2\psi$ is the metric coefficient of that polar chart. The coordinate basis $\partial_\theta,\partial_\phi$ collapses at $\psi\to 0,\pi$. Those are chart singularities. In $\mathbb{R}^4$ the poles are ordinary points of a smooth embedded $S^3$, and $SO(4)$ acts transitively.

**Two different curvatures.** Orthonormalize the leaf directions by $E_i=\partial_i/\sin\psi$. The Riemann tensor of the round metric gives sectional curvature $+1$ on every $2$-plane, including planes tangent to the leaf and planes spanned by $\partial_\psi$ and a leaf direction. The leaf with the induced metric $g_{\mathrm{leaf}}=\sin^2\psi\,g_{S^2}$ is a round $2$-sphere of radius $\sin\psi$, so its own sectional curvature is $1/\sin^2\psi$. Gauss confirms the split: the leaf is totally umbilic in $S^3$ with principal curvatures $\cot\psi$, and
$$K_{\mathrm{leaf}}=K_{S^3}+\cot^2\psi=1+\cot^2\psi=\frac{1}{\sin^2\psi}.$$
The divergent factor is extrinsic curvature of the geodesic sphere of radius $\psi$. It is not the intrinsic curvature of round $S^3$, which stays $+1$ through the poles. Line 18’s phrase “intrinsic slice curvature $\kappa\propto 1/\sin^2\psi$” names the leaf quantity and then treats it as a property of the ambient hypersphere.

**What is invariant, and of what.** Once a pole $p\in S^3$ is fixed, $\psi=d(p,\cdot)$ and the area $4\pi\sin^2\psi$ of the geodesic sphere are isometry invariants of the pointed space $(S^3,p)$. They are not invariants of an unpointed $S^3$. Any point may be declared the pole. The transformer object in lines 16–18 is a layer stack. The map
$$\psi_\ell=\frac{\ell+1/2}{L}\pi$$
(line 16) is an extra identification of discrete depth with that polar coordinate. Nothing in $S^{d-1}\times\{0,\ldots,L-1\}$ supplies a pole, an equator, or a unit-speed $\psi$-geodesic. Polar-versus-equatorial capacity is a property of this chosen labeling.

**The implemented profiles are a second, independent replacement.** Line 18 does not allocate width by $1/\sin^2\psi$, which is unbounded and has no finite pole-to-equator ratio. It allocates
$$w_{\mathrm{pol}}(\psi)=a+b\cos^2\psi,\qquad \frac{w_{\max}}{w_{\min}}=2,$$
and line 24 uses $w_{\mathrm{eq}}=a+b\sin^2\psi$ at the same ratio. The ratio forces $b=a$, hence
$$w_{\mathrm{pol}}=a(1+\cos^2\psi)=a(2-\sin^2\psi),\qquad w_{\mathrm{eq}}=a(1+\sin^2\psi).$$
Both are smooth, bounded, and affine in $\sin^2\psi$. Neither is proportional to leaf area on $(0,\pi)$, and neither is proportional to leaf curvature. With $L=12$ (line 20) the samples $\psi_\ell$ are twelve numbers; any U-shaped sequence could be given the same widths. The $S^3$ metric does not determine the $2{:}1$ clamp.

**What the arms still identify.** Lines 21–25 compare a uniform width, a U-shaped schedule, an inverted-U schedule, and a permutation of the U-shaped multiset, at matched parameter and FLOP budgets (lines 20, 27–30). That factorial is a valid test of depth order of a width multiset. `S3-Permuted` (line 25) permutes only the polar multiset. The equatorial multiset $\{1+\sin^2\psi_\ell\}$ is a different multiset, so a single polar permutation is not a null for both shapes. A positive result supports “this width schedule, in this depth order.” It does not support “foliation by intrinsic $S^3$ curvature.”

---

## 2. `H7b` — BCH, the torus, and cancellation of $\tau_\ell$

Identify $\mathbb{H}\cong\mathbb{R}^4$ and $SU(2)$ with unit quaternions. Left and right multiplications by unit quaternions are in $SO(4)$ and preserve the Euclidean inner product used in line 41.

**Single generator: relativity holds and the group is Abelian.** For a fixed skew generator $\Omega\in\mathfrak{so}(4)$,
$$U(t)=\exp(t\Omega),\qquad U(m)^{-1}U(n)=\exp((n-m)\Omega),$$
because $[m\Omega,n\Omega]=0$ and every BCH bracket vanishes. Line 41’s identity $\langle U(m)Q, U(n)K\rangle=\langle Q, U(m)^{-1}U(n)K\rangle$ is then exact relative position. Arm `Quat-SU2-Rel` (line 46) is this case: one fixed axis per $4$-block and no extra parameters.

Take the axis along $i$. Left multiplication by $e^{i\phi}=\cos\phi+i\sin\phi$ has matrix, in coordinates $(1,i,j,k)$,
$$\mathrm{diag}\!\left(R_\phi, R_\phi\right),\qquad R_\phi=\begin{pmatrix}\cos\phi&-\sin\phi\\ \sin\phi&\cos\phi\end{pmatrix}.$$
Both invariant $2$-planes rotate by the same angle. This is the diagonal circle inside a maximal torus of $SO(4)$, isomorphic to ordinary RoPE on $\mathbb{R}^4$ with the two plane frequencies tied. A $1$-parameter subgroup is Abelian even though $\mathfrak{su}(2)$ is not. Non-commutativity of the ambient Lie algebra is not in the circuit. The $S_3$/$A_5$ probe in line 51 does not become available: each step multiplies by the same infinitesimal rotation, which is a cyclic action.

**Where relativity actually breaks.** Let $A,B\in\mathfrak{so}(4)$ with $[A,B]\neq 0$ and set $U(t)=\exp(tA)\exp(tB)$. Then $\exp(-mA)\exp(nA)=\exp((n-m)A)$ still, but
$$U(m)^{-1}U(n)=\exp(-mB)\,\exp((n-m)A)\,\exp(nB).$$
BCH through the first product, kept to the first commutator,
$$\exp(-mB)\exp((n-m)A)=\exp\Big((n-m)A-mB+\frac{m(n-m)}{2}[A,B]+\cdots\Big),$$
and the following product with $\exp(nB)$ produces a further $\tfrac12 n(n-m)$ commutator. The exponent contains $n^2-m^2=(n-m)(n+m)$ times $[A,B]$. Dependence on $n+m$ is absolute-position leakage. The same leak appears if the axis depends on token content, $\hat n(h_m)\neq\hat n(h_n)$, because $\exp(m\theta\Omega(h_m))$ and $\exp(n\theta\Omega(h_n))$ need not lie on one line. That is the optional tilt $\hat n_k(h)$ in line 47, and it is the only knob in the track that uses $[A,B]\neq 0$.

**Right Hopf phase commutes and drops out of the logit.** Line 39 applies $L(u_{\mathrm{seq}}(t))$ and $R(e^{i\tau_\ell})$. Associativity gives operator commutation for every pair of unit quaternions:
$$L_u R_r(q)=uqr=R_r L_u(q)\Rightarrow[L_{*\Omega}, R_{*\Xi}]=0\ \text{in }\mathfrak{so}(4).$$
Sequence-left and depth-right therefore contribute no BCH term. Line 41’s “$\Omega_k\times$ depth axis $\Xi_k$” does not break commutativity when depth is right multiplication. The Hopf identity $\pi(qe^{i\tau})=\pi(q)$ is true and irrelevant to the logit: the fiber coordinate is exactly the phase being removed. For a shared unit $r=e^{i\tau_\ell}$,
$$\langle Qr, Kr\rangle=\mathrm{Re}(\bar r\,\bar Q K\, r)=\mathrm{Re}(\bar Q K),$$
since conjugation by a unit quaternion fixes the real part. Inside one layer, $\tau_\ell$ is the same for every token (lines 39, 47), so it cancels in every QK score. If $V$ is multiplied by the same $r$, the attention mixture transforms by a single block rotation, which an unconstrained output map absorbs. Layerwise $\tau_\ell$ is gauge for standard intra-layer attention.

**Prior art, matched to the formulas.**

| Construction | Algebra actually used | Relation to lines 39–47 |
|---|---|---|
| RoPE (Su et al.) | Block-diagonal $SO(2)$’s, $R_m^\top R_n=R_{n-m}$ | Arm 1 copies this on two planes with tied angles. |
| Axial RoPE-2D / RoPE-$n$D | A product of those circles, one per coordinate | Still Abelian. Independent frequencies strictly contain tied $SU(2)$ phase. |
| LieRE (Ostmeier et al.) | One learned skew matrix, $R(t)=\exp(tA)$, relativity kept | Contains fixed-axis $SU(2)\subset SO(4)$ as the case where $A$ spans a single left-invariant generator. |
| Quaternion / Clifford / spherical RoPE | Usually this same $4$D $1$-parameter action, sometimes a full torus | Same relative Abelian family. A non-commuting product is a different, relativity-breaking model. |
| nGPT (Loshchilov et al., 2024) | Unit-norm states and eigen step-sizes | Lines 8 and 45 are the right normalization control. nGPT does not specify $SU(2)$ position. Beating `RoPE-nGPT` does not clear LieRE or tied RoPE. |

`Block4-RandOrtho` (line 48) is a valid null for unstructured $4$D mixing. It is not a null for “non-Abelian versus Abelian,” because Arm 1 is Abelian. Law-4 on lines 86–88 cannot grade an Arm 1 win as $N_1$ on a non-Abelian axis. The honest $N_0$ for Arm 1 is tied-frequency RoPE / LieRE.

---

## 3. `H8a` and `H8b`

### 3.1 Hybrid concatenation

Line 35 sets $E(r,p)=\mathrm{Norm}([A_r\otimes B_p; A_r; B_p])$ with $A_r\in\mathbb{R}^{d_a}$, $B_p\in\mathbb{R}^{d_b}$, ambient dimension $d_ad_b+d_a+d_b$.

**Pre-norm inner products repair orthogonal factors.** With $\alpha=\|A_r\|$, $\beta=\|B_p\|$, $\beta'=\|B_{p'}\|$,
$$\big\langle[A_r\otimes B_p; A_r; B_p],\,[A_r\otimes B_{p'}; A_r; B_{p'}]\big\rangle=\alpha^2\langle B_p,B_{p'}\rangle+\alpha^2+\langle B_p,B_{p'}\rangle.$$
If $\langle B_p,B_{p'}\rangle=0$ and $\alpha>0$, this equals $\alpha^2>0$. If $\langle A_r,A_{r'}\rangle=0$ and the pattern vector is shared and nonzero, it equals $\|B_p\|^2>0$. Lines 34–35 are right before normalization. Sphere normalization divides by the two Euclidean norms and does not change sign, so the cosine stays positive exactly when that quantity is positive.

**Scale gauge.** The same inner product over the product of norms is
$$\cos=\frac{\alpha^2}{\sqrt{\alpha^2\beta^2+\alpha^2+\beta^2}\,\sqrt{\alpha^2\beta'^2+\alpha^2+\beta'^2}}$$
when the patterns are orthogonal and $\beta'=\beta$. The bypass term is $\alpha^2$ in the numerator against $\alpha^2\beta^2$ from the Kronecker block. Sending $\beta\to\infty$ at fixed $\alpha$ drives the cosine to $0$ and returns the Theorem 8 annihilation after normalization. Sending $\alpha,\beta\to 0$ kills $A\otimes B$ and leaves an additive pair $[A;B]$ with no root–pattern interaction. The Kronecker scale symmetry $(A,B)\mapsto(\lambda A,\lambda^{-1}B)$ changes these three block norms, so it is no longer a symmetry, and it is also not fixed by the formula. Without a declared norm budget on each block, positivity is not stable under gradient descent.

**Rank and identifiability.** Matricizing $A_r\otimes B_p$ recovers a rank-$1$ matrix of size $d_a\times d_b$. Across the table, the $A$-slots of the concatenation are constant in $p$ and the $B$-slots are constant in $r$, so those blocks have row-rank at most $|\mathcal{R}|$ and $|\mathcal{P}|$. Parameters are $|\mathcal{R}|d_a+|\mathcal{P}|d_b$ plus whatever projects this dimension onto the residual width. A dense projection applied after concatenation can send $(0,A_r,0)$ and $(0,0,B_p)$ to $0$ and reproduce pure rank-$1$ Kronecker embeddings. The obstruction of line 34 then returns in the column space. Identifiability of the factorization $(r,p)$ is a separate gauge: line 43’s hashed-pair null is the right control for “the partition carries morphology,” and it does not control the scale collapse above.

**$C_{\mathrm{row}}(E)=1$ and the compression numbers.** Row normalization forces every nonzero concatenated row onto the sphere. The same map applied to a flat table also yields $C_{\mathrm{row}}=1$. Unit rows remove radial concentration and leave angular collapse free, so line 36’s DPI claim is the definition of $\mathrm{Norm}$, not a consequence of the hybrid. The factors $10\times$–$575\times$ are not derived from $d_a,d_b,|\mathcal{R}|,|\mathcal{P}|$ anywhere in the protocol. BPB gates on lines 45–47 remain interpretable only if block scales are frozen and the embedding width is the concatenated width or a block-structured map that cannot zero the side blocks.

### 3.2 Angular step versus cosine chunking versus entropy

Line 55 defines $\theta_t=\arccos\langle u_t,u_{t-1}\rangle\in[0,\pi]$ for $u_t\in S^{d_b-1}$, and line 56 cuts where $\theta_t/\pi>\tau_{\mathrm{turn}}$.

On $[-1,1]$, $\arccos$ is continuous and strictly decreasing, with derivative $-(1-c^2)^{-1/2}$. Therefore for every $\tau\in(0,\pi)$,
$$\{\theta_t>\tau\}=\{\langle u_t,u_{t-1}\rangle<\cos\tau\}=\{1-\langle u_t,u_{t-1}\rangle>1-\cos\tau\}.$$
The chordal identity $\tfrac12\|u_t-u_{t-1}\|^2=1-\langle u_t,u_{t-1}\rangle$ is strictly increasing in $\theta_t$ on $[0,\pi]$. Threshold sets of $\theta_t$, of $\theta_t/\pi$, of cosine distance $1-\langle u_t,u_{t-1}\rangle$, and of squared chord length coincide after a monotone recalibration of one threshold. Dividing by $\pi$ does not add a degree of freedom. `H-Net` dynamic chunking that scores adjacent encoder states by cosine similarity, then matches a target rate with a load-balance loss, selects the same boundaries as line 56 at matched average $C$. That is the $N_0$ for this arm. S108 lines 9 and 56 cite `H-Net` for the loss and omit it from the arm list (lines 59–63). Beating `BLT-Entropy` and `Fixed-Byte4` (lines 64–66) leaves an `H-Net` reproduction untested.

**Entropy is a different functional.** `BLT` places cuts using next-byte entropy of an auxiliary predictive model. There is no function of the single scalar $\langle u_t,u_{t-1}\rangle$ that recovers $H(b_t\mid b_{<t})$ on all streams. A predictable byte can sit at a large angle from $u_{t-1}$, and a high-entropy byte can sit at a small angle. The `BLT` comparison is a real empirical contrast. It is not a contrast between two formulas for one signal.

**The quantity is a step length.** For a discrete curve on the sphere, $\theta_t$ is the length of the great-circle step from $u_{t-1}$ to $u_t$. Geodesic curvature is the turning of successive tangents. If $v_t$ is the unit velocity of that step in $T_{u_{t-1}}S^{d_b-1}$, a curvature proxy is $\arccos\langle v_t^{\parallel}, v_{t-1}\rangle$ after parallel transport, which is not a monotone function of $\theta_t$. A long geodesic segment has large $\theta_t$ and zero turning. Lines 51 and 54–56 call this step “geodesic-curvature” and “high-curvature turns.” The formula that is written is angular speed of the sampled curve.

**Gradient.** $d(\arccos c)/dc$ diverges as $c\to\pm 1$, and a slow byte encoder lives near $c\to 1$. Backpropagation through $\theta_t$ is ill-conditioned exactly where most steps sit. The monotone equivalent $1-\langle u_t,u_{t-1}\rangle$ is a polynomial in the states and has a bounded derivative on the sphere. The load-balance constraint that pins $C\in[4,6]$ (line 56) can move cuts off the superlevel set of $\theta_t$; the fitted boundary measure should be reported against the unconstrained superlevel set or the signal is not identified.

---

## 4. Amendments

1. **`H7a` claim text.** Replace “intrinsic slice curvature $\kappa\propto 1/\sin^2\psi$” (S107:18) with: width schedules $a(1+\cos^2\psi_\ell)$ and $a(1+\sin^2\psi_\ell)$ under the arbitrary chart $\psi_\ell=(\ell+\tfrac12)\pi/L$. State that round sectional curvature is $+1$ and that $1/\sin^2\psi$ is induced leaf curvature of the pointed polar foliation. Add an equatorial width permutation, parallel to `S3-Permuted` (S107:25). Grade outcomes as depth-ordered width schedules.
2. **`H7b` Arm 1.** Rename `Quat-SU2-Rel` to tied-frequency $4$D RoPE, the diagonal $U(1)\subset SU(2)$. Its $N_0$ is RoPE with equal plane angles, and LieRE. Remove it from the non-Abelian confirmation clause (S107:51–52).
3. **`H7b` Hopf depth.** Record $[L_u,R_{e^{i\tau}}]=0$ and $\langle Qr,Kr\rangle=\langle Q,K\rangle$ for layer-constant $r$. Delete the claim that depth $\times$ sequence produces a BCH term (S107:41). Keep a non-Abelian arm only if both factors are left (or both right) multiplications by non-commuting, content-dependent axes, and then mark exact relativity as failed. Keep `Block4-RandOrtho`.
4. **`H8a` norms.** Before $\mathrm{Norm}$, fix block weights $\gamma_k,\gamma_a,\gamma_b>0$ a priori, or constrain $\|A_r\|=\|B_p\|=1$ and $\gamma_k$ separately, so the bypass cosine cannot be scaled away. If a projection to model width exists, make it block-structured so the $A$ and $B$ slots have a reserved nonzero column space. Drop “enforces $C_{\mathrm{row}}=1$” as a hybrid-specific claim (S108:36). Treat $10\times$–$575\times$ as a measured parameter ratio, not a theorem.
5. **`H8b` signal and arms.** Define the cut on $s_t=1-\langle u_t,u_{t-1}\rangle$. State monotone equivalence to $\arccos$ and to cosine distance. Add an `H-Net` cosine-routing arm at the same $C$ and the same balance loss (S108:9, S108:56–63). Keep `BLT-Entropy` as a non-equivalent predictive-entropy control. Rename the arm from geodesic curvature to adjacent angular step. Do not backpropagate through $\arccos$.
6. **Confirmation logic.** A `CONFIRMED` gate that fires against `nGPT`, `BLT`, or uniform RoPE while matching LieRE or `H-Net` is graded `N0` on the axis those anchors already cover (S107:86–88, S108:6–9).

**Final verdict: `NEEDS_THEORY_AMENDMENT`.** `H7a`’s factorial is executable after the curvature wording is cut. `H7b`’s non-Abelian reading of fixed-axis left multiplication and of $\tau_\ell$ is `OBSTRUCTED`; only a content-dependent product of non-commuting one-sided rotations is a live non-Abelian hypothesis, and it leaks absolute position. `H8a`’s bypass identity is true at fixed block scale and false as a scale-free or projection-free theorem. `H8b`’s boundary rule is monotone-equivalent to cosine-distance `H-Net` routing and is not equivalent to `BLT` entropy.
