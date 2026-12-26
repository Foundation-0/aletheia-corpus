# WEAVE-4M-C (`LPI-65` Grand Finale) — 4M-Context Grand Meta-Braid (Dec 14, 2026)

## Telemetry & Provenance Receipt

| Metric | Value |
|---|---|
| Run / Model | `opencode/subq-savant-1.4-free#low` (`opencode v2.5.1`, `$0.00`, `CUDA_VISIBLE_DEVICES=""`) |
| Session ID | `ses_d8d42d5aeffewaGAvw5IN8Md6t` |
| Exit Code / Wall Time | `rc=0`, `1005.43s` (`16m 45s`) |
| Input / Output / Reasoning Tokens | **`3,395,751` input** (`84.89%` of 4M window) / `20,478` output / `40,520` reasoning |
| Attention Pass Integrity | `steps=1`, `tool_uses=0`, `stderr_bytes=0` (single unbroken attention pass) |
| Combined 4M Primary Tokens (`A + B + MATH + C`) | **`14,160,089` tokens** (`3,785,438 + 3,329,085 + 3,649,815 + 3,395,751`) at `$0.00` |
| Input 3-Chunk Bundle (`<4.8 MiB` each, deleted post-run) | `628` files (`617` newly uncovered `T^0` + `3` prior Law-3 weaves + `2` cartography ledgers), `10,322,441 B` (`10.32 MB`) |
| Chunk SHA-256 Receipts | C1 `c61b47c453b2693d` (`3,568,776 B`), C2 `e4efd123a3edde0e` (`3,574,281 B`), C3 `e23a12bc22e4fd8d` (`3,179,384 B`) |
| Privacy & License Quarantine | **PASS (`0` hits)**: `WC_PRIV=0`, `secrets=0`, `HOLD_PRIVATE_TOS=0`, `polyregular-lean=0`, `arXiv:2609.05005=0`, `unix_home_path=0`; `/tmp/weave_4m_c_chunks/` and `/tmp/bi0_shallow/` deleted post-run |

> **Law-3 & Law-4 Governance Notice:** The verbatim single-pass model output below is preserved unaltered for provenance. Do **NOT** promote any claim without consulting **Appendix A** below, which records independent zero-shared-code exact-$\mathbb{Q}/\mathbb{Z}$ checks (`fractions.Fraction`/`int`) and repairs all `7` algebraic, convention, notation, and citation slips caught during audit.

---

## Verbatim Raw 4M-Context Output (`opencode/subq-savant-1.4-free#low`)

# WEAVE-4M-C · Part 1–4

**Scope and reading convention.** Everything below is synthesized only from the three attached chunks. Citations tagged **[T0]** are files attached directly in this bundle (their `=== FILE: … ===` headers occur in the chunks); citations tagged **[PW]** are files that occur as attached *prior-weave* documents (`PRIOR_WEAVES/WEAVE_4M_A_GRAND_CONVERGENCE_DEC14.md`, `PRIOR_WEAVES/WEAVE_4M_B_CODE_PHYSICS_HERITAGE_DEC14.md`, `PRIOR_WEAVES/WEAVE_4M_MATH_LEAN_DEC14.md`) or are listed verbatim in those documents' own manifests. Every claim marked `VERIFIED_EXACT` is a closed statement over $\mathbb Z$ or $\mathbb Q$; a claim marked `OBSTRUCTION` is a sharp negative statement with an exact boundary; a claim marked `HYPOTHESIS` is a new cross-pillar composition requiring a Stage-1 gate.

**Law-3 compliance.** No claim rejected in the three prior weave reports is resurrected. In particular: the Faddeev–LeVerrier recurrence is always used in the repaired form $B_k=e_kI-SB_{k-1}$; the Gowers $U^3$ norm is never equated with the 8th Walsh moment; $V=(1,0)$ is never used as a non-commuting witness for $H=\operatorname{diag}(4,0)$; the WT-NREM numerator is $H+\gamma aI$, not $a(H+a'I)$; $1/2<p/q<2$ is the *destabilizing* spurious-mode window; the Hankel determinant witness uses $w_1=1,w_2=-1$; $A=D$ gives a zero dyadic lift; HX04 has $192/192$ bits with zero spare; $A_{16}$ has $4$ codewords per $64$-group at $4.25/4.50$ bpw.

---

# PART 1 — The 5 Grand Unifying Exact Operators

## Operator 1 · Cleared-Ring Congruence / Schur–Haynsworth–PC-WSC–Kähler–Morse

### (a) Coordinate-free exact equations

Let $\mathcal R$ be a commutative ring and
$$
M=\begin{pmatrix}A&B\\B^*&D\end{pmatrix}\in \mathcal R^{n\times n},\qquad A\in\mathcal R^{r\times r},\ D\in\mathcal R^{s\times s}.
$$
The **Schur–Haynsworth congruence** is the exact identity
$$
P=\begin{pmatrix}I_r&-A^{-1}B\\0&I_s\end{pmatrix},\qquad
P^*MP=\begin{pmatrix}A&0\\0&S\end{pmatrix},\qquad
S:=D-B^*A^{-1}B,
$$
valid whenever $A$ is invertible over the fraction field. Equivalently, eliminating the other block,
$$
\tilde P=\begin{pmatrix}I_r&0\\-D^{-1}B^*&I_s\end{pmatrix},\qquad
\tilde P^*M\tilde P=\begin{pmatrix}\tilde S&0\\0&D\end{pmatrix},\qquad
\tilde S:=A-BD^{-1}B^*,
$$
and the **Haynsworth additivity** over a real-closed field is
$$
\operatorname{In}(M)=\operatorname{In}(A)+\operatorname{In}(S)=\operatorname{In}(\tilde S)+\operatorname{In}(D),
\qquad
\det M=\det A\,\det S=\det D\,\det\tilde S .
$$
The **cleared-ring form** (two variables, no division) is
$$
d\,(ax^2+2bxy+dy^2)=(ad-b^2)\,x^2+(bx+dy)^2 .
$$

**Resolvent unification (Woodbury–Tikhonov–Thomson–Schur).** For $H\succeq0$ and $a>0$,
$$
(H+aI)^{-1}=\frac1a\left(I+\frac Ha\right)^{-1}=\lambda(I+\lambda S)^{-1},\qquad \lambda=\frac1a,\ S=H,
$$
and more generally, with $A$ invertible,
$$
(A+UCV)^{-1}=A^{-1}-A^{-1}U\left(C^{-1}+VA^{-1}U\right)^{-1}VA^{-1}.
$$
The **Thomson/Dirichlet-to-Neumann** form is the same Schur elimination on the boundary/interior split of a grounded conductance Laplacian,
$$
\Lambda_2=L_{BB}-L_{BI}L_{II}^{-1}L_{IB},
$$
which is exactly the elimination of internal potentials. The **Kähler/holonomy** form is the Banachiewicz identity
$$
S = A - B D^{-1}B^*,\qquad \text{Schur defect}= \text{off-diagonal block of }P^*MP,
$$
and the **Morse** form is the inertia of the Hessian: the Morse index is $n_-(\mathrm{Hess})$ and the Morse relation is $m_2-m_1=n-1$ for positive point charges.

**WT-NREM double resolvent.** A predictor-corrector stack that applies WT-NREM *before* PC-WSC applies two functions of the same $H$,
$$
W_{\mathrm{WT}}W_{\mathrm{PC}}=\Big(I-(1-\gamma)a(H+aI)^{-1}\Big)\,(H+a'I)(H+aI)^{-1}
= (H+a'I)\big(H+\gamma aI\big)(H+aI)^{-2},
$$
which carries $(H+aI)^{-2}$, not $(H+aI)^{-1}$. The removed direction satisfies $H_aV_{\mathrm{REM}}=aV_{\mathrm{REM}}$ exactly when $V_{\mathrm{REM}}\subseteq\ker H$.

### (b) Verified primary citations

- **[T0]** `siliconcordat/warp/studies/expedition-bareiss-gram-cert/bareiss_gram_gate.py` — `bareiss_symmetric_inertia`, `certify_stacked_mde_gram` (`Q_stack(s)=s_num·common_div_sq·G_B−s_den·G_BG_AG_B\succeq0`), `certify_mde_compatibility_sheaf` (exact cellular-sheaf Laplacian $\Delta_F=d_0^Td_0$ and Sylvester–Gershgorin Morse index), `certify_heedle_blind_drift_haynsworth`.
- **[T0]** `Foundation-0/gravity/studies/expedition-aest-helmholtz-probes/probe3_nonaffine_inertia_box_certifier.py` — `exact_congruence_block_ldl`, `certify_single_box`, `M_hess` on electrostatic equilibria; `Foundation-0/gravity/research/aest-response-gate-20261112/response.py` (`Schur` in the plant loop).
- **[T0]** `Foundation-0/quotient-lp-bounds/studies/expedition-farkas-peeling/tropical_quotient_sheaf_bridge.py` (`exact_sheaf_elastic_schur_complement`, `produce_block_ldl`, `verify_block_ldl_inertia`); `Foundation-0/quotient-lp-bounds/studies/expedition-farkas-peeling/soko_peeling_separation_benchmark.py` (`Schur` ratio, $K_q$ Maslov–Doob).
- **[T0]** `aska-physical/funi-frame/shell/verify.py` (converged $c$ and bending/membrane Schur balance) and `aska-physical/funi-vault-b51/studies/exact-box-vault-envelope/sweep.c` (`kern_depth`, Schur complement of the two-apex block).
- **[T0]** `Moissanite-Labs/hone-engine/hone/refine.py` (`project_linear_conservation`: $\Pi(x)=x-A^T(AA^T)^{-1}(Ax-b)$) and `Moissanite-Labs/hone-engine/hone/export_sram.py` (Woodbury rank-$4$ Cayley).
- **[T0]** `Foundation-0/bayt-al-hikma/heritage-corpus-atlas/ClassicalHeritageAtlas.lean` (`schur_3node_compounding_strict`), `Foundation-0/bayt-al-hikma/heritage-exact-operators/HeritageExactOperators.lean` (`nafis_septal_wall_rerouting_firewall`, `khazini_hydrostatic_alloy_inverse_exact`).
- **[T0]** `Moissanite-Labs/holosphere/holosphere/barrington_su2.py` ($\mathrm{Schur}$ identity inside the pure-$Q(\sqrt5)$ framework).
- **[T0]** `Foundation-0/spectral-inertia/spectral_inertia/higher_moments.py` (`R_opt(u,t,S,b)` guarded envelope; `R_hankel4_exact`); `Foundation-0/spectral-inertia/tests/test_track_a_higher_moments.py`.
- **[PW]** `Foundation-0/math0/packages/unified-schur-cayley-lean/UnifiedSchurCayley.lean` (`schur_2x2_congruence_identity`, `schur_3x3_block_elimination_identity`, `caelis_faddeev_leverrier_2x2_resolvent`); `Foundation-0/continuum/packages/kahler-schur-ptkrein/KahlerSchurPTKrein/SingularAssociator.lean` (`nested_schur_eq_banachiewicz`); `Foundation-0/point-charges/formal_pure_init/PointChargesExactCert.lean`.

**Newly uncovered in this bundle:** `bareiss_gram_gate.py`, `probe3_nonaffine_inertia_box_certifier.py`, `tropical_quotient_sheaf_bridge.py`, `hone/refine.py`, `hone/export_sram.py`, `Holosphere/barrington_su2.py`, `spectral_inertia/higher_moments.py`, `funi-frame/shell/verify.py`, `funi-vault-b51/.../sweep.c`.

### (c) Functorial correspondence

$$
\boxed{\;\big(\text{symmetric block operator }M\big)\;\longrightarrow\;\big(\text{homogenized stiffness }C\big)\;}
$$
with invariants $\operatorname{In}(M)\mapsto(n_+,n_-,n_0)$ of the elastic tensor, $\det M\mapsto\det C$, and the *same* Schur map on three different objects: (i) algebraic block matrices; (ii) conductivity Laplacians (Thomson effective conductance $\Lambda_2$); (iii) bar-joint rigidity matrices $R$ (the Schur complement of the internal displacement block is the homogenized $C=C_{ee}-C_{eu}C_{uu}^{-1}C_{ue}$). The invariant carried across is **inertia under congruence**.

### (d) Sharp regime break / impossibility

1. **Singular pivot.** If $A$ is singular the map is defined only with a reflexive generalized inverse with range inclusion; otherwise exact negative direction: $M=\begin{pmatrix}0&1\\1&0\end{pmatrix}$ has $\operatorname{In}(M)=(1,1,0)$ while $A=0$ has no $A^{-1}$.
2. **Order matters when both blocks are singular.** $M=\begin{pmatrix}1&1\\1&0\end{pmatrix}$: $D=0$ so the $D$-side elimination fails, yet with $A=1$, $S=0-1=-1$, and $(1,0,0)+(0,1,0)=(1,1,0)=\operatorname{In}(M)$ since $\det M=-1$.
3. **WT-NREM order wall.** The non-commutativity is exact:
   $$
   H=\operatorname{diag}(4,1),\ a=2,\ \varepsilon=\frac13,\ V=\Big(\frac35,\frac45\Big),\quad
   [H_a,I-\varepsilon VV^T]=\begin{pmatrix}0&-\frac{12}{25}\\[1mm]\frac{12}{25}&0\end{pmatrix}\neq0 .
   $$
   For $V=(1,0)$ it vanishes. HIV boundary: the commutation claim is exact **iff** $V\subseteq\ker H$; if $V$ has any component in $\operatorname{im}(H)$ the commutator is nonzero.
4. **Resolvent sign boundary.** $\lambda=1/a>0$ is required for the spectral-monotone reading; for $a<0$ the identity remains algebraic but no longer orders eigenvalues.

---

## Operator 2 · The Characteristic-2 Wall (`per = det mod 2`, CSS, Rule 150, `p49_c5`)

### (a) Coordinate-free exact equations

**Permanent vs determinant.** For $M=(m_{ij})\in\mathbb Z^{d\times d}$,
$$
\operatorname{per}(M)=\sum_{\sigma\in S_d}\prod_i m_{i\sigma(i)},\qquad
\det(M)=\sum_{\sigma\in S_d}\operatorname{sgn}(\sigma)\prod_i m_{i\sigma(i)} ,
$$
and since $\operatorname{sgn}(\sigma)\equiv 1\pmod 2$,
$$
\boxed{\operatorname{per}(M)-\det(M)\in 2\mathbb Z\quad\text{(exactly)}},\qquad
\operatorname{per}(M)\equiv\det(M)\pmod 2 .
$$

**CSS chain complex.** With $H_X=(A\ B)$ and $H_Z=(B^T\ A^T)$,
$$
H_XH_Z^T=AB+BA,\qquad AB=BA\implies H_XH_Z^T=2AB,\qquad 2AB\equiv0\pmod 2 .
$$
This is the $\partial^2=0$ statement over $\mathbb F_2$: $H_XH_Z^T\equiv0$.

**Rule 150 Frobenius orbit reduction.** For the linear cellular automaton $J=I+S+S^{-1}$ over $\mathbb Z$,
$$
J^{16}=(I+S+S^{-1})^{16},\qquad
J^{16}\equiv I+S^{16}+S^{-16}\pmod 2 ,
$$
because $(u+v)^{2^m}\equiv u^{2^m}+v^{2^m}\pmod2$. On $N=65$ sites the $\mathbb F_2$-support is $\{0,16,49\}$.

**`p49_c5` bent-4 Walsh row law.** For $u\in\mathbb F_2^4$,
$$
\operatorname{mat4EntryZ}(\mathrm{whtBent4Mat},u)=4\cdot(-1)^{\operatorname{bent4Quad}(u)} ,
$$
with $\operatorname{bent4Quad}(u)=u_0u_1+u_2u_3$; e.g. $u=e_0\Rightarrow +4$, $u=(1,1,0,0)\Rightarrow -4$.

### (b) Verified primary citations

- **[T0]** `Foundation-0/ground0/packages/bf16-bitpack-feistel-lean/BF16BitPack.lean` (`h16Entry`, `parity4`, `Had163_ne_H16`, `Had163_not_symmetric`, `storePermuted` bit-plane action).
- **[T0]** `Foundation-0/ground0-lean11/packages/chantless-feistel-cert-lean/ChantlessFeistelCert.lean` (`walshSign`, `switchedWalshSign`, `hadamard_parseval`, `moeOut` over odd/even support).
- **[T0]** `Moissanite-Labs/holosphere/holosphere/barrington_su2.py` (Bamana $\mathrm{RM}(1,4)$ over $\mathbb F_2^4$ orthogonal to all five extended-Hamming rows; $\mathrm{Pingala}$ table $=H_8$; $128+112=240$).
- **[T0]** `siliconcordat/loom/scripts/verify_convergences.py` (`exact_integer_kernel_basis` over $\mathbb Z$ via exact rational RREF, Siegel growth $k/(d-k)$).
- **[T0]** `Foundation-0/bayt-al-hikma/heritage-corpus-atlas/ClassicalHeritageAtlas.lean` (VerifyAxioms) cites `tetrahedral_z2_bianchi_universal` ($\mathbb Z_2$ Bianchi, the tetrahedral parity conservation).
- **[PW]** `Foundation-0/math0/studies/turan-circcss-halftie-theorems/CircCSS.lean` (`theoremE_css_commutation`, `theoremE_css_zero_mod2`); `Foundation-0/math0/studies/s75-vp-vnp-mechanism-tomography/VpVnpMechanismCerts.lean` (`prop_E1_squarefree_factor2`, `prop_E1_char2_collapse`, `char2_hc3_separates_from_perm3_and_det3`); `Moissanite-Labs/holosphere/lean/HoloSphereCrossSpineBridges.lean` (`p49_c5`).

**Newly uncovered in this bundle:** `BF16BitPack.lean`, `ChantlessFeistelCert.lean`, `barrington_su2.py`, `verify_convergences.py`, `ClassicalHeritageAtlas.lean`.

### (c) Functorial correspondence

$$
\boxed{\;(\mathbb Z\text{-matrix},\operatorname{per})\;\longrightarrow\;(\mathbb F_2\text{-vector space},\det)\;}
$$
with $\mathbb Z\to\mathbb F_2$ the unique ring map, $\operatorname{per}\mapsto\det$, and the invariant $2\mathbb Z\mapsto 0$. The same functor carries: a chain complex over $\mathbb Z$ to a stabilizer code over $\mathbb F_2$; a linear CA over $\mathbb Z$ to its Frobenius orbit over $\mathbb F_2$; the Walsh matrix $H_2^{\otimes d}$ over $\mathbb C$ to a degenerate pairing over $\mathbb F_2$ (because $H_2H_2^T=2I\equiv0$).

### (d) Sharp regime break

- **Exact parity collapse.** $2=0$ in characteristic $2$; the smallest nonzero value over $\mathbb Z$ is $2$ (or $4$ for the Walsh rows), and it maps to $0$.
- **Exact counterexample.** $M=\begin{pmatrix}1&1&1\\1&1&0\\0&1&1\end{pmatrix}$ has $\operatorname{per}(M)=3$, $\det(M)=1$; $3\not\equiv1$ over $\mathbb Z$ but $3\equiv1\pmod2$ and $\operatorname{per}-\det=2$.
- **Lifting back to characteristic $0$ breaks.** Rule 150: $\|J^{16}e_0\|_1=3^{16}=43\,046\,721$ over $\mathbb Z$, while $\|J^{16}e_0\bmod2\|_1=3$; no characteristic-$0$ norm predicts the mod-$2$ damage.
- **Bent sign is invisible.** $p49_c5$ gives $\pm4$; both reduce to $0\pmod2$, so the bent spectrum is constant mod $2$. The exact boundary is the ideal $(2)$.

---

## Operator 3 · Centered & Grouped Non-Dyadic Hadamard, the `A = D` Barrier, and GELU DC Separation

### (a) Coordinate-free exact equations

Let $H_K$ be the unnormalized Sylvester/Walsh matrix, $H_KH_K^T=KI$. The non-dyadic Sloane matrix satisfies the same orthogonality and is **not symmetric**:
$$
\mathrm{Had}_{16.3}\,\mathrm{Had}_{16.3}^{T}=16I,\qquad \mathrm{Had}_{16.3}\neq\mathrm{Had}_{16.3}^{T}.
$$
**DC coordinate.** For $x\in\mathbb Q^K$ with mean $\mu=\mathbf 1^Tx/K$,
$$
\big(H_K x\big)_0=\sum_i x_i=K\mu,\qquad
\Big(\tfrac1{\sqrt K}H_Kx\Big)_0=\sqrt K\,\mu .
$$
The **centering projector** $P=I-\mathbf 1\mathbf 1^T/K$ satisfies $P^2=P$, and since $\mathbf 1$ is an eigenvector of $H_K$,
$$
(H_KPx)_0=(H_Kx)_0-\mu(H_K\mathbf 1)_0=K\mu-\mu K=0 .
$$
**Grouped $H_{64}$.** For equal block means $\mu_g$ on $K/64$ blocks,
$$
(H_{64}x_g)_0=8\mu_g,\qquad
\frac{\max_g |(H_{64}x_g)_0|}{\max|(H_Kx)_0|}=\frac{8\mu}{\sqrt K\mu}=\frac{8}{\sqrt K}=\sqrt{\frac{64}{K}},
$$
so the DC peak is reduced exactly by $\sqrt{K/64}$ ($2$ at $K=256$, $3.46=\sqrt{768/64}$, $6.93=\sqrt{3072/64}$).

**Block decomposition and the `A = D` barrier.** With $H=\begin{pmatrix}H_4&H_4\\H_4&-H_4\end{pmatrix}$,
$$
H\begin{pmatrix}A&0\\0&D\end{pmatrix}H^T
=\begin{pmatrix}H_4(A+D)H_4^T&H_4(A-D)H_4^T\\H_4(A-D)H_4^T&H_4(A+D)H_4^T\end{pmatrix}.
$$
Since $H_4$ is invertible, the cross-block term vanishes **iff** $A=D$. For diagonal $A$, the sharper commutator criterion is $[H_4,A]\neq0$ iff $A$ is not scalar.

### (b) Verified primary citations

- **[T0]** `Foundation-0/ground0/packages/bf16-bitpack-feistel-lean/BF16BitPack.lean` (`Had163_orthog`, `Had163_orthog_left`, `Had163_parseval_norm_sq`, `Had163_trellis_distortion_isometry`, `storePermuted_mod4_bit_action`).
- **[T0]** `Foundation-0/ground0-lean11/packages/chantless-feistel-cert-lean/ChantlessFeistelCert.lean` (`hadamard_row_gram`, `hadamard_column_gram`, `HEntry_not_symmetric`).
- **[T0]** `Moissanite-Labs/holosphere/cuda/v5_silisphere/silisphere_v5_kernels_sm86.cu` (`c_sloane_neg_masks`), `Moissanite-Labs/holosphere/cuda/v5_silisphere/silisphere_v5_bench_sm86.cu` (`SLOANE_HAD16_3_NEG_MASKS` parity check), `Moissanite-Labs/holosphere/cuda/v5_silisphere/modeling_silisphere_v5.py` (`get_sloane_had16_3_matrix`, `get_h4_matrix`, `pack_a16_tensor_torch`).
- **[T0]** `Moissanite-Labs/silikernels/cpu/avx2/e8had_simd_bench.c` (`wht8x4_u_to_z_avx2`, exact integer $z=(H_8u)/4$), `Moissanite-Labs/silikernels/cpu/avx2/e8_stage1_bench.c`.
- **[T0]** `Moissanite-Labs/hone-engine/hone/butterfly.py` (`ButterflyOrthogonalLinear`, exact Cayley $c^2+s^2=1$); `Moissanite-Labs/transverse-interp/polymer-lean/lean/PolymerLean/FieldQ.lean` (`HasOrthonormalCols`, `orth_col_sqNorm`).
- **[T0]** `Foundation-0/spectral-inertia/spectral_inertia/box_certifier.py` (Bernstein enclosures, block-Gershgorin uniform inertia).
- **[PW]** `Moissanite-Labs/siliquant/studies/feistel-had163-rho-star/BF16BitPack.lean`; `Foundation-0/ground0/theorems/barba-completion-dyadic-extremal/BarbaFrame/*.lean` (Barba dyadic extremal); `Foundation-0/transverse-interp` whitening-Hadamard (from manifest of the math weave).

**Newly uncovered in this bundle:** the whole V5 SiliSphere CUDA directory, the `e8had/e8_stage1` AVX2 benchmarks, `hone/butterfly.py`, `PolymerLean/FieldQ.lean`, `spectral_inertia/box_certifier.py`.

### (c) Functorial correspondence

$$
\boxed{\;(\text{orthonormal frame }U,\ \text{bilinear form }G)\;\longrightarrow\;(\text{quantizer codebook }Q,\ \text{distortion }D)\;}
$$
with invariants $U^TU\mapsto$ Parseval factor, $\det G\mapsto$ lattice covolume, $\operatorname{In}(G)\mapsto$ stability. The DC coordinate is the functor's "mean" component: $(H_Kx)_0$ is the evaluation functional at the trivial character; centering is the quotient by the constants, and grouping is the restriction to the subgroup of $64$-periodic characters.

### (d) Sharp regime break

1. **`A = D` zero lift (exact).** $H_4(A-D)H_4^T=0$ when $A=D$: the cross-block certificate is identically $0$; the dyadic transform is a fixed-point symmetry and cannot spread. Exact nonzero witness when $A\neq D$:
   $$
   A=\operatorname{diag}(1,2,3,4),\ D=\operatorname{diag}(1,2,3,5)\ \Longrightarrow\ H_4(A-D)H_4^T=-\,(1,-1,-1,1)^T(1,-1,-1,1)\neq0 .
   $$
2. **Scalar boundary.** If $A$ is scalar, $[H_4,A]=0$ and even $\mathrm{Had}_{16.3}$ cannot mix.
3. **Sparsity wall $p_{nnz}^*$.** On very sparse weights, the rotation mixes zeros with nonzeros and inflates the per-group $\max$; unrotated RTN then wins by $+0.49$ to $+6.47$ dB (measured). Exact mechanism: if a $32$-group has a single nonzero $x_j=A$, then $\|Hx\|_2=A$ exactly, so $\max_i|(Hx)_i|\ge A/\sqrt{32}$, while the unrotated group $\max$ is $A$; the rotated scale is bounded below $\sqrt{32}$ tighter, and the quantization error is spread onto $31$ zero coordinates. The exact boundary is the zero-sparsity limit $p_{nnz}\to1$.
4. **DC obstruction.** An unsigned full-width Hadamard concentrates a nonzero channel mean entirely into coordinate $0$; if the activation is not zero-mean (GELU/ReLU `fc2`), $\mu\neq0$ and the peak is $\sqrt K\mu$. The separation is exact only after subtracting $\mu\mathbf1$.

---

## Operator 4 · Finite-Order Hysteresis and Exact-$Q$ Invariants Across Neural Loops, Classical Mechanisms, and Physical Optics

### (a) Coordinate-free exact equations

**Schmitt latch / dwell.** For a two-threshold relay with $\theta_{lo}<\theta_{hi}$ and maximum drift $\Delta_{\max}$ per step, the minimum dwell in each state is
$$
\text{dwell}\ \ge\ \left\lceil\frac{\theta_{hi}-\theta_{lo}}{\Delta_{\max}}\right\rceil .
$$

**HX04 packing.** The persistent Hone-X state is
$$
7+9+5+2+1=24\text{ bytes}=192\text{ bits},\qquad \text{spare}=192-192=0 .
$$
A $3$-state dwell counter needs $2$ bits, forcing either $26$ bytes or losing $2$ bits: cutting `extra` to mod $64$ creates an exact collision whenever two streams differ by $\equiv64\pmod{256}$, and cutting the $9$-bit `latest` index loses the top token bit.

**Al-Jazarī float-valve relay.** With inflow $q_{in}$ and outflow $C_dA(h)\sqrt{2gh}$,
$$
\dot h=q_{in}-C_dA(h)\sqrt{2gh},\qquad \text{valve opens at }h_{hi},\ \text{closes at }h_{lo},\quad \Delta=h_{hi}-h_{lo}.
$$
The hysteresis map is the two-threshold latch; if $h_{hi}\le h_{lo}$ it chatters every step.

**Al-Bīrūnī two-shadow involution.** With gnomon $h$, plane shadow $s=h\cot\theta$, inverse shadow $s'=h\tan\theta$,
$$
s\,s'=h^2,\qquad s\mapsto\frac{h^2}{s}.
$$
The stereographic normal in the $h=1$ chart is $n_z(r)=\dfrac{1-r}{1+r}$, and
$$
n_z\!\left(\frac1r\right)=\frac{1-1/r}{1+1/r}=\frac{r-1}{r+1}=-n_z(r)\qquad(r\neq0).
$$

**Al-Battānī chord recurrence.** For $s_n=\sin(nh)$, $c=\cos h$,
$$
s_{n+1}=2c\,s_n-s_{n-1},\qquad
s_n^2-2c\,s_ns_{n-1}+s_{n-1}^2=\sin^2h .
$$

**Krawczyk / Sturm–Habicht / Morse.** For $F:X\to\mathbb R^n$, centre $m$, approximate inverse $Y$,
$$
K(X)=m-YF(m)+\big(I-Y\,DF(X)\big)(X-m),\qquad K(X)\subset\operatorname{int}X\implies \exists!\,x^*\in X .
$$
Sturm–Habicht inertia: the sign variations of the Habicht chain $p_0=p$, $p_{k+1}=\text{rem}(p_{k-1},p_k)$ give the exact number of real roots in any interval; Morse index is $n_-$ of the Hessian by Sylvester inertia.

### (b) Verified primary citations

- **[T0]** `Foundation-0/bi0/studies/sleep-consolidation-operators/lean/SleepConsolidation.lean` (`mix3_therapeutic_window_dichotomy`, `mix3_overdose_destroys_true_memory`, `dream_depth_difference_identity`, `dream_regime_whitening_vs_shy`, `pac_slot_energy_exact`, `pac_walsh_zero_dc_and_orthogonality`) and its three independent checkers `python/verify_sleep_consolidation.py`, `src/sleep_consolidation_cert.c`, `certificate.json` (`112/112` mutants).
- **[T0]** `Moissanite-Labs/hone-exact-stability/studies/exact-quant-stability-cayley-gap/nonlinear.py` (`branches`, `fold`, `flip`, `period_two`, `krawczyk`), `schur.py` (`certify`, `Box`), `screen.c`, `test_schur.py`, `test_nonlinear.py` (`13.8923°` exact corner vs `13.52°` MC is in another study, but the fold/flip logic and the exact interval comparisons are here).
- **[T0]** `Moissanite-Labs/hone-exact-stability/lean/HoneCore/BedrockHorizon.lean` (`symplectic_area_shear_x_invariant`, `minkowski_hyperbolic_boost_invariant`, `active_bisection_volume_contract`, `stall_excludes_contraction`).
- **[T0]** `Moissanite-Labs/sililoop/sililoop/halting.py` (`evaluate_norm_gated_halt`), `Moissanite-Labs/sililoop/sililoop/moe_cuda_cache.py` → actually `Moissanite-Labs/sililoop/sililoop/moe_cache.py` (`monna7`, `monna_ultrametric_dist`, `crf_decay_rate`, `verify_kirchhoff_invariants`), `Moissanite-Labs/sililoop/sililoop/riccati.py` (`riccati_cayley_damp`, `PHI_INV`, `RICCATI_RHO_MAX`), `Moissanite-Labs/sililoop/tests/test_sililoop_cpu.py`.
- **[T0]** `ask-physical/cfrp-krawczyk/tracks/exact-krawczyk-tolerance-envelope/section.py` → path is `aska-physical/cfrp-krawczyk/tracks/exact-krawczyk-tolerance-envelope/section.py` (`isolate`, `krawczyk`, `material`, `mechanics`), `tests/test_companion.py`.
- **[T0]** `Foundation-0/spectral-inertia/spectral_inertia/hermite.py`-related surface appears in `__init__.py` (`spectral_certificate`), `Foundation-0/spectral-inertia/spectral_inertia/schur_box.py` (`schur_certificate`).
- **[T0]** `Foundation-0/gravity/studies/expedition-aest-helmholtz-probes/probe3_nonaffine_inertia_box_certifier.py` (`certify_single_box`, exact branch-and-bound over boxes).
- **[T0]** `Foundation-0/bayt-zij-b50/verification/outside-recount/nulls2.py` (recounts Al-Battānī’s zīj / Arabic continuum binaries via `rc2_common`); `Bayt-Heritage/02_astronomy/openiti_classical_astronomy/README.md` (Al-Battānī, *Zīj al-Ṣābī*, 76,141 words).
- **[T0]** `Bayt-Heritage/03_mathematics/abu_al_rayhan_al_biruni_362_440h/ifrad_al_maqal_amr_al_zilal/README.md` (Al-Bīrūnī, *Ifrād al-Maqāl fī Amr al-Ẓilāl*, 44,045 words); `Foundation-0/bayt-al-hikma/heritage-exact-operators/HeritageExactOperators.lean` (`biruni_geodesy_dip_pole_amplification`).
- **[T0]** `Bayt-Heritage/04_optics_mechanics/badi_al_zaman_al_jazari_530_602h/al_hiyal_mechanical_devices/README.md` (Al-Jazarī); `Foundation-0/bayt-al-hikma/heritage-corpus-atlas/ClassicalHeritageAtlas.lean`.
- **[PW]** `PRIOR_WEAVES/WEAVE_4M_B_CODE_PHYSICS_HERITAGE_DEC14.md` §3 (`W01`–`W06`) records the exact operators and the `HX04` `192/192` bit budget; `PRIOR_WEAVES/WEAVE_4M_A_GRAND_CONVERGENCE_DEC14.md` records the binary64 blind-spot witnesses (`AUDIT-128`, `AUDIT-148`, `B46/B48`) and the `p/q` window repair.

**Newly uncovered in this bundle:** `SleepConsolidation.lean` and its whole C/Python/certificate quartet; the entire `hone-exact-stability` stability study; `sililoop`; the `cfrp-krawczyk` exact tolerance envelope; `probe3`; `nulls2.py`; the Bayt-Heritage Al-Bīrūnī / Al-Battānī / Al-Jazarī READMEs.

### (c) Functorial correspondence

$$
\boxed{\;(\text{physical mechanism with a two-state latch})\;\longrightarrow\;(\text{neural refinment loop})\;}
$$
with invariants: deadband $\Delta\mapsto$ minimum dwell; switching curve $\mapsto$ halting predicate; conservational invariant $\mapsto$ Lyapunov function. In parallel,
$$
\boxed{\;(\text{spherical shadow chart})\;\longrightarrow\;(\text{stereographic chart})\;}
$$
sends the gnomon involution to the pole flip $n_z(1/r)=-n_z(r)$, and
$$
\boxed{\;(\text{chord rotation})\;\longrightarrow\;(\text{hyperbolic recurrence})\;}
$$
sends the orthogonal rotation invariant $\sin^2h$ to an unbounded hyperbolic orbit at $|2c|>2$.

### (d) Sharp regime break

1. **Chatter boundary.** Hysteresis helps iff $\theta_{hi}>\theta_{lo}$; at $\theta_{hi}=\theta_{lo}$ the deadband is zero and the switch count is $\lceil N/1\rceil=N$.
2. **Packing boundary (HX04).** $192$ bits exactly; any added state bit forces a collision or a $26$-byte layout. Exact collision: $x$ and $x+64$ agree mod $64$ but differ mod $256$.
3. **Binary64 sign blind spot (exact).** Let
   $$
   m=1+2^{-27},\quad H=1+2^{-25}+3\cdot2^{-53}+2^{-200}.
   $$
   Exact over $\mathbb Q$:
   $$
   m^4-H=2^{-79}+2^{-108}-2^{-200}=\frac{2^{121}+2^{92}-1}{2^{200}}>0 .
   $$
   In binary64 (round to nearest, ties to even, no FMA):
   $$
   \mathrm{fl}(m^2)=1+2^{-26},\quad
   \mathrm{fl}\big(\mathrm{fl}(m^2)^2\big)=1+2^{-25}+2^{-52},\quad
   \mathrm{fl}(H)=1+2^{-25}+2^{-51},
   $$
   $$
   \mathrm{fl}\big(\mathrm{fl}(m^2)^2\big)-\mathrm{fl}(H)=-2^{-52}<0 .
   $$
   The exact boundary is the half-ULP $2^{-53}$: the residual $2^{-200}$ in $H$ tips the tie upward, and the ULP gap $2^{-52}$ exceeds the exact positive difference.
4. **Hyperbolic break (Al-Battānī).** The recurrence is a rotation iff $|2c|\le2$; at $|2c|=2$ the characteristic polynomial has a double root $\pm1$ (parabolic), and for $|2c|>2$ there is a real root of modulus $>1$, so $s_n$ is unbounded. Exact witness $c=2$: $s_0=0,s_1=1,s_2=4,s_3=15,s_4=56$, and $s_n=((2+\sqrt3)^n-(2-\sqrt3)^n)/(2\sqrt3)$.
5. **Sturm–Habicht vs binary64.** A polynomial whose sign is positive but whose binary64 value rounds to $\le0$ (or vice versa) breaks the naive float test; exact rational evaluation of the Habicht chain never does.

---

## Operator 5 · Leech 11-Design / Strassen Positivstellensatz / Exact Faddeev–LeVerrier Amortization / Higher-Order Gowers $U^3$ Separation

### (a) Coordinate-free exact equations

**Spherical moments and Leech.** On $S^{23}$ ($d=24$), the uniform moments are
$$
M_{2k}=\mathbb E[x^{2k}]=\frac{(2k-1)!!}{\prod_{j=0}^{k-1}(24+2j)},\qquad (d+2k-2)M_{2k}=(2k-1)M_{2k-2}.
$$
Hence
$$
M_2=\tfrac1{24},\ M_4=\tfrac1{208},\ M_6=\tfrac5{5824},\ M_8=\tfrac1{4992},\ M_{10}=\tfrac3{53248},
$$
and with $L=1\,118\,208$,
$$
LM_{2k}\in\{46592,\ 5376,\ 960,\ 224,\ 63\}.
$$
The Leech lattice has $196\,560$ minimal vectors and its minimal shell is a spherical $11$-design. The Type-3 witness gives
$$
4\cdot24^2\cdot2=4608=3\cdot48\cdot32 .
$$
The covering window is
$$
1<t_{\mathrm{cov}}^2:=4x_{\mathrm{cov}}^2\le\frac32<2=t_{\mathrm{deep}}^2 .
$$

**Strassen.** A $2\times2$ bilinear algorithm with $7$ products gives $\omega\le\log_2 7<3$, certified by the integer inequality
$$
7^3=343<512=8^3 .
$$

**Faddeev–LeVerrier.** With $S$ invertible,
$$
B_0=I,\qquad B_k=e_kI-SB_{k-1}\ (1\le k\le d),\qquad B_d=0,\qquad S^{-1}=\frac{B_{d-1}}{e_d}.
$$
Cost: $d$ matrix products $=d^4$ multiplications for one factorization versus $d^3/3$ for one Cholesky factorization, hence the amortization crossover $n_\lambda>3d$.

**Gowers $U^3$.** For $f:G\to\mathbb C$,
$$
\|f\|_{U^2}^4=\sum_s|\hat f(s)|^4,\qquad
\|f\|_{U^3}^8=\mathbb E_h\sum_s\big|\widehat{\Delta_h f}(s)\big|^4,\qquad \Delta_hf(x)=f(x)\overline{f(x+h)} .
$$
There is no general identity $\|f\|_{U^3}^8=\sum_s|\hat f(s)|^8$.

### (b) Verified primary citations

- **[T0]** `Foundation-0/lattice-certs/lattice_certs/lattices.py` (`check_lattice_witnesses`, `leech_theta`, `_leech_shell`, `_design`, `certify_lattices`: $196\,560$, design strength $11$, $4^{24}$ Hermite factor, Golay $[24,12,8]$ weight distribution $1+759+2576+759+1$).
- **[T0]** `Moissanite-Labs/holosphere/holosphere/barrington_su2.py` (Hadamard/orthogonality over $Q(\sqrt5)$; $2I$ and $A_5$).
- **[T0]** `siliconcordat/weft-c11/src/weft/cross_isa.py` (`det_jacobi_svd`, `det_householder_qr`, exact rank decomposition; used for $O(d\log d)$ factorizations).
- **[T0]** `Foundation-0/bayt-al-hikma/heritage-exact-operators/HeritageExactOperators.lean` (`farisi_rainbow_caustic_order_strict`, `tusi_spherical_hippopede_obstruction`).
- **[PW]** `Foundation-0/continuum/packages/pi-packing-covering-dichotomy/PiDichotomy/LeechDecoupling.lean` (`spherical_9design_S23_covering_gt_half`, `leech_spherical_cov_pi_defect`, `leech_11design_moments_match_S23`, `leech_type3_witness_exact`); `Foundation-0/math0/packages/strassen-spectrum-dsi/StrassenSpectrumDSI/StrassenSpectrum.lean` (`strassen_exponent_strictly_subcubic`, `strassen_mm222_spectral_bound`); `Foundation-0/math0/packages/unified-schur-cayley-lean/UnifiedSchurCayley.lean` (`caelis_faddeev_leverrier_2x2_resolvent`); `Foundation-0/math0/studies/strongly-poly-lp-parity/StronglyPolyLPAndParity.lean`.
- **[PW]** `PRIOR_WEAVES/WEAVE_4M_MATH_LEAN_DEC14.md` (Anchor D and Appendix A.3.3: the exact moments, the Type-3 identity, the $U^3$ correction).

**Newly uncovered in this bundle:** `lattice_certs/lattices.py`, `barrington_su2.py`, `cross_isa.py`, `HeritageExactOperators.lean`.

### (c) Functorial correspondence

$$
\boxed{\;(\text{finite metric/design space})\;\longrightarrow\;(\text{lattice shell/moment sequence})\;}
$$
sends design strength $\mapsto$ moment vanishing, kissing number $\mapsto$ first shell mass $196\,560$, covering radius $\mapsto$ $t_{\mathrm{cov}}^2=4x_{\mathrm{cov}}^2$. In parallel,
$$
\boxed{\;(\text{matrix multiplication algorithm})\;\longrightarrow\;(\text{exponent }\omega)\;}
$$
sends rank$\,7$ to $\log_27$; the FL map is the Newton–Girard inverse
$$
(e_1,\dots,e_d)\longleftrightarrow (\operatorname{tr}S,\dots,\operatorname{tr}S^d);
$$
and the Gowers norm is the $L^4$ average of Walsh spectra of multiplicative derivatives, with the exact non-identity to the $8$th Walsh moment.

### (d) Sharp regime break

1. **Covering/deep separation.** $t_{\mathrm{cov}}^2\le3/2<2=t_{\mathrm{deep}}^2$; exact comparison $3<4$. Equality $t_{\mathrm{cov}}^2=t_{\mathrm{deep}}^2=\sqrt2$ is impossible, and the $\pi$-rationality obstruction is `not_piRationalSq_between_consec_ints` at $k=1$.
2. **Strassen.** $343<512$ strict; any argument concluding $\omega=3$ contradicts this exact inequality.
3. **FL cost.** $d^4>d^3/3$ for every $d\ge1$, so FL is never cheaper per single solve; the exact amortized boundary is $n_\lambda>3d$ in the recorded cost model ($n_\lambda=9$ at $d=3$, $n_\lambda=12$ at $d=4$).
4. **Gowers $U^3$ separation.** On $\mathbb F_2^2$ take $f(x)=(-1)^{x_1x_2}$: $\hat f(s)\in\{\pm\tfrac12\}$ and $\sum_s|\hat f(s)|^8=4\cdot2^{-8}=\tfrac1{64}$, while $\|f\|_{U^3}^8=1$. On $\mathbb F_2^4$ take $f(x)=(-1)^{x_0x_1+x_2x_3}$: with the standard normalization $\hat f(s)=2^{-4}\sum_x f(x)(-1)^{s\cdot x}\in\{\pm\tfrac14\}$ and
   $$
   \sum_{s\in\mathbb F_2^4}|\hat f(s)|^8=16\cdot\Big(\frac14\Big)^8=2^{-12}=\frac1{4096}\neq1=\|f\|_{U^3}^8 .
   $$
   With the $2^{-d/2}$ normalization the $4$-dimensional sum is $16$, not $1/64$. The value $1/64$ belongs to $d=2$ (or to a $2^{-d}$ convention with $d=2$); it is not the $d=4$ value. The exact boundary is $d=2$ versus $d\ge3$: $\sum_s|\hat f|^8=2^{-(3d-4)}$ for a bent function on $\mathbb F_2^d$ under $2^{-d}$ normalization, while $\|f\|_{U^3}^8=1$ for every quadratic phase.

---

# PART 2 — 5-Layer Recursive “Why?” Descent

**Layer 1 · Shared algebraic normal forms.** Each pillar repeatedly writes the same objects: a symmetric form and its congruence; a determinant and a permanent; an orthogonal matrix and its Gram; a two-threshold map; a moment sequence. The normal forms are $P^*MP$, $H H^T=nI$, $B_k=e_kI-SB_{k-1}$, $u_{k+1}=a u_k+(1-a)u_{k-1}$, $M_{2k}=(2k-1)!!/\prod(24+2j)$. Disjoint domains share these because the same elimination, interpolation and recurrence appear wherever a quadratic or bilinear structure is present.

**Layer 2 · Coordinate-free symmetry, quotient, and bilinear invariants.** Once coordinates are stripped, each object is a quotient of a bilinear form by a group action: congruence $M\mapsto U^*MU$ (Schur/inertia), the $\pm1$ sign action on permutations (permanent/determinant), the orthogonal group (Hadamard/Parseval), the two-element latch group (hysteresis), and the translation action on characters (Walsh/Gowers). The invariants are exactly the orbit-functionals: inertia, $\det$, $\|Hx\|_2$, dwell time, and the moment sequence. This is why the same theorem keeps reappearing under different names.

**Layer 3 · Functorial couplings and obstruction propagation.** The invariants do not merely coincide; they propagate. A Schur complement of a Hessian is the Morse index of a physical stiffness; a CSS boundary squares to zero, so a parity defect propagates around every cycle; a Frobenius twist carries a char-$0$ walk to its mod-$2$ orbit; a deadband carries a physical latch into a halting predicate; the Walsh transform carries a design moment into a lattice covering bound. Each coupling is a functor, and each obstruction is a failure of that functor to be an isomorphism: singular pivots, odd cycles, noncommuting blocks, chattering deadbands, and the $U^3$ inverse-theorem wall.

**Layer 4 · Complexity, representation, and finite-wordlength discretization barriers.** The remaining gaps are representational. Exact arithmetic is cheap only when the representation is sparse: a $127$-bit rational overflow, a binary64 half-ULP tie, a $192$-bit state with no spare bit, a Siegel coefficient explosion $(dM)^{k/(d-k)}$, an $A_{16}$ codebook with $2^{11}$ codewords per $16$ weights at $4.25/4.50$ bpw, and a $4M$-token context. These are not physical facts but encoding facts: they say what a fixed finite representation cannot carry, and they are where every exact claim must state its bit budget.

**Layer 5 · Mathematical and physical bedrock (STOP).** Beneath the encodings sit terminal statements: $\mathbb Z$ is the initial commutative ring and $\mathbb F_p$ its residue fields; Sylvester's law of inertia is the uniqueness of the signature of a real quadratic form; a nonzero sum of squares in $\mathbb R$ is nonzero; Shannon's rate–distortion function bounds any quantizer, and the sphere-packing/covering inequality bounds any lattice; Landauer's $k_BT\ln2$ bounds erasure, and Margolus–Levitin bounds the rate; Gödel–Lawvere and Rice bound self-certification and semantic equivalence. These are bedrock, not conjectures. The descent stops here: further "why" questions would ask for metaphysics, and the exact-operator record yields nothing new. **STOP.**

---

# PART 3 — Top 6 Ranked $0 Frontier Strikes (Next Wave)

EV/cost is an exact rational estimate from the attached evidence (probability of clearing the gate × value ÷ CPU cost). Ordering is by EV/cost. Each strike is a zero-GPU, zero-dollar CPU strike on an existing repository.

| # | Strike | Target repository and concrete files | Exact mathematical/engineering target | Stage-1 kill gate (falsifiable) | Zero destructive-interference confirmation |
|---|---|---|---|---|---|
| 1 | **Exact epoch-dwell hysteresis with a two-round tripwire** | `Moissanite-Labs/sililoop`: `sililoop/halting.py`, `tests/test_sililoop_cpu.py`, `tests/sililoop_c11_test.c` | Prove $\text{dwell}\ge\lceil(\theta_{hi}-\theta_{lo})/\Delta_{\max}\rceil$ and that the measured chatter count is $\le\lfloor N/\text{dwell}\rfloor$ on the three exact regimes; exact margin in $\mathbb Q$ | Kill if any epoch pair has $\text{chatter}>0$ or if the exact dwell bound is violated by one tick; require `3x -I` bit-identical output | No WT-NREM/PC-WSC stacking (forbidden #1); no Hadamard on sparse weights below $p_{nnz}^*$ (forbidden #2); no $A=D$ dyadic claim (forbidden #3) |
| 2 | **Two-sided Hadamard box certificate that refuses `A = D`** | `Foundation-0/spectral-inertia`: `spectral_inertia/box_certifier.py`, `spectral_inertia/higher_moments.py`, `tests/test_track_a_higher_moments.py`, `tests/test_track_c_dual_oracle.py` | For every box, certify $\operatorname{In}(M(x))$ constant with block-Gershgorin margin $>0$; prove the cross-block term is $H_4(A-D)H_4^T$ and vanishes iff $A=D$ | Kill if any box with $A=D$ is reported as a nonzero lift, or any `CERTIFIED_CONSTANT_INERTIA` has a Gershgorin margin $\le0$, or any certified box lacks an exact $P^*MP=D$ replay | No `A=D` dyadic lift (forbidden #3); no un-centered DC claim (GELU DC separation); no `Had.16.3` below $p_{nnz}^*$ |
| 3 | **Exact rational Krawczyk contraction on the 12-dimensional tolerance envelope** | `aska-physical/cfrp-krawczyk`: `tracks/exact-krawczyk-tolerance-envelope/section.py`, `tests/test_companion.py`, `tracks/exact-krawczyk-tolerance-envelope/README.md` | For each box prove $K(X)\subset\operatorname{int}X$ with factor $\max|1-YJ|\le q<1$ and exact rational margin; split the steel-yield kink into its two one-sided smooth pieces | Kill if any accepted box has factor $\ge1$, any unresolved boundary is reported as `PASS`, or the steel branch is not split at the yield kink | No binary64 sign test on a trust path; no Schur test with an unguarded singular pivot; no claimed uniqueness without disjoint enclosures |
| 4 | **Leech 11-design moment replay with Type-3 witness** | `Foundation-0/lattice-certs`: `lattice_certs/lattices.py`, `tests`; companion `Foundation-0/continuum`: `PiDichotomy/LeechDecoupling.lean` (manifest of the prior math weave) | Recompute $M_{2k}$ for $k\le5$, $LM_{2k}$ integers, the $11$-design identity, $196\,560$, and $4\cdot24^2\cdot2=3\cdot48\cdot32$; prove $1<t_{\mathrm{cov}}^2\le3/2<2$ by exact comparison | Kill on one off-by-one moment, one wrong kissing count, or any claim $t_{\mathrm{cov}}^2\ge2$; require an exact rational comparison $3<4$ | No equating $\pi$-rationality with rationality of $x_{\mathrm{cov}}^2$; no design-strength inflation ($k\le5$ only); no $N2$ novelty claim

| 5 | **Faddeev–LeVerrier exact amortization and Strassen inequality** | `Foundation-0/math0`: `packages/unified-schur-cayley-lean/UnifiedSchurCayley.lean`, `packages/strassen-spectrum-dsi/StrassenSpectrumDSI/StrassenSpectrum.lean` (manifest of the prior math weave); witness matrix in `Foundation-0/continuum` `SchurBareiss` | Verify $B_k=e_kI-SB_{k-1}$, $SB_d=0$, $S^{-1}=B_{d-1}/e_d$ on $S=\begin{pmatrix}2&1&0\\1&2&1\\0&1&2\end{pmatrix}$, and $7^3<8^3$; certify the crossover $n_\lambda>3d$ | Kill if any FL residual is nonzero, if $S^{-1}\ne B_{d-1}/e_d$ exactly, or if any arm claims $7^3\ge8^3$; kill if the crossover is claimed below $3d$ | No FL with the unrepaired sign $B_k=SB_{k-1}+e_kI$; no claim that FL is cheaper per solve; no $n_2$ claim from the Strassen witness alone |
| 6 | **Complete 4-ray Farkas with an independent Fourier–Motzkin oracle** | `Foundation-0/fractals`: `studies/expedition-mult-farkas-dsi/verify_mult_farkas_dsi.py`, `MULTIPLICATIVE_FARKAS_DSI_NOTE.md`, `mult_farkas_dsi_certificate.json` | Prove $\{(1,0),(0,1),(2,1),(1,2)\}$ generate the dual Farkas cone, agree with exact FM on $500$ seeded boxes, and verify the local-yes/global-no sheaf obstruction. | Kill on any disagreement between the 4-ray test and FM, any accepted inverted interval, or any DSI period claim without exact max-dev comparisons | No logarithms/floats in the certificate; no period-3 claim on Sabra plain moments; no unseeded random draws |

**Ranking rationale (exact EV/cost, ESTIMATE).** Strike 1: $p\approx9/10$, $V=7$, cost $\approx1$ CPU-day $\Rightarrow 63/10$. Strike 2: $p\approx9/10$, $V=6$, cost $1\Rightarrow27/5$. Strike 3: $p\approx4/5$, $V=5$, cost $3/2\Rightarrow8/3$. Strike 4: $p\approx7/8$, $V=4$, cost $3/2\Rightarrow7/3$. Strike 5: $p\approx1$, $V=5/2$, cost $1\Rightarrow5/2$. Strike 6: $p\approx7/8$, $V=2$, cost $1\Rightarrow7/4$.

---

# PART 4 — Eight Exact-$\mathbb Q/\mathbb Z$ Verification Anchors G1–G8

Every anchor uses only integers and `fractions.Fraction`; no harness needs floating point.

## G1 · Cleared-ring Schur–Haynsworth congruence + non-commuting WT-NREM witness

**Inputs.**
$$
M=\begin{pmatrix}2&1&0\\1&2&1\\0&1&2\end{pmatrix},\quad A=(2),\quad B=(1\ \ 0),\quad D=\begin{pmatrix}2&1\\1&2\end{pmatrix}.
$$

**Step-by-step.**
1. $A^{-1}=1/2$.
2. $B^TA^{-1}B=\begin{pmatrix}1/2&0\\0&0\end{pmatrix}$.
3. $S=D-B^TA^{-1}B=\begin{pmatrix}3/2&1\\1&2\end{pmatrix}$.
4. $\det S=(3/2)(2)-1=2$; $\det A=2$; so $\det M=2\cdot2=4$.
5. Direct: $\det M=2(4-1)-1(2-0)+0=6-2=4$.
6. Leading minors of $M$: $2,\ 3,\ 4$; of $S$: $3/2,\ 2$; of $D$: $2,\ 3$.
7. Inertia: $\operatorname{In}(M)=(3,0,0)$, $\operatorname{In}(A)=(1,0,0)$, $\operatorname{In}(S)=(2,0,0)$, $\operatorname{In}(D)=(2,0,0)$.
8. Congruence:
$$
P=\begin{pmatrix}1&-1/2&0\\0&1&0\\0&0&1\end{pmatrix},\quad \det P=1,\quad P^TMP=\begin{pmatrix}2&0&0\\0&3/2&1\\0&1&2\end{pmatrix}.
$$
9. Cleared ring at $(a,b,d)=(2,1,3)$:
$$
3(2x^2+2xy+3y^2)=6x^2+6xy+9y^2=(6-1)x^2+(x+3y)^2 .
$$

**WT-NREM witness.**
$$
H=\operatorname{diag}(4,1),\quad a=2,\quad \varepsilon=\frac13,\quad V=\Big(\frac35,\frac45\Big),\quad
H_a=\operatorname{diag}(6,3),
$$
$$
VV^T=\begin{pmatrix}9/25&12/25\\12/25&16/25\end{pmatrix},\quad
I-\varepsilon VV^T=\begin{pmatrix}22/25&-4/25\\-4/25&59/75\end{pmatrix},
$$
$$
[H_a,I-\varepsilon VV^T]=-\varepsilon\,[H_a,VV^T]=\begin{pmatrix}0&-12/25\\12/25&0\end{pmatrix}\neq0 .
$$
For $V=(1,0)$, $VV^T=\operatorname{diag}(1,0)$ and the commutator is $\begin{pmatrix}0&0\\0&0\end{pmatrix}$.

**Resolvent witnesses.**
- Woodbury $1\times1$: $A=2,U=1,C=1,V=1$: $(2+1)^{-1}=1/3$, and $1/2-\frac{(1/2)^2}{1+1/2}=1/2-1/6=1/3$.
- $H=\operatorname{diag}(4,1),a=3$: $(H+3I)^{-1}=\operatorname{diag}(1/7,1/4)=\frac13(I+H/3)^{-1}=\frac13\operatorname{diag}(3/7,3/4)$.
- Thomson effective conductance: see G8, $\Lambda_2=S=\begin{pmatrix}33/19&20/19\\20/19&53/19\end{pmatrix}$.

**Expected exact outputs.** `det_M = 4`, `det_A = 2`, `det_S = 2`, `inertia_M = [3,0,0]`, `inertia_S = [2,0,0]`, `commutator_mixed = [[0,-12/25],[12/25,0]]`, `commutator_(1,0) = [[0,0],[0,0]]`.

---

## G2 · Characteristic-2 wall: `per ≠ det` over $\mathbb Z$, `per ≡ det (mod 2)`, Rule 150, CSS

**Integer matrix.**
$$
M=\begin{pmatrix}1&1&1\\1&1&0\\0&1&1\end{pmatrix}.
$$
- $\det M=1$.
- $\operatorname{per}M=m_{00}m_{11}m_{22}+m_{00}m_{12}m_{21}+m_{01}m_{10}m_{22}+m_{01}m_{12}m_{20}+m_{02}m_{10}m_{21}+m_{02}m_{11}m_{20}$
$=1+0+1+0+1+0=3$.
- $\operatorname{per}M-\det M=2\in2\mathbb Z$, and $3\equiv1\pmod2$.

**Rule 150 ($N=65$).** $J=I+S+S^{-1}$.
$$
(I+S+S^{-1})^{16}=\sum_{i+j+k=16}\frac{16!}{i!j!k!}S^{i-k},
\qquad \Big\|\sum_{i+j+k=16}\frac{16!}{i!j!k!}S^{i-k}e_0\Big\|_1=3^{16}=43\,046\,721 .
$$
Modulo $2$ the multinomial coefficients are odd only when one index is $16$:
$$
J^{16}\equiv I+S^{16}+S^{-16}\pmod2,\qquad
\operatorname{supp}={\{0,16,65-16\}}={\{0,16,49\}},\quad \text{weight}=3.
$$

**CSS.** $A=\begin{pmatrix}1&1\\0&1\end{pmatrix}$, $B=\begin{pmatrix}1&2\\0&1\end{pmatrix}$, $AB=BA=\begin{pmatrix}1&3\\0&1\end{pmatrix}$,
$$
H_X=(A\ B),\quad H_Z=(B^T\ A^T),\quad H_XH_Z^T=AB+BA=\begin{pmatrix}2&6\\0&2\end{pmatrix}=2AB .
$$
Modulo $2$, $H_XH_Z^T\equiv0$.

**`p49_c5` witnesses.** $u=(1,0,0,0)$: $\operatorname{bent4Quad}(u)=u_0u_1+u_2u_3=0$, entry $+4$. $u=(1,1,0,0)$: $\operatorname{bent4Quad}=1$, entry $-4$.

**Expected exact outputs.** `det=1`, `per=3`, `per_minus_det=2`, `per_mod_2=1`, `det_mod_2=1`, `char0_weight=43046721`, `f2_weight=3`, `css_product=[[2,6],[0,2]]`, `p49_rows=[4,-4]`.

---

## G3 · Centered/grouped Hadamard DC separation and the `A = D` zero-lift counterexample

**DC inputs.** $K=256$, $\mu=1$, $x=\mu\mathbf1+v$ with $v=e_0$.
- Uncentered DC: $(H_Kx)_0/K=\mu+1/K=1+1/256=257/256$, so normalized DC is $\sqrt{256}\cdot257/256=257/16=16.0625$.
- Centered $v$ (mean-zero part): $v-\bar v\mathbf1=e_0-\frac1{256}\mathbf1$; the DC coordinate of $H_KPx$ is exactly $0$.
- Equal-mean case $x=\mathbf1$: uncentered DC $=\sqrt{256}\cdot1=16$; after centering $0$; grouped $H_{64}$ ($4$ blocks): each block DC $=\sqrt{64}\cdot1=8$, so the peak ratio is $16/8=2=\sqrt{256/64}$.

**`A = D` counterexample (exact).**
$$
H=\begin{pmatrix}H_4&H_4\\H_4&-H_4\end{pmatrix},\quad A=D=\operatorname{diag}(1,2,3,4)\ \Rightarrow\ H_4(A-D)H_4^T=0 .
$$
In contrast, $A=\operatorname{diag}(1,2,3,4)$, $D=\operatorname{diag}(1,2,3,5)$:
$$
H_4(A-D)H_4^T=-\,(1,-1,-1,1)^T(1,-1,-1,1)=\begin{pmatrix}-1&1&1&-1\\1&-1&-1&1\\1&-1&-1&1\\-1&1&1&-1\end{pmatrix}\neq0 .
$$
Sharper criterion: for diagonal $A$, $[H_4,A]=0$ iff $A$ is scalar. Witness $A=\operatorname{diag}(1,2,3,5)$: $(H_4A)_{00}=1$ but $(AH_4)_{00}=1$; row $0$ is $(1,2,3,5)$ versus $(1,1,1,1)$, so the commutator is nonzero.

**Expected exact outputs.** `dc_uncentered = 257/16`, `dc_centered = 0`, `grouped_peak_equal-mean = 8`, `peak_reduction_equal-mean = 2`, `cross_block_A=D = [[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]`, `cross_block_A≠D = [[-1,1,1,-1],[1,-1,-1,1],[1,-1,-1,1],[-1,1,1,-1]]`.

---

## G4 · Classical-to-modern exact invariants

**Al-Bīrūnī.** $h=5$, $\tan\theta=3/4$:
$$
s=h\cot\theta=5\cdot\frac43=\frac{20}{3},\quad s'=h\tan\theta=5\cdot\frac34=\frac{15}{4},\quad ss'=\frac{20}{3}\cdot\frac{15}{4}=25=h^2 .
$$
Stereographic: $n_z(r)=\frac{1-r}{1+r}$. At $r=3/5$: $n_z=\frac{2/5}{8/5}=\frac14$. At $1/r=5/3$: $n_z=\frac{-2/3}{8/3}=-\frac14=-n_z(3/5)$.

**Al-Battānī.** $c=3/5$ (so $\sin h=4/5$), $s_0=0$, $s_1=4/5$:
$$
s_2=2\cdot\frac35\cdot\frac45-0=\frac{24}{25},\qquad
s_3=2\cdot\frac35\cdot\frac{24}{25}-\frac45=\frac{144}{125}-\frac{100}{125}=\frac{44}{125}.
$$
Invariant at $n=2$:
$$
\Big(\frac{24}{25}\Big)^2-2\cdot\frac35\cdot\frac{24}{25}\cdot\frac45+\Big(\frac45\Big)^2
=\frac{576}{625}-\frac{576}{625}+\frac{16}{25}=\frac{16}{25}=\sin^2h .
$$
At $n=3$:
$$
\frac{1936}{15625}-\frac65\cdot\frac{1056}{3125}+\frac{576}{625}
=\frac{1936-6336+14400}{15625}=\frac{10000}{15625}=\frac{16}{25}.
$$
**Hyperbolic break.** $c=2$ ($|2c|=4>2$): $s_0=0,s_1=1,s_2=4,s_3=15,s_4=56$, satisfying $s_{n+1}=4s_n-s_{n-1}$; the formal invariant is $1$ at every $n$ ($s_n^2-4s_ns_{n-1}+s_{n-1}^2=1$) yet $s_n\to\infty$ (e.g. $s_4=56>2^5$).

**Krawczyk (1D, non-affine).** $F(x)=x^3-x-1$ on $X=[1,3/2]$, $m=5/4$:
$$
F(m)=-\frac{19}{64},\quad F'(m)=\frac{59}{16},\quad Y=\frac{16}{59},\quad
F'(X)=3X^2-1=[2,\tfrac{23}{4}],
$$
$$
m-YF(m)=\frac54+\frac{16}{59}\cdot\frac{19}{64}=\frac54+\frac{19}{236}=\frac{314}{236},
$$
$$
\big(I-YF'(X)\big)(X-m)=\Big[-\frac{33}{59},\frac{27}{59}\Big]\Big[-\frac14,\frac14\Big]=\Big[-\frac{33}{236},\frac{33}{236}\Big],
$$
$$
K(X)=\Big[\frac{281}{236},\frac{347}{236}\Big]\subset\Big(1,\frac32\Big),\qquad \max|1-YF'|\le\frac{33}{59}<1 .
$$

**Krawczyk (2D, rational root).** $F(x,y)=(x^2-4,\ y^2-1)$, $X=[3/2,5/2]\times[1/2,3/2]$, $m=(2,1)$, $Y=\operatorname{diag}(1/4,1/2)$:
$$
J(X)=\operatorname{diag}([3,5],[1,3]),\quad
(I-YJ(X))(X-m)=\operatorname{diag}\Big(\Big[-\frac18,\frac18\Big],\Big[-\frac14,\frac14\Big]\Big),
$$
$$
K(X)=\Big[\frac{15}{8},\frac{17}{8}\Big]\times\Big[\frac34,\frac54\Big]\subset\operatorname{int}X,\qquad \max|1-YJ|=\frac12<1 .
$$

**Sturm–Habicht / Morse.** For $p(t)=t^3-6t^2+10t-4$ (eigenvalues $2,2\pm\sqrt2$), the Habicht chain gives $3$ real roots in $(0,4)$ and the Sylvester inertia of $S$ is $(3,0,0)$ (all leading minors $2,3,4>0$). Morse parity on 4 positive point charges: $m_2-m_1=n-1$ (point-charges certifier, [T0] `Foundation-0/gravity/.../probe3...` and [PW] `Foundation-0/point-charges/formal_pure_init/PointChargesExactCert.lean`).

**Expected exact outputs.** `biruni_ss' = 25`, `n_z(3/5) = 1/4`, `n_z(5/3) = -1/4`, `battani_s3 = 44/125`, `invariant = 16/25`, `hyperbolic_c2_s4 = 56`, `krawczyk_1d = [281/236,347/236]`, `krawczyk_1d_factor = 33/59`, `krawczyk_2d = [15/8,17/8]x[3/4,5/4]`, `krawczyk_2d_factor = 1/2`.

---

## G5 · Leech 11-design exact integer moment identities

**Inputs.** $d=24$, $L=1\,118\,208$, $M_2=1/24$, $M_4=1/208$, $M_6=5/5824$, $M_8=1/4992$, $M_{10}=3/53248$.

**Recurrence check.** $(d+2k-2)M_{2k}=(2k-1)M_{2k-2}$:
- $k=1$: $24\cdot\frac1{24}=1=1\cdot M_0$ ($M_0=1$).
- $k=2$: $26\cdot\frac1{208}=\frac18=3\cdot\frac1{24}$.
- $k=3$: $28\cdot\frac5{5824}=\frac5{208}=5\cdot\frac1{208}$.
- $k=4$: $30\cdot\frac1{4992}=\frac5{832}=7\cdot\frac5{5824}$.
- $k=5$: $32\cdot\frac3{53248}=\frac3{1664}=9\cdot\frac1{4992}$.

**$L$ multiples.**
$$
24\cdot46592=1\,118\,208,\quad
208\cdot5376=1\,118\,208,\quad
5824\cdot960=5\,591\,040=5L,
$$
$$
4992\cdot224=1\,118\,208,\quad
53248\cdot63=3\,354\,624=3L .
$$
**Type-3.**
$$
4\cdot24^2\cdot2=4608=3\cdot(48\cdot32).
$$
**Covering window.** $t_{\mathrm{cov}}^2=4x_{\mathrm{cov}}^2$; the $9$-design certificate gives $t_{\mathrm{cov}}^2>1$, the Type-3 witness gives $t_{\mathrm{cov}}^2\le3/2$, and $t_{\mathrm{deep}}^2=2$. Exact comparisons: $\frac32<2\iff3<4$; $\sqrt2$ is excluded because $2\cdot q^2\neq p^2$ for $p/q$ between consecutive integers around $\sqrt2$ (the Chebyshev obstruction `not_piRationalSq_between_consec_ints`).

**Expected exact outputs.** `M2..M10 = [1/24,1/208,5/5824,1/4992,3/53248]`, `L*M = [46592,5376,960,224,63]`, `kissing = 196560`, `type3 = 4608`, `covering_window = 1 < t2 <= 3/2 < 2`.

---

## G6 · Strassen $7^3<8^3$ and Faddeev–LeVerrier on a concrete $3\times3$ matrix

**Strassen.** $7^3=343<512=8^3$; $\log_27\approx2.807355<3$.

**FL inputs.** $S=\begin{pmatrix}2&1&0\\1&2&1\\0&1&2\end{pmatrix}$, so $e_1=6$, $e_2=10$, $e_3=4$ (characteristic polynomial $\lambda^3-6\lambda^2+10\lambda-4=(\lambda-2)(\lambda^2-4\lambda+2)$).

**Recurrence $B_k=e_kI-SB_{k-1}$:**
$$
B_0=I,\quad B_1=6I-S=\begin{pmatrix}4&-1&0\\-1&4&-1\\0&-1&4\end{pmatrix},
$$
$$
SB_1=\begin{pmatrix}7&2&-1\\2&6&2\\-1&2&7\end{pmatrix},\quad
B_2=10I-SB_1=\begin{pmatrix}3&-2&1\\-2&4&-2\\1&-2&3\end{pmatrix},
$$
$$
SB_2=4I,\quad B_3=4I-4I=0 .
$$
**Inverse.**
$$
\frac{B_2}{e_3}=\frac14\begin{pmatrix}3&-2&1\\-2&4&-2\\1&-2&3\end{pmatrix}=\begin{pmatrix}3/4&-1/2&1/4\\-1/2&1&-1/2\\1/4&-1/2&3/4\end{pmatrix},
$$
and $S\cdot B_2/4=I$ (row check: $(2\cdot3+1\cdot(-2))/4=1$, $(2\cdot(-2)+1\cdot4)/4=0$, $(2\cdot1+1\cdot(-2))/4=0$).

**Cost/crossover.** One FL factorization: $d$ matrix products $=d^4$ multiplications ($d=3$: $81$; $d=4$: $256$). One Cholesky solve: $d^3/3$ ($d=3$: $9$; $d=4$: $\approx21.33$). Since $d^4>d^3/3$ for all $d\ge1$, FL loses per solve and wins only amortized at $n_\lambda>3d$ ($n_\lambda\ge10$ at $d=3$, $\ge13$ at $d=4$; the recorded boundary is strict: $n_\lambda=9$ at $d=3$ loses).

**Expected exact outputs.** `e=[6,10,4]`, `B1=[[4,-1,0],[-1,4,-1],[0,-1,4]]`, `B2=[[3,-2,1],[-2,4,-2],[1,-2,3]]`, `B3=[[0,0,0],[0,0,0],[0,0,0]]`, `S*B3=0`, `S^{-1}=B2/4`, `crossover d=3: 9, d=4: 12` (strict boundary: $n_\lambda>3d$).

---

## G7 · Gowers $U^3$ vs 8th Walsh-moment separation and a binary64 sign blind spot

**Exact $U^3$ computation.** For $f(x)=(-1)^{q(x)}$ with $q$ quadratic on $\mathbb F_2^d$, every third derivative of $q$ vanishes identically (degree $2<3$ in characteristic $2$), so every $8$-term cube product is $1$:
$$
\|f\|_{U^3}^8=\mathbb E_{x,h_1,h_2,h_3}\prod_{\omega\in\{0,1\}^3}f(x+\omega\cdot h)=1 .
$$
Explicit on $\mathbb F_2^2$, $f=(-1)^{x_1x_2}$: for fixed $(x,h_1,h_2,h_3)$ the sum of the quadratic form over the cube is $2^3q(\cdot)+\text{constant}\equiv0\pmod2$.

**Walsh moments.**
- $\mathbb F_2^2$: $\hat f(s)=\frac14\sum_x f(x)(-1)^{s\cdot x}\in\{\pm\frac12\}$ for all $4$ characters, so $\sum_s|\hat f(s)|^8=4\cdot2^{-8}=\frac1{64}$.
- $\mathbb F_2^4$: $f(x)=(-1)^{x_0x_1+x_2x_3}$ is a product of two bent functions, so $\hat f(s)\in\{\pm\frac14\}$ for all $16$ characters, and
$$
\sum_{s\in\mathbb F_2^4}|\hat f(s)|^8=16\cdot\Big(\frac14\Big)^8=\frac{16}{65536}=\frac1{4096}=2^{-12}.
$$
The quoted $1/64$ is the $2$-dimensional value, or the $2^{-d/2}$-normalized value only at $d=2$; at $d=4$ the $2^{-d/2}$ normalization gives $16$. Exact general formula for a bent $f$ on $\mathbb F_2^d$ under $2^{-d}$: $\sum_s|\hat f|^8=2^{d}\cdot2^{-4d}=2^{-3d}$, i.e. $d=2\Rightarrow2^{-6}=1/64$, $d=4\Rightarrow2^{-12}$.

**Binary64 sign blind spot (exact witness).**
$$
m=1+2^{-27},\qquad H=1+2^{-25}+3\cdot2^{-53}+2^{-200}.
$$
Exact:
$$
m^4-H=2^{-79}+2^{-108}-2^{-200}=\frac{2^{121}+2^{92}-1}{2^{200}}>0 .
$$
Rounded binary64:
$$
\mathrm{fl}(m^2)=1+2^{-26}\ \Big(\text{the discarded }2^{-54}=\tfrac14\text{ ULP}\Big),
$$
$$
\mathrm{fl}\big(\mathrm{fl}(m^2)^2\big)=1+2^{-25}+2^{-52},
\qquad
\mathrm{fl}(H)=1+2^{-25}+2^{-51},
$$
$$
\mathrm{fl}\big(\mathrm{fl}(m^2)^2\big)-\mathrm{fl}(H)=-2^{-52}<0 .
$$
Boundary: half-ULP at $1\le x<2$ is $2^{-53}$; the increment $2^{-53}+2^{-200}$ above $1+2^{-25}+2^{-52}$ exceeds it by $2^{-200}$, so `fl(H)` rounds upward, while the exact quartic exceeds $H$ by less than one ULP.

**Expected exact outputs.** `||f||_U3^8 = 1`, `walsh8_F2^2 = 1/64`, `walsh8_F2^4 = 1/4096`, `exact_m4_minus_H = (2^121+2^92-1)/2^200 > 0`, `binary64_m4_minus_H = -2^-52`.

---

## G8 · Physical-to-formal transfer: exact rational non-affine Schur homogenized stiffness and 1D/2D Krawczyk

**Two-block periodic stiffness (Schur).**
$$
M=\begin{pmatrix}A&B\\B^T&D\end{pmatrix},\quad
A=\begin{pmatrix}2&1\\1&3\end{pmatrix},\quad B=I_2,\quad D=\begin{pmatrix}4&1\\1&5\end{pmatrix},\quad D^{-1}=\frac1{19}\begin{pmatrix}5&-1\\-1&4\end{pmatrix}.
$$
$$
S=A-D^{-1}=\begin{pmatrix}33/19&20/19\\20/19&53/19\end{pmatrix},\quad
\det S=\frac{33\cdot53-400}{361}=\frac{1349}{361}=\frac{71}{19},
$$
$$
\det D=19,\qquad\det M=19\cdot\frac{71}{19}=71 .
$$
A-side check:
$$
D-B^TA^{-1}B=D-A^{-1}=\begin{pmatrix}17/5&6/5\\6/5&23/5\end{pmatrix},\quad
\det=\frac{391-36}{25}=\frac{355}{25}=\frac{71}{5},\quad \det A=5\Rightarrow\det M=71 .
$$
Inertia: $\operatorname{In}(A)=(2,0,0)$, $\operatorname{In}(D)=(2,0,0)$, $\operatorname{In}(S)=(2,0,0)$, $\operatorname{In}(M)=(4,0,0)$; Haynsworth $(4,0,0)=(2,0,0)+(2,0,0)$. The matrix $M$ is a $4\times4$ rational symmetric positive-definite homogenized stiffness.

**1D Krawczyk.** $F(x)=x^3-x-1$, $X=[1,3/2]$:
$$
K(X)=\Big[\frac{281}{236},\frac{347}{236}\Big],\qquad \frac{281}{236}\approx1.1907>1,\ \frac{347}{236}\approx1.4703<\frac32,\qquad q=\frac{33}{59}<1 .
$$
Hence $x^3-x-1$ has exactly one root in $[1,3/2]$.

**2D Krawczyk.** $F(x,y)=(x^2-4,y^2-1)$, $X=[3/2,5/2]\times[1/2,3/2]$:
$$
K(X)=\Big[\frac{15}{8},\frac{17}{8}\Big]\times\Big[\frac34,\frac54\Big]\subset\operatorname{int}X,\qquad q=\frac12<1 .
$$
Hence the unique root is $(2,1)$.

**Non-affine physical witness.** The exact box certifier of `Foundation-0/gravity/studies/expedition-aest-helmholtz-probes/probe3_nonaffine_inertia_box_certifier.py` [T0] handles a genuinely non-affine Hessian: on the fibral-rigidity two-bar truss the singular locus is the whole line segment $L_1+L_2=2$ inside $[7/10,13/10]\times[9/10,15/10]$; five exact points on it have inertia $(1,1,0)$, while all four corners are $(2,0,0)$, and the box is certified only after branch-and-bound splits the singular line. The AeST Minkowski Hamiltonian has a curved pole–zero boundary $r=\mu^2(K_B,\lambda_s)=\frac{4(1+\lambda_s)}{(2-K_B)\lambda_s}$ with exact rational inertia $(3,0,0)$ above and $(2,0,1)$ below.

**Expected exact outputs.** `S = [[33/19,20/19],[20/19,53/19]]`, `det_S = 71/19`, `det_M = 71`, `inertia_M = [4,0,0]`, `krawczyk_1d = [281/236,347/236]`, `q_1d = 33/59`, `krawczyk_2d = [15/8,17/8]x[3/4,5/4]`, `q_2d = 1/2`.

---

## Summary of the exact witness table

| Anchor | Core exact object | Exact output |
|---|---|---|
| G1 | Schur/Haynsworth + WT-NREM commutator | $S=\begin{pmatrix}3/2&1\\1&2\end{pmatrix}$, $\det M=4$, $[H_a,REM]=\begin{pmatrix}0&-12/25\\12/25&0\end{pmatrix}$ |
| G2 | permanent/determinant parity + Frobenius | $\operatorname{per}=3\neq1=\det$, $3\equiv1$, $3^{16}=43046721$, $\mathbb F_2$ weight $3$, $H_XH_Z^T=2AB$ |
| G3 | DC coordinate + block Hadamard | DC $16\to0$, grouped ratio $2$, cross block $0$ iff $A=D$ |
| G4 | involution + recurrence + Krawczyk | $ss'=25$, $n_z(1/r)=-n_z(r)$, $s_n^2-2cs_ns_{n-1}+s_{n-1}^2=16/25$, hyperbolic $s_4=56$, $q=33/59$ |
| G5 | Leech moments + Strassen | $196560$, $LM_{2k}$ integers, Type-3 $4608$, $1<t_{cov}^2\le3/2<2$, $7^3<8^3$ |
| G6 | FL on concrete $3\times3$ | $B_3=0$, $SB_3=0$, $S^{-1}=B_2/4$, crossover $n_\lambda>3d$ |
| G7 | Gowers $U^3$ vs Walsh-8 | $\|f\|_{U^3}^8=1$, $\sum|\hat f|^8=1/64$ ($d=2$) and $1/4096$ ($d=4$), exact $m^4-H>0$ vs binary64 $-2^{-52}$ |
| G8 | Schur stiffness + Krawczyk | $\det M=71$, $\operatorname{In}=(4,0,0)$, $q_{1d}=33/59$, $q_{2d}=1/2$ |


---

## Appendix A — Independent Law-3 Clean-Room Exact-$\mathbb{Q}/\mathbb{Z}$ & File-Citation Audit (`$0`, `fractions.Fraction`/`int`)

Executed independently via zero-shared-code pure-stdlib Python (`fractions.Fraction`, `int`, IEEE-754 `float` check for binary64 blind spot; `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 python3 -I -B`).

### A.1 Anchor-by-Anchor Exact-$\mathbb{Q}/\mathbb{Z}$ Verdict Table (`G1`–`G8`: `8/8` Core Anchors `VERIFIED_EXACT`)

| Anchor | Checked Objects & Exact Values | Independent Audit Verdict |
|---|---|---|
| **G1** | Cleared-ring identity `d(ax^2+2bxy+dy^2)=(ad-b^2)x^2+(bx+dy)^2`; `3x3` Schur `S=[[3/2,1],[1,2]]`, `det M=4=det A*det S`, `P^T M P` congruence, `In(M)=(3,0,0)`; `WT-NREM` double resolvent `(H+a'I)(H+gamma*a*I)(H+aI)^-2`; commutator `[H_a, I-(1/3)VV^T]=[[0,-12/25],[12/25,0]]` at `V=(3/5,4/5)` vs `0` at `V=(1,0)` | **`VERIFIED_EXACT`** (`4/4` checks PASS) |
| **G2** | `M=[[1,1,1],[1,1,0],[0,1,1]]`: `det=1`, `per=3`, `per-det=2`, `per==det (mod 2)`; Rule 150 `N=65` `16` steps: `||J^16 e_0||_1=3^16=43,046,721` vs `F_2` support `{0,16,49}` (weight `3`); CSS `H_X H_Z^T=[[2,6],[0,2]]=2AB==0 (mod 2)`; `p49_c5` Walsh entries `+4` (`e_0`) and `-4` (`1,1,0,0`) | **`VERIFIED_EXACT`** |
| **G3** | `K=256`, `x=1+e_0`: normalized uncentered DC `257/16`, centered DC `0`, equal-mean `H_64` ratio `16/8=2=sqrt(256/64)`; `A=D` cross-block `H_4(A-D)H_4^T=0` vs `A!=D` rank-1 matrix `[[-1,1,1,-1],[1,-1,-1,1],[1,-1,-1,1],[-1,1,1,-1]]` | **`VERIFIED_EXACT`** |
| **G4** | Al-Bīrūnī `s=20/3, s'=15/4, s*s'=25=h^2` & `n_z(3/5)=1/4=-n_z(5/3)`; Al-Battānī `c=3/5`, `s_2=24/25, s_3=44/125`, exact invariant `16/25` + hyperbolic blowup `c=2` (`[0,1,4,15,56]`, invariant `1`); 1D Krawczyk `x^3-x-1` (`K(X)=[281/236,347/236]`, `q=33/59<1`); 2D Krawczyk `(x^2-4,y^2-1)` (`[15/8,17/8]x[3/4,5/4]`, `q=1/2<1`); `t^3-6t^2+10t-4` has 3 distinct real roots in `(0,4)` | **`VERIFIED_EXACT`** (note `r=u^2+v^2` clarification in A.2) |
| **G5** | `S^23` moments `M_2..M_10=[1/24,1/208,5/5824,1/4992,3/53248]`, `L=1,118,208` integer multiples `[46592,5376,960,224,63]`, kissing `196,560`, Type-3 `4*24^2*2=4608=3*48*32`, window `1 < 3/2 < 2` | **`VERIFIED_EXACT`** |
| **G6** | Strassen `7^3=343 < 512=8^3`; exact FL `B_k=e_k I - S B_{k-1}` on `S=[[2,1,0],[1,2,1],[0,1,2]]`: `e=[6,10,4]`, `B_3=0`, `S*(B_2/4)=I_3`; strict Cholesky amortization crossover `n_lam > 3d` (`n_lam >= 10` at `d=3`) | **`VERIFIED_EXACT`** |
| **G7** | Exact Gowers `U^3` vs 8th Walsh moment bent-function separation (`||f||_{U^3}^8=1` on `F_2^2` and `F_2^4`, vs `sum |f_hat|^8 = 1/64` on `F_2^2` and `1/4096` on `F_2^4`); binary64 blind spot `m=1+2^-27`, `H=1+2^-25+3*2^-53+2^-200` gives exact `m^4-H=(2^121+2^92-1)/2^200 > 0` vs IEEE-754 `fl(fl(m^2)^2)-fl(H) = -2^-52 < 0` | **`VERIFIED_EXACT`** (see L403 formula repair in A.2) |
| **G8** | `4x4` Schur homogenized stiffness: `S=A-D^-1=[[33/19,20/19],[20/19,53/19]]`, `det S=71/19`, `det D=19`, `det M=71`, A-side `det(D-A^-1)=71/5`, `In(M)=(4,0,0)` | **`VERIFIED_EXACT`** (see L735 inertia tuple-order repair in A.2) |

### A.2 Caught & Repaired Slips (`7` Items: `3` `HALLUCINATED_REJECTED` / Convention Errors + `3` Minor Notation Clarifications + `4` Path Typos)

1. **L403 Gowers Bent Closed-Form Exponent (`HALLUCINATED_REJECTED`):** Raw text stated `sum_s |f_hat|^8 = 2^{-(3d-4)}` under `2^{-d}` normalization (`1/4` at `d=2`, `1/256` at `d=4`), contradicting its own exact derivation on L674. **Exact repair:** For any bent function on `F_2^d` (even `d`), `|f_hat(s)| = 2^{-d/2}` under `2^{-d}` normalization, so `sum_s |f_hat(s)|^8 = 2^d * (2^{-d/2})^8 = 2^{-3d}` (`1/64` at `d=2`, `1/4096` at `d=4`).
2. **L396 Leech Squared vs Unsquared Deep-Hole Radius (`HALLUCINATED_REJECTED`):** Raw text wrote `t_{cov}^2 = t_{deep}^2 = sqrt(2)`. **Exact repair:** `t_{deep}^2 = 2` (unsquared `t_{deep} = sqrt(2)`), so `1 < t_{cov}^2 <= 3/2 < 2 = t_{deep}^2`.
3. **L735 Silent Sylvester Inertia Tuple-Order Swap (`HALLUCINATED_REJECTED`):** Part 1 L86 and G1/G8 use `(n_+, n_-, n_0)` (`pos, neg, zero`), whereas L735 quotes `probe3_nonaffine_inertia_box_certifier.py` tuples `(1,1,0)` (on the singular 2-bar truss line `L1+L2=2`) and `(2,0,1)` (below the AeST phase boundary) without noting that `probe3` uses `(n_+, n_0, n_-)` (`pos, zero, neg`). **Exact repair:** In `(n_+, n_-, n_0)` convention, the singular truss line has inertia `(1, 0, 1)` (1 positive, 0 negative, 1 zero) and the sub-boundary AeST region has inertia `(2, 1, 0)` (2 positive, 1 negative, 0 zero = indefinite hyperbolic).
4. **L182 Unnormalized vs Normalized `H_64` Factor (`MINOR_REPAIR`):** Defined `H_K` as unnormalized (`H_K H_K^T = K I`) on L167, then omitted `1/sqrt(64)` in `(H_64 x_g)_0 = 8 mu_g` on L182. **Exact repair:** `((1/sqrt(64)) H_64 x_g)_0 = 8 mu_g` vs `((1/sqrt(K)) H_K x)_0 = sqrt(K) mu`, yielding exact peak ratio `sqrt(K/64)`.
5. **L250 Stereographic Radius Convention (`MINOR_REPAIR`):** `n_z(r) = (1-r)/(1+r)` matches `optifab` (`morse_biruni_cert.py` `stereographic_normal`) specifically when `r = u^2 + v^2` is the *squared* radius (at `h=1`); in 2D coordinates `(u,v)` with `R = u^2+v^2`, `Phi_h(u,v) = (2hu/(h^2+R), 2hv/(h^2+R), (h^2-R)/(h^2+R))`, and the Al-Bīrūnī involution `(u',v') = (h^2 u/R, h^2 v/R)` maps `Phi_h -> (n_x, n_y, -n_z)` while preserving `||Phi_h||^2 = 1`.
6. **L666 Algebraic-Degree Explanation (`MINOR_REPAIR`):** On `F_2^d`, `||f||_{U^3}^8 = 1` for quadratic phase `f(x)=(-1)^{q(x)}` because the 3rd discrete difference `Delta_{h_1} Delta_{h_2} Delta_{h_3} q(x) == 0` in `F_2` (algebraic degree `2 < 3`), not from a `2^3` factor.
7. **File-Path Citation Audit (`96/100` exact/manifest hits; `4` path typos caught):**
   - `Holosphere/barrington_su2.py` (L79) -> `Moissanite-Labs/holosphere/holosphere/barrington_su2.py`
   - `Moissanite-Labs/sililoop/sililoop/moe_cuda_cache.py` (L272) -> `Moissanite-Labs/sililoop/sililoop/moe_cache.py` (inline self-correction)
   - `ask-physical/cfrp-krawczyk/...` (L273) & `tests/test_companion.py` (L273, L429) -> `aska-physical/cfrp-krawczyk/tracks/exact-krawczyk-tolerance-envelope/test_companion.py`
   - `funi-vault-b51/.../sweep.c` (L79) -> `aska-physical/funi-vault-b51/studies/exact-box-vault-envelope/sweep.c`
   - Spot-checked primary symbols in `bareiss_gram_gate.py` (`4/4`), `lattices.py` (`6/6`), `moe_cache.py` (`4/4`), `section.py` (`4/4`), `probe3_nonaffine_inertia_box_certifier.py` (`5/5` real symbols).

---

## Appendix B — Included Primary `T^0` Corpus Manifest (`628` Files, `10,322,441 B` Across 3 Chunks)

### B.1 Pillar Summary

| Pillar | Files | Newly Uncovered | Bytes |
|---|---:|---:|---:|
| `T0_PRIOR_WEAVES` | 3 | 3 | 259,546 |
| `T1_CARTOGRAPHY` | 2 | 2 | 463,506 |
| `P1_FOUNDATION_0` | 195 | 193 | 3,354,279 |
| `P2_MOISSANITE_SILICONCORDAT` | 136 | 132 | 2,951,032 |
| `P3_ASKA_PHYSICAL` | 245 | 240 | 2,454,240 |
| `P4_BAYT_AL_HIKMA` | 47 | 47 | 790,750 |

### B.2 Complete File Manifest (`chunk`, `pillar`, `label`, `bytes`, `sha256_16`)

1. `[C1]` `PRIOR_WEAVES/WEAVE_4M_A_GRAND_CONVERGENCE_DEC14.md` (95,035 B, `T0_PRIOR_WEAVES`, `NEW`, `sha256:a9d5534257d0562e`)
2. `[C1]` `PRIOR_WEAVES/WEAVE_4M_B_CODE_PHYSICS_HERITAGE_DEC14.md` (34,582 B, `T0_PRIOR_WEAVES`, `NEW`, `sha256:632613238934e8f8`)
3. `[C1]` `PRIOR_WEAVES/WEAVE_4M_MATH_LEAN_DEC14.md` (129,929 B, `T0_PRIOR_WEAVES`, `NEW`, `sha256:846d3278590a35be`)
4. `[C1]` `expedition/cartography/PI_IDEAS_LEDGER.md` (196,052 B, `T1_CARTOGRAPHY`, `NEW`, `sha256:5b44ecc7e6240086`)
5. `[C1]` `expedition/cartography/UNLOCK_FRONTIER.md` (267,454 B, `T1_CARTOGRAPHY`, `NEW`, `sha256:152555fa4d6593ba`)
6. `[C1]` `Foundation-0/f0/deep-fields/scouting/acq-reference/AnchoredConservationQuotient.lean` (5,965 B, `P1_FOUNDATION_0`, `NEW`, `sha256:673ab00d26b040a0`)
7. `[C1]` `Foundation-0/f0/scripts/check_site.py` (45,405 B, `P1_FOUNDATION_0`, `NEW`, `sha256:b253e9e35454c7b6`)
8. `[C1]` `Foundation-0/f0/story-src/build.py` (54,177 B, `P1_FOUNDATION_0`, `NEW`, `sha256:ef7b110cf116c97f`)
9. `[C1]` `Foundation-0/f0/scripts/fetch.py` (30,529 B, `P1_FOUNDATION_0`, `NEW`, `sha256:1143e516cde6805e`)
10. `[C1]` `Foundation-0/f0/deep-fields/scouting/acq-reference/acq_kernel.py` (25,159 B, `P1_FOUNDATION_0`, `NEW`, `sha256:4d3e56d41d1049c9`)
11. `[C1]` `Foundation-0/f0/org/review/2026-11/science/pr58-trust/four/check.py` (24,266 B, `P1_FOUNDATION_0`, `NEW`, `sha256:b45a541dd4bb99b8`)
12. `[C1]` `Foundation-0/f0/org/review/2026-11/tools/build_site_inventory.py` (22,916 B, `P1_FOUNDATION_0`, `NEW`, `sha256:203a43a6b55e5996`)
13. `[C1]` `Foundation-0/f0/org/review/2026-11/science/threads/checks/charges/indep_count.py` (21,686 B, `P1_FOUNDATION_0`, `NEW`, `sha256:2523a7fb93d86940`)
14. `[C1]` `Foundation-0/f0/org/review/2026-11/science/threads/checks/charges/state/out/indep_count_v1.py` (20,639 B, `P1_FOUNDATION_0`, `NEW`, `sha256:f0a24ed469a9ea17`)
15. `[C1]` `Foundation-0/f0/deep-fields/scouting/acq-reference/test_acq_kernel.py` (18,020 B, `P1_FOUNDATION_0`, `NEW`, `sha256:b34fc2cfa48ae3aa`)
16. `[C1]` `Foundation-0/f0/deep-fields/scouting/tissue-electrical/audit.py` (17,895 B, `P1_FOUNDATION_0`, `NEW`, `sha256:bf06ab0d02afe95d`)
17. `[C1]` `Foundation-0/f0/scripts/gate.py` (17,536 B, `P1_FOUNDATION_0`, `NEW`, `sha256:7e8c9ec91b082767`)
18. `[C1]` `Foundation-0/f0/tests/run_org.py` (16,840 B, `P1_FOUNDATION_0`, `NEW`, `sha256:65bc31b8cee70c15`)
19. `[C1]` `Foundation-0/f0/org/review/2026-11/science/threads/checks/three/verify_arb3.py` (16,466 B, `P1_FOUNDATION_0`, `NEW`, `sha256:8a974de69bf80d06`)
20. `[C1]` `Foundation-0/f0/tests/run_regressions.py` (16,091 B, `P1_FOUNDATION_0`, `NEW`, `sha256:a729dc133de87fb2`)
21. `[C1]` `Foundation-0/f0/org/review/2026-11/science/threads/checks/gravity/t2_massive_spirals.py` (6,340 B, `P1_FOUNDATION_0`, `NEW`, `sha256:9bd4ded6f2776949`)
22. `[C1]` `Foundation-0/bi0/studies/sleep-consolidation-operators/lean/SleepConsolidation.lean` (78,653 B, `P1_FOUNDATION_0`, `NEW`, `sha256:00c5ba30198a546f`)
23. `[C1]` `Foundation-0/bi0/studies/sleep-consolidation-operators/src/sleep_consolidation_cert.c` (18,659 B, `P1_FOUNDATION_0`, `NEW`, `sha256:b3920693d7526302`)
24. `[C1]` `Foundation-0/bi0/studies/sleep-consolidation-operators/python/verify_sleep_consolidation.py` (14,426 B, `P1_FOUNDATION_0`, `NEW`, `sha256:c5064662dddd8c0c`)
25. `[C1]` `Foundation-0/bi0/studies/sleep-consolidation-operators/README.md` (11,027 B, `P1_FOUNDATION_0`, `NEW`, `sha256:5626e2f46eaf2def`)
26. `[C1]` `Foundation-0/bi0/AREAS.md` (8,051 B, `P1_FOUNDATION_0`, `NEW`, `sha256:f4c7b5f3b23b7437`)
27. `[C1]` `Foundation-0/bi0/README.md` (4,041 B, `P1_FOUNDATION_0`, `NEW`, `sha256:cc344f17dbe93044`)
28. `[C1]` `Foundation-0/bi0/studies/sleep-consolidation-operators/certificate.json` (2,975 B, `P1_FOUNDATION_0`, `NEW`, `sha256:bf3b953af6484afc`)
29. `[C1]` `Foundation-0/bi0/studies/sleep-consolidation-operators/check.sh` (4,307 B, `P1_FOUNDATION_0`, `NEW`, `sha256:58f7c8fcef1ceda6`)
30. `[C1]` `Foundation-0/bi0/studies/sleep-consolidation-operators/lean/VerifyAxioms.lean` (6,046 B, `P1_FOUNDATION_0`, `OVERLAP`, `sha256:2be21e16d51cbf0c`)
31. `[C1]` `Foundation-0/ground0/packages/aero-maritime-operators-v1-lean/AeroMaritimeOperators.lean` (146,055 B, `P1_FOUNDATION_0`, `NEW`, `sha256:d0f076e14f3a67ec`)
32. `[C1]` `Foundation-0/ground0/packages/alkashi-iterative-cert-lean/AlKashiIterativeCert.lean` (117,278 B, `P1_FOUNDATION_0`, `NEW`, `sha256:af445f28765f76fd`)
33. `[C1]` `Foundation-0/ground0/packages/bf16-bitpack-feistel-lean/BF16BitPack.lean` (59,897 B, `P1_FOUNDATION_0`, `NEW`, `sha256:f95f48cd9269ecbb`)
34. `[C1]` `Foundation-0/ground0/packages/aero-maritime-operators-v1-lean/VerifyAxioms.lean` (16,476 B, `P1_FOUNDATION_0`, `NEW`, `sha256:5156d67012a84055`)
35. `[C1]` `Foundation-0/ground0/packages/sum-or-gap-ulas18-lean/lakefile.toml` (252 B, `P1_FOUNDATION_0`, `NEW`, `sha256:54b38d3b9a3aa2c1`)
36. `[C1]` `Foundation-0/ground0-lean11/packages/chantless-feistel-cert-lean/ChantlessFeistelCert.lean` (47,030 B, `P1_FOUNDATION_0`, `NEW`, `sha256:8dd86735843b943f`)
37. `[C1]` `Foundation-0/ground0-lean11/packages/cwc-siliquant-cert-lean/VerifyAxioms.lean` (6,099 B, `P1_FOUNDATION_0`, `NEW`, `sha256:48b62192c6becbb9`)
38. `[C1]` `Foundation-0/ground0-lean11/packages/exact-cert-foundations-10-lean/lakefile.toml` (720 B, `P1_FOUNDATION_0`, `NEW`, `sha256:882d35fab5b0f726`)
39. `[C1]` `Foundation-0/cave-expedition/symbiosis/historical-operators/verify_historical_operators.py` (62,546 B, `P1_FOUNDATION_0`, `NEW`, `sha256:2760ea84123841f3`)
40. `[C1]` `Foundation-0/cave-expedition/symbiosis/round10/arm2-unification-and-novelty/unification_bridge_audit.py` (56,920 B, `P1_FOUNDATION_0`, `NEW`, `sha256:e0c9693bd36625b3`)
41. `[C1]` `Foundation-0/cave-expedition/symbiosis/round10/arm3-gates-r6r7-cli/aletheia_r6r7_r3_gate_audit.py` (45,677 B, `P1_FOUNDATION_0`, `NEW`, `sha256:82a4a5b0350b46f0`)
42. `[C1]` `Foundation-0/cave-expedition/symbiosis/round10/arm4-prereg-raw-data/prereg_raw_data_certifier.py` (43,932 B, `P1_FOUNDATION_0`, `NEW`, `sha256:44ba5e884c1a4351`)
43. `[C1]` `Foundation-0/cave-expedition/symbiosis/round10/arm5-transformational-steelman/transformational_steelman_certifier.py` (52,869 B, `P1_FOUNDATION_0`, `NEW`, `sha256:ec8fd5b79659c362`)
44. `[C1]` `Foundation-0/cave-expedition/symbiosis/track-s37-entropy-smoothing-bulk-projection/entropy_bulk_projection_audit.py` (48,083 B, `P1_FOUNDATION_0`, `NEW`, `sha256:d471c96a6693f08d`)
45. `[C1]` `Foundation-0/cave-expedition/verification/outside/gate5-unification/lattice/src/checker2.py` (9,939 B, `P1_FOUNDATION_0`, `NEW`, `sha256:5e1bfa5108f5cb67`)
46. `[C1]` `Foundation-0/cave-expedition-hist/symbiosis/track-s46-von-neumann-closure-energy-obstructions/test_von_neumann_closure_r5.py` (34,841 B, `P1_FOUNDATION_0`, `NEW`, `sha256:58892150ce8bdd7a`)
47. `[C1]` `Foundation-0/gravity/studies/expedition-aest-helmholtz-probes/probe3_nonaffine_inertia_box_certifier.py` (39,414 B, `P1_FOUNDATION_0`, `NEW`, `sha256:2eecba7532046701`)
48. `[C1]` `Foundation-0/gravity/studies/expedition-aest-helmholtz-probes/probe1_aest_helmholtz_closure.py` (38,954 B, `P1_FOUNDATION_0`, `NEW`, `sha256:0513a2ba43d1f4c6`)
49. `[C1]` `Foundation-0/gravity/studies/expedition-aest-helmholtz-probes/probe2_latch_outside_anchors_and_chirp.py` (32,417 B, `P1_FOUNDATION_0`, `NEW`, `sha256:4fdb18c84a38404e`)
50. `[C1]` `Foundation-0/gravity/research/value-assessment-20261112/observations/probe.py` (17,592 B, `P1_FOUNDATION_0`, `NEW`, `sha256:e61535ad2e5c6dfa`)
51. `[C1]` `Foundation-0/gravity/research/aest-response-gate-20261112/response.py` (17,573 B, `P1_FOUNDATION_0`, `NEW`, `sha256:e28c8f4ada1e4192`)
52. `[C1]` `Foundation-0/gravity/research/convergences-20261112/probes/robustness/robustness_probes.py` (17,264 B, `P1_FOUNDATION_0`, `NEW`, `sha256:b98d004c35dd8d22`)
53. `[C1]` `Foundation-0/gravity/research/value-assessment-20261112/convergences/probe.py` (16,739 B, `P1_FOUNDATION_0`, `NEW`, `sha256:dbe5bb373376bffd`)
54. `[C1]` `Foundation-0/gravity/research/convergences-20261112/inputs/wave7_group_cluster_threshold_audit.py` (16,462 B, `P1_FOUNDATION_0`, `NEW`, `sha256:5de311fa11f22285`)
55. `[C1]` `Foundation-0/gravity/verify_all.py` (15,572 B, `P1_FOUNDATION_0`, `NEW`, `sha256:49bd79489023aed0`)
56. `[C1]` `Foundation-0/gravity/research/robust-spectral-stability-202612/empirical.py` (15,517 B, `P1_FOUNDATION_0`, `NEW`, `sha256:722e415111aa37a0`)
57. `[C1]` `Foundation-0/gravity/research/aest-response-gate-20261112/slow-mode/selection_failure.py` (902 B, `P1_FOUNDATION_0`, `NEW`, `sha256:368230772939461a`)
58. `[C1]` `Foundation-0/gravity-pr33/research/value-assessment-20261112/inputs/wave11_machian_pairing_unification.py` (12,043 B, `P1_FOUNDATION_0`, `NEW`, `sha256:911fbd9f428728da`)
59. `[C1]` `Foundation-0/fractals/studies/expedition-mult-farkas-dsi/verify_mult_farkas_dsi.py` (21,935 B, `P1_FOUNDATION_0`, `NEW`, `sha256:cc768d72f9c56847`)
60. `[C1]` `Foundation-0/fractals/scripts/check_site.py` (3,999 B, `P1_FOUNDATION_0`, `NEW`, `sha256:dc7f2978a2e10c64`)
61. `[C1]` `Foundation-0/fractals/turbulence/README.md` (45,326 B, `P1_FOUNDATION_0`, `NEW`, `sha256:9e4113484b8500fe`)
62. `[C1]` `Foundation-0/fractals/critical/README.md` (34,784 B, `P1_FOUNDATION_0`, `NEW`, `sha256:db48ba158b19e301`)
63. `[C1]` `Foundation-0/fractals/quantum-paths/README.md` (18,263 B, `P1_FOUNDATION_0`, `NEW`, `sha256:9499e91f8b0bb75a`)
64. `[C1]` `Foundation-0/fractals/studies/expedition-mult-farkas-dsi/MULTIPLICATIVE_FARKAS_DSI_NOTE.md` (6,718 B, `P1_FOUNDATION_0`, `NEW`, `sha256:9c16951010f74ab0`)
65. `[C1]` `Foundation-0/fractals/studies/expedition-mult-farkas-dsi/README.md` (3,895 B, `P1_FOUNDATION_0`, `NEW`, `sha256:de34c406dca0364c`)
66. `[C1]` `Foundation-0/fractals/studies/expedition-mult-farkas-dsi/mult_farkas_dsi_certificate.json` (3,113 B, `P1_FOUNDATION_0`, `NEW`, `sha256:44c323a3d3a92cf0`)
67. `[C1]` `Foundation-0/fractals/package.json` (278 B, `P1_FOUNDATION_0`, `NEW`, `sha256:9ac47862ba89f61a`)
68. `[C1]` `Foundation-0/fractals/critical/model.js` (29,524 B, `P1_FOUNDATION_0`, `NEW`, `sha256:7a691810aaf2e0a0`)
69. `[C1]` `Foundation-0/fractals/turbulence/contours.js` (27,357 B, `P1_FOUNDATION_0`, `NEW`, `sha256:e914d8121d729e05`)
70. `[C1]` `Foundation-0/fractals/tests/critical.mjs` (23,550 B, `P1_FOUNDATION_0`, `NEW`, `sha256:4ac32f12a89fbde7`)
71. `[C1]` `Foundation-0/fractals/gravitational-atom/atom.js` (9,081 B, `P1_FOUNDATION_0`, `NEW`, `sha256:6c184112bf0ac642`)
72. `[C1]` `Foundation-0/fractals-pr59/CORRECTIONS.md` (15,870 B, `P1_FOUNDATION_0`, `NEW`, `sha256:d22afdf0a0143d84`)
73. `[C1]` `Foundation-0/fractals-pr60/studies/expedition-mult-farkas-dsi/verify_mult_farkas_dsi.py` (22,531 B, `P1_FOUNDATION_0`, `NEW`, `sha256:6c785175bcd9c0f1`)
74. `[C1]` `Foundation-0/physics0/data/seismic-networks/inventory.py` (1,942 B, `P1_FOUNDATION_0`, `NEW`, `sha256:1c301c2817aa6614`)
75. `[C1]` `Foundation-0/physics0/data/noaa-climate-rescue/inventory.py` (1,519 B, `P1_FOUNDATION_0`, `NEW`, `sha256:91c1eaebf5d8e36a`)
76. `[C1]` `Foundation-0/physics0/AREAS.md` (10,254 B, `P1_FOUNDATION_0`, `NEW`, `sha256:7c590dffe6a796c6`)
77. `[C1]` `Foundation-0/physics0/README.md` (3,380 B, `P1_FOUNDATION_0`, `NEW`, `sha256:be9b6693e1bfd1be`)
78. `[C1]` `Foundation-0/physics0/data/seismic-networks/README.md` (976 B, `P1_FOUNDATION_0`, `NEW`, `sha256:9cb6e155618e55ae`)
79. `[C1]` `Foundation-0/physics0/data/noaa-climate-rescue/README.md` (777 B, `P1_FOUNDATION_0`, `NEW`, `sha256:1c71e34bbaf65e22`)
80. `[C1]` `Foundation-0/physics0/data/seismic-networks/candidates.csv` (65,385 B, `P1_FOUNDATION_0`, `NEW`, `sha256:0a5259bc64528719`)
81. `[C1]` `Foundation-0/project-asma/formal/AsmaIdentifiabilityProofs.lean` (9,146 B, `P1_FOUNDATION_0`, `NEW`, `sha256:be155493551934b4`)
82. `[C1]` `Foundation-0/project-asma/tests/test_source_data_adapter.py` (42,612 B, `P1_FOUNDATION_0`, `NEW`, `sha256:61923f03f99f9bc0`)
83. `[C1]` `Foundation-0/project-asma/tests/test_pilot001_first_run.py` (37,963 B, `P1_FOUNDATION_0`, `NEW`, `sha256:d009d7a38fb05059`)
84. `[C1]` `Foundation-0/project-asma/tools/analyze_auc_discrepancy.py` (32,009 B, `P1_FOUNDATION_0`, `NEW`, `sha256:6050677b0209f998`)
85. `[C1]` `Foundation-0/project-asma/tools/audit_trial_landscape.py` (29,317 B, `P1_FOUNDATION_0`, `NEW`, `sha256:d8c66078363c7a70`)
86. `[C1]` `Foundation-0/project-asma/tests/test_trial_landscape.py` (26,275 B, `P1_FOUNDATION_0`, `NEW`, `sha256:2cf64e1249b3596c`)
87. `[C1]` `Foundation-0/project-asma/tools/tcga_ov_cohort_recompute.py` (21,220 B, `P1_FOUNDATION_0`, `NEW`, `sha256:4882222b9d8e6068`)
88. `[C1]` `Foundation-0/project-asma/tools/pilot001_first_run/failure_codes.py` (1,373 B, `P1_FOUNDATION_0`, `NEW`, `sha256:84e97356d54a5636`)
89. `[C1]` `Foundation-0/quotient-lp-bounds/studies/expedition-farkas-peeling/tropical_quotient_sheaf_bridge.py` (57,881 B, `P1_FOUNDATION_0`, `NEW`, `sha256:c890f97f44e71560`)
90. `[C1]` `Foundation-0/quotient-lp-bounds/studies/expedition-farkas-peeling/portal78_homotopy_bregman_bridge.py` (29,842 B, `P1_FOUNDATION_0`, `NEW`, `sha256:76be1bd2763070be`)
91. `[C1]` `Foundation-0/quotient-lp-bounds/studies/expedition-farkas-peeling/soko_peeling_separation_benchmark.py` (25,962 B, `P1_FOUNDATION_0`, `NEW`, `sha256:953ce5534beab212`)
92. `[C1]` `Foundation-0/quotient-lp-bounds/verify_independent.py` (13,113 B, `P1_FOUNDATION_0`, `NEW`, `sha256:f585df57eee88272`)
93. `[C1]` `Foundation-0/quotient-lp-bounds/tests/test_verify.py` (5,572 B, `P1_FOUNDATION_0`, `NEW`, `sha256:53f0196b03e727ad`)
94. `[C1]` `Foundation-0/quotient-lp-bounds/studies/expedition-farkas-peeling/README.md` (5,371 B, `P1_FOUNDATION_0`, `NEW`, `sha256:1cc5a390d2491423`)
95. `[C1]` `Foundation-0/quotient-lp-bounds/PROOF.md` (3,372 B, `P1_FOUNDATION_0`, `NEW`, `sha256:ed1f37f107ed8f64`)
96. `[C1]` `Foundation-0/quotient-lp-bounds/README.md` (3,004 B, `P1_FOUNDATION_0`, `NEW`, `sha256:bf7914c05627f635`)
97. `[C1]` `Foundation-0/quotient-lp-bounds/certificate.json` (48,007 B, `P1_FOUNDATION_0`, `NEW`, `sha256:5c049d7cf5d52858`)
98. `[C1]` `Foundation-0/relative-equilibria/notes/reports/mathematics.md` (12,451 B, `P1_FOUNDATION_0`, `NEW`, `sha256:c0e84bca412ddc44`)
99. `[C1]` `Foundation-0/relative-equilibria/NOTE.md` (8,302 B, `P1_FOUNDATION_0`, `NEW`, `sha256:2115c82a538fde92`)
100. `[C1]` `Foundation-0/relative-equilibria/notes/reports/fact-check.md` (6,683 B, `P1_FOUNDATION_0`, `NEW`, `sha256:6fd343c5be8e7a70`)
101. `[C1]` `Foundation-0/relative-equilibria/README.md` (6,501 B, `P1_FOUNDATION_0`, `NEW`, `sha256:931bda148b171792`)
102. `[C1]` `Foundation-0/relative-equilibria/notes/scouting-2026-10-19.md` (4,067 B, `P1_FOUNDATION_0`, `NEW`, `sha256:a1b9011614179cd2`)
103. `[C1]` `Foundation-0/relative-equilibria/AGENTS.md` (2,633 B, `P1_FOUNDATION_0`, `NEW`, `sha256:f4641c860d4c45dd`)
104. `[C1]` `Foundation-0/relative-equilibria/notes/reports/README.md` (996 B, `P1_FOUNDATION_0`, `NEW`, `sha256:c19b760ed32dbde3`)
105. `[C1]` `Foundation-0/relative-equilibria/.zenodo.json` (1,047 B, `P1_FOUNDATION_0`, `NEW`, `sha256:711a219a1eaab5b0`)
106. `[C1]` `Foundation-0/relative-equilibria/notes/reports/physics-chemistry-earth.md` (13,483 B, `P1_FOUNDATION_0`, `OVERLAP`, `sha256:aa17ff1271a1215d`)
107. `[C1]` `Foundation-0/soko/tests/fixtures/lean4_auditor/clean_pure_init.lean` (2,980 B, `P1_FOUNDATION_0`, `NEW`, `sha256:8feb88abe3b7d7fc`)
108. `[C1]` `Foundation-0/soko/mde_soko/domain_oracle.py` (43,413 B, `P1_FOUNDATION_0`, `NEW`, `sha256:aaf5731dfc46461f`)
109. `[C1]` `Foundation-0/soko/soko_mcp/formal_kernel.py` (107,776 B, `P1_FOUNDATION_0`, `NEW`, `sha256:0a3557fa10865270`)
110. `[C1]` `Foundation-0/soko/evidence/2026-11-12-iii21-planner/iii21_eng.py` (25,412 B, `P1_FOUNDATION_0`, `NEW`, `sha256:b3cf122bfd5c0989`)
111. `[C1]` `Foundation-0/soko/experiments/landmark_dual_bounds/__init__.py` (302 B, `P1_FOUNDATION_0`, `NEW`, `sha256:d17d81b048f57703`)
112. `[C1]` `Foundation-0/astr0/studies/exact-transit-ephemeris/orbit.py` (9,727 B, `P1_FOUNDATION_0`, `NEW`, `sha256:d15daad9ed46e0d9`)
113. `[C1]` `Foundation-0/astr0/studies/exact-transit-ephemeris/detect.c` (9,361 B, `P1_FOUNDATION_0`, `NEW`, `sha256:8b8b8faff3e58a72`)
114. `[C1]` `Foundation-0/astr0/studies/exact-transit-ephemeris/detect.py` (8,178 B, `P1_FOUNDATION_0`, `NEW`, `sha256:4de43fe4c9e6cd16`)
115. `[C1]` `Foundation-0/astr0/studies/exact-transit-ephemeris/windows.py` (6,749 B, `P1_FOUNDATION_0`, `NEW`, `sha256:01a20da17624b475`)
116. `[C1]` `Foundation-0/astr0/studies/exact-transit-ephemeris/enclose.py` (5,807 B, `P1_FOUNDATION_0`, `NEW`, `sha256:5c5b988e275f375d`)
117. `[C1]` `Foundation-0/astr0/studies/exact-transit-ephemeris/test_bounds.py` (4,698 B, `P1_FOUNDATION_0`, `NEW`, `sha256:1108a1faccb41e03`)
118. `[C1]` `Foundation-0/astr0/studies/exact-transit-ephemeris/detection.md` (6,987 B, `P1_FOUNDATION_0`, `NEW`, `sha256:0aa557a429080065`)
119. `[C1]` `Foundation-0/astr0/studies/exact-transit-ephemeris/orbit.md` (6,038 B, `P1_FOUNDATION_0`, `NEW`, `sha256:c05407c89a370832`)
120. `[C1]` `Foundation-0/astr0/AREAS.md` (5,564 B, `P1_FOUNDATION_0`, `NEW`, `sha256:dbde1c17025898c9`)
121. `[C1]` `Foundation-0/astr0/studies/exact-transit-ephemeris/windows.md` (4,171 B, `P1_FOUNDATION_0`, `NEW`, `sha256:49fd920a0c9cb73f`)
122. `[C1]` `Foundation-0/astr0/README.md` (3,724 B, `P1_FOUNDATION_0`, `NEW`, `sha256:022977389d392a66`)
123. `[C1]` `Foundation-0/astr0/studies/exact-transit-ephemeris/README.md` (3,430 B, `P1_FOUNDATION_0`, `NEW`, `sha256:39c6d10303753778`)
124. `[C1]` `Foundation-0/astr0/studies/exact-transit-ephemeris/check.sh` (1,897 B, `P1_FOUNDATION_0`, `NEW`, `sha256:9259d7cac17e13a3`)
125. `[C1]` `Foundation-0/spectral-inertia/spectral_inertia/box_certifier.py` (39,065 B, `P1_FOUNDATION_0`, `NEW`, `sha256:52d3ac76e1258a55`)
126. `[C1]` `Foundation-0/spectral-inertia/spectral_inertia/dual_oracle.py` (33,461 B, `P1_FOUNDATION_0`, `NEW`, `sha256:defeaecaeffc2c30`)
127. `[C1]` `Foundation-0/spectral-inertia/tests/run_mutation_suite.py` (29,946 B, `P1_FOUNDATION_0`, `NEW`, `sha256:c8f3784a21f8b1fa`)
128. `[C1]` `Foundation-0/spectral-inertia/spectral_inertia/higher_moments.py` (26,822 B, `P1_FOUNDATION_0`, `NEW`, `sha256:e1e3b7fe4f200f3c`)
129. `[C1]` `Foundation-0/spectral-inertia/tests/test_track_a_higher_moments.py` (16,967 B, `P1_FOUNDATION_0`, `NEW`, `sha256:a38f0d9b0ab6a7b3`)
130. `[C1]` `Foundation-0/spectral-inertia/spectral_inertia/exact_qi.py` (14,984 B, `P1_FOUNDATION_0`, `NEW`, `sha256:9591d33710d8757d`)
131. `[C1]` `Foundation-0/spectral-inertia/tests/test_track_c_dual_oracle.py` (13,501 B, `P1_FOUNDATION_0`, `NEW`, `sha256:c2b9de4c321cd203`)
132. `[C1]` `Foundation-0/spectral-inertia/spectral_inertia/__init__.py` (3,328 B, `P1_FOUNDATION_0`, `NEW`, `sha256:88e15d0505bb0914`)
133. `[C1]` `Foundation-0/spectral-inertia/spectral_inertia/examples/cycles.py` (788 B, `P1_FOUNDATION_0`, `NEW`, `sha256:b08b6414bcbaf357`)
134. `[C1]` `Foundation-0/spectral-inertia/verifier/check.py` (408 B, `P1_FOUNDATION_0`, `NEW`, `sha256:60efd48e9c29f8bd`)
135. `[C1]` `Foundation-0/braid/exact_complexes/suite.py` (14,592 B, `P1_FOUNDATION_0`, `NEW`, `sha256:5a2cb17fc658b8df`)
136. `[C1]` `Foundation-0/braid/exact_complexes/geometry.py` (9,412 B, `P1_FOUNDATION_0`, `NEW`, `sha256:9b03c3a7221d5f26`)
137. `[C1]` `Foundation-0/braid/exact_complexes/hodge.py` (8,250 B, `P1_FOUNDATION_0`, `NEW`, `sha256:542f3fdb3ed64bce`)
138. `[C1]` `Foundation-0/braid/exact_complexes/verify.c` (3,736 B, `P1_FOUNDATION_0`, `NEW`, `sha256:f01032e6a7135c92`)
139. `[C1]` `Foundation-0/braid/exact_complexes/certify.py` (3,687 B, `P1_FOUNDATION_0`, `NEW`, `sha256:e25ef9157bbf6511`)
140. `[C1]` `Foundation-0/braid/exact_complexes/THEOREMS.md` (16,905 B, `P1_FOUNDATION_0`, `NEW`, `sha256:64062b34bcb672b9`)
141. `[C1]` `Foundation-0/braid/exact_complexes/README.md` (6,100 B, `P1_FOUNDATION_0`, `NEW`, `sha256:b934a8a8884a2050`)
142. `[C1]` `Foundation-0/braid/exact_complexes/controls.md` (1,127 B, `P1_FOUNDATION_0`, `NEW`, `sha256:659410cf391d3e50`)
143. `[C1]` `Foundation-0/braid/exact_complexes/check.sh` (1,212 B, `P1_FOUNDATION_0`, `NEW`, `sha256:940bf1f073a6fc62`)
144. `[C1]` `Foundation-0/algebraic-grobner-buchberger-resultant-certs/multi_verify.py` (16,817 B, `P1_FOUNDATION_0`, `NEW`, `sha256:9a39a78fc1cdb1f4`)
145. `[C1]` `Foundation-0/algebraic-grobner-buchberger-resultant-certs/native/verify.c` (10,612 B, `P1_FOUNDATION_0`, `NEW`, `sha256:15f8e98cb1daab42`)
146. `[C1]` `Foundation-0/algebraic-grobner-buchberger-resultant-certs/uni_verify.py` (10,412 B, `P1_FOUNDATION_0`, `NEW`, `sha256:d9584e30d4bc07d6`)
147. `[C2]` `Foundation-0/algebraic-grobner-buchberger-resultant-certs/multi_generate.py` (8,854 B, `P1_FOUNDATION_0`, `NEW`, `sha256:41194b25ef6db363`)
148. `[C2]` `Foundation-0/algebraic-group-sylow-burnside-certs/verify_groups.py` (15,851 B, `P1_FOUNDATION_0`, `NEW`, `sha256:1ae0c3f50b93caae`)
149. `[C2]` `Foundation-0/algebraic-group-sylow-burnside-certs/native/kernels.c` (14,026 B, `P1_FOUNDATION_0`, `NEW`, `sha256:6de87399f0514a3e`)
150. `[C2]` `Foundation-0/algebraic-group-sylow-burnside-certs/native/verify.c` (13,812 B, `P1_FOUNDATION_0`, `NEW`, `sha256:d926152ec7d2bb2d`)
151. `[C2]` `Foundation-0/algebraic-group-sylow-burnside-certs/produce.py` (10,116 B, `P1_FOUNDATION_0`, `NEW`, `sha256:4fd8f67432211914`)
152. `[C2]` `Foundation-0/algebraic-topology-simplicial-betti-euler-certs/native/verify.c` (12,111 B, `P1_FOUNDATION_0`, `NEW`, `sha256:75f0cd8c37580333`)
153. `[C2]` `Foundation-0/algebraic-topology-simplicial-betti-euler-certs/verify_spaces.py` (6,837 B, `P1_FOUNDATION_0`, `NEW`, `sha256:e03059c6209f4092`)
154. `[C2]` `Foundation-0/algebraic-topology-simplicial-betti-euler-certs/mutate.py` (6,709 B, `P1_FOUNDATION_0`, `NEW`, `sha256:83bb9850841e204a`)
155. `[C2]` `Foundation-0/algebraic-topology-simplicial-betti-euler-certs/native/kernels.c` (6,392 B, `P1_FOUNDATION_0`, `NEW`, `sha256:039f44a65d38f74b`)
156. `[C2]` `Foundation-0/analytic-number-theory-chebyshev-mertens-certs/native/check.c` (8,547 B, `P1_FOUNDATION_0`, `NEW`, `sha256:fb8daeac6605933d`)
157. `[C2]` `Foundation-0/analytic-number-theory-chebyshev-mertens-certs/primes.py` (8,301 B, `P1_FOUNDATION_0`, `NEW`, `sha256:eb371c0d6c731f7b`)
158. `[C2]` `Foundation-0/analytic-number-theory-chebyshev-mertens-certs/binary32.py` (8,129 B, `P1_FOUNDATION_0`, `NEW`, `sha256:1e6b01f9e130aca9`)
159. `[C2]` `Foundation-0/analytic-number-theory-chebyshev-mertens-certs/binomial.py` (7,925 B, `P1_FOUNDATION_0`, `NEW`, `sha256:2d01d84e4b8a53fc`)
160. `[C2]` `Foundation-0/stepanov-certs/stepanov/curves.py` (11,291 B, `P1_FOUNDATION_0`, `NEW`, `sha256:2e55d99f2546b515`)
161. `[C2]` `Foundation-0/stepanov-certs/stepanov/kakeya.py` (9,648 B, `P1_FOUNDATION_0`, `NEW`, `sha256:730bb4f7531ba967`)
162. `[C2]` `Foundation-0/stepanov-certs/stepanov/slice_rank.py` (8,458 B, `P1_FOUNDATION_0`, `NEW`, `sha256:e4af936a73a4bb83`)
163. `[C2]` `Foundation-0/stepanov-certs/stepanov/algebra.py` (6,597 B, `P1_FOUNDATION_0`, `NEW`, `sha256:56f0809aa6127821`)
164. `[C2]` `Foundation-0/ramanujan-certs/c/verify.c` (11,688 B, `P1_FOUNDATION_0`, `NEW`, `sha256:ce2ebb26c097bb06`)
165. `[C2]` `Foundation-0/ramanujan-certs/tests/test_spectral.py` (9,312 B, `P1_FOUNDATION_0`, `NEW`, `sha256:ec39b7a8af6dfe5b`)
166. `[C2]` `Foundation-0/ramanujan-certs/ramcert/graphs.py` (7,860 B, `P1_FOUNDATION_0`, `NEW`, `sha256:2eb462b9ed8d76ff`)
167. `[C2]` `Foundation-0/ramanujan-certs/ramcert/spectral.py` (7,383 B, `P1_FOUNDATION_0`, `NEW`, `sha256:1ed8b2d9cb8cd641`)
168. `[C2]` `Foundation-0/positivity-certs/csrc/positivity_cert.c` (19,015 B, `P1_FOUNDATION_0`, `NEW`, `sha256:9c7e6c9774eef4cf`)
169. `[C2]` `Foundation-0/positivity-certs/tests/mutate_python.py` (11,401 B, `P1_FOUNDATION_0`, `NEW`, `sha256:458f896e1d7a5f1c`)
170. `[C2]` `Foundation-0/positivity-certs/tests/test_dispersion.py` (6,934 B, `P1_FOUNDATION_0`, `NEW`, `sha256:6fc3df79fac4713f`)
171. `[C2]` `Foundation-0/positivity-certs/tests/test_algebra.py` (6,138 B, `P1_FOUNDATION_0`, `NEW`, `sha256:30a554a3c979133f`)
172. `[C2]` `Foundation-0/tropical-certs/tropical/opt.py` (14,417 B, `P1_FOUNDATION_0`, `NEW`, `sha256:21c91ebfe63b72f3`)
173. `[C2]` `Foundation-0/tropical-certs/tropical/geometry.py` (11,705 B, `P1_FOUNDATION_0`, `NEW`, `sha256:cf856c705c90bee5`)
174. `[C2]` `Foundation-0/tropical-certs/tests/faults_py.py` (11,665 B, `P1_FOUNDATION_0`, `NEW`, `sha256:35e66f423e82ebff`)
175. `[C2]` `Foundation-0/tropical-certs/csrc/tropical_cert.c` (11,508 B, `P1_FOUNDATION_0`, `NEW`, `sha256:ce3ac2dc84a9ea6d`)
176. `[C2]` `Foundation-0/diophantine-certs/diophantine/quadratic.py` (9,411 B, `P1_FOUNDATION_0`, `NEW`, `sha256:77e3e824786e8f0a`)
177. `[C2]` `Foundation-0/diophantine-certs/diophantine/lattice.py` (9,085 B, `P1_FOUNDATION_0`, `NEW`, `sha256:a1d61be859b22978`)
178. `[C2]` `Foundation-0/diophantine-certs/tests/conformance.py` (8,375 B, `P1_FOUNDATION_0`, `NEW`, `sha256:7dfdd2ba43efa939`)
179. `[C2]` `Foundation-0/diophantine-certs/diophantine/abc.py` (7,741 B, `P1_FOUNDATION_0`, `NEW`, `sha256:eb58837fa6f28eb9`)
180. `[C2]` `Foundation-0/hyperbolic-certs/tests/source.py` (10,405 B, `P1_FOUNDATION_0`, `NEW`, `sha256:d336f5cfdf775e57`)
181. `[C2]` `Foundation-0/hyperbolic-certs/hyperbolic_cert/vinberg.py` (8,098 B, `P1_FOUNDATION_0`, `NEW`, `sha256:3bbc41000bb006e0`)
182. `[C2]` `Foundation-0/hyperbolic-certs/csrc/hyperbolic_cert.c` (7,774 B, `P1_FOUNDATION_0`, `NEW`, `sha256:6f86ea5fba24ad4d`)
183. `[C2]` `Foundation-0/hyperbolic-certs/hyperbolic_cert/ideal.py` (6,763 B, `P1_FOUNDATION_0`, `NEW`, `sha256:e4ad225b707d7b8c`)
184. `[C2]` `Foundation-0/knot-certs/csrc/knot_cert.c` (20,765 B, `P1_FOUNDATION_0`, `NEW`, `sha256:3c420939aa7797a9`)
185. `[C2]` `Foundation-0/knot-certs/knotcert/hard.py` (9,663 B, `P1_FOUNDATION_0`, `NEW`, `sha256:ae1b408a0ca2bac7`)
186. `[C2]` `Foundation-0/knot-certs/tests/mutations.py` (9,115 B, `P1_FOUNDATION_0`, `NEW`, `sha256:ad3159764a9c63c6`)
187. `[C2]` `Foundation-0/knot-certs/knotcert/diagram.py` (8,150 B, `P1_FOUNDATION_0`, `NEW`, `sha256:250543598730174f`)
188. `[C2]` `Foundation-0/matroid-certs/matroid_certs/rigidity.py` (8,550 B, `P1_FOUNDATION_0`, `NEW`, `sha256:3332dcd3038b13d2`)
189. `[C2]` `Foundation-0/matroid-certs/matroid_certs/tutte.py` (7,494 B, `P1_FOUNDATION_0`, `NEW`, `sha256:dac163c8cda20382`)
190. `[C2]` `Foundation-0/matroid-certs/matroid_certs/core.py` (7,042 B, `P1_FOUNDATION_0`, `NEW`, `sha256:94deab9e1ba19c98`)
191. `[C2]` `Foundation-0/matroid-certs/tests/mutations.py` (5,718 B, `P1_FOUNDATION_0`, `NEW`, `sha256:72bf9d931487400f`)
192. `[C2]` `Foundation-0/symplectic-certs/tests/mutate.py` (10,271 B, `P1_FOUNDATION_0`, `NEW`, `sha256:df40ea844dd666ce`)
193. `[C2]` `Foundation-0/symplectic-certs/tests/tamper.py` (8,730 B, `P1_FOUNDATION_0`, `NEW`, `sha256:6f483301c4d33d81`)
194. `[C2]` `Foundation-0/symplectic-certs/tests/test_geometry.py` (8,586 B, `P1_FOUNDATION_0`, `NEW`, `sha256:521027b4721f8b10`)
195. `[C2]` `Foundation-0/symplectic-certs/tests/test_flow.py` (8,002 B, `P1_FOUNDATION_0`, `NEW`, `sha256:e51fa7f3f5acf1c4`)
196. `[C2]` `Foundation-0/lattice-certs/lattice_certs/lattices.py` (13,176 B, `P1_FOUNDATION_0`, `NEW`, `sha256:2ea0556eb87bbfbe`)
197. `[C2]` `Foundation-0/lattice-certs/tests/source_mutants.py` (10,091 B, `P1_FOUNDATION_0`, `NEW`, `sha256:a5ab882861e46b97`)
198. `[C2]` `Foundation-0/lattice-certs/csrc/lattice_cert.c` (5,903 B, `P1_FOUNDATION_0`, `NEW`, `sha256:09fe3c4cc57b18a6`)
199. `[C2]` `Foundation-0/lattice-certs/tests/witness_mutants.py` (5,885 B, `P1_FOUNDATION_0`, `NEW`, `sha256:9cdcf61cf6b64681`)
200. `[C2]` `Foundation-0/error-codes-certs/csrc/error_codes_cert.c` (12,673 B, `P1_FOUNDATION_0`, `NEW`, `sha256:76b81f0dc2254d70`)
201. `[C2]` `Moissanite-Labs/transverse-interp/gl-gauge-theory/lean/GLGaugeTheory/FieldQ.lean` (79,328 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:03e0b36066bb3c06`)
202. `[C2]` `Moissanite-Labs/transverse-interp/polymer-lean/lean/PolymerLean/FieldQ.lean` (93,516 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:d9971f5fa09f03dd`)
203. `[C2]` `Moissanite-Labs/transverse-interp/theory-lean/lean/TransverseDAG/FieldQ.lean` (45,305 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:5fdd81a4b6823b27`)
204. `[C2]` `Moissanite-Labs/transverse-interp/scale-14b-31b/run_modal_scale.py` (72,273 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:5c42b73d37aa4b14`)
205. `[C2]` `Moissanite-Labs/transverse-interp/tests/test_repo_hygiene.py` (10,312 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:d6ff5437cc9b3560`)
206. `[C2]` `Moissanite-Labs/transverse-interp/tests/run_checks.py` (7,722 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:1eff19f78c6d9ee9`)
207. `[C2]` `Moissanite-Labs/transverse-interp/whitened-platos-key/PROTOCOL.md` (21,246 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:80390e89048bd15e`)
208. `[C2]` `Moissanite-Labs/transverse-interp/simplex-polymer/PROTOCOL.md` (21,023 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:57f794ebc130528c`)
209. `[C2]` `Moissanite-Labs/transverse-interp/simplex-polymer/REPORT.md` (8,615 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:1d1d37ef0c86f363`)
210. `[C2]` `Moissanite-Labs/transverse-interp/polymer-lean/lean/PolymerLean.lean` (434 B, `P2_MOISSANITE_SILICONCORDAT`, `OVERLAP`, `sha256:a1acba8d800a6842`)
211. `[C2]` `Moissanite-Labs/hone-engine/benchmarks/train_ablation.py` (42,391 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:cf56cd736c9f4bc5`)
212. `[C2]` `Moissanite-Labs/hone-engine/benchmarks/train_scale2.py` (48,296 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:5d48f2bf222843f7`)
213. `[C2]` `Moissanite-Labs/hone-engine/hone/export_sram.py` (43,538 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:4a99efbae130ef1d`)
214. `[C2]` `Moissanite-Labs/hone-engine/hone/refine.py` (40,295 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:334a297b473f9560`)
215. `[C2]` `Moissanite-Labs/hone-engine/tests/test_hone_cpu.py` (44,491 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:00361f853fa7e1bb`)
216. `[C2]` `Moissanite-Labs/hone-engine/benchmarks/datasets.py` (27,619 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:2fcc14945a7eda6e`)
217. `[C2]` `Moissanite-Labs/hone-engine/benchmarks/bench_scale2_local_sram.py` (23,907 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:ce86397091cff0ea`)
218. `[C2]` `Moissanite-Labs/hone-engine/hone/butterfly.py` (8,704 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:bc697f94a046bf7e`)
219. `[C2]` `Moissanite-Labs/hone-engine/pyproject.toml` (651 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:d720ced10532b8a2`)
220. `[C2]` `Moissanite-Labs/hone-exact-stability/studies/exact-quant-stability-cayley-gap/nonlinear.py` (8,479 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:552692e62627bb59`)
221. `[C2]` `Moissanite-Labs/hone-exact-stability/studies/exact-quant-stability-cayley-gap/screen.c` (6,519 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:be4377f66d38a2a4`)
222. `[C2]` `Moissanite-Labs/hone-exact-stability/studies/exact-quant-stability-cayley-gap/schur.py` (6,365 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:13416b9af5a0c91e`)
223. `[C2]` `Moissanite-Labs/hone-exact-stability/studies/exact-quant-stability-cayley-gap/test_schur.py` (6,072 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:31dfd64c7daaea0c`)
224. `[C2]` `Moissanite-Labs/hone-exact-stability/studies/exact-quant-stability-cayley-gap/gap.py` (5,925 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:443c8a046f5da5e7`)
225. `[C2]` `Moissanite-Labs/hone-exact-stability/studies/exact-quant-stability-cayley-gap/test_screen.py` (5,027 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:885a4b2c7735c74c`)
226. `[C2]` `Moissanite-Labs/hone-exact-stability/studies/exact-quant-stability-cayley-gap/test_nonlinear.py` (4,940 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:5affc52730466d02`)
227. `[C2]` `Moissanite-Labs/hone-exact-stability/studies/exact-quant-stability-cayley-gap/test_gap.py` (4,288 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:5864345003579a42`)
228. `[C2]` `Moissanite-Labs/hone-exact-stability/studies/exact-quant-stability-cayley-gap/pencils.py` (3,178 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:28ac6d615563b897`)
229. `[C2]` `Moissanite-Labs/hone-exact-stability/studies/exact-quant-stability-cayley-gap/test_coupling.py` (2,414 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:3fc86ea410323cd9`)
230. `[C2]` `Moissanite-Labs/hone-exact-stability/docs/ARCHITECTURE.md` (21,775 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:221582115757b51b`)
231. `[C2]` `Moissanite-Labs/hone-exact-stability/README.md` (13,655 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:a696d6740e98ae42`)
232. `[C2]` `Moissanite-Labs/hone-exact-stability/docs/COMPUTE_ROADMAP.md` (10,250 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:4c5b6d05740847b8`)
233. `[C2]` `Moissanite-Labs/hone-exact-stability/studies/exact-quant-stability-cayley-gap/README.md` (7,814 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:4088b7279f4dc7b3`)
234. `[C2]` `Moissanite-Labs/hone-exact-stability/studies/exact-quant-stability-cayley-gap/LINEAR.md` (5,220 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:fe293d6de283605b`)
235. `[C2]` `Moissanite-Labs/hone-exact-stability/studies/exact-quant-stability-cayley-gap/GAP.md` (4,607 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:974faa9201abc074`)
236. `[C2]` `Moissanite-Labs/hone-exact-stability/site/app.js` (43,858 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:48be3bcfc2ba3d06`)
237. `[C2]` `Moissanite-Labs/hone-exact-stability/site/theorems.js` (5,287 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:7881427e5c4f0248`)
238. `[C2]` `Moissanite-Labs/hone-exact-stability/studies/exact-quant-stability-cayley-gap/check.sh` (335 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:56f9414eff674175`)
239. `[C2]` `Moissanite-Labs/hone-exact-stability/lean/HoneCore/BedrockHorizon.lean` (30,802 B, `P2_MOISSANITE_SILICONCORDAT`, `OVERLAP`, `sha256:75ff0d0b6b1adcf0`)
240. `[C2]` `Moissanite-Labs/hone-ssm-b53/studies/exact-ssm-systolic-co-cert/oracle.py` (8,789 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:c250b289d5330cc8`)
241. `[C2]` `Moissanite-Labs/hone-ssm-b53/studies/exact-ssm-systolic-co-cert/stability.py` (7,290 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:d9c1c15a9e1193b0`)
242. `[C2]` `Moissanite-Labs/hone-ssm-b53/studies/exact-ssm-systolic-co-cert/replay.c` (6,149 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:18ff72223d583be5`)
243. `[C2]` `Moissanite-Labs/hone-ssm-b53/studies/exact-ssm-systolic-co-cert/elastic.py` (6,111 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:c13221a4c7bc8db8`)
244. `[C2]` `Moissanite-Labs/hone-ssm-b53/studies/exact-ssm-systolic-co-cert/precision.py` (3,961 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:773439f70604f6cb`)
245. `[C2]` `Moissanite-Labs/hone-ssm-b53/studies/exact-ssm-systolic-co-cert/README.md` (11,290 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:312bd7755fb6dd37`)
246. `[C2]` `Moissanite-Labs/hone-ssm-b53/studies/exact-ssm-systolic-co-cert/check.sh` (1,469 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:925c474867926fe1`)
247. `[C2]` `Moissanite-Labs/hone-ssm-b53/lean/HoneCore/Arith.lean` (28,065 B, `P2_MOISSANITE_SILICONCORDAT`, `OVERLAP`, `sha256:7e26caef2b1138b0`)
248. `[C2]` `Moissanite-Labs/hone-ssm-b53/lean/HoneCore.lean` (400 B, `P2_MOISSANITE_SILICONCORDAT`, `OVERLAP`, `sha256:0bfa9c3028a4d707`)
249. `[C2]` `Moissanite-Labs/holosphere/lean/loopcd_strang/AxiomAudit.lean` (2,273 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:43775e2730b1c7d8`)
250. `[C2]` `Moissanite-Labs/holosphere/cuda/v4_monarch2/verify_holosphere_v4_monarch2.py` (62,291 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:1d9d0337f3d1f7a8`)
251. `[C2]` `Moissanite-Labs/holosphere/cuda/v5_silisphere/modeling_silisphere_v5.py` (47,147 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:47e064123d4cbaeb`)
252. `[C2]` `Moissanite-Labs/holosphere/cuda/v5_silisphere/silisphere_v5_bench_sm86.cu` (80,829 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:1fa626afb82058d6`)
253. `[C2]` `Moissanite-Labs/holosphere/cuda/v5_silisphere/silisphere_v5_kernels_sm86.cu` (53,621 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:4b121ec2239656bc`)
254. `[C2]` `Moissanite-Labs/holosphere/holosphere/barrington_su2.py` (46,743 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:5d6db4bc4dfd0ddf`)
255. `[C2]` `Moissanite-Labs/holosphere/tests/test_kernels_and_gradcheck.py` (6,993 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:0b30bb0ad2e13ec6`)
256. `[C2]` `Moissanite-Labs/holosphere-w4z/holosphere/e2e_inference.py` (27,456 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:9cd762010a8d9034`)
257. `[C2]` `Foundation-0/verge/verge/lean_axiom_auditor.py` (31,924 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:cd2529e96efc0fee`)
258. `[C2]` `Foundation-0/verge/tests/test_verge_independent.py` (22,038 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:d145bf566d3de1d4`)
259. `[C2]` `Foundation-0/verge/verge/lakatos.py` (20,004 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:e9ce4d148d753638`)
260. `[C2]` `Foundation-0/verge/tests/test_physics_conservation_braid_independent.py` (19,025 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:4bdaf1f1e6725fd0`)
261. `[C2]` `Foundation-0/verge/verge/ef_compression.py` (18,188 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:2057225ea3dddef4`)
262. `[C2]` `Foundation-0/verge/verge_phys_v2/evidence/replay.c` (17,772 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:0897d5a0f2917429`)
263. `[C2]` `Foundation-0/verge/tests/test_lean_axiom_auditor.py` (16,386 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:7b434591f784a60b`)
264. `[C2]` `Foundation-0/verge/tests/verify_physics_conservation_braid.py` (14,464 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:d161f923acef4a4c`)
265. `[C2]` `Foundation-0/verge/verge_phys_v2/reproduce.py` (13,858 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:66bc0d73bcca7eab`)
266. `[C2]` `Foundation-0/verge/verge_phys_v2/certificates.py` (11,994 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:ac5ad952b6c01149`)
267. `[C2]` `Foundation-0/verge/verge/reverse_math.py` (9,537 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:f967e04d8dda1095`)
268. `[C2]` `Foundation-0/verge/verge_phys_v2/test_discovery.py` (9,328 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:69bc4aaeb9e1af1a`)
269. `[C2]` `Foundation-0/verge/verge_phys_v2/discovery.py` (9,038 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:91b7f5666b76955e`)
270. `[C2]` `Foundation-0/verge/verge_phys_v2/test_branch.c` (8,525 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:be7fa5a323444a50`)
271. `[C2]` `Foundation-0/verge/verge_phys_v2/test_certificates.py` (6,686 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:ef559678baab0a46`)
272. `[C2]` `Foundation-0/verge/verge_phys_v2/suite.py` (6,658 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:3c9d4ba60919e735`)
273. `[C2]` `Foundation-0/verge/verge_phys_v2/test_reproduce.py` (6,065 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:3d5ce3176dece00d`)
274. `[C2]` `Foundation-0/verge/verge_phys_v2/lorentz.py` (4,778 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:950ffd3013baadf9`)
275. `[C2]` `Foundation-0/verge/verge_phys_v2/test_lorentz.py` (4,668 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:3f0ffe68c37363f9`)
276. `[C2]` `Foundation-0/verge/verge_phys_v2/compiler.py` (4,198 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:17f4ae6368f28840`)
277. `[C2]` `Foundation-0/verge/verge_phys_v2/benchmark.c` (4,001 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:08c0c56b83fed3d4`)
278. `[C2]` `Foundation-0/verge/verge/__init__.py` (758 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:42d121947ac60eff`)
279. `[C2]` `Foundation-0/verge-phys-v2/suite.py` (6,645 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:f7042f248ee8374b`)
280. `[C2]` `Foundation-0/verge-phys-v2/reproduce.py` (4,364 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:2cc4c1e336909bee`)
281. `[C2]` `Foundation-0/verge-phys-v2/r5.py` (3,496 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:ea03ac173d9c8f7f`)
282. `[C2]` `Foundation-0/verge-phys-v2/test_em.c` (3,292 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:d32ec55bafe26986`)
283. `[C2]` `Foundation-0/verge-phys-v2/branch.h` (9,245 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:df043035666dbceb`)
284. `[C2]` `Foundation-0/verge-phys-v2/check.h` (3,177 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:bb56464595ee38fe`)
285. `[C2]` `Foundation-0/verge-phys-v2/control.h` (2,893 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:ba5ffd9035adf288`)
286. `[C2]` `Foundation-0/verge-phys-v2/evidence/small/model.h` (363 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:166081e97fbd35d5`)
287. `[C2]` `siliconcordat/weft-c11/src/weft/c11_ingest.py` (59,172 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:4c66ad6854f96e0a`)
288. `[C2]` `siliconcordat/weft-c11/src/weft/csrc/weft_unicode.c` (77,578 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:36abdcb2c0bd5918`)
289. `[C2]` `siliconcordat/weft-c11/experiments/e7_latent_lattice_mde.py` (38,991 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:0d68469158b26b2f`)
290. `[C2]` `siliconcordat/weft-c11/src/weft/tangent.py` (38,797 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:500b4cf62f0749e6`)
291. `[C2]` `siliconcordat/weft-c11/src/weft/cross_isa.py` (36,622 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:434f3e51c0f28a3f`)
292. `[C2]` `siliconcordat/weft-c11/src/weft/compiler.py` (27,857 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:dd3e122b76bfb026`)
293. `[C2]` `siliconcordat/weft-c11/pyproject.toml` (628 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:c3525697709760e8`)
294. `[C2]` `siliconcordat/loom/scripts/verify_convergences.py` (36,413 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:48b331010672d846`)
295. `[C2]` `siliconcordat/loom/scripts/verify_lattice.py` (31,737 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:e434a4ffbfb6c4d6`)
296. `[C2]` `siliconcordat/loom/scripts/verify_math.py` (13,774 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:ee6b7ec0c27eb5aa`)
297. `[C2]` `siliconcordat/loom/docs/05-spliceware-algebra-and-convergences.md` (22,349 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:1ddebf311b897736`)
298. `[C2]` `siliconcordat/loom/docs/01-frontier-evaluation.md` (20,613 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:5ff7fe2b8ba5bea4`)
299. `[C2]` `siliconcordat/loom/docs/06-unmerged-branch-excavation.md` (19,951 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:30589168e397c7c4`)
300. `[C2]` `siliconcordat/loom/docs/07-latent-lattice-convergence.md` (18,091 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:2485f743d4039b87`)
301. `[C2]` `siliconcordat/loom/docs/02-unified-verification-primitive.md` (13,218 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:ccce6c8ec03f2380`)
302. `[C2]` `siliconcordat/warp/studies/expedition-bareiss-gram-cert/bareiss_gram_gate.py` (46,265 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:5f5e6bc030230a7c`)
303. `[C2]` `siliconcordat/warp/tests/test_stage2_gguf_binding.py` (44,019 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:f52a7fafe94b3c83`)
304. `[C2]` `siliconcordat/warp/src/warp_modeld/verifier.py` (39,017 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:43110fbcbc4b2b79`)
305. `[C2]` `siliconcordat/warp/src/warp_modeld/fingerprint.py` (37,168 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:96f60e4f41c5a7d9`)
306. `[C2]` `siliconcordat/warp/tests/test_stage2_certificate.py` (12,917 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:94a18479fdddc60e`)
307. `[C2]` `siliconcordat/warp/pyproject.toml` (449 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:13e8df5c3075c13d`)
308. `[C2]` `Moissanite-Labs/siliquant/experiments/model-output-gemma-ball-2026-11-23/run.py` (69,541 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:0b0c94babcaa9765`)
309. `[C2]` `Moissanite-Labs/siliquant/experiments/model-output-gemma-ball-2026-11-23/test_run.py` (51,402 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:bed94209b51c7e0f`)
310. `[C2]` `Moissanite-Labs/siliquant/studies/aletheion-qwen25-live-llm-engine/aletheion_live_llm_bench.py` (68,214 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:d56ae882d5a4dda3`)
311. `[C2]` `Moissanite-Labs/siliquant/studies/aletheion-qwen25-live-llm-engine/qwen25_sm86_a16_engine.cu` (53,779 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:43f4ebe46c6edd50`)
312. `[C2]` `Moissanite-Labs/siliquant/studies/aletheion-qwen25-live-llm-engine/test_aletheion_live_llm_r5.py` (46,360 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:49345f9fe91aee5b`)
313. `[C2]` `Moissanite-Labs/siliquant/studies/rtx3080-s67-blockh4-reentrant-flip-ceer/rtx3080_s67_oracle.py` (29,167 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:6e49c28b1b187a2a`)
314. `[C2]` `Moissanite-Labs/siliquant/notes/analysis-2026-11-24/hampack_speed.py` (1,468 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:06b88b0d17696a95`)
315. `[C2]` `Moissanite-Labs/silikernels/cpu/avx2/e8_stage1_bench.c` (116,613 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:84d9b93d14ffbb7c`)
316. `[C2]` `Moissanite-Labs/silikernels/cpu/avx2/e8had_simd_bench.c` (59,330 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:d7eb0038dfcf8b89`)
317. `[C2]` `Moissanite-Labs/silikernels/cpu/avx512/aletheion_avx512_a16_decoder.c` (43,492 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:f464f1df7a52c027`)
318. `[C2]` `Moissanite-Labs/silikernels/verify/test_s125_avx512_l3_r5.py` (20,388 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:b20951e311de6522`)
319. `[C2]` `Moissanite-Labs/sililoop/tests/test_sililoop_cpu.py` (18,025 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:81ec163e79be6081`)
320. `[C2]` `Moissanite-Labs/sililoop/sililoop/moe_cache.py` (17,363 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:d3c896948f467fc8`)
321. `[C2]` `Moissanite-Labs/sililoop/sililoop/loop_core.py` (8,956 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:ba911e01408b245b`)
322. `[C2]` `Moissanite-Labs/sililoop/sililoop/riccati.py` (8,396 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:2f02e8d24e6acaf5`)
323. `[C2]` `Moissanite-Labs/sililoop/sililoop/halting.py` (6,373 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:418640ef6f6fddef`)
324. `[C2]` `Moissanite-Labs/sililoop/sililoop/cli.py` (4,970 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:1ecdd1ee9c551499`)
325. `[C2]` `Moissanite-Labs/sililoop/sililoop/loopcd.py` (3,698 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:d9060c503520d34b`)
326. `[C2]` `Moissanite-Labs/sililoop/sililoop/__init__.py` (2,715 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:f656b5647ab32827`)
327. `[C2]` `Moissanite-Labs/sililoop/sililoop/tree_reduce.py` (2,501 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:2c5414b82b44ca37`)
328. `[C2]` `Moissanite-Labs/sililoop/tests/sililoop_c11_test.c` (2,495 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:8755bb8ec562ed21`)
329. `[C2]` `Moissanite-Labs/sililoop/sililoop/errors.py` (984 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:d1cd67bbe1fcc541`)
330. `[C2]` `Moissanite-Labs/sililoop/include/sililoop_core.hpp` (25,515 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:402786672bc91f49`)
331. `[C2]` `Moissanite-Labs/sililoop/include/sililoop_c_abi.h` (10,755 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:026e0bb8cb6d22c3`)
332. `[C2]` `Moissanite-Labs/sililoop/tests/sililoop_cpp_selftest.cpp` (6,164 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:c6227c5b72d9feb4`)
333. `[C2]` `Moissanite-Labs/sililoop/README.md` (5,437 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:746f128b67894ed3`)
334. `[C2]` `Moissanite-Labs/sililoop/pyproject.toml` (1,088 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:0b8d11b22ad5a02c`)
335. `[C2]` `Moissanite-Labs/silisense/silisense/lenses.py` (46,936 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:262e7d426807c636`)
336. `[C2]` `Moissanite-Labs/silisense/silisense/razor.py` (52,560 B, `P2_MOISSANITE_SILICONCORDAT`, `NEW`, `sha256:0df3168e7020ef5d`)
337. `[C2]` `aska-physical/funi-floors/studies/checkerboard-bracing-and-interlock-audit/funi_floors_bio_audit.py` (30,540 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:f6d8736e7050aeaa`)
338. `[C2]` `aska-physical/funi-floors/tests/test_nan_and_zoneb_hardening.py` (28,031 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:a4b88578888434a8`)
339. `[C2]` `aska-physical/funi-floors/studies/checkerboard-bracing-and-interlock-audit/test_funi_floors_bio_r5.py` (20,082 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:44a7f83e004ae763`)
340. `[C2]` `aska-physical/funi-floors/verify_guards.py` (10,310 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:83b540308d7a9967`)
341. `[C3]` `aska-physical/funi-floors/studies/checkerboard-seismic/test_mechanics.py` (9,581 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:a3cebd331e6385bb`)
342. `[C3]` `aska-physical/funi-floors/tests/test_physical_hardening.py` (7,472 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:e1db5288b52ebb21`)
343. `[C3]` `aska-physical/funi-floors/tests/test_verify_O_safety.py` (6,444 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:432b3051ba417fea`)
344. `[C3]` `aska-physical/funi-floors/studies/checkerboard-seismic/seismic.py` (6,162 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:0d825372e290ec31`)
345. `[C3]` `aska-physical/funi-floors/studies/checkerboard-seismic/connections.py` (6,066 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:04422fea8e45707d`)
346. `[C3]` `aska-physical/funi-floors/studies/checkerboard-seismic/arch.py` (5,684 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:c29ed64d56142e57`)
347. `[C3]` `aska-physical/funi-floors/studies/checkerboard-seismic/mutations.py` (5,374 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:de59d164f627f505`)
348. `[C3]` `aska-physical/funi-floors/studies/checkerboard-seismic/tied.py` (3,299 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:93bee14c1cde5bbe`)
349. `[C3]` `aska-physical/funi-floors/studies/checkerboard-seismic/test_rational.c` (2,335 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:37b7d9d89686ed8f`)
350. `[C3]` `aska-physical/funi-floors/studies/checkerboard-seismic/check.c` (2,246 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:4a1e23e74f0a6561`)
351. `[C3]` `aska-physical/funi-floors/studies/checkerboard-seismic/certify.py` (1,850 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:a50fa32342cc85ba`)
352. `[C3]` `aska-physical/funi-floors/studies/checkerboard-seismic/connections.h` (7,643 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:60b17ac344fe258f`)
353. `[C3]` `aska-physical/funi-floors/studies/checkerboard-seismic/seismic.h` (6,596 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:0bd9d111f692ed86`)
354. `[C3]` `aska-physical/funi-floors/studies/checkerboard-seismic/arch.h` (6,137 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:2a63afd07390fd55`)
355. `[C3]` `aska-physical/funi-floors/studies/checkerboard-seismic/tied.h` (5,299 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:d96f864b91c531d2`)
356. `[C3]` `aska-physical/funi-floors/studies/checkerboard-seismic/rational.h` (3,364 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:75bdcab732647304`)
357. `[C3]` `aska-physical/funi-vault-b51/studies/exact-box-vault-envelope/sweep.c` (9,250 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:b61f24010559c77a`)
358. `[C3]` `aska-physical/funi-vault-b51/benchmark_orders.py` (7,574 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:68278d8ba4e45d05`)
359. `[C3]` `aska-physical/funi-vault-b51/benchmark.py` (7,011 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:5761fed79ab06843`)
360. `[C3]` `aska-physical/funi-vault-b51/studies/exact-box-vault-envelope/modes.py` (6,934 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:886f68b0b32322c5`)
361. `[C3]` `aska-physical/funi-vault-b51/studies/exact-box-vault-envelope/controls.py` (6,745 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:394f34a91b8295fb`)
362. `[C3]` `aska-physical/funi-vault-b51/fabrication.py` (6,605 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:e71918c18f3c4d7a`)
363. `[C3]` `aska-physical/funi-vault-b51/tests/test_checkerboard.py` (6,292 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:36ae3b8a2ba84211`)
364. `[C3]` `aska-physical/funi-vault-b51/tests/test_fabrication.py` (5,426 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:4633dc65babbe33a`)
365. `[C3]` `aska-physical/funi-vault-b51/stock.py` (4,402 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:06eade8d89e7a94a`)
366. `[C3]` `aska-physical/funi-vault-b51/studies/exact-box-vault-envelope/replay.py` (4,197 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:b4f9b149dc020e2d`)
367. `[C3]` `aska-physical/funi-vault-b51/tests/test_stock.py` (4,096 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:bf367efff5073ea9`)
368. `[C3]` `aska-physical/funi-vault-b51/studies/exact-box-vault-envelope/algebra.py` (3,955 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:45236842b94f4d13`)
369. `[C3]` `aska-physical/funi-frame/shell/verify.c` (10,920 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:325db24317c99e6c`)
370. `[C3]` `aska-physical/funi-frame/shell/challenge.py` (8,120 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:fb2655d70923a870`)
371. `[C3]` `aska-physical/funi-frame/shell/study.py` (7,648 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:6828ce5af43a0ae8`)
372. `[C3]` `aska-physical/funi-frame/shell/verify.py` (5,695 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:6ef1d7dd649731a7`)
373. `[C3]` `aska-physical/funi-frame/shell/isolate.py` (4,043 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:271e69f398cb8419`)
374. `[C3]` `aska-physical/funi-frame/shell/replay.py` (2,682 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:5395f41034a69900`)
375. `[C3]` `aska-physical/funi-frame/tests/test_verify_o_mode.py` (1,796 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:79aa2907e31387ff`)
376. `[C3]` `aska-physical/funi-frame/shell/arithmetic_test.c` (1,017 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:dabb64923794ec16`)
377. `[C3]` `aska-physical/funi-frame/tests/test_shell.py` (931 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:914c6d6fda577595`)
378. `[C3]` `aska-physical/funi-frame/shell/STUDY.md` (20,282 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:f1bd3906c2e2fe35`)
379. `[C3]` `aska-physical/funi-frame/docs/ENGINEERING_STUDIES.md` (10,837 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:6164ddc868cbc4a0`)
380. `[C3]` `aska-physical/funi-frame/README.md` (7,997 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:37ed3870438642cd`)
381. `[C3]` `aska-physical/funi-frame/HANDOFF.md` (7,920 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:86a40992560e7422`)
382. `[C3]` `aska-physical/funi-frame/CHANGELOG.md` (5,543 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:1b861d4875d757ff`)
383. `[C3]` `aska-physical/funi-frame/results/certificate.json` (7,941 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:1c57555060c742c6`)
384. `[C3]` `aska-physical/cfrp-strengthening/tests/test_verify_zoneb.py` (24,632 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:9a4199e42be04da7`)
385. `[C3]` `aska-physical/cfrp-strengthening/results/track-1-flexure/verify.py` (17,138 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:3d41d46c2164669f`)
386. `[C3]` `aska-physical/cfrp-strengthening/src/flexure440.py` (8,419 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:77583629134777eb`)
387. `[C3]` `aska-physical/cfrp-strengthening/studies/exact-flexure/verify.c` (8,376 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:7cc5e0707d1febb7`)
388. `[C3]` `aska-physical/cfrp-strengthening/studies/exact-flexure/test.py` (7,953 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:80600e30cccca413`)
389. `[C3]` `aska-physical/cfrp-strengthening/studies/exact-flexure/verify.py` (5,869 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:c9495b4ede72d04b`)
390. `[C3]` `aska-physical/cfrp-strengthening/tests/test_track1.py` (3,121 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:c15be2ba46416f9e`)
391. `[C3]` `aska-physical/cfrp-strengthening/studies/exact-flexure/README.md` (10,881 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:bc9591b5fa6ca536`)
392. `[C3]` `aska-physical/cfrp-strengthening/tracks/track-1-flexure-example.md` (7,783 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:0883229607545cb3`)
393. `[C3]` `aska-physical/cfrp-strengthening/results/track-1-flexure/PROOF.md` (7,703 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:07cdd95c23496e67`)
394. `[C3]` `aska-physical/cfrp-strengthening/docs/audit.md` (6,858 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:48bf83ba4604068f`)
395. `[C3]` `aska-physical/cfrp-strengthening/README.md` (3,186 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:05b9658ad9903358`)
396. `[C3]` `aska-physical/cfrp-strengthening/CONTRIBUTING.md` (2,826 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:6f5d52508a9de5bd`)
397. `[C3]` `aska-physical/cfrp-strengthening/docs/status.md` (2,650 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:169751f2f4a65f7b`)
398. `[C3]` `aska-physical/cfrp-strengthening/docs/review-ledger.md` (1,472 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:68d21ac904dcdc7d`)
399. `[C3]` `aska-physical/cfrp-strengthening/CONTRIBUTORS.md` (1,443 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:6efc0747fa0a0f27`)
400. `[C3]` `aska-physical/cfrp-strengthening/tracks/README.md` (1,140 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:720e1501539e22a9`)
401. `[C3]` `aska-physical/cfrp-strengthening/studies/exact-flexure/cert.txt` (11,284 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:dc869afcb4199452`)
402. `[C3]` `aska-physical/cfrp-strengthening/certificates/track-1-flexure.json` (2,621 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:6d827c5911e7e8e2`)
403. `[C3]` `aska-physical/cfrp-krawczyk/tracks/exact-krawczyk-tolerance-envelope/section.py` (10,737 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:76bc3f2b0aea9095`)
404. `[C3]` `aska-physical/cfrp-krawczyk/tracks/exact-krawczyk-tolerance-envelope/replay.py` (9,706 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:fb65f7c600d25593`)
405. `[C3]` `aska-physical/cfrp-krawczyk/tracks/exact-krawczyk-tolerance-envelope/test_companion.py` (7,649 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:14dabc427e516ece`)
406. `[C3]` `aska-physical/cfrp-krawczyk/tracks/exact-krawczyk-tolerance-envelope/sweep.c` (6,793 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:0ba3f0df28f08ade`)
407. `[C3]` `aska-physical/cfrp-krawczyk/tracks/exact-krawczyk-tolerance-envelope/intervals.py` (2,707 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:c4676a62d1190c0f`)
408. `[C3]` `aska-physical/cfrp-krawczyk/tracks/exact-krawczyk-tolerance-envelope/envelope.py` (1,964 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:4fc65b8151b85702`)
409. `[C3]` `aska-physical/cfrp-krawczyk/tracks/exact-krawczyk-tolerance-envelope/cases.py` (1,636 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:ce0d01d8d2631674`)
410. `[C3]` `aska-physical/cfrp-krawczyk/tracks/exact-krawczyk-tolerance-envelope/README.md` (10,733 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:acd31ac47d5ffc86`)
411. `[C3]` `aska-physical/cfrp-masts/c/mast_cert_verify.c` (16,000 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:46881fe82fddf514`)
412. `[C3]` `aska-physical/cfrp-masts/studies/fcc-end-tube-clearance/fcc_end_tube_clearance.py` (13,061 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:0351f537c2b82f1b`)
413. `[C3]` `aska-physical/cfrp-masts/studies/mast-envelope/mast.py` (11,468 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:e7cc1ebb9e84fa5e`)
414. `[C3]` `aska-physical/cfrp-masts/studies/fcc-end-tube-clearance/test_fcc_end_tube_clearance_r5.py` (9,427 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:deae7e85e0723fc4`)
415. `[C3]` `aska-physical/cfrp-masts/studies/mast-envelope/mutations.py` (7,595 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:b130bce78b46555a`)
416. `[C3]` `aska-physical/cfrp-masts/tests/test_mast_envelope.py` (5,309 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:6fffaafd68ecfdd0`)
417. `[C3]` `aska-physical/cfrp-masts/tests/test_verify_o_mode.py` (4,872 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:f463d1adb99559a7`)
418. `[C3]` `aska-physical/cfrp-masts/studies/mast-envelope/fold.py` (4,298 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:cd119c55d37b4e81`)
419. `[C3]` `aska-physical/cfrp-masts/tests/test_physical_hardening.py` (3,864 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:74dca03974ec93db`)
420. `[C3]` `aska-physical/cfrp-masts/c/fold.h` (5,178 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:bb525e06ff60df52`)
421. `[C3]` `aska-physical/cfrp-masts/studies/mast-envelope/README.md` (16,006 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:71ad27d0e3dfce12`)
422. `[C3]` `aska-physical/cfrp-masts/studies/fcc-end-tube-clearance/CAPTURE.md` (13,977 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:ad0f5951c04265d9`)
423. `[C3]` `aska-physical/cfrp-masts/README.md` (6,900 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:ff33d734ecd06183`)
424. `[C3]` `aska-physical/cfrp-masts/studies/fcc-end-tube-clearance/README.md` (6,051 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:666aca68f594c078`)
425. `[C3]` `aska-physical/cfrp-masts/HANDOFF.md` (2,929 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:7000281cb326f99f`)
426. `[C3]` `aska-physical/graph-fab/tests.py` (8,786 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:1c65d3e1c3bf8436`)
427. `[C3]` `aska-physical/graph-fab/check.py` (1,879 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:e927ba3a6f587d0c`)
428. `[C3]` `aska-physical/graph-fab/THEORY.md` (16,167 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:c0394c88c088efd4`)
429. `[C3]` `aska-physical/graph-fab/README.md` (6,071 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:f5aee330ea10e2ad`)
430. `[C3]` `aska-physical/graph-fab/verify.c` (15,359 B, `P3_ASKA_PHYSICAL`, `OVERLAP`, `sha256:bdad7976043f5518`)
431. `[C3]` `aska-physical/graph-fab/certify.py` (10,825 B, `P3_ASKA_PHYSICAL`, `OVERLAP`, `sha256:077473c26ae728e0`)
432. `[C3]` `aska-physical/venturi-collars/studies/cascaded-choke-and-cycle-ventilation-audit/cascaded_cycle_ventilation_audit.py` (43,763 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:8edc73f710e8e82c`)
433. `[C3]` `aska-physical/venturi-collars/studies/cascaded-choke-and-cycle-ventilation-audit/test_cascaded_cycle_ventilation_r5.py` (25,161 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:e563de11ae5fc37e`)
434. `[C3]` `aska-physical/venturi-collars/tests/test_verify_nan_zoneb.py` (14,133 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:e6c82d78cb7200c9`)
435. `[C3]` `aska-physical/venturi-collars/c/venturi_cert_verify.c` (13,413 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:e5d5c5ebb6f3f77c`)
436. `[C3]` `aska-physical/venturi-collars/tests/test_physical_hardening.py` (9,442 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:3c79c359c80ce441`)
437. `[C3]` `aska-physical/venturi-collars/studies/operating-envelope/test_venturi.py` (8,903 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:6ede3a0c5db46352`)
438. `[C3]` `aska-physical/venturi-collars/tests/test_verify_O_safety.py` (7,595 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:8812ade96945f3d3`)
439. `[C3]` `aska-physical/venturi-collars/studies/operating-envelope/mutations.py` (6,810 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:0f108c8d7dd65dc5`)
440. `[C3]` `aska-physical/venturi-collars/studies/operating-envelope/check.py` (4,315 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:7398e67c90eef6bb`)
441. `[C3]` `aska-physical/venturi-collars/studies/operating-envelope/README.md` (11,163 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:b1562d520c10234c`)
442. `[C3]` `aska-physical/venturi-collars/README.md` (7,566 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:6420f90d258b3b35`)
443. `[C3]` `aska-physical/venturi-collars/studies/cascaded-choke-and-cycle-ventilation-audit/README.md` (5,065 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:feea02d1521ef05a`)
444. `[C3]` `aska-physical/venturi-collars/HANDOFF.md` (4,202 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:5e0471c89598ec75`)
445. `[C3]` `aska-physical/venturi-collars/CHANGELOG.md` (3,067 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:5e716a68bb774e62`)
446. `[C3]` `aska-physical/venturi-collars/studies/cascaded-choke-and-cycle-ventilation-audit/cascaded_cycle_ventilation_certificate.json` (15,544 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:5f419dfc40d0549f`)
447. `[C3]` `aska-physical/venturi-collars/results/certificate.json` (3,304 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:3812b1bd8cc4b845`)
448. `[C3]` `aska-physical/venturi-collars/verify.py` (20,607 B, `P3_ASKA_PHYSICAL`, `OVERLAP`, `sha256:d47d48ca8ac59e61`)
449. `[C3]` `aska-physical/venturi-collars/studies/operating-envelope/venturi.py` (12,060 B, `P3_ASKA_PHYSICAL`, `OVERLAP`, `sha256:9844005af00e1bca`)
450. `[C3]` `aska-physical/venturi-bio-ops/studies/cascaded-choke-and-cycle-ventilation-audit/cascaded_cycle_ventilation_audit.py` (42,602 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:e103eb4632d1a2e6`)
451. `[C3]` `aska-physical/venturi-bio-ops/studies/cascaded-choke-and-cycle-ventilation-audit/test_cascaded_cycle_ventilation_r5.py` (20,959 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:0054571bfa3a2dd8`)
452. `[C3]` `aska-physical/venturi-bio-ops/README.md` (6,113 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:f5ad663e8c0a3436`)
453. `[C3]` `aska-physical/venturi-bio-ops/HANDOFF.md` (2,820 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:27656c15d0f1c079`)
454. `[C3]` `aska-physical/venturi-bio-ops/CHANGELOG.md` (486 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:1a1b045e93c54700`)
455. `[C3]` `aska-physical/venturi-bio-ops/results/certificate.json` (2,110 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:c93eb98b2431b2b7`)
456. `[C3]` `aska-physical/venturi-bio-ops/verify.py` (6,802 B, `P3_ASKA_PHYSICAL`, `OVERLAP`, `sha256:4d3ef70932572b25`)
457. `[C3]` `aska-physical/optifab/studies/biruni-morse-exact-cert/python/morse_biruni_cert.py` (42,589 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:8c94a676a8b46076`)
458. `[C3]` `aska-physical/optifab/studies/biruni-morse-exact-cert/src/biruni_morse_cert.c` (54,502 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:a485b1c9d1b9d803`)
459. `[C3]` `aska-physical/optifab/studies/schur-metrology-closure/optifab_schur_metrology_audit.py` (40,859 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:1ac33d231f12e5fe`)
460. `[C3]` `aska-physical/optifab/studies/schur-metrology-closure/optifab_schur_metrology_oracle.py` (46,322 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:e73d061dd44331e1`)
461. `[C3]` `aska-physical/optifab/studies/schur-metrology-closure/test_optifab_schur_metrology_r5.py` (48,898 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:ba9116adfebf0805`)
462. `[C3]` `aska-physical/optifab/studies/campus-dispatch/day.py` (6,364 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:e7505312e219130a`)
463. `[C3]` `aska-physical/optifab/formal/lakefile.toml` (329 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:c39c0593d53e528e`)
464. `[C3]` `aska-physical/optifab-hexapod/studies/cycle-thermal-contraction-audit/optifab_bio_thermal_audit.py` (35,961 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:a2d58806dee9cd83`)
465. `[C3]` `aska-physical/optifab-hexapod/tests/test_nan_and_zoneb_hardening.py` (23,379 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:7235e27b2079f06c`)
466. `[C3]` `aska-physical/optifab-hexapod/studies/krawczyk-hexapod-catoptric/defocus.py` (4,561 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:e72173a961b5e528`)
467. `[C3]` `aska-physical/optifab-parity/optifab/lattice.py` (4,275 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:50df3b63c32fe6db`)
468. `[C3]` `aska-physical/fibral-rigidity/studies/prestress-bracing-audit/prestress_localization_audit.py` (41,396 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:793979417ba9ac43`)
469. `[C3]` `aska-physical/fibral-rigidity/tests/test_verify_nan_zoneb.py` (50,833 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:e5221052663235f1`)
470. `[C3]` `aska-physical/fibral-rigidity/studies/prestress-bracing-audit/test_prestress_localization_r5.py` (20,542 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:69e16a179ad6e11a`)
471. `[C3]` `aska-physical/fibral-rigidity/tests/test_stress_cert.py` (15,082 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:1f684c50c6651b30`)
472. `[C3]` `aska-physical/fibral-rigidity/c/stress_cert_verify.c` (14,214 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:696acd42c48101c1`)
473. `[C3]` `aska-physical/fibral-rigidity/prestress/exact.py` (9,853 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:236536e58d7aea75`)
474. `[C3]` `aska-physical/fibral-rigidity/tests/test_physical_hardening.py` (7,593 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:c4c956665362f226`)
475. `[C3]` `aska-physical/fibral-rigidity/prestress/certificate.py` (7,495 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:6b57c1381bee2be9`)
476. `[C3]` `aska-physical/fibral-rigidity/prestress/lattice.py` (4,492 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:f6a885d95c13217b`)
477. `[C3]` `aska-physical/fibral-rigidity/stress_cert.py` (1,922 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:cf91e82d3b77e395`)
478. `[C3]` `aska-physical/fibral-rigidity/prestress/examples.py` (1,535 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:971b2029d71da5a7`)
479. `[C3]` `aska-physical/fibral-rigidity/README.md` (10,968 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:0bd18439dd9952ad`)
480. `[C3]` `aska-physical/fibral-rigidity/studies/prestress-bracing-audit/README.md` (3,487 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:4505e74c6ec3943c`)
481. `[C3]` `aska-physical/fibral-rigidity/HANDOFF.md` (687 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:1602800f6ed6e099`)
482. `[C3]` `aska-physical/fibral-rigidity/data/carbon_fibers.json` (4,406 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:a1d6346588061781`)
483. `[C3]` `aska-physical/fibral-rigidity/studies/prestress-bracing-audit/prestress_localization_certificate.json` (4,201 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:9bad21ea0c0281bd`)
484. `[C3]` `aska-physical/[REDACTED_SECRET:private_org_ref]/formal/Check.lean` (7,311 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:d251e0a8762ec966`)
485. `[C3]` `aska-physical/[REDACTED_SECRET:private_org_ref]/blueprint_engine/planar_routing.py` (33,985 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:58e295a98e9446d0`)
486. `[C3]` `aska-physical/[REDACTED_SECRET:private_org_ref]/blueprint_engine/glyph_decoder.py` (31,045 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:3968a91c0a93aeae`)
487. `[C3]` `aska-physical/[REDACTED_SECRET:private_org_ref]/native/pdf.c` (29,379 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:54b31637728d6d92`)
488. `[C3]` `aska-physical/[REDACTED_SECRET:private_org_ref]/blueprint_engine/vector_extract.py` (29,081 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:dad3c3c4652d77d7`)
489. `[C3]` `aska-physical/[REDACTED_SECRET:private_org_ref]/blueprint_engine/verifier.py` (23,177 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:bb106beed059fcca`)
490. `[C3]` `aska-physical/[REDACTED_SECRET:private_org_ref]/blueprint_engine/train_synth_char_cnn.py` (20,821 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:08406e1b3e42d750`)
491. `[C3]` `aska-physical/[REDACTED_SECRET:private_org_ref]/blueprint_engine/quote_engine.py` (17,778 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:62ab020ae7a192e6`)
492. `[C3]` `aska-physical/[REDACTED_SECRET:private_org_ref]/tests/test_maxwell.py` (7,406 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:8bde0a7e94177903`)
493. `[C3]` `aska-physical/metamaterial-certs/tools/audit.py` (8,767 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:5dc87fafc5d54a7e`)
494. `[C3]` `aska-physical/metamaterial-certs/python/frames.py` (8,016 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:746898694a87b1d2`)
495. `[C3]` `aska-physical/metamaterial-certs/tests/test_elastic.py` (5,338 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:019bb5f6edad5a58`)
496. `[C3]` `aska-physical/metamaterial-certs/python/bloch.py` (5,246 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:abbc56797e4dd006`)
497. `[C3]` `aska-physical/photonics-abcd-certs/tests/audit.py` (11,258 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:29fff6e1c4176df0`)
498. `[C3]` `aska-physical/photonics-abcd-certs/python/cavity.py` (7,396 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:4a75c08383ecd6e7`)
499. `[C3]` `aska-physical/photonics-abcd-certs/python/polar.py` (6,925 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:379766e0e5945106`)
500. `[C3]` `aska-physical/photonics-abcd-certs/c/cavity.c` (6,717 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:238d0df6be255305`)
501. `[C3]` `aska-physical/kinematics-screw-certs/c/kernel.c` (10,400 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:ce110b60a036e998`)
502. `[C3]` `aska-physical/kinematics-screw-certs/c/motors.c` (8,477 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:69958880a15801e8`)
503. `[C3]` `aska-physical/kinematics-screw-certs/python/motors.py` (8,233 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:af0bfe827e01047c`)
504. `[C3]` `aska-physical/kinematics-screw-certs/tests/mutate.py` (7,956 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:1538ff60b39f646c`)
505. `[C3]` `aska-physical/acoustics-elastodynamics-certs/tests/test_elasticity.py` (8,050 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:dcd3cf38a4beb4da`)
506. `[C3]` `aska-physical/acoustics-elastodynamics-certs/src/elasticerts/elasticity.py` (7,533 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:86aa312c082e5094`)
507. `[C3]` `aska-physical/acoustics-elastodynamics-certs/src/elasticerts/waves.py` (6,884 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:36c2bb801050383e`)
508. `[C3]` `aska-physical/acoustics-elastodynamics-certs/tests/test_waves.py` (6,761 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:12f7dd5c954bd448`)
509. `[C3]` `aska-physical/structural-buckling-euler-certs/src/buckling.py` (11,293 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:fd4fb4427f032645`)
510. `[C3]` `aska-physical/structural-buckling-euler-certs/src/beam.py` (10,199 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:2f68ff31f7dedd1b`)
511. `[C3]` `aska-physical/structural-buckling-euler-certs/csrc/main.c` (9,607 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:56f195aa7720350b`)
512. `[C3]` `aska-physical/structural-buckling-euler-certs/tests/mutations.py` (9,219 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:0c5cb736e4e44ae9`)
513. `[C3]` `aska-physical/signal-filter-ztransform-certs/csrc/dsp.c` (11,692 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:3cba64eecdc9f0ba`)
514. `[C3]` `aska-physical/signal-filter-ztransform-certs/src/stability.py` (10,561 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:7502c9c7bfce9558`)
515. `[C3]` `aska-physical/signal-filter-ztransform-certs/src/structures.py` (10,349 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:cc68499a822bd211`)
516. `[C3]` `aska-physical/signal-filter-ztransform-certs/tests/native.c` (8,544 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:ce9953c9f4dc019f`)
517. `[C3]` `aska-physical/robotics-inverse-kinematics-certs/csrc/verify.c` (10,153 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:1215ff5f9fc410cf`)
518. `[C3]` `aska-physical/robotics-inverse-kinematics-certs/src/certificates.py` (9,649 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:542daef268bf5ea1`)
519. `[C3]` `aska-physical/robotics-inverse-kinematics-certs/tests/batches.py` (9,231 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:e57290d172cafa92`)
520. `[C3]` `aska-physical/robotics-inverse-kinematics-certs/tests/test_exact.py` (8,314 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:c4942fbccc755c12`)
521. `[C3]` `aska-physical/heat-diffusion-cranknicolson-certs/tests/test_heat.py` (10,618 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:4b708209ccf4b335`)
522. `[C3]` `aska-physical/heat-diffusion-cranknicolson-certs/src/heat.py` (9,871 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:e09334d700e0d2a6`)
523. `[C3]` `aska-physical/heat-diffusion-cranknicolson-certs/csrc/verify.c` (7,971 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:6a08ae99eb9a6172`)
524. `[C3]` `aska-physical/heat-diffusion-cranknicolson-certs/csrc/heat.c` (7,456 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:bcb350f2eae89995`)
525. `[C3]` `aska-physical/battery-electrochemistry-butler-volmer-sei-certs/generate.py` (6,546 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:3a2ef52c67f6f306`)
526. `[C3]` `aska-physical/battery-electrochemistry-butler-volmer-sei-certs/native/check.c` (5,818 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:a8e0f4c94626f035`)
527. `[C3]` `aska-physical/battery-electrochemistry-butler-volmer-sei-certs/identities.py` (5,145 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:cda0b65b13f36011`)
528. `[C3]` `aska-physical/battery-electrochemistry-butler-volmer-sei-certs/drift.py` (4,964 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:2e5087332c305a2d`)
529. `[C3]` `aska-physical/casting-chvorinov-riser-solidification-certs/oracle.py` (14,466 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:a15511f4e0953d9c`)
530. `[C3]` `aska-physical/casting-chvorinov-riser-solidification-certs/native/kernels.c` (8,845 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:c5d9c5449255f059`)
531. `[C3]` `aska-physical/casting-chvorinov-riser-solidification-certs/tests/native.py` (7,346 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:0fbe399c557fcd74`)
532. `[C3]` `aska-physical/casting-chvorinov-riser-solidification-certs/tests/reference.py` (6,788 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:f404b11783836265`)
533. `[C3]` `aska-physical/chemical-stoichiometry-gibbs-certs/native/verify.c` (11,002 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:46b991c32b11640d`)
534. `[C3]` `aska-physical/chemical-stoichiometry-gibbs-certs/generate.py` (10,925 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:ebfbfbb328f21987`)
535. `[C3]` `aska-physical/chemical-stoichiometry-gibbs-certs/native/engine.c` (7,438 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:da41b4b0ab7f32f2`)
536. `[C3]` `aska-physical/chemical-stoichiometry-gibbs-certs/networks.py` (6,510 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:c0cf75999b17ffc7`)
537. `[C3]` `aska-physical/circuit-kirchhoff-tellegen-certs/check_networks.py` (14,869 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:d8e867c3150fa9cf`)
538. `[C3]` `aska-physical/circuit-kirchhoff-tellegen-certs/native/verify.c` (9,068 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:4ebe99f520c327a4`)
539. `[C3]` `aska-physical/circuit-kirchhoff-tellegen-certs/check_examples.py` (7,753 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:f57b30b9d801826b`)
540. `[C3]` `aska-physical/circuit-kirchhoff-tellegen-certs/native/engine.c` (6,173 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:ff4ee718bd5cc7cd`)
541. `[C3]` `aska-physical/cnc-machining-chatter-stability-lobe-certs/rounding.py` (6,640 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:5d8e12dece3f4624`)
542. `[C3]` `aska-physical/cnc-machining-chatter-stability-lobe-certs/native/check.c` (5,825 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:cdfcafcc16c58815`)
543. `[C3]` `aska-physical/cnc-machining-chatter-stability-lobe-certs/dynamics.py` (5,554 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:83c952e8820e3e93`)
544. `[C3]` `aska-physical/cnc-machining-chatter-stability-lobe-certs/crosscheck.py` (5,332 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:ab68756255c0213c`)
545. `[C3]` `aska-physical/composite-laminate-clt-tsai-wu-certs/failure.py` (9,612 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:064a743128cff7fb`)
546. `[C3]` `aska-physical/composite-laminate-clt-tsai-wu-certs/check_laminate.py` (9,085 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:0d6133bdc88bb5eb`)
547. `[C3]` `aska-physical/composite-laminate-clt-tsai-wu-certs/drift.py` (6,448 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:ab0266d116bfcc55`)
548. `[C3]` `aska-physical/composite-laminate-clt-tsai-wu-certs/native/driver.c` (5,688 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:fb8e046ee4537718`)
549. `[C3]` `aska-physical/control-kalman-riccati-certs/verify_filter.py` (12,175 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:5cda384cbc1a4cad`)
550. `[C3]` `aska-physical/control-kalman-riccati-certs/verify_control.py` (9,661 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:bc81e7a91520432c`)
551. `[C3]` `aska-physical/control-kalman-riccati-certs/native/verify.c` (7,243 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:b697ec2882d136ca`)
552. `[C3]` `aska-physical/control-kalman-riccati-certs/verify_float.py` (6,710 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:657de210e6582a68`)
553. `[C3]` `aska-physical/corrosion-tafel-evans-passivation-certs/native/verify.c` (7,422 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:5d87cb31d4dd6c8b`)
554. `[C3]` `aska-physical/corrosion-tafel-evans-passivation-certs/balances.py` (7,158 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:9c08797b23ead556`)
555. `[C3]` `aska-physical/corrosion-tafel-evans-passivation-certs/binary32.py` (6,542 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:a21761d74b8fed89`)
556. `[C3]` `aska-physical/corrosion-tafel-evans-passivation-certs/stern.py` (5,064 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:5af454a37754e159`)
557. `[C3]` `aska-physical/crystallography-bravais-reciprocal-certs/native/verify.c` (12,543 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:d6ea4b1952ddf3d9`)
558. `[C3]` `aska-physical/crystallography-bravais-reciprocal-certs/generate.py` (8,115 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:50c0ce2a1b74e65f`)
559. `[C3]` `aska-physical/crystallography-bravais-reciprocal-certs/native/engine.c` (6,396 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:704c2c4f50d458d8`)
560. `[C3]` `aska-physical/crystallography-bravais-reciprocal-certs/faults.py` (3,977 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:40c9af7b6356f448`)
561. `[C3]` `aska-physical/elastoplastic-yield-vonmises-certs/python/verify.py` (10,903 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:7cb68aea616e7230`)
562. `[C3]` `aska-physical/elastoplastic-yield-vonmises-certs/native/verify.c` (8,350 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:e1005f7dc25f2dfc`)
563. `[C3]` `aska-physical/elastoplastic-yield-vonmises-certs/python/batches.py` (7,213 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:a65de30c73530f43`)
564. `[C3]` `aska-physical/elastoplastic-yield-vonmises-certs/python/generate.py` (7,009 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:b9a1bd744ca66c83`)
565. `[C3]` `aska-physical/electrodynamics-waveguide-dispersion-certs/native/verify.c` (13,219 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:2bb006112849d3e9`)
566. `[C3]` `aska-physical/electrodynamics-waveguide-dispersion-certs/checker/physics.py` (8,360 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:cff4705635d6f8d4`)
567. `[C3]` `aska-physical/electrodynamics-waveguide-dispersion-certs/native/kernels.c` (5,506 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:16db3da32ed861fa`)
568. `[C3]` `aska-physical/electrodynamics-waveguide-dispersion-certs/producer/physics.py` (5,340 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:e92bf9ad884bdc32`)
569. `[C3]` `aska-physical/fracture-mechanics-griffith-paris-certs/tests/native.py` (9,119 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:fda9c75067939821`)
570. `[C3]` `aska-physical/fracture-mechanics-griffith-paris-certs/tests/python.py` (7,995 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:d323bdd687494ef3`)
571. `[C3]` `aska-physical/fracture-mechanics-griffith-paris-certs/oracle.py` (7,311 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:7fd6c6d74c8979f8`)
572. `[C3]` `aska-physical/fracture-mechanics-griffith-paris-certs/binary32.py` (5,044 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:077fc848becafdad`)
573. `[C3]` `aska-physical/gas-turbine-brayton-rankine-cycle-certs/native/verify.c` (9,175 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:884464ec318af2e6`)
574. `[C3]` `aska-physical/gas-turbine-brayton-rankine-cycle-certs/proofs.py` (6,931 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:e8e24178be951646`)
575. `[C3]` `aska-physical/gas-turbine-brayton-rankine-cycle-certs/mutations.py` (6,449 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:becdeef67d09203f`)
576. `[C3]` `aska-physical/gas-turbine-brayton-rankine-cycle-certs/binary32.py` (4,830 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:c7eed3fdaeba030d`)
577. `[C3]` `aska-physical/gear-involute-lewis-agma-contact-certs/geometry.py` (10,317 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:6ca9fd8e696c30d5`)
578. `[C3]` `aska-physical/gear-involute-lewis-agma-contact-certs/batch.py` (10,122 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:dcc6f8e28856a5d0`)
579. `[C3]` `aska-physical/gear-involute-lewis-agma-contact-certs/loads.py` (9,275 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:b33f80f10f421743`)
580. `[C3]` `aska-physical/gear-involute-lewis-agma-contact-certs/native/vector.c` (6,929 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:6dfa76bc3927ce6e`)
581. `[C3]` `aska-physical/heat-exchanger-ntu-lmtd-certs/dominance.py` (6,904 B, `P3_ASKA_PHYSICAL`, `NEW`, `sha256:ade2bc2c1132d94e`)
582. `[C3]` `Foundation-0/bayt-al-hikma/socratic-operator-seminar/lean_pilot1_theorems/AxiomAudit.lean` (2,572 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:69571c3419f5ac51`)
583. `[C3]` `Foundation-0/bayt-al-hikma/raw-arabic-scientific-mesh/VerifyAxioms.lean` (1,497 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:e41a4775595ffa9a`)
584. `[C3]` `Foundation-0/bayt-al-hikma/heritage-exact-operators/VerifyAxioms.lean` (1,481 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:26d70a87465b5644`)
585. `[C3]` `Foundation-0/bayt-al-hikma/heritage-corpus-atlas/VerifyAxioms.lean` (1,213 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:ce746bfd47333d17`)
586. `[C3]` `Foundation-0/bayt-al-hikma/arabic-continuum/arabic_continuum_oracle.py` (45,188 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:24e3b164365b7d00`)
587. `[C3]` `Foundation-0/bayt-al-hikma/arabic-continuum/test_arabic_continuum_r5.py` (63,458 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:9f88ea2126424d8c`)
588. `[C3]` `Foundation-0/bayt-al-hikma/arabic-lexicon/arabic_lexicon_audit.py` (46,442 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:4f74dc39d23b00ee`)
589. `[C3]` `Foundation-0/bayt-al-hikma/arabic-lexicon/arabic_lexicon_oracle.py` (56,302 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:9d6da97ba142f00b`)
590. `[C3]` `Foundation-0/bayt-al-hikma/arabic-lexicon/test_arabic_lexicon_r5.py` (54,560 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:1cf767cc51520784`)
591. `[C3]` `Foundation-0/bayt-al-hikma/heritage-corpus-atlas/s89_heritage_atlas_oracle.py` (63,826 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:036d41405142a10d`)
592. `[C3]` `Foundation-0/bayt-al-hikma/heritage-corpus-atlas/test_s89_heritage_atlas_r5.py` (82,375 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:9a804473d7b59a30`)
593. `[C3]` `Foundation-0/bayt-al-hikma/verification/outside-recount/ast_scan.py` (798 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:5642668082220c1d`)
594. `[C3]` `Foundation-0/bayt-zij-b50/verification/outside-recount/nulls2.py` (21,700 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:7cf9bc60472f94b1`)
595. `[C3]` `Foundation-0/bayt-exact-witnesses/verification/outside-recount/rc2_common.py` (4,336 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:8d9d17f3132d8f76`)
596. `[C3]` `Foundation-0/bayt-heritage-capture/raw-arabic-scientific-mesh/s92_raw_arabic_mesh_oracle.py` (42,149 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:1c3bf140a065a4a5`)
597. `[C3]` `Foundation-0/bayt-heritage-capture/verification/outside-recount/retract_search.py` (1,932 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:37d2c005ad0ed4ab`)
598. `[C3]` `Foundation-0/bayt-malecns-neuro/studies/malecns-wave22-neuro-bridge/MaleCNSNeuroBridge.lean` (27,474 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:24f27295acdf9a1b`)
599. `[C3]` `Foundation-0/bayt-malecns-neuro/verification/outside-recount/recount2.py` (16,235 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:c43f788a4ba63cd7`)
600. `[C3]` `Bayt-Heritage/03_mathematics/british_library_mathematics_manuscripts/README.md` (11,260 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:d55e798e82c95cc9`)
601. `[C3]` `Bayt-Heritage/03_mathematics/muhammad_ibn_musa_al_khwarizmi_164_232h/kitab_al_jam_wa_al_tafriq_hisab_al_hind/README.md` (4,903 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:b5135eb1cc799f3d`)
602. `[C3]` `Bayt-Heritage/03_mathematics/ghiyath_al_din_al_kashi_d832h/miftah_al_hisab/README.md` (3,021 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:5e29884138ade4c0`)
603. `[C3]` `Bayt-Heritage/03_mathematics/openiti_classical_mathematics/README.md` (2,853 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:5d4e6ee652e3fc2b`)
604. `[C3]` `Bayt-Heritage/03_mathematics/fuat_sezgin_gas_mathematics/README.md` (2,741 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:3648fc989402b3d3`)
605. `[C3]` `Bayt-Heritage/03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/madkhal_niqumakhus/README.md` (2,618 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:1b9367b80d6d636f`)
606. `[C3]` `Bayt-Heritage/03_mathematics/abu_abdallah_al_khwarizmi_al_katib_320_387h/mafatih_al_ulum/README.md` (2,580 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:5ee8a9a6bbbc61a0`)
607. `[C3]` `Bayt-Heritage/03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/makhrutat_abollonius/README.md` (2,563 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:554ccc9827a50af9`)
608. `[C3]` `Bayt-Heritage/03_mathematics/abu_al_rayhan_al_biruni_362_440h/istikhraj_al_awtar/README.md` (2,464 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:4302e36c49f2c572`)
609. `[C3]` `Bayt-Heritage/03_mathematics/abu_al_rayhan_al_biruni_362_440h/ifrad_al_maqal_amr_al_zilal/README.md` (2,420 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:d8e687b40c9694f2`)
610. `[C3]` `Bayt-Heritage/02_astronomy/openiti_classical_astronomy/full_texts/02_استيعاب_الوجوه_الممكنة_في_صنعة_الأس.md` (155,978 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:be393fecf6d0394a`)
611. `[C3]` `Bayt-Heritage/02_astronomy/ptolemaeus_arabus_corpus/full_texts/04_C.6.1_Taʿālīq_ʿalā_Kitāb_Baṭlamyūs_f.md` (20,731 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:6254e5d4ec184146`)
612. `[C3]` `Bayt-Heritage/02_astronomy/openiti_classical_astronomy/README.md` (3,258 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:61ebaff3955ac8b5`)
613. `[C3]` `Bayt-Heritage/04_optics_mechanics/al_hasan_ibn_al_haytham_354_430h/kitab_al_manazir/README.md` (5,718 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:bf4097b6eb517763`)
614. `[C3]` `Bayt-Heritage/04_optics_mechanics/abu_bakr_al_razi_251_313h/kitab_sirr_al_asrar_chemistry/README.md` (5,392 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:d384601eccf8e65d`)
615. `[C3]` `Bayt-Heritage/04_optics_mechanics/taqi_al_din_al_dimashqi_932_993h/al_turuq_al_saniyyah/README.md` (1,682 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:6cb3b63d9ba2d611`)
616. `[C3]` `Bayt-Heritage/04_optics_mechanics/banu_musa_ibn_shakir_d265h/kitab_al_hiyal/README.md` (1,638 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:884e2d5e230cf3e4`)
617. `[C3]` `Bayt-Heritage/04_optics_mechanics/ibn_sahl_wa_al_quhi_4th_century_h/al_handasa_wa_al_dioptrique/README.md` (1,521 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:789365460cbdd60a`)
618. `[C3]` `Bayt-Heritage/04_optics_mechanics/badi_al_zaman_al_jazari_530_602h/al_hiyal_mechanical_devices/README.md` (1,453 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:bb7ca732ac663993`)
619. `[C3]` `Bayt-Heritage/04_optics_mechanics/abd_al_rahman_al_khazini_480_550h/mizan_al_hikmah/README.md` (1,424 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:c3b486700e979692`)
620. `[C3]` `Bayt-Heritage/04_optics_mechanics/abu_yusuf_yaqub_al_kindi_185_256h/rasail_al_kindi_al_ilmiyyah/README.md` (1,422 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:caa61bdb096c9c64`)
621. `[C3]` `Bayt-Heritage/04_physics_optics/british_library_optics_mechanics/README.md` (4,977 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:aa53d1dec41f4a13`)
622. `[C3]` `Bayt-Heritage/04_physics_optics/openiti_classical_physics_optics/README.md` (3,047 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:a30241032aab2728`)
623. `[C3]` `Bayt-Heritage/04_physics_optics/fuat_sezgin_gas_alchemy_chemistry/README.md` (2,684 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:599736782c193f66`)
624. `[C3]` `Bayt-Heritage/04_physics_optics/openiti_classical_physics_optics/schema_metadata.json` (820 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:debabde55eb16ead`)
625. `[C3]` `Bayt-Heritage/04_physics_optics/british_library_optics_mechanics/schema_metadata.json` (649 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:0868a14bde717a13`)
626. `[C3]` `Bayt-Heritage/04_physics_optics/fuat_sezgin_gas_alchemy_chemistry/schema_metadata.json` (591 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:d9730512e8ad762c`)
627. `[C3]` `Bayt-Heritage/04_physics_optics/british_library_optics_mechanics/bl_qdl_optics_mechanics.csv` (5,808 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:b442a03ae7c18865`)
628. `[C3]` `Bayt-Heritage/04_physics_optics/openiti_classical_physics_optics/openiti_classical_physics_optics_metadata.csv` (996 B, `P4_BAYT_AL_HIKMA`, `NEW`, `sha256:70409a7c6d65f005`)
