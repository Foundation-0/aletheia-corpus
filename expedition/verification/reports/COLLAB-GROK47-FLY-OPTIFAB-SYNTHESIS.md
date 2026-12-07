I'll read the synthesis report and the S99/S102 oracle files only, then extract the exact operator, the divergence obstruction, and one Farkas-closed benchmark.

The synthesis names Bottleneck 3 as an unclosed graph-to-geometry map. I'll extract the exact operators from the S99 and S102 sources before stating the obstruction.

The two Lean files share one algebraic identity. I'll pull the certified rational witnesses and check the inertia conventions before naming the operator.

The shared operator is the Haynsworth completion over \(\mathbb{Q}\). On the pinned Central Complex it has no printable kernel: the Farkas multiplier below is the obstruction.

## 1. Operator

\[
a\,Q(x,y)=(ax+by)^2+(ad-b^2)\,y^2,
\qquad
\Delta:=ad-b^2,
\qquad
\mathcal{S}_A\begin{pmatrix}A&B\\B^\top&D\end{pmatrix}=D-B^\top A^{-1}B.
\]

If \(a>0\) and \(\Delta<0\), then \(Q(-b,a)<0\). That is one polynomial, proved twice:

- `S99OptiFabFiveOrgConvergence.pillar2_haynsworth_square_completion` and `pillar2_schur_2x2_negative_inertia_witness`
- `DrosophilaConnectomeOperators.schur_complement_2x2_completion` and `krein_indefinite_signature_witness`

S101 only has the pivot sign: `sylvester_2x2_indefinite_negative_det_universal` says \(ac<b^2\Rightarrow ac-b^2<0\). Inertia order is \([n_+,n_0,n_-]\) in S99 and \([n_+,n_-,n_0]\) in S102. The tuples agree only when both non-positive slots are zero.

Three instantiations of \(\mathcal{S}_A\), not three vocabularies:

**Ring routing (S102).** Dale-signed \(W\in\mathbb{Z}^{n\times n}\), \(s_{ij}=W_{ij}+W_{ji}\),
\[
L_{ii}=\sum_{j\neq i}|s_{ij}|,\quad L_{ij}=-s_{ij}.
\]
Certificate on the 8-module supergraph (boundary \(\{M0\_Sensory, M6\_Descending, M7\_VNC\_Motor\}\), interior the other five, which include the Central Complex): \(L\) has LDLT inertia \([8,0,0]\), interior \([5,0,0]\), \(\mathcal{S}(L)\) has inertia \([3,0,0]\). Haynsworth: a positive-definite interior leaves a positive-definite boundary. The ring does not open a kernel on the sensorimotor cut.

**Plant × silicon (S99).** \(A\in\mathrm{Sym}_4(\mathbb{Q})\) physical, \(D\in\mathrm{Sym}_2(\mathbb{Q})\) digital, \(B(\eta)=\eta B_0\). \(\det M=\det A\cdot\det\mathcal{S}_A\). At \(\eta=1\), inertia \([6,0,0]\) in S99 order, verdict `ADMIT`. At \(\eta=3\), \(A\) and \(D\) stay \([4,0,0]\) and \([2,0,0]\), while \(\mathcal{S}\) has inertia \([1,0,1]\) and
\[
v=\Bigl(-\frac{3}{10},-\frac{2091}{3118},-\frac{990}{1559},-\frac{3885}{12472},1,0\Bigr),\quad v^\top Mv=-\frac{464071}{1247200}<0.
\]
Verdict `REFUSE_SCHUR_NEGATIVE_INERTIA`. Decoupled positive-definiteness does not pass the coupling.

**Memory hierarchy (S86/S101), as the boundary block of that same pivot.** Fast-tier feasibility is the scalar sign test \(\mathrm{bpw}\cdot\mathrm{params}\le 8\cdot\mathrm{budget}\) (`pillar2_residency_cliff_split`, S101 `residency_cliff_overflow_positive_universal`). The certified cliff is \(b_{\mathrm{crit}}=325/171\). S101 `double_buffer_latency_hiding_obstruction_universal` is the rank-1 case: \(0<\mathrm{slab}\cdot B_{\mathrm{pcie}}<\mathrm{slab}\cdot B_{\mathrm{gpu}}\) whenever \(B_{\mathrm{pcie}}<B_{\mathrm{gpu}}\), instantiated at \(B_{\mathrm{gpu}}/B_{\mathrm{pcie}}=1783/60\). Dense \(B=1\) streaming therefore cannot hide behind the GPU tier, so the digital coordinate binds first. S99's comparison of headrooms:
\[
\frac{1635789}{8388608}<\frac{27419}{137820},
\]
because \(1635789\cdot 137820=225444439980<230007242752=27419\cdot 8388608\). VRAM headroom of the rank-128 8 GiB stack is strictly tighter than the binding structural state `floor_punching_collar` (\(110401/137820\) used, headroom \(27419/137820\)).

Entropy bits \(12360/1279\) and the active-bitmap speedup \(55\) are conservation and work bounds (`entropy_coding_bit_savings`, `active_bitmap_two_level_work_bound`). They are not \(\mathcal{S}_A\).

## 2. Obstruction

A fab geometry in this corpus is an unsigned conductance Laplacian: Foster on \(K_8\) gives \(R_{\mathrm{eff}}=1/4\), \(\sum R=7\), and \(L\mathbf{1}=0\). The Dale operator is a different quadratic form.

On the Central Complex \(6\times 6\) (EPG, PEN, \(\Delta 7\), PEG, ER, PFL), row signs \((+1,+1,-1,+1,-1,+1)\), certificate inertia of \(L\) is \([6,0,0]\). Four symmetrized pairs are net inhibitory and
\[
\mathbf{1}^\top L\mathbf{1}=514732=4\sum_{s_{ij}<0}|s_{ij}|>0.
\]
So \(L\mathbf{1}\neq 0\). The linear system \(Ly=0\), \(\mathbf{1}^\top y=1\) is infeasible over \(\mathbb{Q}\). Its Farkas multiplier is \(q=L^{-1}\mathbf{1}\), checked in memory on the pinned anchor (`payload_sha256` `f72c14e9…a553ad`) by \(Lq=\mathbf{1}\):

| node | sign | \(q_i\) |
|---|---|---|
| EPG | \(+\) | \(614176496377715722884/13565664147358331824076959\) |
| PEN | \(+\) | \(1614486892455588932805/27131328294716663648153918\) |
| \(\Delta 7\) | \(-\) | \(-48672419544428742795/27131328294716663648153918\) |
| PEG | \(+\) | \(2800945620351917034703/27131328294716663648153918\) |
| ER | \(-\) | \(-449000171846805584665/13565664147358331824076959\) |
| PFL | \(+\) | \(1884140194424224688993/27131328294716663648153918\) |

Then \(p=(q,-1)\) kills the coefficient block of \(\begin{pmatrix}L\\\mathbf{1}^\top\end{pmatrix}\) and pairs to \(-1\neq 0\) with the right-hand side \((0,1)\). The constant mode costs
\[
\mathbf{1}^\top L^{-1}\mathbf{1}=\frac{3290626468374561095072}{13565664147358331824076959}>0.
\]
Because \(L\) is positive definite, every Schur complement is positive definite. The EPG|PFL cut (interior = PEN, \(\Delta 7\), PEG, ER) has
\[
a=\frac{23216477313908228763757}{699500715061237130}>0,\quad
\Delta=\frac{27131328294716663648153918}{69950071506123713}>0,
\]
so the completion identity gives \(Q>0\) off \(0\). No I/O pair carries a rational equilibrium.

The ring is also invisible to every static length. `al_tusi_pythagorean_frobenius_2x2` splits \(\|W\|_F^2\) into symmetric plus skew parts. The commutator norm on a \(2\times 2\) block is \(2(b-c)^2\bigl((b+c)^2+(a-d)^2\bigr)\), and `nonnormal_commutator_strict_pos` says this is positive when \(b\neq c\) and \(b+c\neq 0\). Certified CX skew fraction \(11068878987/91086359393\). The EPG\(\leftrightarrow\)ER block is \(20053\) against \(-123998\), opposing Dale signs, commutator square \(3719729622902507520948\). `al_tusi_ei_loop_oscillatory_obstruction`: \(\lambda^2+\alpha\beta>0\) for every \(\lambda\in\mathbb{Z}\). Squared distances depend only on the symmetric part, so a perfect length fit does not see the attractor.

`signed_triad_switching_invariance`: \(g_i\in\{\pm 1\}\) preserves cycle sign products and moves which edges are negative. Feature size and overhang do not. Absolute values are a gauge choice, not an invariant of \(W\).

Illegal identifications, each rejected by a certified inequality:

- Top-\(0.5\%\) synapse mass is \(1472611/12403908\); S86 top-\(0.5\%\) Hessian-CSR capture is \(3101/10000\). Gap \(5934602177/31009770000>0\) (`bio_vs_hessian_concentration_gap`). The Hessian tail is the heavier one.
- \(12360/1279\) bits per calculator edge is not \(325/171\) bpw.
- \(K_8\) Foster conductance is not the MaleCNS adjacency.
- ML4's \(D(\varphi)=\max\bigl|\|\varphi(u)-\varphi(v)\|-w_{uv}\bigr|\) uses a Euclidean norm, which is not a map on \(\mathbb{Q}\).

## 3. Benchmark `B3-CX6-FARKAS`

Inputs, both already pinned, no `.feather` copy: CX \(W\) from `s102_malecns_anchor.json`, and the S99 fab margins \(110401/137820\), \(1635789/8388608\), \(b_{\mathrm{crit}}=325/171\), \(\eta\in\{1,3\}\).

Arithmetic: `Fraction` only. Build \(L\) as above. Solve \(Ly=0\), \(\mathbf{1}^\top y=1\).

- Feasible: emit \(y\in\mathbb{Q}^6\) and stop. A squared-distance Gram of rank \(\le 3\) is a later test; this instance does not reach it.
- Infeasible: emit \(q=L^{-1}\mathbf{1}\) and the two positive pivots of \(\mathcal{S}\) on \(\{\mathrm{EPG},\mathrm{PFL}\}\).

This run is the infeasible branch. The multiplier \(q\) and the pivots \(\bigl(a,\,\Delta/a\bigr)\) are the certificate. No \(\varphi:V\to\mathbb{Q}^3\) is produced, so none is offered to a printer.

The fab half stays on its own matrix. Admit a plant state only when every physical utilization is \(\le 1\), \(\mathrm{bpw}\le 325/171\), and \(\mathcal{S}_A\) at the operating \(\eta\) has S99-inertia \([2,0,0]\). Nominal \(\eta=1\) admits. Overload \(\eta=3\) refuses by \(v^\top Mv=-464071/1247200\). The connectome trace ratio is not a VRAM occupancy and is not a third input to that gate.
