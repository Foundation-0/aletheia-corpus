# LPI-159 | ASTRA mathematical-to-neural medium blueprint

**Decision under PREREG-LPI-159-V1 — retain the bordered compatibility test as a candidate. K1 is PARTIAL, K2 and K3 are FALSIFIED, K4 is deferred.** The best signal is a global consistency test on supplied observations. There is no demonstrated end-to-end advantage for any of the three proposed replacements. Keep the Transformer. Test which additional operations preserve information that a particular readout discards.

This is a design and derivation pass using the preregistration, both continuum receipts and the Vibe Stage-1 summary. Upstream results are taken as supplied. No builds, verifier runs, new measurements or external literature audit were performed. The receipts cover continuum #87 at 22691245 and #88 at c73b51bb. The preregistration also identifies math0 #191 and fractals #71. Exact upstream checks, pending Stage-1 R4 and future neural tests have different scopes. The constructions below specify implementable specializations. They do not attribute new neural theorems, normalization constants or undocumented APIs to those sources.

## 1. Decision record before any redesign

Three seeds, means from SUMMARY_VIBE_STAGE1.md. Model sizes are trainable counts per competitor within each row. A lower duplication ratio indicates less relative degradation, while absolute OOD MSE measures accuracy.

| Probe | Parameters | Observation | Consequence |
|---|---:|---|---|
| 1A | 128 | Schur MSE 4.8635 → 4.9032, mean ratio 1.0092 ± 0.0113. Softmax 9.3213 → 8.8061, ratio 0.9432. Linear 9.7780 → 51.1637, ratio 5.4886 | Stable, but only 1.80× better OOD MSE than softmax and worse on ratio. Misses H1a under either reading of 3×. |
| 1B | 82 | Bordered AUROC 1.0000 ± 0 vs pairwise 0.5993 ± 0.1084 | H1b signal +0.4007. Check whether the generator gives the answer to an analytic feature. |
| 2A | 700 / 1116 / 674 | Tower 68.23%, 7.55%, 64.06% on carry, product, gcd predicate. All four carry means coincide | All below 80%. Valuation plus log at 68.23% misses the ≤60% control, below the >75% leakage flag. Audit class priors. |
| 3A | 151 | Directed head at depths 3–6 scores 67.87, 66.26, 68.97, 68.59%. Reverse 74.66%, cycles 62.08% vs bilinear cycles 71.88% | K3 fires. Symmetric reverse 86.82% is compatible with a biased single-direction test. It warrants a paired audit. |
| 3B | analytic | Green det 1, squared-distance Gram det −4, numerical minimum −1 | Geometry survives. The claimed 9/4 floor needs correction below. |

No post hoc metric replaces these decisions. The next three experiments are conditional proposals, including synthetic repairs before any H4 run. A successful redesign would require a separately versioned preregistration.

## 2. SOP-27 why-peel and puzzle artwork

A medium here specifies a state, legal updates, an observable and a failure certificate. Start with two inputs that look identical after the proposed compression. Ask which answer must change, what statistic separates them, and how to falsify its usefulness.

~~~text
                       o                     reported pair ✓
                     / | \                    1 ───── 2
                    a  b  c                   │ ╲   ╱ │
                  unit branches               │   ×   │    all four ?
                                              │ ╱   ╲ │
        units mod 3   1 + 1 → 2               3 ───── 4
                      1 + 2 → 0  carry
                                              A → B → C
        swap the terminals of a dot score     ↑_______│   strict cycle
~~~

* **Data.** Repeating a key with logit l changes its aggregate softmax mass from exp(l)/(Z+exp(l)) to r exp(l)/(Z+r exp(l)). A repeated report and r independent measurements can have identical tokens. Only provenance or a noise model tells them apart. Normalization supplies no cross-key precision or joint feasibility test. Partial observations require a restriction map to observed coordinates, uncertainty on the remainder and an update when another tap arrives. Filling missing entries with zero conflates absence with evidence.
* **Numbers.** BPE segmentation carries no fixed place-value or congruence law. Binary32 rounds 2^24+1 to 2^24 under ties-to-even. Even exact valuations collapse 1 and 2 at p=3, so the two sums in the picture have identical input depths and output depths 0 and 1. Keeping the leading unit distinguishes this pair. Longer carries need further digits. A real log channel can leak identity over a finite range. The impossibility concerns depths alone.
* **Logic.** For a common embedding and symmetric M, xᵀMy=yᵀMx. A single threshold gives the same decision on swapped arguments. A strict order cannot satisfy a positive-margin directed cycle. Pair scores alone need no shared potential. Separate Q and K, causal context, role tokens or a nonlinear decoder already escape the symmetry assumption. No universal Transformer impossibility follows.

### What the tripod actually rules out

Let o be the root of the unit star with three leaves. The grounded Green matrix is G=I₃. The resistance formula Gᵢᵢ+Gⱼⱼ−2Gᵢⱼ with a zero root row gives exactly the path lengths 1 and 2. Reading those lengths as **ordinary Euclidean distances** instead requires the rooted polarization Cᵢⱼ=(dᵢₒ²+dⱼₒ²−dᵢⱼ²)/2. Thus Cₒ=2I₃−11ᵀ has eigenvalues 2,2,−1, determinant −4 and inertia (2,1,0). For three displacement vectors the Cayley–Menger determinant is 8 det C, hence 8 for the Green realization with squared distances equal to paths, versus −32 for squared paths. Distortion one for the resistance readout does not give an isometric Euclidean norm embedding of the paths.

**Resolve the 9/4 conflict before scoring H3b.** Define D²=max(‖fᵢ−fⱼ‖²/dᵢⱼ²)/min(‖fᵢ−fⱼ‖²/dᵢⱼ²) over distinct pairs. Scale max to 1 and center the root at 0. For leaves uᵢ, 12/D² ≤ Σᵢ<ⱼ‖uᵢ−uⱼ‖² = 3Σᵢ‖uᵢ‖²−‖Σᵢuᵢ‖² ≤ 9. An equilateral centered unit triple has off-diagonal Gram −1/2 and attains D²=4/3. Thus **9/4 is false as a universal squared-distortion floor under this definition**. It is the square of 3/2, whereas this optimum is 2/√3 before squaring. The #87 receipt lists 4/3 and the Stage-1 caveat flags 9/4. Retain 9/4 as a disputed preregistered number only. A different constrained ratio would need its own definition and proof.

### Global compatibility, curvature and direction

With true nested subspaces T⊆U, Q_T=‖Π_T Y‖² and H=‖Y‖², orthogonality gives H−Q_T=(H−Q_U)+‖(Π_U−Π_T)Y‖². The two pivots of the bordered Gram [G v; vᵀ H] test the same global condition for G≻0,H>0. Pairwise tests can miss a negative collective direction. The supplied K₄ wall requires one H/log p to be both 15 and 12 across presentations. The discrepancy is 3 log p. A single presentation can have nonnegative slack and still disagree with the other. Check the shared scalar as well as each border.

For the Bures–Wasserstein metric d²(A,B)=tr(A+B)−2 tr√(A^{1/2}BA^{1/2}), take A=diag(16,4), B=diag(4,16), midpoint M=9I and X=[[5/2,3/2],[3/2,5/2]]. The commuting endpoints give d²(A,B)=8. In two dimensions the fidelity term is √(tr(AX)+2√(det A det X))=√82 at either endpoint and 9 at M. CAT(0) would imply 5=d²(M,X)≤25−2√82−2=23−2√82, impossible since √82>9. Unique projection arguments below use a different metric.

For D=diag(u,v), ‖[D,Q]‖²_F=(Q₁₂²+Q₂₁²)(u−v)² in the two-coordinate block. It detects mixing across distinct eigenvalues, vanishes on a degenerate block and is invariant under transpose. Its sign cannot orient an edge. A symmetric indefinite form remains symmetric. Direction needs an oriented operation, and contradiction needs a shared constraint.

## 3. Medium I | Grounded Schur–Green conditioning

### Forward state, border and second pivot

For N observed rows kᵢᵀ of K∈ℝ^{N×d}, scalar reported responses v and λ>0, set G=KKᵀ+λI, A=λI+KᵀK, P=A⁻¹, b=Kᵀv, c=vᵀv. Select rows before forming the state. For known independent precision weights scale both row and response by √wᵢ. Correlated noise requires joint whitening or a structured noise factor. General dense noise can erase the cost advantage.

~~~text
G⁻¹ = (I−KPKᵀ)/λ                 w = Pb                 read(q) = qᵀw
α = G⁻¹v = (v−Kw)/λ              Q = vᵀα = (c−bᵀw)/λ   s = H−Q
P₀ = I/λ, b₀ = 0, c₀ = 0          t = Pk                 ρ = 1+kᵀt
P⁺ = P−ttᵀ/ρ                     b⁺ = b+kv_new          c⁺ = c+v_new²
Q⁺ = Q+(v_new−kᵀw)²/(λρ)         w⁺ = w+t(v_new−kᵀw)/ρ
~~~

The feature rows (kᵢ,√λ eᵢ) realize G in a common augmented Hilbert space. For a genuine target Y with inner products v and norm budget H, s≥0 is unexplained squared norm. It is epistemic only relative to that feature and noise model. It is neither calibrated entropy nor a proof of a factual contradiction. A negative s on externally reported v,H certifies no such realization. If H and v are generated from the same Y, this alarm cannot fire. For a query target with v=Kq,H=qᵀq, s=λqᵀPq. Separate that uncertainty channel from the externally claimed budget. Report violations below −τ with scale-aware roundoff tolerance and recompute marginal cases at higher precision. Never clip before audit.

Second pivot C_T^⊥=G_T−v_Tv_Tᵀ/H is the Gram after removing the target direction. For H>0 require Cᵢᵢ≥0 and Cᵢⱼ²≤CᵢᵢCⱼⱼ. Equality means collinear projected vectors, including a zero vector. Sample pairs in O(d) each. Full PSD follows exactly from s≥0 when G≻0. At H=0 require v=0. Singular undamped G additionally needs v in range(G) and a pseudoinverse.

An explicit **synthetic** four-tap fixture uses G=I₄, vᵢ=√(15 log p/4), H=12 log p. Each three-tap cost is 11.25 log p, full cost 15 log p, s=−3 log p. C has collective eigenvalue −1/4. This illustrates the gap independently of the upstream two-presentation construction. Randomize row order, scale, sign and correlations. Include valid cases with identical marginal ranges and both feasible and incompatible shared budgets.

Repeated noisy rows increase evidence even here. For one repeated observation w_r=rkv/(λ+r‖k‖²). Exact replay invariance requires stable source IDs and total weight one per replay group, or genuinely redundant noiseless constraints. Give every baseline the same metadata. Report raw and grouped arms separately.

### Reverse equations, cost and selection

With bars denoting loss derivatives, use dL=⟨bar X,dX⟩_F. For scalar readout upstream g, u=Pq, residual e=v−Kw, add bar q=gw, bar v=gKu, bar K=g(euᵀ−(Ku)wᵀ), bar λ=−g uᵀw. For slack cotangent h add bar H=h, bar v=−2hα, bar K=2hα(αᵀK), bar λ=h‖α‖². For a symmetric second-pivot cotangent R add 2RK, −2Rv/H, vᵀRv/H² and tr R to bar K, bar v, bar H and bar λ respectively. Symmetrize R first. These are exact batch derivatives and sum over prefixes for causal outputs. Efficient reverse scanning uses dP⁺=dP−(dt tᵀ+t dtᵀ)/ρ+ttᵀdρ/ρ², dt=dP k+P dk, dρ=dkᵀt+kᵀdt, db⁺=db+dk v_new+k dv_new and dc⁺=dc+2v_new dv_new. Transpose each local differential once in reverse time. Checkpoint chunks to trade recomputation for training memory.

For m value channels keep KᵀV and per-channel squared norms. Work O(N(d²+dm)), streaming state O(d²+dm) for m≤d up to constants. Prefix training may otherwise save O(Nd²). No free all-pairs C. A dense initial solve costs O(d³), avoided by the diagonal start. Use blocked KᵀK, KᵀV GEMMs, blocked Woodbury updates with a small inner solve, FP32 accumulation and periodic Cholesky refresh. A one-token outer product is bandwidth limited. Benchmark decode separately. Use the positive Q increment or a square-root residual computation to avoid cancellation.

**Faddeev–LeVerrier scope.** For a d×d A, B₀=I, cⱼ=−tr(ABⱼ₋₁)/j, Bⱼ=ABⱼ₋₁+cⱼI, A⁻¹=−B_{d−1}/c_d when invertible. With E=dA, dcⱼ=−tr(EBⱼ₋₁+A dBⱼ₋₁)/j and dBⱼ=EBⱼ₋₁+A dBⱼ₋₁+dcⱼI. Dense recurrence costs O(d⁴) with ordinary products. For the **terminal determinant and adjugate only**, stream D=det A=(−1)^d c_d and J=DP=(−1)^{d−1}B_{d−1}. Initialize D=λ^d. The determinant lemma gives D⁺=Dρ, J⁺=ρJ−Dttᵀ. The pushforward uses dD⁺=ρ dD+D dρ and dJ⁺=dρ J+ρ dJ−dD ttᵀ−D(dt tᵀ+t dtᵀ). This realizes the requested O(Nd²) terminal quantities and one tangent via rank-one updates. It confers no such bound on all polynomial coefficients. Store log D and P in production.

**Theorem E selection.** On an ordered bridge with fixed endpoints, integer gaps xᵢ≥1 summing to n, use L=Σᵢ(xᵢ³−xᵢ)/(3n²). The per-gap sum of conditional variances in this normalization is Σ_{j=1}^{x−1}2j(x−j)/(xn²). Moving one unit from gap a to b with a≥b+2 decreases L by [a(a−1)−b(b+1)]/n²>0. For m gaps choose lengths floor(n/m) or ceil(n/m) with the required remainder. A split into a,b gains ab(a+b)/n². Select balanced taps on ordered stretches, then compare adaptive residual selection at equal budget. Online midpoint splitting need not be the fixed-budget optimum. Arbitrary semantic token kernels have no such proof. Hard indices are frozen in backward.

### Law 4 comparison

| N0 comparator | Overlap and decisive control |
|---|---|
| Softmax attention | Content weighting with possible learned redundancy suppression. Include a source-grouped softmax and a learned pairwise head. |
| Linear attention | Same additive cross-moment KᵀV. Add normalization and compare directly to a precision solve. |
| DeltaNet | Error-correcting fast weights already use prediction residuals. Test the matrix gain Pk/ρ against a learned scalar step. |
| MesaNet | Associative least-squares memory and recursive inverse updates are direct overlap. Match damping, initialization and update order. |
| TTT | Online fitting already adapts a predictor in context. Match inner objective, data access, update count and wall time. |
| Kalman / GP / recursive least squares | Precision update, innovation, Schur variance and conditioning are established. A matched analytic solver must tie on identical inputs. |

**N1 candidate only** — incremental utility of externally budgeted compatibility, selected second-pivot equalities and ordered context selection over the same recursive solver. Ablate each independently. If a scalar innovation or a GP with the same budget ties, demote the added mechanism.

## 4. Medium II | Finite adelic residue towers

### Lossless domain and Green operator

Parse completed integer spans causally. Keep sign, a zero flag and log(1+|n|), with log|n| available for nonzero n. Use distinct primes p, depths L_p, moduli m_p=p^{L_p} and M=∏m_p. Define r_{p,0}=0, r_{p,j}=n mod p^j in [0,p^j), a_{p,j}=(r_{p,j+1}−r_{p,j})/p^j. The least-significant digit comes first. With M_p=M/m_p and u_p=M_p⁻¹ mod m_p, n≡Σ_p r_{p,L_p} M_p u_p mod M. Reconstruct uniquely only on a declared interval of width <M, e.g. |n|<M/2. Track overflow explicitly. This finite product plus a real channel is a computational truncation of the adelic idea.

The digit-point information interface named HasFullNorm.inner_digitPoint_info motivates a shared-prefix inner product. Here is an explicit Theorem C style tree realization with a stated normalization. A depth-j residue cylinder has normalized Haar mass μ_j=p^{−j}. Choose edge resistance w_e=μ_j here and compare unit and reciprocal weights. For all nonroot nodes let F_{ue}=1 if e lies on the grounded path to u. Set W=diag(w), B=F⁻¹ the child-minus-parent incidence with root fixed to zero.

~~~text
φ_p(n)_e = √w_e 1[e on path(n)]         ℓ = min(L_p,v_p(n−n′)), v_p(0)=∞
⟨φ_p(n),φ_p(n′)⟩ = Σ_{j=1}^ℓ w_j       ‖φ_p(n)−φ_p(n′)‖² = 2Σ_{j>ℓ}^{L_p} w_j
G_tower = F W Fᵀ                         S_tower = Bᵀ W⁻¹ B
zᵀ S_tower z = Σ_e (z_child−z_parent)²/w_e
~~~

This follows by path telescoping. Only parent-child off-diagonals survive in S. For leaf-only observations eliminate hidden nodes by Schur complement. Simply slicing S gives a different precision. The supplied summaries do not specify the upstream weight convention. The displayed specialization states its own weights and requires a normalization comparison before claiming exact source parity.

### Operations, gradients and hardware

For addition at each p start c₀=0, tⱼ=aⱼ+bⱼ+cⱼ, output tⱼ mod p and c_{j+1}=floor(tⱼ/p). For multiplication use tⱼ=cⱼ+Σ_{i=0}^j aᵢ b_{j−i}. Equivalently reduce each sum or product mod m_p in a sufficiently wide integer lane. For v₃(a+b) count initial zero output digits. All zeros means ≥L₃ unless the range disambiguates. For positive a,b≤10⁶ choose L₃=14 since 3¹⁴=4,782,969>2·10⁶. Use 2² and 3² for mod 36, and test whether some p∈{2,3,5} divides both operands for gcd(a,b,30)>1. These tasks need no exact reconstruction of the full product. A full product to 10¹² needs a larger M. Reject invalid spans and audit signed inputs separately.

For a learned branch gather E_{p,j,aⱼ} with weight √w_j, retaining the digit sequence. Shared digit embeddings alone need not realize the prefix Gram. Preserve explicit path IDs or prefix equality for that kernel. For soft digit logits l, π=softmax(l), z=√w Eᵀπ and cotangent g, bar E=√w πgᵀ, bar l=√w(diag π−ππᵀ)Eg, bar w=gᵀz/(2w). A hard gather scatters its gradient only to selected rows. For y=G_tower x, bar x=G_tower bar y, bar w=(Fᵀbar y)⊙(Fᵀx). For y=S_tower x, bar x=S_tower bar y, bar w=−(B bar y)⊙(Bx)/w². No derivative through parsing, hard carries, CRT, floor or token choice. If learning an addition table use y_t=Σ_{i,j,c:T(i,j,c)=t}π_i σ_j γ_c over output digit/carry pairs, bar π_i=Σ_{j,c}bar y_{T(i,j,c)}σ_j γ_c and permute for the other arguments. Local independence is a model assumption. Soft arithmetic cannot certify an exact integer.

Let L=ΣL_p, h the embedding width and U occupied trie edges. For fixed-width lanes extraction from a machine integer and addition take O(L), schoolbook multiplication O(ΣL_p²), learned gathers O(Lh), tree passes O(Uh) with O(Uh) activations. Decimal strings of b digits can update all residues by Horner in O(b·#primes) modular steps, subject to word width. Full trees scale exponentially in depth. Compress observed paths and use segmented gathers, integer kernels for exact operations, then pack the h-wide features into GEMMs. BF16 matmuls cannot guarantee the modular result. Count conversion, transfers and irregular memory access.

### Law 4 comparison

| N0 comparator | Test that isolates the proposed contribution |
|---|---|
| Abacus | Digit alignment and relative positions already expose carries. Match digit access, depth and available computation. |
| xVal | Scalar magnitude provides continuous scale. Compare sign/log alone, then with identical residue digits. |
| RNS / CRT networks | Parallel residues, ring operations and reconstruction are established. Compare identical moduli and readout without the tree. |
| Fourier features | Complete characters encode residues invertibly. Match periods and include periodic features at every power. |
| p-adic networks | Shared prefixes and ultrametric distances are standard. Remove Haar weights or replace them with learned level weights. |
| Hyperbolic trees | Hierarchical capacity alone gives no carry law. Match branching and depth, then supply the same arithmetic transitions. |

**N1 candidate only** — a measured benefit of the grounded Haar precision on learned carry transfer after fixing residues, digit access and arithmetic supervision. The exact calculator is a positive control. Feeding its answers to a classifier invalidates a learned-arithmetic claim.

## 5. Medium III | Projection, Strassen witnesses and directed order

### A well-posed projection

Use small SPD blocks X=exp Z, Z symmetric. The affine-invariant distance is ‖log(X^{-1/2}YX^{-1/2})‖_F. Its geodesic is X^{1/2}(X^{-1/2}YX^{-1/2})^t X^{1/2}. Nonempty closed geodesically convex sets have unique projections in this CAT(0) geometry. In the log-Euclidean alternative d=‖log X−log Y‖_F the log chart is an isometry. Use this second choice for linear inequalities. A log-halfspace need not be affine-invariant geodesically convex. No projection exists onto an empty set.

Let z=svec(Z) with √2 scaling off diagonal. Project z₀ onto Lz≤b. For independent active rows R and corresponding bounds b_I, η=(RRᵀ)⁻¹(Rz₀−b_I), z*=z₀−Rᵀη, η≥0. Check every inactive inequality. With fixed constraints and active set, bar z₀=[I−Rᵀ(RRᵀ)⁻¹R]bar z*, bar b_I=(RRᵀ)⁻¹R bar z*. For learned rows differentiate [I Rᵀ; R 0][dz;dη]=[dz₀−dRᵀη;db_I−dR z*] and apply the transposed solve. For exp or log of X=U diag(λ)Uᵀ use the self-adjoint derivative U[f[λᵢ,λⱼ]⊙(Uᵀ sym(g) U)]Uᵀ with divided differences and f′ on ties. Active-set changes require a declared subgradient or abstention. Keep infeasibility as an output before any repair. Dense spectral work costs O(n³) per n×n block. With t active rows and m=n(n+1)/2, a candidate solve costs O(mt²+t³) plus constraint scans, multiplied by actual iterations. Fixed log coordinates can bypass exp in the inner loop.

### A certificate with the correct zero

Given a declared finite order relation R, normalized masses μ,ν and cᵢⱼ=1[(i,j)∉R], solve the following pair over **all** pairs.

~~~text
P* = min ⟨c,π⟩       π≥0, π1=μ, πᵀ1=ν
D* = max μᵀa+νᵀb    aᵢ+bⱼ≤cᵢⱼ
δ = P* = D* = max_S [μ(S)−ν(R(S))] ≥ 0
~~~

The last equality follows by routing maximal mass along allowed arcs and completing the remainder on forbidden arcs. The cut S gives dual a=1_S, b=−1_{R(S)}. A feasible supported coupling certifies δ=0. A positive cut certifies impossibility. Return (π,a,b), marginal residuals, dual feasibility, **optimality gap** P−D and **consistency defect** δ. Strong duality makes P*−D*=0 even on inconsistent data. For example a forbidden singleton has P*=D*=1. The requested iff applies only to δ under this specified coupling semantics. A proposed pair can be checked by the interval D≤δ≤P when feasible. Approximate solvers with an unresolved interval must abstain. Rational counts allow exact integer max flow after common scaling.

For increasing φ the order implies Δ_φ=E_ν φ−E_μ φ≥0. One potential cannot prove consistency. For a finite poset all upper-set indicators suffice, since a violating S expands to its upward closure. The supplied rel_of_forall_lt motif requires the full separating family and its hypotheses. A learned finite subset is a screen. For a total order δ=max_t(F_ν(t)−F_μ(t))_+ with common ordered support. When δ=0 intersect cumulative mass intervals to obtain the monotone quantile coupling. If i<i′ and j>j′ on allowed arcs i≤j, i′≤j′, moving their shared minimum mass to (i,j′),(i′,j) preserves feasibility and uncrosses them. No such general guarantee follows for a partial order or arbitrary forbidden-cost optimum.

For fixed c and optimal witnesses, a,b are subgradients of δ in μ,ν and π is a supergradient in c. For μ=softmax(l), bar l=bar δ (diag μ−μμᵀ)a and similarly for ν,b. For an active total-order cut take the corresponding signed CDF indicators, averaging ties by a declared convention. Hard support choices have no ordinary gradient. Use supervised edge loss and separate exact evaluation. Sorted support size k gives O(k log k) sorting and O(k) scan, or linear time on preordered bins. General support requires up to O(k²) arcs and an actual flow solve, e.g. Dinic O(V²E) worst case with V vertices and E arcs. Keep that path off full-token attention.

### Directed score and global strict cycles

Write J=diag(I_r,−I_s), S=UᵀJU and Ω=(B−Bᵀ)/2. The symmetric score xᵀSy can encode signed compatibility. It supplies no positive metric. Use the separate SPD block for energy. For embeddings x,y and fixed potential vector h set

~~~text
f(x,y) = xᵀ(S+Ω)y + hᵀ(y−x)
f(x,y)−f(y,x) = 2xᵀΩy + 2hᵀ(y−x)
bar x = g[(S+Ω)y−h]               bar y = g[(S−Ω)x+h]
bar B = g(xyᵀ−yxᵀ)/2             bar U = g JU(xyᵀ+yxᵀ)       bar h = g(y−x)
~~~

This implements a Regime-III inspired signed channel and a distinct skew channel. Use the commutator norm from §2 as a diagnostic only. For fixed D its Q gradient is 2[D,[D,Q]]. An unconstrained bilinear matrix already decomposes into symmetric and skew parts. Any advantage must come from constraints, supervision or optimization.

For declared strict edges i→j require u_j−u_i≥ε>0 with one potential per node. Summing around a directed cycle gives 0≥length·ε. Conversely a DAG admits scaled topological ranks. Use DFS or topological sorting in O(V+E) to return a cycle or ranks. For a differentiable loss use Σ_edges [ε+u_i−u_j]_+², gradient per edge 2[ε+u_i−u_j]_+(e_i−e_j). Zero attained iff these constraints are feasible for some u. Non-strict equivalences need separate treatment. A transitive query can use reachability on the extracted graph. Keep oracle graph access separate from text extraction. Neither a positive pair score nor a monotone coupling proves logical consequence in unrestricted language.

For an explicit joint test require a DAG, a nonempty declared projection set and a supported coupling on its specified relation. If constraints share variables, solve jointly or check one common witness. Independent per-head feasibility does not imply a common solution. Evaluate dense pair scores by two GEMMs for a block of candidates, O(Vd²+Ed) with projected embeddings and E scored edges, or use low rank. Exact graph decisions run only on compact extracted graphs.

### Law 4 comparison

| N0 comparator | What must survive a matched comparison |
|---|---|
| Order embeddings | Coordinate order already enforces transitivity. Compare the same positive-margin graph and reverse-pair training. |
| Box embeddings | Containment and overlap support asymmetric inclusion. Match uncertainty and negative sampling. |
| Lorentz / hyperbolic entailment cones | Direction and hierarchy already exist. Match curvature capacity, depth and graph access. |
| SATNet | Differentiable constraint solving is established. Compare identical propositional encodings and an exact solver control. |
| DiffLog | Rule-based differentiable inference already composes paths. Match supplied rules, path budget and extraction errors. |

**N1 candidate only** — demonstrably better calibrated abstention or depth transfer from separately inspectable transport cuts, strict-cycle witnesses and constrained signed scoring. Hold graph extraction fixed. Include a plain bilinear head plus the same solver.

## 6. Product adapter and operator bridges

For a frozen causal residual stream X use independent projections z_j=XW_j for j∈{data,number,logic}. Return X′=X+Σ_j m_j σ(g_j) F_j(z_j)O_j. Here m_j is an availability mask from completed spans or observed facts, g_j a learned gate, and F_j returns bounded normalized continuous features plus explicit validity bits. Preserve integer payloads, scale units, source IDs, witness objects and solver status outside the residual stream. No future taps, incomplete numerals or gold relations at inference. A missing head emits zero with a missingness flag. Give each head separate output coordinates before the final mixer, small initial gates and per-head norm caps. Log cross-head gradient cosines and compare single-head against joint gains. Orthogonal output coordinates alone do not prevent interference in later layers.

Fuse the input projections, pack active spans by shape, batch low-rank GEMMs and scatter once. Start with d=32 data channels, small 4×4 log blocks and bounded candidate graphs. These are trial sizes. Quantify FLOPs, bytes, integer work, synchronization, solver fallbacks, prefill and decode independently. Keep certificate computation outside low-precision GEMMs. Any asynchronous result used for a decision must arrive before that decision. At a budget limit abstain and count it. No hardware speed claim precedes profiling.

**SiliQuant.** Let H here denote a PSD calibration Hessian or Gram, distinct from the scalar border. H_a=H+aI with a>0 has energy zᵀHz+a‖z‖². For a graph Laplacian this is an edge of conductance a from each node to ground. A generic PSD Hessian lacks that graph interpretation. For fixed quantization error e_T and freely adjustable coordinates U, e_U*=−(H_a)_{UU}⁻¹(H_a)_{UT}e_T. The minimized quadratic is e_Tᵀ[(H_a)_{TT}−(H_a)_{TU}(H_a)_{UU}⁻¹(H_a)_{UT}]e_T = e_Tᵀ[((H_a)⁻¹)_{TT}]⁻¹e_T. This is an exact Schur metric for the quadratic model. Record its error against held-out activation reconstruction and actual loss.

**SiliSense.** For calibration rows k_i and perturbations dk_i, dA=Σ(dk_i k_iᵀ+k_i dk_iᵀ)+dλ I. Use §3's terminal Faddeev–LeVerrier pushforward or d log det A=tr(P dA), dP=−P dA P and d(qᵀPq)=2dqᵀPq−qᵀP dA Pq. Stream dP with the rank-one recurrence to retain O(Nd²) for one perturbation direction. Compare the directional prediction to a step-size sweep on frozen activations. This is an operator contract, without an assumption about installed implementations.

**Model Specializer.** In the intended Moissanite-Labs workspace, pair inkling-2-mini-base with a lineage-compatible post-trained checkpoint. Record immutable revisions, tokenizer, tensor orientation, layer map and common prompt template before computing ΔW=W_post−W_base. For matching linear maps evaluate tr(ΔW H_a ΔWᵀ) on the same base calibration rows and contrast with observed activation changes. Replay ΔW on fixed base activations to distinguish weight effects from upstream drift. Do not subtract unrelated checkpoints or silently align different tokenizations. Three primary paired measurements follow.

1. **Tripod.** At matched root/leaf token spans pool the same residual positions. Compute D² from §2 on the six pairs, record collapsed pairs separately and compare excess D²−4/3. Also fit the resistance target by reporting the scale-normalized squared-distance error against d instead of d². Report paired layerwise changes and a shuffled-star control.
2. **Duplication.** With the same final query, duplicate a distractor 1→16 times within the context window. Measure ‖o₁₆−o₁‖²/(‖o₁‖²+ε) for actual attention outputs and a replayed Schur read on fixed K,V,q. Log Δs and Δlog det A. Use position-matched neutral padding, raw and source-normalized duplicates, then repeat with real tokenized repeats.
3. **Direction.** For a column-vector head set M=W_QᵀW_K/√d_h at a fixed common position or include the known relative rotation. Compute ‖(M−Mᵀ)/2‖²_F/(‖M‖²_F+ε) and xᵀ(M−Mᵀ)y on frozen matched pairs. Compare signed margin against paired entailment accuracy and cycle errors. Repeat on arithmetic operand swaps with commutative targets as controls. Skew energy alone is no success criterion.

## 7. Kill list

1. Dense N×N inversion per prompt costs O(N³). Reject it without low-rank or sparse structure.
2. Treating a dense Faddeev–LeVerrier loop as linear in N hides d⁴ work. Require the terminal update or report full cost.
3. Claiming replay immunity from damping fails the one-row formula. Distinguish replays and independent evidence.
4. Manufacturing H,v from one feature realization makes negative slack impossible. Do not declare an always-feasible score a contradiction detector.
5. Valuation-only addition fails at 1+1 versus 1+2. A real log side channel changes the information available.
6. Bures as a universal CAT(0) substrate fails the √82 midpoint example. Unchecked nonconvex constraints also invalidate projection guarantees.
7. A zero LP duality gap cannot certify feasible order support. Report forbidden mass and an actual witness.
8. Indefinite symmetry and commutator energy cannot supply arrow direction. Skew by itself permits cycles.
9. Replacing every tensor-core GEMM with pairwise manifold operations creates a spectral or graph bottleneck. Profile sparse dispatch and fallbacks too.
10. Shared vocabulary such as Green, curvature or information proves no cross-domain identity. Require a specified map, preserved observable and discriminating ablation.
11. Passing exact answers or oracle graphs into one learned model measures privileged inputs. Separate solver, representation and extraction controls.

## 8. Stage-2 roadmap | three ranked experiments, currently gated

**Release policy.** Preserve the original verdicts. First reproduce the synthetic tests, log full per-seed outcomes and repair confounds in separately labeled arms. The preregistration defers H4 until H1–H3 pass. Do not promote a repaired arm to an original pass. Before launching a revised real-model track obtain a recorded change to that gate or meet the original conditions, including resolving the incompatible 3B metric. The experiments below are designs for Moissanite-Labs, with no assumption that a particular checkout or post-trained revision is available.

**Common protocol.** Freeze splits, prompt templates, data hashes, layer choices, thresholds and compute budgets before seeing test results. Use ≥3 independent paired seeds, identical data order, optimizer search budget and effective trainable parameter counts within each contest. Match counts by useful projection widths or active low-rank maps, never dead padding. Record frozen and trainable counts, fixed solver inputs and separate zero-parameter controls. Report per-seed metrics, population SD, paired intervals by example family and all failures. Require all seeds to clear pass thresholds for promotion, report mixed results as unresolved with each kill explicitly marked. No test tuning. For future verification scripts require zero bare asserts and R4 parity under python3 -I -B, python3 -I -O -B and python3 -I -B -W error. Append passes, ties and kills verbatim to verification/AUDIT_LOG.md and cartography/PI_IDEAS_LEDGER.md in that future run.

### 1. Joint consistency and duplicate replay

Train only at r=1. Test r=16 against softmax, normalized and unnormalized linear attention and matched recursive least squares. On four-tap sets hide the class label, randomize nuisance units, hold out dimensions, scales and presentation families, and give each model identical G,v,H information. Compare border alone, border plus pivot, and pairwise MLP. Include an analytic zero-parameter border as a ceiling. Real arm uses conflicting numerical reports and repeated evidence in matched prompts, with an extraction-only baseline.

* Pass H1a at ratio ≤1.25 and ≥3× advantage over both required baselines. Log both baseline/model degradation ratios and OOD MSE ratios to resolve metric ambiguity conservatively. Pass H1b at AUROC ≥0.90 and gain ≥0.15.
* K1 if degradation >2, failure to beat either required baseline, AUROC <0.80 or gain <0.05. Intermediate results remain partial. Demote any added pivot benefit if a matched border alone ties. Prioritize the border because 1B was the sole strong learned signal.

### 2. Carry transfer with equal arithmetic access

Train on a,b∈[1,2000], test [10,000,1,000,000]. Preserve the original distribution and add a separately scored class-balanced carry panel with held-out carry lengths. Report majority, per-depth recall and exact accuracy for v₃(a+b), ab mod 36 and gcd(a,b,30)>1. Compare sinusoidal, binary, Abacus-style, flat residues, Haar tower, depth-only and depth-plus-log. Share a digit transition map across depths. Separate exact calculator, learned transitions and text parsing. Real arm varies numeral segmentation, leading zeros and distractor numbers. Hold out formatting families.

* Pass H2a at ≥90% on each and ≥30 percentage points over both required baselines, H2b at ≤60% valuation-plus-log carry. K2 if any task <80% or margin <15 points. Above 75% on the specified ablation triggers SOP-25 review, including information leaked by log magnitude. A tie against flat residues kills the Haar-specific claim even if arithmetic succeeds.

### 3. Paired entailment and cycle witnesses

Train only at distance ≤2. Test distances 3,4,5,6 separately on unseen graphs and labels. Supply both orientations for each comparable pair with identical frozen node encodings. A symmetric shared-threshold score then gets exactly half right across the pair. Report reverse rejection separately, since rejecting everything scores 100% on reversed examples. Match DAG and cyclic controls on local statistics. Compare symmetric, bilinear, bilinear plus solver, skew plus potential, and full projection plus witnesses. Real arm uses paraphrased premises, shuffled presentation and held-out relation names. Report extraction accuracy, verified witness coverage and errors conditional on coverage.

* Pass H3a at ≥85% deep and cycle accuracy, ≥95% reverse rejection, ≥10 points over both required baselines on depth and cycles, symmetric paired control ≤55%. K3 if reverse <90% or advantage over bilinear <5 points on d≥4 or cycles. Reject an invalid certificate regardless of classifier accuracy. H3b retains the determinant and resistance checks with the §2 discrepancy recorded.

**Common real-model gate.** For each surviving adapter compare frozen, equal-parameter ordinary adapter, specialized adapter and joint ablations on the same hardware, context lengths, batch sizes, precision and token budgets. Measure synchronized warmed prefill and decode time including parsing, transfers and solvers. Require each time ratio ≤1.5×, held-out general-language perplexity ratio ≤1.005 and positive paired OOD gain over the matched adapter on real prompts. Kill hardware or transfer claims above 1.5× or if gain vanishes. Reject deployment above the perplexity budget. A synthetic pass alone earns no hardware claim.

**Law 4 disposition.** All mechanisms remain N0. N1 denotes only the three conditional research hypotheses above. A full source-level prior-art diff, parameter-matched empirical separation and completed 3× R4 are outstanding. The evidence currently justifies a test of joint feasibility, a redesign of the arithmetic supervision and a stricter direction benchmark.
