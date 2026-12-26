# LPI-206 · Track 2 | Mathematical operators for the three flagship candidates

**Decision on 20 December 2026. Keep the CPU references. Hold all three model promotions.** The tested dyadic packer trades zero gauge drift and fewer scale bits for higher held-out error than SmoothQuant. The stabilized reset has a finite-depth inverse and rapidly attenuates gradients. The page adapter wins only on the planted hybrid family. Band clipping removes the rare negative-tail explosion at the price of bias. None of the tests measures a new checkpoint.

Run from the expedition root with `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B scratch/lpi206_ml_campaign/scripts/verify_t2_operators.py`. The deterministic JSON contains rational distortions, full depth traces, adapter errors, exact panel means and variances, integration checks and threshold tests. See [receipt](RECEIPT_T2.md) and [CPU reference](scripts/verify_t2_operators.py). Inputs are synthetic except the two adapter index lists. BF16 is a storage cast. Solves, state evolution and accumulations use CPU float64 unless marked rational.

## Which bridges survive?

The [seed-205 receipt](../portals/ml_wave_dec20/STAGE1_SEED205_RESULTS.txt) is truncated and says `r4_parity=False`. Its 01 has 0 dyadic errors and 0.6809234619140625 off-grid. Its 03 squared jumps are 16/5, 16/25 and 4/5 with fiber radius 1/2. A one-row continuous factor cannot be inferred from the projector. Its 04 shows first-step radial leakage 2.1014961e−5 and antipodal response 0.51854843. Its 05 gives 1445/91 with **squared log moment**, not KL, 0.011639832655488055. Its 06 SQL overlap 0.088100466 misses 0.10 despite lift 0.074301889. No missing suffixes are inferred. This run tests different operators.

[Peel §§2,4,5](../portals/ml_wave_dec20/SOP27_WHY_PEEL_ML_WAVE_DEC20.md) and [coordinator Slot 1](../../cartography/crystals/coordinator_crystal.md) constrain the substitutions below.

* **Exact restricted map.** For a nested digit stack define \(v_i(k)=\sqrt{2^{-k}}\mathbf1_{k\le i}\). Its Gram is \(t_{\min(i,j)}\), \(t_i=1-2^{-i}\), so squared distance is \(|t_i-t_j|\). The verifier checks eight levels. This realizes the HasFullNorm nested profile on a chain. Binary exponent translation preserves normalized significand digits and hence their prefix comparisons. No prime-power theorem in the inputs supplies a metric identification with the learned Hessian. **NO_MAP** from abc to a quantization optimum, or from scalar RMS to a digit profile. The operational symmetry comes from BF16 representability.
* **Structural obstruction.** For unit rows \(U\), NeDO's \(G=UU^\top\) survives reflection. Taking \(U=I_3\) and flipping one coordinate preserves \(\det G=1\) while reversing orientation. Test invertibility directly. SEAM-01's \(2\operatorname{tr}P+2c\operatorname{tr}Q-\|P+Q\|_F^2\le\operatorname{rk}P+c^2b\) has no supplied identification of its admissible \(P,Q,b\) with adapter payloads. Use the actual singular-value tail instead. S220/222's \(R_t(W_kh_t+b_k)=R_t(W_kh_t)+R_t(b_k)\) requires additivity on that pair. Even scalar nearest-integer rounding fails on \(0.4+0.4\). No bias folding through roundoff is assumed.

## 1 · Dyadic-SiliQuant v2

**Stage A → B.** A stored linear pair \((W,X)\) goes to \((WD,D^{-1}X)\), then to \((Q,D^{-1}X)\) with \(D=\operatorname{diag}(2^{k_i})\). \(Q\) denotes reconstructed scaled weights. For \(H=XX^\top/N,\ M=H+3I/20,\ E=W-QD^{-1}\),
\[
J=\operatorname{tr}(EME^\top)=\|EX\|_F^2/N+0.15\|E\|_F^2.
\]
This uses Slot 1's absolute shift. In scaled coordinates use \(D^{-1}MD^{-1}\) on \(ED\). Adding \(0.15I\) again after scaling quadruples the penalty at \(D=2I\). The verifier checks both identities. The map \(E\mapsto EM^{1/2}\) is an isometry to Euclidean space. The CAT(0) midpoint inequality is equality here, \(J((E+F)/2)=(J(E)+J(F))/2-J(E-F)/4\). Discrete code sets need not contain that midpoint.

**Storage theorem.** For zero or already stored BF16 normals whose translated nonzero values remain normal and finite, a power of two changes only the exponent. Both inverse casts recover the inputs and each paired real product is unchanged. Conversely, a multiplier exact on both unit operands requires both it and its reciprocal to be finite binary rationals. In lowest terms both numerator and denominator must be powers of two. No nonidentity shift works over the whole finite range. The code fails closed on an underflow witness. New cast sites, subnormals, reordered reductions, unscaled biases and mixing coordinates before cancellation require new checks. The result precedes low-bit packing.

**Block elimination.** Process two columns \(B\) together with free tail \(I\). For current error \(e_B\) complete the square in \(e_I\) to obtain
\[
R=M_{II}^{-1}M_{IB},\quad
\Lambda=M_{BB}-M_{BI}R,\qquad
J=\|e_B\|_\Lambda^2+\|e_I+e_BR^\top\|_{M_{II}}^2 .
\]
This is C1+C2+C8 by triangular congruence. Inertia adds, and both pivots are positive. Set the remaining working target to its old value **plus** \(e_BR^\top\). That is the unique continuous optimum. Repeating on principal tails telescopes the realized block costs. The discrete two-column rounding itself is greedy. For SQ, costs telescope about the rounded target \(\mathrm{BF16}(WD)D^{-1}\), and scoring returns to the original \(W\).

**Exact exponent law and its scope.** Let \(Q_i\) be scaled column \(i\) and hold all packed codes and row scales fixed. Write \(u=2^{-k_i}\), \(a_i=M_{ii}\|Q_i\|^2\), \(b_i=Q_i^\top(EM)_{:i}\). Replacing \(u\) by \(v\) changes \(J\) by
\[
a_i(v-u)^2-2b_i(v-u).
\]
For \(a_i>0\) pick the admissible power closest in **linear** distance to \(u+b_i/a_i\), preserving the old value on equal cost. Neighbors \(p,2p\) switch at \(3p/2\), whereas log rounding switches at \(\sqrt2p\). A zero column is indifferent. Diagonal \(M\) makes this globally separable for fixed codes. Otherwise cross coefficients \(M_{ij}Q_i^\top Q_j\) couple decisions, and a row maximum can change every code. Strict cyclic descent terminates on the finite grid at a coordinate optimum. The integer implementation uses ticks \(256u\), checks all nine costs and exercises a nontrivial change on \(Q=2W\). It made no further changes on the three selected panels.

For a specified deterministic packer \(P\) and finite admissible family \(\mathcal K\), the global rule is to enumerate \(k\in\mathcal K\), recompute \(Q=P(W,D_k,M)\) and minimize the rational \(J\), taking the first tie. Correctness follows by exhaustive comparison. For \(m\) outputs and \(d\) columns, naive precomputed two-column solves cost \(O(d^4)\) once, then \(O(md^2)\) arithmetic per candidate excluding bit complexity and construction of \(M\). Full independent search costs \(9^d\) candidates. The verifier independently scores all \(3^4=81\) vectors on a small grid via activation residuals. Minimum \(6869685871327/149533581377536\). This certifies the exponent search for the implemented floating packer. Joint optimality over arbitrary codes or all \(9^{64}\) choices is untested.

**Matched experiment.** Seeds 205–207, BF16 \(64\times64\) weights with Student-t(4) entries divided by \(8\sqrt{g_i}\), \(g_i\) geometrically spaced from 1/8 to 8. Each calibration and independent test panel uses 512 columns, eight Student-t(3) factors, the same Gaussian loadings and 0.04 Gaussian noise before channel gains. Damped condition numbers 2585, 2344, 3376. Each row has one stored BF16 max-absolute/7 scale. Round to nearest signed codes −7…7. PC is the unscaled PC-WSC metric with identical Schur feedback. SQ uses BF16 SmoothQuant weight multiplier \(s_i=(\max|X_i|/\max|W_{:i}|)^{1/2}\) in a matched weight-only harness. Activations stay BF16. This isolates scaling from integer activation quantization.

D partitions \(z=\log_2s\) at −1 and 1, independently adds −1, 0 or 1 to rounded logs in each bin, clips to [−4,4], and includes identity. SQ-search uses the same 27 bin offsets on unrounded logs plus identity and selects by float64 calibration error. All reported calibration scores are recomputed as fractions from stored values. Held error is \(\|WX'-Q\,\mathrm{BF16}(D^{-1}X')\|_F^2/512\), with no ridge. Static reuses D's selected scales with feedback disabled.

| Arm | J 205 | J 206 | J 207 | Mean J | Mean held | payload bpw |
|---|---:|---:|---:|---:|---:|---:|
| PC |65.324641|67.773563|78.375866|70.491357|70.202070|4.2500|
| SQ |6.323420|3.288753|4.882180|4.831451|2.632050|4.5000|
| SQ-search |4.759671|2.702954|4.243423|3.902016|2.949496|4.5000|
| D |4.590852|3.164458|4.512512|4.089274|2.962177|4.3125|
| D static |13.712370|12.535725|18.457500|14.901865|14.087308|4.3125|

D moved 44/45/64 channels. PC and D had zero cast-back mismatches and zero pre-pack output drift. SQ mismatched 3235/3723/3445 of 36864 stored entries per panel with maximum output errors 0.099055/0.063745/0.119849. Those counts use a different test from 205-01. D saves 11.6875 bpw vs BF16 and 0.1875 vs SQ, costs 0.0625 vs PC, counting four bits per exponent plus 16 scale bits per row, no headers. Folding scales into producers could remove that overhead for either gauge. D loses held error to SQ on 206 and 207. Do not promote on calibration alone.


## 2 · HoloLoop-FERN v2

**Stage A → B.** Freeze prompt, position, cache, nonzero anchor \(x=x_0\), and controller \(W\). Ideal FERN sends \(h\ne0\) to \(x+\|x\|W h/\|h\|\), exactly the RMS formula. It identifies \(h,2h\), so cannot preserve all state distinctions. Even the sphere's two opposite semicircles give two midpoints for antipodes. The sphere is not CAT(0). Adding RMS epsilon breaks exact ray descent near zero. Keep the identity path in Euclidean space and use the quotient only on the outer branch.

Eliminate \(y\) from \(\|z\|^2+\|Bz-y\|^2+\|y\|^2\). The minimum at \(y=Bz/2\) gives \(S=I+B^\top B/2\). This is a Thomson-type minimum energy, without assuming a physical graph. Put \(R=(I+\lambda S)^{-1}\), \(M=RW\), \(\rho>0\),
\[
p_\rho(h)=h/\max(\rho,\|h\|),\quad
F(h)=x+\|x\|Mp_\rho(h),\qquad T(h)=h+\eta(F(h)-h),\quad \eta=1/2 .
\]
Solve the SPD system. For an independent small-dimensional certificate, Faddeev–LeVerrier gives \(B_0=I,\ e_j=\operatorname{tr}(SB_{j-1})/j,\ B_j=e_jI-SB_{j-1}\), \(e_0=1\). Multiplying the numerator by \(I+\lambda S\) telescopes, \(B_d=0\) by Cayley–Hamilton. Thus \(R=\sum_{j<d}\lambda^jB_j/\sum_{j\le d}\lambda^je_j\). The code compares determinant and full matrix. Use solves at scale since this polynomial can lose precision.

**Certificate.** \(p_\rho\) is projection onto the closed Euclidean unit ball after scaling by \(1/\rho\). It has Lipschitz constant \(1/\rho\). Its derivative is \(I/\rho\) inside and \((I-uu^\top)/\|h\|\) outside, \(u=h/\|h\|\). Consequently
\[
DT=(1-\eta)I+\eta\|x\|M Dp_\rho,\qquad
L=\operatorname{Lip}(F)=\|x\|\|M\|_2/\rho
\le \|x\|\|W\|_2/[\rho(1+\lambda\lambda_{\min}(S))].
\]
The interior realizes the norm. Global distance bounds cover the nondifferentiable seam. If \(L<1\), the residual field \(F-I\) has bound \(K=1+L<1/\eta=2\). Triangle and reverse triangle bound all pair ratios for \(T\) in \([a,b]=[(1-L)/2,(1+L)/2]\). For each output \(y\), \(h=2y-F(h)\) is a contraction equation with a unique solution. The inverse is Lipschitz and the path from step zero to half remains invertible. Also \(T^t\) has bounds \([a^t,b^t]\), a unique attracting fixed point for the tied map, and \(\|T^t h\|\le b^t\|h\|+\|x\|(1-b^t)/(2(1-b))\). This finite-depth homeomorphism can converge to a constant. [Yang, Poggio, Chuang and Ziyin](https://arxiv.org/abs/2510.02670) study neuron training dynamics. The proof here concerns a fixed hidden-state map. Changing anchors with the input, top-k routing, active KV updates, BF16 state rounding or arbitrary transformer blocks fall outside it.

**Depth experiment.** Seed 2062, eight dimensions, \(W=2.4Q\) with random orthogonal \(Q\), \(B\) five by eight, \(\lambda=4,\rho=0.75\|x\|\), so \(L=0.64,K=1.64,[a,b]=[0.18,0.82]\). Sixteen starts include \(x,2x,0.01x,-x\). Controls share the matrix and starts. Res uses \(h+Wh/2\), RMS uses \(h+\|x\|Wh/(2\|h\|)\). FERN replaces the state, epsilon uses \(10^{-6}\) inside mean square, and midpoint-only uses \(R=I\) with the same floor. No varying positional information. At every depth 1…16, the verifier composes autograd Jacobians, checks Holo's analytic derivatives, all 120 pair ratios, singular bounds and positive orientation. Peak is maximum state norm divided by anchor norm. Gradients are \(\|(DT^t)^\top v\|\) for a shared unit probe, variance across starts. Sampled ratios alone cannot prove global topology.

| At depth 16 | Peak | Gradient mean | Population variance | Max Jacobian norm | Min pair ratio |
|---|---:|---:|---:|---:|---:|
| Res |196326.57|24720.04|0|301136.15|3922.07|
| RMS |19.0886|80.0839|72253.6592|2128.98|1.09636|
| Ideal FERN |2.72404|8.46015|806.4938|127.156|0|
| Epsilon FERN |2.7240|8.4639|807.33|127.23|1.4952e−7|
| Midpoint only |2.6219|1.3354|14.667|42.731|0.0069893|
| Holo |0.860313|0.000228877|2.22096e−9|0.00343521|2.75013e−5|

Holo peaks at depths 1/4/8/16 are 1.3920/0.90401/0.87468/0.86031. Its smallest measured singular value at 16 is 4.17e−11. Res has zero gradient variance because its Jacobian is constant across starts. Both observations argue for monitoring magnitude as well as variance. Use short loops.

## 3 · Page view, dyadic row gains and a residual adapter

**Obstruction.** Orthogonality of a permutation is a norm identity. It says nothing universal about the angle between its displacement and a LoRA update. A permutation \(P\) of pages is a Birkhoff vertex. A signed permutation remains orthogonal but generally leaves the doubly stochastic polytope. For an orthogonal involution \(P=P^\top\), \(U=(I-P)/2\) is a projector. With positive right metric \(H\), \(D=(P-I)W=-2UW\),
\[
\|D\|_H^2=2\operatorname{tr}((I-P)WHW^\top),\quad
\langle D,bv^\top\rangle_H=-2(Ub)^\top WHv.
\]
A disjoint unsigned swap adds \((e_i-e_j)(W_j-W_i)\), itself rank one when rows differ. It is orthogonal to constant left directions. Taking that displacement as the target gives overlap one. For general \(b\), Cauchy bounds squared overlap by \(\|Ub\|^2/\|b\|^2\). For an independent isotropic left direction and fixed nonzero \(D,v\), averaging \(bb^\top/\|b\|^2=I/m\) yields expected squared overlap \(\|DHv\|^2/(m\|D\|_H^2 v^\top Hv)\le1/m\). Selection on shared data can violate independence. The observed 0.0881 is no theorem of orthogonality. Eliminating a scalar fit to \(l\) leaves the Gram Schur residual \(\|D\|_H^2-\langle D,l\rangle_H^2/\|l\|_H^2\).

**Stage A → B.** Given immutable \(W\), target \(Y\), legal disjoint pairs and \(H\), form \(V=\operatorname{diag}(2^{j_i})PW\), \(j_i\in\{-1,0,1\}\). For each pair compare stay/swap and choose the best gain for each destination. The row sum splits, so this exactly minimizes pre-adapter error over those choices in \(O(md)\) for diagonal \(H\) with fixed gain alphabet. Then use
\[
\widehat Y=V+[(Y-V)H^{1/2}]_r H^{-1/2}.
\]
Whitening preserves rank. An orthogonal projection onto any \(r\)-space captures at most the top \(r\) squared singular values by the trace maximum principle, attained by left singular vectors. Thus the real minimum residual for fixed \(V\) is the remaining squared tail. BF16 factor storage is scored after rounding. The sequential choices need not jointly minimize error. Only the gather is an involution. Gains and residuals change the function. No kernel page-table operation is needed.

**Test.** Both local 205 adapter headers, endpoints, disjointness, slots and parity are validated. Take eight even pairs per list in slot zero. Four independent draws per list, 16×2048 BF16 page panels, \(H=\operatorname{diag}(1.15,2.15,\ldots)\). Hybrid applies four allowed swaps and repeating exponents (1,−1,0,0) plus \(0.08AB\) of rank \(r\). Rank-only adds the same residual to the original. Dense adds iid noise of SD 0.1. Relative error divides by \(\|Y-W\|_H^2\). Standard LoRA has the best real weighted rank fit before BF16 factor rounding, no optimizer handicap.

| r | Hybrid braid | Hybrid LoRA r | Hybrid LoRA r+1 | Rank-only both ≈ | Dense braid | Dense LoRA r+1 | Max used / budget bytes |
|---|---:|---:|---:|---:|---:|---:|---:|
|2|4.29999e−8|0.455466|0.280919|5.1560e−6|0.854943|0.784988|8336 / 12384|
|3|7.38844e−8|0.284256|0.165760|5.1082e−6|0.785417|0.717593|12464 / 16512|
|4|1.02661e−7|0.168109|0.120371|5.8222e−6|0.720330|0.654352|16592 / 20640|

Equal transmitted envelope \(2(r+1)(16+2048)\) bytes. LoRA uses all of it for factors. Braid uses \(4128r+32+8s+16\) bytes with \(s\) swaps, then zero padding. Both payloads are serialized and decoded, assuming a shared panel index and layout. This deliberately gives LoRA the extra full rank. The hybrid wins all 24 and even beats the real rank-\(r+1\) tails. Rank-only ties within \(10^{-12}\), dense loses all 24. These panels test representational fit with known targets. Require real held-out prediction gains before using the adapter.


## 4 · REINFORCE-K-Band

**Stage A → B.** Freeze a reward panel, common positive support at one history, logging law \(q\) and learner \(p\). Write \(w=p/q,\ell=\log w,\ A_i=r_i-\bar r\). Project onto \(a_i\le0\) on nonpositive rewards, leaving positive rewards free. The coordinatewise nearest point \(B_i=\min(0,A_i)\) on that subset and \(B_i=A_i\) elsewhere satisfies \(B^\top(A-B)=0\) by disjoint support. The script checks all \(3^8=6561\) ternary panels. Slot 1's cosine −0.00085262 concerns separate weight changes. This projection cannot prove that training gradients are orthogonal. If a fixed nonzero direction \(u\) must be protected in Euclidean SGD, use \(g_\perp=g-u(u^\top g)/(u^\top u)\). Pythagoras gives \(u^\top g_\perp=0,\ \|g_\perp\|\le\|g\|\). Momentum and preconditioning can change the step, so project the actual proposed displacement if needed.

With \(c=\ln(5/4),z=\operatorname{clip}(\ell,-c,c), C=e^z\), use detached \(B\) and
\[
\mathcal L=-\frac1n\sum_i\frac{1}{T_i}\sum_{t\in i} C_{it} B_i
+\frac{\beta}{2\sum_i T_i}\sum_{it} z_{it}^2,\qquad \beta=0.1 .
\]
Mask padding and reject empty sequences. The penalty is also clamped. The unequal-length autograd test includes log ratios ±1000. Outside the band both terms are flat. This can stall recovery from large mismatches. Record saturation before using the update.

**Bounds and cost.** \(\kappa(t)=(e^t-1)/t=\int_0^1 e^{ut}du\) is increasing with \(\kappa(0)=1\). On full support inside the band, squaring \(w-1=\ell\kappa(\ell)\) and using \(E_q w=1\) proves the requested sandwich with \(\epsilon^2=E_q\ell^2\). Off band the same sandwich applied to \(z\) bounds \(E_q(C-1)^2\). Subtract \((E_q C-1)^2\) for variance. Also
\[
\operatorname{Var}_q C\le (5/4-4/5)^2/4=81/1600,\quad
\operatorname{Var}_q(CB)\le(5M/4)^2\quad\text{if } |B|\le M .
\]
The first follows by bounding squared distance to the interval midpoint, the second by the second moment. The full random loss lies in \([-5M/4,5M/4+\beta c^2/2]\), so its variance is bounded by one quarter of squared width even with dependent tokens. For bounded score norm \(G\), the gradient norm is at most \(G(5M/4+\beta c)\) for fixed histories, including valid one-sided derivatives. Without a score bound the scalar theorem cannot bound parameter gradients. Cost is linear in valid tokens. The bias against raw importance sampling is exactly \(E_q[(C-w)B]+E_p[B-A]\). Neither history shift nor endogenous baselines are corrected.

**Exact full-support test.** \(p_1=1/16,\ q_1=1/4096\), hence \(w=(256,256/273)\). Raw ratio variance \(1445/91\) falls to \(581405/24427626496\) but \(E_qC=15365/16384\). The script checks the tail family \(k=4\ldots12\) and the original \(p_1=2q_1\) in-band control with \(c=\ln2\). The table gives exact **policy gain variance**, without regularizer, on frozen two-item panels. GRPO here is the sign-aware surrogate \(\min(wA,\operatorname{clip}(w,0.8,1.2)A)\) using identical centered advantages. Matched GRPO changes its upper edge to 1.25. No claim about a full GRPO trainer follows.

| Rewards in rare/common order | Raw | GRPO | Matched GRPO | Band only | Band + safe |
|---|---:|---:|---:|---:|---:|
| −1, 1 |93845/5824|93845/5824|93845/5824|28536605/24427626496|28536605/24427626496|
| 0, −2 |93845/5824|2128681/1908408320|28536605/24427626496|28536605/24427626496|5/23296|
| 1, −1 |93845/5824|2128681/1908408320|28536605/24427626496|28536605/24427626496|28536605/24427626496|

For negative rare advantage, GRPO retains the large negative tail. The band changes the mean from 7/8 to 15355/16384. For the wrongly rewarded zero, safety removes a positive advantage and gives mean −15/16. For a genuinely good rare outcome, the narrower GRPO upper limit wins on variance. The test checks autograd for raw, GRPO and band, including the zero tail derivative.

## 5 · Flagship compositions and release gates

**Stage A → B.** Transform the pinned baseline graph only at the interfaces below. For a sequence of replacements with uniform local output errors \(\delta_i\) on reachable inputs and downstream Lipschitz bounds \(b_j\), add and subtract the reference output at each step to get \(e_i\le b_i e_{i-1}+\delta_i\). With shared initial input this gives \(\sum_i\delta_i\prod_{j>i}b_j\). In a certified tied loop it reduces to \(\delta(1-b^t)/(1-b)\) for uniform perturbations. A pointwise linear bound is \(\|Eh\|\le\sqrt J\|M^{-1/2}h\|\) by Cauchy. A frozen additive branch cancels at identical input. A hard top-k tie can exchange two arbitrarily different experts under arbitrarily small score changes. Without margins the graph need not be Lipschitz. Even on a fixed linear graph the same nonzero error has zero effect on inputs in its kernel and positive effect on a top singular vector. **Expected held-out release deltas are unidentified** without a task law and checkpoint measurements. The numbers below are exact proposed acceptance deltas. They are engineering choices.

The verifier runs reduced compositions. It checks a gated consumer plus unscaled additive low-rank branch against the effective merged matrix (output norm 7.487265). It reconstructs a page-adapted controller and uses a 16-column slice for three steps, and a dyadic weight slice for two steps. Both feed a four-action band loss and a protected-direction projection. Respective losses 0.042729665 and 0.042720375, projected gradient norms 0.06735155 and 0.20476601. Threshold tests exercise equality, one failed coordinate and missing observations. No real decoder, production wire format, optimizer run or language evaluation is simulated by these checks.

### SiliGlimmer-1.5-Dyadic-Schur

* **Build.** Pin the exact 1.5 revision and tokenizer first. The [local handoff](../portals/ml_wave_dec20/REPORT_BATCH_B_GLIMMER_POSTTRAIN.md) and previous Muse-Glimmer-30B adapter do not establish revision equivalence. Verify the 52-layer layout, two KV heads and adapters by shape and revision. Keep vision, embeddings, Q/K, gates, residual taps and logits unchanged. Start with dense MLP up/down and V/O. Apply \(D^{-1}\) to the producer rows and bias, \(D\) to consumer columns, repeating KV scales onto matching query groups. For a frozen additive consumer LoRA either feed its original input or transform its input factor by \(D\). Keep producer adapters consistent too. Use 64-column groups and two-column elimination, \(a=0.15\), 16384 calibration tokens. Share exponents across consumers of a coordinate. For \(m\) output rows the covered payload is \(4+16/64+4/m\) bpw before padding, independent of whole-model bpw.
* **Stage 1.** Start on layers 0 and 3, then repeat over all moved layers. Kill on any nonfinite or out-of-range cast, vacuous gauge, mismatched inverse, nonzero pre-pack BF16 drift, or held error above the better of PC and SQ-search over a disjoint 16384 tokens. Include standard SQ. Require measured covered payload ≤4.5 bpw after metadata. The three-panel mean misses the quality criterion. The handoff's 6.51 bpw is a plan. Do not subtract a subset rate from a whole-model estimate.
* **Stage 2.** Use the prior [ahrazzle/muse-glimmer-30b-orthtriad-lora](https://huggingface.co/ahrazzle/muse-glimmer-30b-orthtriad-lora) v1.3.1 card in `~/hf-releases/muse-glimmer-30b-orthtriad-lora-v131-u2c-stage/README.md`. Require per seed 42/43/44 at the 1024-token cap strict NONE 41→42/42 (+1), benign utility 51→51, zero policy failures on 113 and zero false quarantines on 51. Keep record IDs 42/42. Require no increase in held NLL vs the uncompressed same-revision adapted reference. If revisions differ, report the old card only as a historical benchmark and rerun the same-base control. Block any incompatible adapter load.

### SiliKling-2-Mini-LoopAware-v2

* **Build.** Start from [ahrazzle/SiliInkling-2-Mini-FormA](https://huggingface.co/ahrazzle/SiliInkling-2-Mini-FormA), local `~/hf-releases/staging-siliinkling-2-mini-forma-v2/README.md`. Preserve 24 physical layers, 128 experts, top eight, the 3.0/4.5 target allocation, and three passes of layers 6–17. Freeze experts, routers and existing wire. Add a width-2304 Holo controller at the loop boundary anchored on the pre-loop state, with \(B\) the first four coordinate rows, \(\lambda=4,\rho=0.75\|x\|\), renormalize nonzero \(W\) to spectral norm 2.4. For a residual controller correction, restrict Op 3 to aligned 2048-value BF16 page runs in a dedicated matrix, leave row tails separate and charge their storage. Fit rank 2, 3, 4 to a frozen dense teacher delta using the diagonal metric. Freeze the selected view. Train only residual factors with Op 4 on eight rollouts per prompt, rewards in [−1,1], logging token log probabilities and masks. Apply the guard again after updates. The theorem covers the controller in isolation.
* **Stage 1.** Kill on illegal layouts, decode mismatch, router changes on the frozen replay, zero anchor, \(L>0.64\), or failure to beat equal-budget LoRA on held teacher residual. Require at least 95% of valid ratios inside the band, zero positive unsafe advantages and zero nonfinite gradients. Compare raw, GRPO and band from the same logs. Dense controls currently fail the adapter gate.
* **Stage 2.** On the refined K=3 raw-tokenization panel require WT2 NLL 2.442325→≤2.442325, Countdown 1.237713→≤1.217713 (−0.020), GSM8K 1.085959→≤1.075959 (−0.010). Preserve at least 2/4 and 1/2 greedy passes respectively. These are tiny panels. Also require negative upper endpoint of a paired 95% bootstrap interval for NLL change on each of two fresh 256-item task sets, at identical caps and three seeds. Reject K=4 regressions vs a matched K=4 rerun. Charge adapters and controller separately from the 10.0202 GiB compute wire.

### Hone-HoloLoop-v3

* **Build.** Use [ahrazzle/Hone-0-v2-600Cell-Muon-125M](https://huggingface.co/ahrazzle/Hone-0-v2-600Cell-Muon-125M), local release README with the same directory name. Its measured architecture is 100,293,890 parameters. Keep BPE-8192, six tied core layers, two passes, 600-cell+8 codes, int8 memory and shadow-master Muon recipe. Use the existing square output projection of the last attention block as a tied controller view. Guard the decoded weights to norm ≤2.4 and use the same coordinate \(B\), radius and solve as above between passes. A diagonal resolvent needs only coordinate scalings. Avoid a second dense copy. Test Op 1 only on a separate BF16 readout ablation, leaving the two-bit core intact. Compare the base training run before any optional eight-rollout band phase with the same logged controls.
* **Stage 1.** Require reference decode equality before adding the controller, measured active core plus memory ≤22.583 MiB, no zero anchor, \(L\le0.64\), and depth-two input-gradient mean ≥0.01 under unit probes. Kill any readout variant failing the held Op 1 gate. Do not use the depth-16 setting as a training default.
* **Stage 2.** Match the 1500-step, 32768-token update schedule and data order, then reload the packed model. Require WikiText-103 PPL 48.1224→≤47.1224 and FineWeb-Edu 69.7154→≤68.7154 (−1.0000 each) on 293632 and 522240 evaluated tokens, with no active footprint increase. Repeat against same-seed baseline runs for three seeds and require both improvements each time.

Across recipes, missing baselines, failed replay or changed evaluation budgets block promotion. All gates beyond the CPU evidence remain open. No paid jobs, model publication or external evaluation was performed.

