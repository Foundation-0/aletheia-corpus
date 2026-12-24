# Tidepool | A spherical diffusion denoiser with a shared pressure solve

LPI-239 · Stage 2 · Round 1 · Astra · 2026-12-21  
Stage-1 architecture freeze for Round 2 review and the Stage-3 CPU experiment

**Decision.** Build one C++20 executable, `tidepool`, with three model choices. Give each 98,688 trainable FP32 scalars. Train each from scratch on the same stream of 64-site canvases. Tidepool computes a local conditioning field once, then runs two to six synchronous scans of a shared, bidirectional denoiser. Its external codec gets one read at the exit. A region is one independent canvas. Never freeze part of a coupled pressure solve and silently treat the answer as the full solve.

**Scope.** This is a proposed experiment. The proofs below cover algebra, capacity, a finite-horizon exit bound and specific activation statistics. No training speed, validation score, cache hit rate, W4 tolerance or ternary accuracy has been measured for Tidepool. All thresholds are prospective. A pass authorizes a larger experiment only.

## 1. Frozen dimensions and conventions

| Item | Value |
|---|---|
| Sites per independent example \(N\) | 64, a line or an \(8\times8\) grid |
| State \(z_i\) | column in \(\mathbb S^{63}\), stored as a contiguous row of 64 floats |
| Heads \(H\), head width \(p\) | 2, 32 |
| Local encoder | two distinct blocks, hidden width 128 |
| Shared scan | one block, hidden width 64, \(K=6\) during training and fixed-depth evaluation |
| Trainable vectors | two 64-vectors per block, including the shared block once |
| Trainable biases, dropout, learned codec parameters | none in Tidepool |
| Batch | multiples of 8 independent canvases, one per logical lane per wave |
| Arithmetic | FP32 weights and main arrays, FP64 solve, scalar reductions for checks, statistics and scores in FP64 |

Indices start at zero except updates and scans, which start at one. A matrix is \([o,i]\), maps columns by \(Wx\), and uses row-batch GEMM \(XW^\top\). All unqualified products of vectors with \(\odot\) are pointwise. Define
\[
 n(x)=x/\|x\|_2,\quad P_x=I-xx^\top/(x^\top x),\quad
 s(t)=t/\sqrt{1+t^2},\quad B(x)=x/\sqrt{1+x^\top x}.
\]
Use \(s\) coordinatewise and \(B\) on a whole vector. Only call \(n,P\) on nonzero inputs. Abort on nonfinite data, failed checks or an unexpected zero. No epsilon in a sphere retraction. For each unit row trainable at initialization draw independent standard normals then apply \(n\). Initialize the six control vectors the same way. All are constrained separately. No trained scalar gain can undo the bounds.

## 2. Two boundary codecs and one noise interface

### 2.1 Bytes

Let byte \(b=16a+c\) with nibbles \(a,c\). For \(m(c)=((2c)\bmod16)\operatorname{xor}(3[c\ge8])\), concatenate four length-16 one-hot vectors and divide by two.
\[
 E_b=\tfrac12[e_a,e_c,e_{a\oplus c},e_{a\oplus m(c)}].
\]
Any two of these four symbols recover the pair. For the last two use invertibility of \(c\mapsto c\oplus m(c)\), since multiplication by \(1+x\) is invertible modulo \(x^4+x+1\) over the binary field. Thus distinct words agree in at most one slot, inner product at most \(1/4\), distance at least \(\sqrt{3/2}\). Norm is one. The hard inverse on the code is the first two indices. Off-code use smallest-index argmax of \(l_b=16 E_b^\top z\), equivalently nearest code. Every perturbation of norm below \(\sqrt{3/8}\) decodes correctly. Four gathers and three additions per candidate suffice. No table of learned embeddings. Decode to raw bytes, preserve NUL, and report invalid UTF-8 without repair.

### 2.2 Pixels

Use binary sprites at 16 rows by 32 columns. A site covers a nonoverlapping \(2\times4\) patch. Flatten pixels in raster order to \(b=\sum_{j=0}^7 2^j p_j\), where \(p_j\in\{0,1\}\). Use a different geometry. Define \(h_j[r]=(-1)^{\mathrm{popcount}((j+1)\mathbin{\&}r)}/8\) for \(r=0,\ldots,63\). Set
\[
 E^{\rm img}_b=8^{-1/2}\sum_{j=0}^7(2p_j-1)h_j,\qquad
 l_b=16(E^{\rm img}_b)^\top z .
\]
The columns are orthonormal by sign cancellation. Norm is one, nearest distance \(2/\sqrt8\). Decode \(p_j=[h_j^\top z>0]\), paste into its original location and multiply by 255 for display. This is the same smallest-index argmax, including ties. The softmax over patches factorizes into eight Bernoulli laws with logits \(32h_j^\top z/\sqrt8\). Use the eight-term form or verify against all 256. This codec is lossless on this binary domain only. No VAE, vision tower or latent Gram loss. Both codecs must pass exhaustive round trips for all 256 inputs.

### 2.3 Forward corruption, conditioning and objective

The external driver supplies geometry, positions, a read-only observed bitmap \(o_i\), noise time \(t\), and one unit vector per site. With \(x_i\) the clean code, take the variance-preserving Gaussian process in ambient space with \(\alpha_t=\cos(\pi t/2)\). From \(s<t\), multiply the ambient sample by \(\alpha_t/\alpha_s\) and add an independent Gaussian with coordinate variance \((1-(\alpha_t/\alpha_s)^2)/64\). Project only the requested marginal to the sphere. Do not chain projected samples as Gaussian states.
\[
 z_i^0=\begin{cases}x_i&o_i=1,\\
 n(\alpha_t x_i+\sqrt{1-\alpha_t^2}\,\xi_i/8)&o_i=0,\ t<1,\\
 n(\xi_i)&o_i=0,\ t=1,\end{cases}\qquad \xi_i\sim{\cal N}(0,I_{64}).
\]
Resample a zero Gaussian or zero ambient draw. Implement the last branch without reading the target, including at training. Use the terminal branch for **every scored completion**. Never approximate its zero signal by a trigonometric call. Training uses terminal noise on seven of eight examples and \(t=7/8\) on the eighth, rotating the index each wave. The latter is supervised partial denoising and has signal about the target. Record its loss separately. MDLM always gets the same hidden indices, with discrete corruption. This difference in training channel is part of the treatment. Include a terminal-only Tidepool control in replication.

Tidepool learns a time-conditioned clean endpoint by iterative refinement. It is a finite-step diffusion denoiser. No reverse SDE, exact reverse kernel, or tractable marginal likelihood of the latent generator is claimed. One completion draws noise once, evolves it, then reads the endpoint once. For \(J=\{i:o_i=0\}\ne\varnothing\) and \(p_i=\operatorname{softmax}(l_i)\) in the external codec, use
\[
 L_{\rm ex}=|J|^{-1}\sum_{i\in J}\{-\log p_i[b_i]+0.25(1-x_i^\top z_i^6)\}.
\]
Average over examples. The loss is evaluated after all scans. Both the discrete labels and \(x_i\) for hidden sites are inaccessible to the core. No token choices, remasking, EMA logits, EOS, padding or partially committed guesses occur inside a scan. At the watchdog return all 64 finite vectors with an exit status and decode every requested site. This rules out unresolved mask slots by type. It allows wrong answers and failed early exits. Numerical failure produces a failed run, never a default byte.

## 3. The continuous core

### 3.1 Local conditioning field

Let \(e_j\) now denote a coordinate of \(\mathbb R^{64}\). Build the frozen input
\[
 X_i=8z_i^0+(2o_i-1)e_0+(2t-1)e_1.
\]
For a line the four neighbor indices are offsets \((-1,+1,-2,+2)\). For the grid use west, east, north, south. Replace an invalid neighbor by the center, separately for each offset. No wrapping. In each of two independently parameterized blocks, with input \(X\), compute
\[
 f_i=X_i+\tfrac12\sum_{j=1}^4 A_j X_{\nu_j(i)},\quad
 y_i=s(f_i),\qquad
 g_i=\tfrac12+\tfrac14 s(G y_i+\mathbf1\,a^\top y_i),\quad
 v_i=1+\tfrac12 s(V y_i+\mathbf1\,b^\top y_i),
\]
\[
 h_i=g_i\odot v_i,\qquad X'_i=s(f_i+D h_i).
\]
Use \(A_j:[64,64]\), \(G,V:[128,64]\), \(D:[64,128]\), \(a,b:[64]\). Feed \(X'\) to the next block. Call the last output \(C\). The encoder has no state across examples. Its directional maps give the first hidden byte a direct left-context path. Observed sites may carry derived features in \(C\), but their state is always clamped.

### 3.2 One pressure solve per head per scan

Scan \(k=1,\ldots,6\) reads \(z=z^{k-1}\) and \(C\). Use \(\tau_k=10u^3-15u^4+6u^5\), \(u=(k-1)/5\), once as a conditioning coordinate. No extra time-step gain. Define
\[
 x_i'=s(8z_i+C_i+0.25z_i^0+(2\tau_k-1)e_2),\quad
 q_i=U x_i',\quad u_{ih}=R_{ih} B(q_{ih}).
\]
Here \(U:[64,64]\), \(q_{ih}\) is the contiguous head slice. For pair \(r=0,\ldots,15\) rotate by the ordinary matrix with first row \((\cos\theta,-\sin\theta)\). Text uses \(\theta=i\,10000^{-r/16}\). Grid uses column for the first eight pairs and row for the last eight, times \(10000^{-(r\bmod8)/8}\). Store 16 cosine/sine pairs per position, shared across heads. Fix \(\lambda_0=8,\lambda_1=32,\ w_i=(1+o_i)/2\). Independently per head use columns \(U_c=[u_0,\ldots,u_{63}]\), dropping \(h\) below.
\[
 S=N^{-1}U_c\operatorname{diag}(w)U_c^\top,\quad A=I_p+\lambda S,\quad
 LL^\top=A,\quad LY'=U_c,\quad L^\top Y=Y',\quad
 p_{ih}=R_{ih}^\top Y_{:i}.
\]
Compute the lower Gram triangle, mirror, factor unpivoted in increasing column order, solve all RHS. Each diagonal pivot before square root must be positive. Test \(\|AY-U_c\|_F/\max(1,\|U_c\|_F)\le10^{-11}\) in FP64 verification before casting. No numeric inverse or determinant in the fast path.

**Meaning and cost.** \(0\preceq S\preceq I\) by the weighted trace bound. The eigenvalues of \(A\) are in \([1,33]\). For input \(u\), \(A^{-1}u\) uniquely minimizes
\[
 \tfrac12\|y-u\|^2+\tfrac{\lambda}{2N}\sum_j w_j (u_j^\top y)^2.
\]
Equivalently eliminate the auxiliary variables of the symmetric block matrix with diagonal blocks \(I_p,-I_N\) and upper block \(\sqrt{\lambda/N}U_c\operatorname{diag}(\sqrt w)\). Never build it. This is the Thomson minimum-energy and Schur interpretation. The Faddeev-LeVerrier adjugate divided by the determinant yields this same inverse. Its gain \(1/(1+\lambda s)\) is generally neither idempotent nor exact covariance whitening. “Pressure” denotes this penalized solve. No divergence constraint or global posterior theorem follows.

Per head the lower Gram uses \(Np(p+1)\) multiply-add FLOPs after weighting. The two solves use \(2Np^2\) arithmetic operations counting a divide as one. Cholesky costs \(p^3/3+O(p^2)\). Total \(O(H(Np^2+p^3))\), hence \(O(HNp^2)\) here since \(N\ge p\). Workspace is \(O(Nd+Hp^2)\). Recompute at every scan. No \(N\times N\) scores or growing KV cache.

**Order witness.** Without \(R\), reordering paired columns and weights leaves \(S\) unchanged. Put a single nonzero vector along the first axis of pair 0 at text position 0 versus 1. Its contribution acquires an off-diagonal proportional to \(\sin(1)\cos(1)\) at position 1. A fixed probe in a third slot can distinguish the solves. Unrotation gives \(R_i^\top R_j=R_{j-i}\) in cross terms. This breaks arbitrary permutation symmetry, while collisions of second moments remain possible. The stencil supplies directed information where the Gram loses signs.

### 3.3 Viscosity, routing and damping

In parallel with pressure form the depthwise field
\[
 \ell_{ic}=\tfrac12 x'_{ic}+\tfrac14 x'_{\nu_{j}(i),c}
              +\tfrac18 x'_{\nu_{j+1}(i),c}+\tfrac18 x'_{\nu_{j+2}(i),c},
\]
where the four slots cycle modulo four starting at \(j=1+(c\bmod4)\). Coefficients sum to one and are nonnegative. Each channel preserves constants and contracts the spatial infinity norm weakly. There is no claim of Euclidean contraction with these boundary conditions.

Concatenate the two unrotated pressure heads as \(p_i\). Use shared \(G,V,D:[64,64]\) and \(a,b:[64]\), distinct from the encoder. Define
\[
 m_i=s(\ell_i+4p_i+C_i),\quad
 g_i=\tfrac12+\tfrac14s(Gm_i+\mathbf1\,a^\top m_i),\quad
 v_i=1+\tfrac12s(Vm_i+\mathbf1\,b^\top m_i),\quad h_i=g_i\odot v_i,
\]
\[
 y_i=g_i\odot(4p_i)+(1-g_i)\odot\ell_i+C_i+D h_i,\quad
 \beta_i=\tfrac14+\tfrac12\,\mathrm{mean}(v_i),\quad
 d_i=P_{z_i}y_i,\qquad F_i=\beta_i B(d_i).
\]
The Gate-Switch trades pressure against local transport and selects hidden channels. The Value-Brake controls channel amplitude and a scalar \(1/2<\beta_i<1\). Its global limiter \(\|F_i\|<1\) survives arbitrarily large raw proposals. Radial input is removed. No claim is made about the sign of a logit change. For the four-corner audit substitute \(g,v\) separately from clean and noisy executions at the same scan, hold the other noisy inputs fixed, recompute \(\beta\) with \(v\), and replay the suffix. Record true-minus-best-other logit margins \(M_{00},M_{10},M_{01},M_{11}\), both conditional differences for each factor and \(M_{11}-M_{10}-M_{01}+M_{00}\). Use held-out labels only offline.

### 3.4 Synchronous scan and a finite-horizon certificate

Carry one nonnegative travel budget per hidden site. Set \(c_i^1=3\), \(q_i^1=1/2\). The augmented state is \((z,c,q)\). Its spherical component and its deterministic history variables obey
\[
 T_i^k=c_i^k F_i,\quad r_i=z_i+T_i^k,\quad z_i^k=n(r_i),\quad
 \delta_i^k=\|z_i^k-z_i\|,\quad c_i^{k+1}=q_i^k\delta_i^k.
\]
After computing the second chord, freeze each hidden site's contraction factor for the rest of this invocation. Use
\[
 a_i=\operatorname{clip}((\delta_i^2-0.35)/0.15,0,1),\qquad
 Q_i=0.50+0.47a_i^2(3-2a_i),\qquad q_i^k=Q_i\quad(2\le k\le6).
\]
Here the superscript on \(\delta_i^2\) denotes scan two. Save the FP64 values of \(a_i,Q_i\) in the metadata arena. Use no label, corruption count or difficulty flag. A site with a large second step is permitted more travel. The rule uses no state from another invocation.
For observed sites bypass this write, set \(z_i^k=z_i^0,\delta_i^k=c_i^k=0\). They still contribute to pressure and neighbors. The control sequence is part of BPTT. Suppressing it would change the gradient.

1. **READ** pins the old bank, \(C,z^0,o,t\), positional table and weights. Validate the complete tuple (run, update, weight version, example, codec, noise draw, geometry, scan, bank). Reject stale tags and counter wrap.
2. **COMPUTE** produces all columns from the immutable read, then both solves, local field, routes, brakes, tangent projection and candidate bank. No consumer sees a partially written field.
3. **LATCH** verifies finiteness, norm, pinned-site equality and the motion inequality below. Store every residual. Latch a whole region only after scan 2 or later. There is no reset edge during this example. A new context, seed, time, codec or weight version discards all banks and latches.
4. **ACTUATE** publishes the complete candidate and tag, swaps banks, then exits if latched or at 6. Status is EARLY for a certified skip, FULL for watchdog completion, ERROR for invalid state. The owner of a canvas is a single worker. If ownership changes use a release/acquire handoff after all writes. No asynchronous site commits.

In exact arithmetic \(T\perp z\), hence \(\|r\|^2=1+\|T\|^2\) and
\[
 \delta^2=2-2/\sqrt{1+\|T\|^2}\le\|T\|^2\le c^2 .
\]
Thus \(\delta_i^{k+1}\le q_i^k\delta_i^k\), whatever the neighbors do. With \(D_k=\max_{i\in J}\delta_i^k\), \(m=6-k\), use the same maximum chord metric for every \(k\ge2\) to bound
\[
 \max_i\|z_i^6-z_i^k\|\le R_k=\max_{i\in J}\left(\delta_i^k\sum_{j=1}^{m}Q_i^j\right).
\]
The bound decreases monotonically. This is a Hone-style residual envelope enforced by the actuator and a Verge-style check with an offending site as a refutation witness. It requires no Lipschitz estimate of the moving learned map. It certifies proximity to the six-scan output only. Zero motion can permanently trap a bad guess. A byte with top-two logit gap greater than \(32R_k\) is invariant in real arithmetic, by Cauchy-Schwarz. Decoding for this diagnostic is offline only.

**Floating-point contract.** On stored FP32 banks compute \(\delta\) by FP64 sum of squared coordinate differences and square root. Also enclose it with lower and upper endpoints \(l,u\) by outward rounding each operation (next representable down and up, handle squares spanning zero, lower clamp at zero), or use exact dyadic accumulation and outward square root in the audit. A fast conservative enclosure for finite coordinates of magnitude at most 2 is \([\max(0,\widehat\delta(1-2^{-40})),\widehat\delta(1+2^{-40})]\) rounded outward. FP32 differences when promoted, their nonzero squares and their sums are normal in FP64, and fewer than 140 sequential roundings have relative error below \(2^{-40}\). Use nearest rounding for the actual recurrence. Require \(0.49<Q_i<0.971\) and \(u_{ik}\le q_i^{k-1} l_{i,k-1}+\epsilon_f\) at every \(k>1\), \(\epsilon_f=2^{-18}\). Round the right-hand side downward when checking. Fail on violation. Require \(|\|z\|_2-1|\le2^{-18}\).

For each site start \(b=u_{ik}\), repeat \(b\gets Q_i b+\epsilon_f\) exactly \(m\) times and sum the new \(b\)'s, rounding products and additions upward. Take the maximum of these sums as the deployed \(R_k\). Each site's remaining bound drops by at least its first term up to outward roundoff. Latch when \(2\le k<6\) and \(R_k\le0.32\). The machine bound applies to continuations accepted by the checked transition contract. Replay every early exit at full depth on the test panel, verify every future check and compare actual endpoint distance against the bound. Any invalid continuation refutes the implementation. No claim about an unchecked floating-point continuation or invariant rounded logits. Report top-1 changes and NLL drift even for certified exits. Train with all six scans, with no surrogate for a discrete stop decision.

**Controller fixtures.** A second chord of 0.30 gives \(Q=0.50,\ R_2=0.28125\) in real arithmetic on a single free site. Conversely, supply tangent forces of norm 0.98 each scan in a unit test of the actuator. Substitution into the chord formula gives successive lengths about 1.16, 0.51, 0.45, 0.40 and 0.36. Then \(Q=0.97\) and \(R_5>0.34\), so scan six executes. This tests reachability under the actuator contract. The model must learn to use the available range. A fixed factor of one half would force \(R_3<0.32\) even for the largest legal first step.

### 3.5 What is bounded from the first example

A unit row \(w\) gives \(|w^\top x|\le\|x\|\). Both \(y\) entering the encoder controls and \(m\) entering the scan controls have norm at most 8. Each combined control preactivation has magnitude at most 16. Each solve column has norm at most one. For all three **actual inputs to \(D\)**,
\[
 1/4\le g_j\le3/4,\quad 1/2\le v_j\le3/2,\quad
 1/8\le h_j\le9/8,\quad |(Dh)_r|\le9\sqrt{\dim h}/8 .
\]
For any nonempty panel \(I\), let \(a_j=\sqrt{|I|^{-1}\sum_{i\in I}h_{ij}^2}\). Every \(a_j\) lies in the same interval. Consequently
\[
 \frac{\max_j a_j}{\mathrm{median}_j\,a_j}\le9,\qquad
 \frac{\max_{ij}|h_{ij}|}{\sqrt{\mathrm{mean}_{ij} h_{ij}^2}}\le9.
\]
The first is the Wave 2B channel statistic that reached 6,942.3164 and 7,256.3315. For a state row, peak/RMS is at most 8 because it has 64 entries. These results use the positive floor **and** the bounded envelope. With unit input \(e_1\), one row \(e_1\) and the others \(e_2\), unit rows alone give a zero median. The proof excludes arbitrary raw preactivations, centered variation, gradients, sensitivity and code probabilities. The floor can conceal concentration in the varying part. Section 9 tests that separately. Low-bit quality is a hypothesis.

## 4. Manual adjoints

Write bars for loss derivatives, initialize to zero and **add** contributions wherever a value fans out. Reverse the actual operations, including the shared conditioning field. This is BPTT of the real map evaluated at the saved intermediates, with ordinary floating-point rounding in the implementation.

### 4.1 Library of vector operations

* For \(Y=WX\) in column convention add \(\bar Y X^\top\) to \(\bar W\) and \(W^\top\bar Y\) to \(\bar X\). Sum across examples, sites and every occurrence of a tied weight.
* For \(n(x)=u\), add \(P_u\bar u/\|x\|\). For \(B(x)=v\), add \((I-vv^\top)\bar v/\sqrt{1+x^\top x}\). For \(s\), multiply by \((1+x^2)^{-3/2}\).
* For \(d=P_z y\), \(a=z^\top y/(z^\top z)\) and \(e=\bar d\), add \(P_z e\) to \(\bar y\) and
\[
 -a e-(z^\top e)(y-2az)/(z^\top z)
\]
to \(\bar z\). This differentiates the denominator as well.
* At the external exit use \(\bar l=(p-\mathrm{onehot}(b))/(B_{\rm batch}|J|)\) and \(\bar z=16\sum_b E_b\bar l_b-0.25x/(B_{\rm batch}|J|)\) for a hidden site. Zero direct loss elsewhere. Use max-subtracted log-sum-exp. Neither argmax nor the corruption sampler needs a parameter gradient.

### 4.2 Reverse scans 6 through 1

1. Start with \(\bar c^7=\bar Q=0\) per site. Reverse \(c^{k+1}=q^k\delta\) with \(\bar\delta=q^k\bar c^{k+1}\). For \(k\ge2\) accumulate \(\delta\bar c^{k+1}\) to \(\bar Q\). At \(k=2\) only, add \(\bar Q(0.47/0.15)6a(1-a)\) to \(\bar\delta\). This also gives zero on the two flat portions. Add \(\bar\delta(z^k-z)/\delta\) to \(\bar z^k\) and its negative to \(\bar z\). At exactly zero use the zero subgradient and count the event. Reverse normalization of \(r\). Add \(\bar r\) to \(\bar z\), add \(F^\top\bar r\) to \(\bar c^k\), and set \(\bar F=c^k\bar r\). Bypass these operations on clamped writes, accumulating their output adjoints to the fixed input only.
2. Add \(B(d)^\top\bar F\) to \(\bar\beta\). Send \(\beta\bar F\) through \(B\) and \(P_z\). Add \(\bar\beta/(2\cdot64)\) to each \(\bar v_j\). From \(y\), send \(\bar y\) to \(C\), through \(D\) to \(h\), and add
\[
 (4p-\ell)\odot\bar y\to\bar g,\quad 4g\odot\bar y\to\bar p,\quad
 (1-g)\odot\bar y\to\bar\ell .
\]
3. Add \(v\odot\bar h\) to \(\bar g\), \(g\odot\bar h\) to \(\bar v\). For either branch \(u=u_0+\gamma s(Wm+\mathbf1\,a^\top m)\) let \(j=\gamma s'(\mathrm{pre})\odot\bar u\). Accumulate \(jm^\top\) to \(\bar W\), \(m\sum j\) to \(\bar a\), \(W^\top j+a\sum j\) to \(\bar m\). Use \(\gamma=1/4,1/2\) respectively. Reverse \(s\) in \(m\) and distribute the result to \(\ell,p,C\) with coefficients \(1,4,1\).
4. Apply the stencil transpose by scatter-add to the actual mapped neighbor, including duplicated edge indices. Send \(\bar p_{ih}\) through \(R_{ih}\) to \(\bar Y_{:i}\). Apply the solve adjoint below, then \(R_{ih}^\top\), the headwise \(B\) adjoint, the \(U\) adjoint and \(s'\) at \(x'\). Send the latter to \(z,C,z^0\) with multipliers \(8,1,0.25\). Include observed columns even though their writes were clamped.
5. After all six scans reverse both encoder blocks in reverse order. Reverse \(X'=s(f+Dh)\), split to \(f,D,h\), apply step 3 with input \(y=s(f)\), add the \(s'\) contribution to \(\bar f\). Accumulate the identity edge to \(\bar X_i\), and \(\bar f_i X_{\nu_j(i)}^\top/2\) to \(\bar A_j\), \(A_j^\top\bar f_i/2\) to \(\bar X_{\nu_j(i)}\). The initial \(X\) and all codec tables are fixed.

### 4.3 Solve adjoint, including both occurrences of the columns

With \(A Y=U_c\), \(dY=A^{-1}(dU_c-dA\,Y)\). Reuse the Cholesky factor to solve \(A^\top Z=\bar Y\). With \(\operatorname{sym}(M)=(M+M^\top)/2\), the complete pullback is
\[
 H_A=-\operatorname{sym}(ZY^\top),\quad
 \bar S=\lambda H_A=-\lambda\operatorname{sym}(A^{-1}\bar Y U_c^\top A^{-1}),\quad
 \bar\lambda=\langle H_A,S\rangle_F,
\]
\[
 \bar U_c=Z+\tfrac2N\bar S U_c\operatorname{diag}(w),\qquad
 \bar w_i=u_i^\top\bar S u_i/N .
\]
The latter scalar derivatives are fixture checks, since the schedule is fixed. The factor 2 arises from the two Gram legs. Omitting the \(Z\) term drops the RHS path. No explicit Cholesky derivative, full Jacobian or iterative implicit backward is needed.

### 4.4 Tape contract

Store seven \(64\times64\) state banks and seven length-64 budgets per worker. Retain \(C\) and encoder activations. Use a full six-record tape for the once-per-scan intermediates specified in Section 7. BPTT is linear memory in depth, intentionally. An optional constant-depth-memory oracle resets to the original input and replays through \(k\) before reversing scan \(k\). It needs \(6+5+\cdots+1=21\) forward scans including the original last record. Charge all of them if run. No truncation, stale pressure or implicit fixed point.

## 5. Training geometry and schedule

### 5.1 Oblique update with two-sided block preconditioning

Use a MACRO-style normal removal on **each row**, a small Kronecker approximation inspired by titanprecond, and an eigen-swa style shell readout. This is a specific hybrid. It does not run full SOAP, msign or a spectral eigensolver. The spherical tangent constraint is enforced again after preconditioning because it need not commute with a Kronecker map.

For each \(W\in\mathbb R^{m\times n}\), including each \(1\times64\) control separately, start \(M,L,R=0,\ E=W_0,\ r_i^2=1\). Let \({\cal P}_W\) apply \(P_{w_i}\) to each row. After mean gradient reduction, clip the full ambient gradient by \(\min(1,1/\|G_{\rm all}\|_F)\), with zero unchanged. At global update \(j\),
\[
 H={\cal P}_W G,\quad M'=0.9M+0.1H,\quad
 L\gets0.95L+0.05\,\operatorname{blk}_2(HH^\top/n),\quad
 R\gets0.95R+0.05\,\operatorname{blk}_2(H^\top H/m).
\]
Keep consecutive disjoint \(2\times2\) diagonal blocks only, singleton for one row. Compute them directly from row and column pairs. Store ambient-coordinate covariance estimates, with no moving eigenbasis. Divide \(M'\) by \(1-0.9^j\) and both factors by \(1-0.95^j\) for use only. For a corrected block \(A\) of size \(b\), set \(D_A=A+(10^{-12}+0.01\,\mathrm{tr}(A)/b)I\). Form \(Q_A=D_A^{-1/4}\) in FP64. For a positive two-by-two matrix \(D\),
\[
 \sqrt D=(D+\sqrt{\det D}\,I)/\sqrt{\mathrm{tr}(D)+2\sqrt{\det D}} .
\]
Apply twice and invert the result by the symmetric two-by-two inverse. Use scalar reciprocal fourth root on singletons. Check positive pivots and \(\|Q_A^4D_A-I\|_F<10^{-7}\) before FP32 storage. If FP32 Gram rounding causes an invalid block, fail the run and retain the last complete version for diagnosis. Do not patch individual eigenvalues after scoring.

Assemble the block factors \(Q_L,Q_R\) and use
\[
 J={\cal P}_W[Q_L\widehat M'Q_R],\quad
 d_i=J_i/\max(\|J_i\|,10^{-8}),\quad
 w_i^+=n(w_i-\eta_j d_i),\qquad M^+={\cal P}_{W^+}M'.
\]
Momentum transport is orthogonal projection, generally length reducing. The ambient block moments are an approximation, with cross-block correlations discarded. No weight decay on these rows. Check \(|w_i^\top d_i|\le10^{-5}\) before stepping and \(|\|w_i^+\|-1|\le 2^{-18}\) after. The step angle is at most \(\arctan\eta_j\) in exact arithmetic. Commit only after all blocks pass.

Update the evaluation copy after every accepted step
\[
 E\gets(119E+W^+)/120,\qquad r_i^2\gets(64r_i^2+\|w_i^+\|^2)/65,\qquad
 W_i^{\rm eval}=\sqrt{r_i^2}\,n(E_i).
\]
If \(\|E_i\|<10^{-8}\) use the current row and flag it. For unit endpoints at angle \(\theta\), the squared midpoint norm is \((1+\cos\theta)/2\). Shell restoration removes the squared deficit \(\sin^2(\theta/2)\), without recovering a lost direction at antipodes. Primary scores use **raw** weights for all arms to avoid giving one model a checkpoint ensemble. Also score the shell copy and the unnormalized mean as paired diagnostics. Restore the original bytes and verify their hash. No logit EMA.

### 5.2 Explicit cost ceiling

Let \(P=98,688\). Treat all parameter arrays separately. Each encoder has four \(A\)'s, \(G,V,D,a,b\), and the scan has \(U,G,V,D,a,b\). Thus the implementation has **24 arrays**. Row counts sum to \(2(576+2)+256+2=1,414\). Column counts sum to \(2(512+128)+256+128=1,664\). There are 704 row pairs, six row singletons and 832 column pairs.

Budget 128 arithmetic operations per scalar for clipping, tangent projections, paired Gram sums (at most eight per scalar for both sides), moment updates, two paired multiplies (eight), row normalization, projection transport, EMA, checks and reduction of eight private gradients. Budget another 256 per block including the fourth-root residual. With \(b\) eight-example waves allow another \(8bP\) for lane accumulation. Upper arithmetic allowance per update
\[
 (128+8b)P+256(704+6+832).
\]
For \(b=1\) this is 13,816,320 operations. Forward plus backward dense work alone is at least \(4(81,920+6\cdot16,384)\cdot512=369,098,752\) FLOPs since even a fixed-input linear needs forward and weight gradient. The allowance is below 3.8% and the ratio falls with \(b\). Count multiply-add as two. Roots, divisions, memory and synchronizations can cost much more in cycles. Measure optimizer plus reduction and repacking wall time divided by forward plus backward time, require **strictly below 0.15**. No FLOP estimate waives that test.

### 5.3 Suffix-KKT allocation with integer waves

Freeze identical repeated training periods of \(T=256\) updates for all arms. Within each period \(t=1,\ldots,T\), use the positive multiplier
\[
 f_t=\min(1,t/16)\,[0.1+0.9(1+\cos(\pi\max(0,t-16)/240))/2].
\]
Tidepool uses \(\eta_t=0.025 f_t\) in radians to first order. Both Euclidean baselines use AdamW step \(0.002 f_t\). Keep optimizer state and the global bias-correction counter across period restarts. Define \(S_t=\sum_{j=t}^T\eta_j\), \(a_t=\eta_t^2/S_{t+1}\) for \(t<T\) and \(a_T=\eta_T\). This is the finite suffix convention for \(a(t)=\eta(t)^2/\int_t^T\eta\), with an explicit last step. Use \(f\) to compute the common schedule since a constant LR multiplier cancels in the allocation.

Minimize \(\sum a_t/b_t\) for 512 equal-cost waves per period. The continuous interior solution is proportional to \(\sqrt{a_t/c_t}\) for costs \(c_t\), by stationarity of \(a_t/b_t+\mu c_tb_t\). Here \(c_t=1\) since all training canvases are full length and training depth is fixed within an arm. Start each \(b_t=1\). Assign the remaining 256 waves one at a time to the largest \(a_t/[b_t(b_t+1)]\) among \(b_t<4\), earliest index on ties. These are decreasing marginal improvements, so the selected prefix of gains is integer optimal for the stated separable surrogate. Each batch is \(8b_t\) examples and a period covers 262,144 sites. This optimizes allocation conditional on the chosen LR profile and cost model. It provides no nonconvex training optimum or claim of equal seconds per wave.

## 6. Baselines in the same executable

Both baselines have \(d=64,H=2,p=32\), two independent pre-norm blocks, SwiGLU width 128, tied byte input/output table \(E:[257,64]\) with row 256 reserved for input only, and five learned RMS gains of length 64 initialized to one. Draw the table from \({\cal N}(0,0.02^2)\). Draw the seven matrices per block independently with standard deviation \(1/\sqrt{\mathrm{fan\_in}}\), halved on the two residual outputs \(W_O,W_D\). No biases, dropout, label smoothing or pretraining. Same geometry, rotations and FP32 GEMM kernels. The image arm of each baseline treats the packed patch as its byte class.

For each site \(R_\gamma(x)=\gamma\odot x/\rho,\ \rho=\sqrt{10^{-5}+x^\top x/64}\). Start from the input table lookup, then per block
\[
 a=R_{\gamma_1}(x),\quad Q_i=R_iW_Qa_i,\quad K_i=R_iW_Ka_i,\quad V_i=W_Va_i,\quad
 P_{ij}=\operatorname{softmax}_{j\in{\cal V}_i}(Q_i^\top K_j/\sqrt{32}),
\]
\[
 y_i=x_i+W_O\operatorname{concat}_h\sum_{j\in{\cal V}_i}P_{ijh}V_{jh},\quad
 b_i=R_{\gamma_2}(y_i),\quad
 x_i^+=y_i+W_D[\mathrm{SiLU}(W_G b_i)\odot(W_V^{\rm up} b_i)].
\]
Attention uses head slices after projection, \(Q,K,V,O\) matrices \(64\times64\), \(G,\mathrm{up}\) matrices \(128\times64\) and \(D\) matrix \(64\times128\). Apply the fifth RMS gain after block two and use \(E_{0:256}\) (exclusive upper bound) to get 256 logits. Use stable natural-log CE.

* **AR.** Input is BOS at zero, previous ground-truth byte thereafter. Visibility \(j\le i\). Predict the unshifted class at \(i\), average loss over all 64. In generation append generated classes one at a time. For arbitrary holes advance in raster order, copy observations and never use a future observed byte to predict an earlier one. Only AR may reuse a causal prefix KV cache, verified against recomputation.
* **MDLM.** Replace precisely the selected members of \(J\) by row 256, use all \(j\) at each site, CE averaged over \(J\). The missing fraction supplies the corruption level implicitly. For parallel reconstruction take all hidden argmaxes in one pass. For the separate sequential conditional score replace only the leftmost missing class by the supplied truth after each prediction and recompute. No EOS shortcuts, no predicted mask class.

Both average over examples and apply the same global gradient clip as Tidepool. For the clipped gradient update zero-initialized Adam moments with \(\beta_1=0.9,\beta_2=0.95\), samples \(G,G^2\), bias correction \(1-\beta_i^j\), and
\[
 W^+=(1-\eta\,\mathrm{wd})W-\eta\widehat M/(\sqrt{\widehat V}+10^{-8}).
\]
Use decay 0.1 for the seven block matrices only. The table receives scatter-added lookup gradients and ordinary output gradients on the first 256 rows.

**Backward.** Split both residual additions. For RMSNorm send \(\bar y\odot x/\rho\) to the gain and \((I-xx^\top/(64\rho^2))(\gamma\odot\bar y)/\rho\) to the input. The product uses the two ordinary opposite factors, with \(\mathrm{SiLU}'(s)=\sigma(s)[1+s(1-\sigma(s))]\). In site-row notation \(O=PV\) per head, use \(\bar V=P^\top\bar O,\ \bar P=\bar O V^\top\), \(\bar L_{ij}=P_{ij}(\bar P_{ij}-\sum_sP_{is}\bar P_{is})\) on visible pairs and zero elsewhere. Use \(\bar Q=\bar L K/\sqrt{32},\ \bar K=\bar L^\top Q/\sqrt{32}\), transpose rotations, and Section 4.1. Use the same CE derivative without the chord term and with the stated denominator. Retain probabilities for backward. No causal work on strictly future tiles except charged SIMD tails.

## 7. Native implementation and memory ledger

### 7.1 Capacity

The local read-only CPU identification and cache descriptors report i9-11900H, 64-byte lines, 48 KiB L1d, 1,280 KiB L2 shared by sibling threads and 24,576 KiB shared L3. Keep the brief's smaller **512 KiB L2 and 16 MiB L3** as design limits. Verify actual topology, process affinity and enabled SIMD state again at launch. No dependence on 31 GiB of RAM for hot weights.

| Trainable storage | Scalars | FP32 bytes |
|---|---:|---:|
| Each local block, \(4d^2+3d(128)+2d\) | 41,088 | 164,352 |
| Shared scan, \(4d^2+2d\), stored once | 16,512 | 66,048 |
| Tidepool total | 98,688 | 394,752 |
| AR or MDLM blocks, \(2(4d^2+3d(128))\) | 81,920 | 327,680 |
| Tied table \(257d\) and five gains \(5d\) | 16,768 | 67,072 |
| Each baseline total | 98,688 | 394,752 |

One packed FP32 copy leaves 129,536 B under the smaller L2 limit. A second, transposed copy brings the two to 789,504 B, over that limit. Treat the forward packed order as the master. Derive the transpose at update time. For controls and special rows copy a contiguous vector instead of padding a single row to 16 outputs.

* Global Tidepool arrays for master, transpose, reduced gradient, momentum and EMA use \(5(394,752)=1,973,760\) B. Store factors as consecutive full FP32 two-by-two blocks and six singleton floats, rounding the combined region up to 64 B. This takes \(\mathrm{align64}(4(1536\cdot4+6))=24,640\) B. Reserve the same bytes for inverse roots and \(\mathrm{align64}(4\cdot1414)=5,696\) B for squared radii. Total 2,028,736 B. Eight gradient replicas add 3,158,016 B. Baseline global master, transpose, gradient and Adam moments need 1,973,760 B. Stream the update in tiles using reusable scratch.
* Define \(F=64\cdot64\cdot4=16,384\) B. Save seven state banks, seven FP32 budget vectors, 13 \(F\) per encoder block (input, \(f,y\), both preactivations, \(g,v,h\) with width-128 fields counted twice), and \(C\). Per scan save 15 \(F\) for pre-\(x'\), \(x',q,\ell,p\), pre-\(m\), \(m\), both branch preactivations, \(g,v,h,y,d,r\). Save FP64 \(U_c,Y,L\) for both heads, \(2(2\cdot32\cdot64+32^2)8=81,920\) B. Recover \(\beta,\delta,B\) and norm factors from tape in the same order. Total tape per lane \(34F+1,792+6(15F+81,920)=2,524,928\) B. Eight tapes alone are 20,199,424 B. They exceed the conservative L3 limit.
* Provision each lane with that tape, one gradient replica, a 1 MiB reverse and temporary arena, and 64 KiB for aligned tags, geometric tables, masks, control scalars and input IDs. Use the same arena for the baselines. Per baseline block save input, first norm, Q/K/V, concatenated attention, first residual, second norm, gate/up/product, and two probability planes, totaling \(8F+6F+2F=16F\). Save final residual, final norm and 256 logits per site, another \(6F\). This \(38F\) tape fits. Reserve global arrays separately. Track measured high-water mark, stack and RSS including snapshots and corpus. No allocation inside scan or GEMM.
* Inference can reuse an independent region of \(16F\) per worker for live vector fields, plus 40,960 B for a single head's FP64 columns, solution and factor, 16,384 B panel and 65,536 B metadata arena. The loop plus this allocation is 451,072 B, inside 512 KiB. The entire model plus this allocation is 779,776 B. Shared weights plus eight such private regions are 3,474,944 B. Final codec output is tiled after the scan. Capacity permits a hot loop, while training activations and caching policy can still evict it.

Use hardware counters for cycles, instructions, LLC misses and available L2 events. Record unavailable counters explicitly. Compare 64 warm repetitions against cycling through 512 independent byte-identical copies of the scan weights, equal state inputs, checksum outputs and compare medians over seven trials. The copies span 33,816,576 B. Keep timing of copy creation outside the probe. A speed difference alone does not prove full residency. No promise of 100% physical cache hits.

### 7.2 Layout and kernels

Use a baseline-ISA main and separately targeted functions in the same binary. Build C++20, optimization level 3, OpenMP, no fast math, implicit FP contraction off. Explicit FMA intrinsics in the optimized kernels, identical explicit FMA ordering in the FP32 scalar oracle. Check OSXSAVE, AVX, FMA, AVX-512F and XCR0 bits 1,2,5,6,7, plus BW and F16C for the packed path. Refuse a timed AVX-512 result on fallback. No BLAS, GPU, training framework or autograd dependency.

1. Use 64 B aligned allocations with checked sizes, 64 B rounded strides and separate writer cache lines. Fields are separate arrays ordered [site][head][32], or [site][width/16][16]. FP64 solve storage is [head][32][64] with sites contiguous for RHS solves and [head][32][32] for the factor. Vectorize across eight RHS at a time. Gram reductions use fixed site order or a fixed eight-lane tree. Mirror the lower triangle exactly.
2. Pack \([O,K]\) FP32 weights as [O/32][K][2][16]. Byte offset of \((o,k)\) is \(4[((\lfloor o/32\rfloor K+k)32)+(o\bmod32)]\). The two output halves occupy adjacent lines. All dense widths divide by 32. For \(M=8\) rows retain 16 ZMM accumulators, load two output vectors per \(k\), broadcast the eight input scalars one at a time and FMA into each pair. Panels \(K=64,128\) cost 8,192 and 16,384 B. Use successive row tails 6, 2, 1 as needed. Never read a nonexistent 128-wide input on a 64-wide map.
3. Weight gradient is the same kernel with site reduction and two transposed views as needed. Tile transposes \(16\times16\). Reuse packed input panels and fuse \(G,V\) input traversal, bounded activations and product stores. Fuse tangent dot reductions, brake, norm and write in two passes. Save every required tape field before alias reuse. For attention tile 8 queries by 16 keys, use max subtraction over valid keys, store normalized probabilities and skip future tiles. Sum only real lanes. Include scalar exponential costs in timings.
4. One persistent OpenMP team, static scheduling of eight **logical** lanes. For 4, 6 and 8 threads pin distinct physical cores, no SMT, preserve ascending wave order within each lane. Each worker finishes a complete canvas forward and backward privately. At update barrier reduce gradient tiles over lanes 0 through 7 in that order, parallelize optimizer by parameter tiles with separate factor and commit barriers, then publish the new version. No atomics in numerical reductions. Flush denormal mode and rounding mode must match the oracle, gradual underflow and round-to-nearest ties-to-even. Record compiler, flags, CPU frequency, affinity, throttle events where available and elapsed steady-clock nanoseconds.
5. One executable exposes model selection, scalar-check, SIMD-check, data audit, train, evaluate, pack and replay modes. Write a versioned manifest with all dimensions, input and parameter hashes, PRNG counters, period and update, hyperparameters, flags, clock and cost ledgers. A resumable checkpoint includes all optimizer arrays and cursor. Evaluation snapshots need only the master plus metadata. No preload from a trained model.

### 7.3 Native post-training W4

Use unrotated symmetric round-to-nearest W4 G32 for every dense matrix, including the baseline's first 256 tied rows on **both** lookup and output. Preserve six vectors per arm in FP32 (controls, or five gains and the special input row). This matches bytes exactly and exposes a possible table sensitivity. Also report a diagnostic protecting the tied table with its larger byte count. Never silently swap that diagnostic into the primary comparison.

For each logical output row and consecutive 32 inputs, convert \(\max|w|/7\) to binary16 nearest-even and expand it to FP32 as \(s_g\). Zero group gives zero scale and zero codes. Reject overflow or a nonzero group's rounded-zero scale. Quantize \(\operatorname{clip}(\mathrm{roundEven}(w/s_g),-7,7)\). Reconstruct \(s_g q\). Use two's complement nibbles. Each tile of 32 outputs by 32 inputs has 64 B of scales then 16 rows of 32 packed bytes per input pair **packed contiguously two pairs per line**, giving 512 B of codes. Low nibble for \(k\), high for \(k+16\), \(0\le k<16\). Thus the tile is nine cache lines. Sign-extend by shifts in 32-bit lanes, expand half scales, multiply and decode to the same FP32 panel once for all \(M\) rows. The tied lookup indexes the same packs. No persistent expanded model. Compare against scalar expansion before scoring. Per arm payload
\[
 98,304(18/32)+384(4)=56,832\ {\rm B}.
\]
Report file headers separately. No H128, activation fitting, protected-layer search or calibration. T16 channel scales and group scales are different experiments. Wave 2B did not reproduce a uniform H128 reversal. As a separate ternary stress probe use per-row threshold \(0.7\,\mathrm{mean}|w|\), strict exceedance, sign times mean selected magnitude, zero if empty. Report occupancy, KL and loss without calling ternary viability proved.

## 8. Frozen experiment

### 8.1 Data staging, outside the training binary

Use `$HOME/hf-datasets/lpi239_fable_slice/` to avoid the earlier tmpfs quota. This plan does not stage any data. Source is [DSFFGFG456/fable-5-coding-and-debugging-traces at dd283de3f8b7ab5ecb2f4a26a22717f162d71557](https://huggingface.co/datasets/DSFFGFG456/fable-5-coding-and-debugging-traces/tree/dd283de3f8b7ab5ecb2f4a26a22717f162d71557). Record the publisher, card attribution including greghavens/moonshiner, [declared CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), source URL, revision, extraction changes and provenance review. The dossier's sample lacked teacher attestation. Label it as trace data of unverified teacher identity. Do not run commands in the data, claim independently verified debugging outcomes, or redistribute the raw slice.

1. Read the pinned manifest and active Parquet shards in numeric order. The dossier records 255 shards, 14,399,055 compressed bytes and 12,490 rows. Bound total compressed shard reads at that value, verify manifest sizes and any supplied hashes, and record actual SHA-256 for each. Ignore the large redundant JSONL. A separate staging reader may stream Parquet and discard it after conversion. The only training input is a bounded byte file and index.
2. Require valid UTF-8, legal role sequences, consistent tool IDs, a final assistant at target_message_index equal to n_messages minus one, and step indices within declared bounds. Group by source_trajectory_sha256, deduplicate identical steps, require all steps through assistant_steps, exact cumulative prefix agreement and consistent split metadata. Reject conflicting groups. Retain only the longest conversation per trajectory. Exclude system messages and reasoning fields. Screen for credentials, identifying paths, personal data, injected commands and unresolved provenance or third-party notices. Quarantine suspect records and log reason counts. Treat all text as inert.
3. Serialize remaining messages one per LF-terminated compact UTF-8 JSON object in order. Keys are role, content, tool_calls, tool_call_id, name. A call uses id, type, function, and function uses name, arguments. Preserve strings, missing fields as null, no whitespace outside strings, escape only quote, backslash and control bytes (use lowercase four-digit Unicode escapes for controls). No Unicode normalization. Each whole conversation is a record with u32 little-endian byte length and payload, maximum 2 MiB. Index exact payload hash, trajectory hash, offsets, role spans and split. Never present framing to a model.
4. Assign validation if the first eight hash bytes as unsigned big-endian integer modulo 10 give zero. All other trajectories are training. This is our grouped split of the exposed train collection. Record upstream split fields separately and publish a cross-tab. Sort each partition by trajectory hash. Deduplicate identical payloads globally, giving validation precedence. Greedily admit whole records that fit 800,000 validation and 7,200,000 training payload bytes respectively. Freeze both index hashes. Require 5,000,000 to 8,000,000 combined payload bytes, at least 500,000 validation bytes and 20 validation trajectories.
5. Within each assistant message take disjoint 64-byte windows starting at its first serialized byte, skip the remainder. Windows may split a UTF-8 code point because the alphabet is bytes. Deduplicate exact windows within each split and remove training windows matching any validation window. Also discard training windows with a contiguous 32-byte substring present in any eligible validation window. Verify zero intersections by exact byte comparison after hashing. Require at least 4,096 train and 512 validation windows after filtering. Log effective eligible bytes separately from total serialized bytes. This tests byte modeling on serialized assistant traces, including JSON syntax. It does not measure repository repair. Where UTF-8 validity is scored, splice predictions into the complete original message before checking.

Freeze the data manifest before fitting. An insufficient eligible slice or unresolved rights review leaves the trace comparison unscored. Synthetic fixtures can establish kernel parity only in that event.

### 8.2 Randomness, images and stream

Use separate std::mt19937_64 engines. For stream \(s\) and ordinal \(j\) seed each engine with \(2^{48}\mathrm{seed}+2^{40}s+j\), with \(j<2^{40}\). Use streams 1, 2, 3 for Tidepool, AR and MDLM initialization at ordinal zero, respectively. Draw logical rows in order before packing. Encoder order is \(A_1,A_2,A_3,A_4,G,V,D,a,b\), scan order \(U,G,V,D,a,b\). Baseline order is table then \(Q,K,V,O,G,\mathrm{up},D\) per block. Use stream 4 for text epoch shuffles, 5 for missing sets, 6 for train Gaussian draws, 7 for validation noise, 8 for image order, 9 for generation, 10 for validation sets, 11 for bootstrap draws. Use descending Fisher-Yates with rejection of the incomplete last range before modulo, uniforms \(((r\gg12)+0.5)2^{-52}\), and Box-Muller cosine then sine pairs in site and channel order. Archive panel indices and noise bytes for cross-compiler replay. Primary seed 23901. Seeds 23902 through 23905 are an explicitly separate replication budget. Never select the best seed or describe the one-seed POC as significant.

**Sprites.** On the \(16\times32\) pixel canvas enumerate integer centers \((a,b)\) with \(0\le a<32,0\le b<16\), widths \(w\in\{3,5,7,9\}\), and shape \(s=0,1,2,3\). Let \(u=\min(|x-a|,32-|x-a|)\), \(v=\min(|y-b|,16-|y-b|)\). Foreground tests respectively are
\[
 u+v\le w,\quad \max(u,2v)\le w,\quad
 |u+2v-w|\le1,\quad (u\le1\land v\le w)\lor(v\le1\land u\le w).
\]
These generate diamonds, rectangles, outlines and crosses. Sort by \((s,w,b,a)\), deduplicate exact bitmaps keeping the first. Assign validation when \((a+3b+5w+7s)\bmod 11=0\), otherwise train. Hash both bitmap lists. The pattern wraps at the image edge, the stencil does not. Use train and validation independently. A cheap visual null predicts the nearest observed patch by Manhattan grid distance, ties by smaller raster index. A second predicts all background.

**Waves.** Shuffle train windows and sprites independently without replacement per epoch, seeding with epoch as ordinal. Each wave uses seven text windows and one image, image lane number equal to wave index modulo eight. Cycle text corruption counts \(1,8,16,32,48,56,64\) once each per wave in text order. Alternate final suffix and uniform subset by parity of wave plus text rank. For images take 16 uniform missing patches on even waves, 32 on odd waves. Partial-noise lane is \((\lfloor\mathrm{wave}/8\rfloor+\mathrm{wave})\bmod8\). The mask and Gaussian ordinal is eight times wave plus lane. All arms see identical underlying canvases in the same order. AR uses its native full shifted objective, MDLM the hidden sites, Tidepool the denoising loss. Report sites presented, text bytes, supervised sites, revealed sites and partial-noise cases separately. Neither cost matching nor data matching equalizes these different objectives.

### 8.3 Wall, FLOP and exposure matching

The whole POC training allowance is **720 seconds**, six 10-second strips across the three models for warm-up and scaling combined, then 220 seconds per model. Use the strips as two 10-second trials per model, each covering 4, 6, 8 threads in equal thirds, reverse order on the second trial. Reinitialize all weights, optimizer state and counters. Choose the common thread count maximizing the minimum per-arm throughput normalized by that arm's best trial-mean throughput, ties to fewer threads. Timed arm order rotates in eleven rounds of 20 seconds per arm, starting Tidepool, AR, MDLM, then AR, MDLM, Tidepool, then MDLM, Tidepool, AR and repeating. Carry unused fractional time forward against cumulative deadlines. Time from batch selection through update, diagnostics and in-memory raw snapshot. Include all transpose packing, noise, codec, reductions, native baseline softmax and optimizer work. Exclude one-time preparation, correctness tests and held-out evaluation. Log these separately. Do not start another update if the mean of the last eight durations exceeds the remaining round allowance. Charge any overrun to subsequent rounds and discard an update crossing the final cap. No partial update credit. Measure with steady_clock and publish actual charged seconds and slack.

Keep per-update raw snapshots and counters in preallocated RAM, 3 GiB per arm maximum, no asynchronous disk contention. Retain every update until the limit. If reached, mark the comparison incomplete. All checkpoints in the primary comparison are selected by resource counters before reading any scores. Reconstruct EMA and radii offline from the saved initial rows and successive raw snapshots in FP32 update order for the diagnostic readout. Verify against the live terminal EMA and radii. For the initial duration estimate use the selected thread count's pilot mean, then the available history up to eight updates.

**Cost ledger.** Count a real add, subtract, multiply, divide or square root as one, FMA as two. Log exp, log, trig, half conversions, RNG draws, comparisons, loads and stores separately. This is an algorithmic arithmetic budget with a separate elapsed-time budget. Register one shape-based counter per implemented primitive, audit with instrumented scalar loops on a full update, and charge recomputation, masked physical lanes and padded work actually executed. No dummy FLOPs. Include noise arithmetic, encoder, codec logits/loss, all backward paths, optimizer, gradient reductions and clipping. Report mathematical useful FLOPs alongside charged FLOPs.

* Each dense forward costs \(2MKO\), each needed gradient GEMM the same. Tidepool's main linear forward per site costs \(2(81,920+6\cdot16,384)=360,448\) before controls, solves and codec. Each baseline block pair costs 163,840 linear FLOPs per site, plus \(2\cdot64\cdot256=32,768\) per scored output. Compute only necessary MDLM readout rows. Lookup is a memory operation.
* Per baseline layer with \(P_v\) visible query-key pairs the two attention products cost \(4dP_v\) forward, \(8dP_v\) backward, before scaling and softmax. \(P_v=2080\) causal or 4096 full. Log physical tile counts too.
* For pressure charge Section 3.2, including weighting, matrix shift and each Cholesky column with \(j\) prior terms and \(p-j\) entries costing \((p-j)(2j+1)\). Backward adds another pair of solves, \(2Np^2\) for \(ZY^\top\), \(2Np^2\) for \(\bar S U_c\), plus symmetry and scaling. Count the scalar and stencil operations from the exact executed loops. The optimizer ceiling is a sanity bound, never the charged count.

Publish three paired comparisons from the same trajectories, each with exactly equal trainable scalars and identical architecture-specific settings.

| Comparison | Selection rule |
|---|---|
| Equal wall | Last complete update at or below 220 seconds per arm. Each must use at least 99% of its allowance. |
| Equal compute under the same wall cap | Let \(F_*\) be the smallest terminal charged FLOP count. Take the latest snapshot in each arm with cumulative cost at most \(F_*\). Require each within 1% of \(F_*\). |
| Identical bytes | Take the minimum completed update count and score exactly that update in each arm. Verify ordered canvas IDs, bytes and corruption indices match. |

Also report the joint budget point under \((F_*,220\,\mathrm{s})\) with actual wall utilization, identical to the capped compute row. Exact equality of both consumed seconds and useful operations is generally impossible at different throughputs. No waiting, interpolation of losses, hidden padding work or copying the same score across mismatched cells. Missing tolerances invalidate the comparison. The equal-wall and equal-FLOP rows are co-primary. The byte row diagnoses sample efficiency. The shared clock profile can end mid-period, so record phase for every row.

## 9. Scoring and six preregistered kill gates

### 9.1 Correctness prerequisites

Before timing, require all of the following in the same binary. A failure invalidates the affected comparison, regardless of dashboard scores.

* Exhaust both codecs and all 16 nibble pairs per nibble axis. Verify all-zero observations, all-observed identity with loss bypass, single free site, constant fields, impulse and reversed direction, grid corners, zero proposed tangent, equal logits and stale-tag rejection. Replace every hidden target by unrelated data at \(t=1\) with the same noise. Demand byte-identical output logits. Verify no future leakage for the shifted AR and no mask output for the MDLM.
* For \(p=1,\ldots,8\) use deterministic integer columns \(U_{ri}=((r+1)(i+3)\bmod5)-2\), \(N=8\), weights one and \(\lambda=1\), plus zero and repeated columns. Compare Cholesky with independent FP64 pivoted elimination and the determinant recurrence \(B_0=I,\ e_j=\mathrm{tr}(S B_{j-1})/j,\ B_j=e_jI-SB_{j-1}\). Use \((\sum_{j=0}^{p-1}B_j)U_c/\sum_{j=0}^p e_j\), \(e_0=1\). Require relative Frobenius error using denominator \(\max(1,\|\mathrm{reference}\|_F)\) below \(10^{-8}\). Test the two production lambdas on 32-wide random, collinear and zero columns against elimination. Verify both Gram legs and scalar weight derivatives independently.
* FP64 central differences at \(h=10^{-5}\) and \(h/2\) on 16 fixed unit directions per parameter array and input for each arm. Check one-scan and six-scan losses, a head-only loss with variable \(\lambda,w\), asymmetric stencil transpose, all mask paths, both codecs, and tangent perturbations \(n(w\pm hP_w v)\). Require \(|d_{\rm FD}-d_{\rm adj}|\le 2\cdot10^{-7}+2\cdot10^{-5}\max(|d_{\rm FD}|,|d_{\rm adj}|)\) at the finer step. Use smooth fixtures away from zero chords. Check the declared zero convention separately. Verify optimizer radius, paired factor inverses and zero-gradient behavior on synthetic rows. No training through the early-exit latch.
* Compare optimized against scalar FP32 from identical parameters and tapes on \(M=1,2,3,6,7,8,9,63,64\), inner widths 64 and 128, alternating signs, zero groups, extreme nibbles and nonfinite rejection. Require expanded-versus-packed per-weight equality, logits max absolute difference below \(2\cdot10^{-4}\), each gradient array relative norm error below \(5\cdot10^{-4}\) with denominator \(\max(10^{-6},\|g_{\rm ref}\|)\). Require identical optimized output hashes and update hashes for 4, 6 and 8 threads under the same lane reduction. Check isolation when interleaving modalities. Log disassembly evidence of ZMM FMA in forward and gradient kernels.

### 9.2 Common panels and denominators

Select the first 512 eligible validation windows in round-robin trajectory order, hashes ascending, then byte offset within trajectory. Use streams 7 and 10 with distinct example ordinals \(10^6\cdot\mathrm{panel}+1024\cdot\mathrm{draw}+\mathrm{index}\), sequential panel IDs below. Keep the same realized noise across FP32, W4, adaptive, ablations and matched checkpoints. During all primary evaluations use terminal noise, raw parameters and six scans except where the adaptive sampler is explicitly tested.

1. **Conditional byte score.** For windows 0 through 127 expose the first 56 bytes. Score the final eight by the chain rule. At each step reveal only the preceding truths. MDLM masks the remaining suffix, Tidepool redraws terminal noise for the remaining suffix using draw index equal to the step, AR uses its shifted causal distribution. Score the first unseen byte only. Define \(B=-\sum\log_2 p(b_{\rm true})/1024\). Given the fixed external random tape independent of the targets, each step defines a normalized conditional, hence a valid conditional code length. This is conditional BPB for this protocol, not a bound-free estimate of the latent marginal log likelihood or bidirectional pseudo-perplexity. Also report a Laplace-smoothed training unigram BPB with one count per class.
2. **Denoising.** On all 512 windows hide 16 uniformly chosen sites, then repeat with 32 sites using a prefix of the same shuffled list. Report exact hidden-byte accuracy \(A_r\), hidden CE in bits, complete-window exact match and invalid UTF-8 rate at each count \(r\). Tidepool and MDLM reconstruct all holes in one invocation. AR fills left to right greedily with earlier predictions and clamped observations. Mark its missing right context explicitly. The common suffix score is the primary AR comparison.
3. **Live completion.** On windows 0 through 127 reveal 48 bytes, generate all 16. AR samples serially. MDLM samples the leftmost hole and recomputes until complete. Tidepool takes a single endpoint and samples the 16 external categorical laws independently conditional on that endpoint. Use temperature 1, inverse CDF ascending class order, final bin closed, shared uniform for each site. Report exact bytes, whole suffix hits, UTF-8 errors, distinct within-suffix byte bigrams summed over suffixes divided by \(128\cdot15\), and latency including every forward and codec. This tests factorized generation without treating its marginals as the true data joint.
4. **Halting.** Use the same 512 windows twice. Easy candidates hide a single uniformly chosen interior byte among sites 1 through 62. Hard candidates hide sites 16 through 47. These labels describe available context before any model runs. They are hypotheses about difficulty. Compare per-example full and adaptive outputs with identical initial banks. Log all \(D_k,R_k\), exit histogram, bound slack, flips between exits, changes from wrong to right and right to wrong, two-cycles and watchdog count. Diagnostic intermediate decodes run in a separate replay, never in the timed core.
5. **Image swap.** First 256 held-out bitmaps in frozen order, 16 uniformly random hidden patches per bitmap. Also run a deterministic central \(4\times4\) patch hole for stress reporting. Score only missing pixels and missing patches, plus exact full images. For each patch, unpack its eight pixels using the same convention for every arm. Foreground IoU uses pooled intersection divided by pooled union. Empty union makes this panel invalid. Verify the unmodified weight hash before text, between text and images, and after replaying text.

### 9.3 Decision table

Pass only if every clause holds. Evaluate gates 2 through 6 at **both** co-primary checkpoints, deduplicating identical snapshots. Gate 1 covers the complete timed runs. Publish the byte-matched scores for all six. Any missing measurement means no pass. All thresholds below are proposed engineering cutoffs, not prior results. Report every seed individually and uncertainty by resampling validation trajectories as whole groups for 1,000 paired bootstrap draws. Never average away a failed seed.

**G1. Training productivity.** Count exactly \(64\cdot8\sum b_t\) input sites divided by charged training seconds, with no scan multiplier. Require Tidepool at least **2,000 sites/s**, at least **20% of the faster baseline**, at least one complete period, optimizer ratio below 0.15, and successful wall and compute matching. Report text-only bytes/s, supervised bytes/s, cycles/site, arithmetic intensity from measured bytes where available, rate at 4, 6 and 8 threads, model and process RSS. A throughput pass permits slower training. A speedup claim requires a measured ratio above one.

**G2. Predictive quality.** Require \(B_{\rm Tide}\le\min(B_{\rm AR},B_{\rm MDLM})+0.25\) bits/byte and at least 0.10 bits/byte better than the training unigram. At each of 16 and 32 holes require \(A_{\rm Tide}\ge\max(A_{\rm AR},A_{\rm MDLM})-0.03\) and \(A_{\rm Tide}\ge0.20\). Require live distinct-2 at least 90% of the smaller baseline value, no missing output slots and invalid UTF-8 rate at most 0.02 above the worse baseline. All differences in rates are absolute fractions. Report losses on supplied ground truth only. Self-scored confidence cannot rescue a failure.

**G3. Outliers.** On both denoising panels at initialization and at each scored checkpoint, at every encoder block, shared invocation and baseline block collect the exact down-projection input \(h\) or SwiGLU product over all sites. Use Section 3.5's two ratios with even median the average of the two central RMS values. Log maximum over blocks and scans, top 1% channel energy share rounded up to a full channel, and the same ratios after subtracting each channel's panel mean. A zero denominator is a failure for Tidepool and reported as infinite for controls. Require both raw Tidepool maxima **strictly below 20**, raw max-to-median at most the smaller baseline value plus 1, and centered max-to-median below 20. Record raw input extrema and row-shell violations during every training update. Any violation of the analytical raw bound beyond \(10^{-4}\) fails. The centered comparison prevents a constant positive offset from passing alone.

**G4. Native W4 robustness.** On the conditional score panel compute \(K=\mathrm{mean}\sum_b p_{\rm FP}(b)\log[p_{\rm FP}(b)/p_{\rm W4}(b)]\) in nats with the same forced history and noise. Compute \(\Delta=\max(0,B_{\rm W4}-B_{\rm FP})\) in bits. Require \(K_{\rm Tide}\le0.030\) and \(K_{\rm Tide}\le\min(K_{\rm AR},K_{\rm MDLM})+0.003\). Require \(\Delta_{\rm Tide}\le0.05\) and \(\Delta_{\rm Tide}\le\min(\Delta_{\rm AR},\Delta_{\rm MDLM})+0.01\). At each hole count permit at most 0.01 accuracy loss versus own FP32. Require live distinct-2 at least 95% of own FP32 and live byte accuracy loss at most 0.02. Require exact payload equality and zero unresolved slots. Report packed latency and expanded parity. These are noninferiority margins. Claim superiority only on strict paired wins. Ternary results are exploratory.

**G5. Adaptive relaminarization.** Let \(k_e,k_h\) be panel means of executed depth. Require at least 25% of easy windows exiting at 2, \(k_e\le3.6,\ k_h-k_e\ge0.5\), and \(1-(k_e+k_h)/12\ge0.25\). Require no endpoint bound violations, at most 0.01 hidden accuracy loss and at most 0.05 bits/hidden byte CE increase versus six scans **on each panel**. Require at least 1.10 times realized pooled throughput versus full depth including controller, solves, codec and load imbalance. Use seven alternating paired repetitions after one warm-up, median elapsed seconds over the complete panels. For an equal-work null, permute the recorded exit depths across all 1,024 examples by reversing their order (easy first, then hard), run to those fixed depths ignoring latches, and verify the same total number of scans and same dense/solve FLOPs. Compare mean per-example hidden CE. Require adaptive CE at least 0.005 bits lower than that null. Also publish fixed depths 2 through 6. Discounting work for frozen sites within a live solve is forbidden.

**G6. Modality swap.** Require zero clean round-trip errors, zero observed-site changes and bitwise identical text logits after text, image, text replay with identical noise, weights and tags reset. At 16 random missing patches require pooled foreground IoU at least 0.50, hidden pixel accuracy at least 0.80 and at least 0.02 higher than the better of the two visual nulls. Require exact missing-patch accuracy within 0.05 of the better learned baseline or higher. Report central-hole metrics separately. No adapter fitting, modality-specific checkpoint, enlarged scan count or validation-time temperature tuning. This tests mixed training with a codec swap, not zero-shot vision.

### 9.4 Required diagnostic interventions

Before the first update preserve an initialization snapshot. After checkpoint selection repeat the W4 and ternary probes on that snapshot to distinguish numerical tolerance at initialization from learned robustness. Compare per-row peak/RMS and W4 relative Frobenius error at initialization and both co-primary checkpoints. A nearly uniform initial predictor can have small KL without useful accuracy.

On the first 64 validation windows of panel 2 at 16 holes, hold parameters fixed. Measure changes to hidden CE, accuracy and wall time with \(\lambda=0\), with all rotations set to identity, with \(\ell=x'\), and with \(p\) replaced by the complementary field \(R^\top(U_c-Y)\) per head, one change at a time. Run Section 3.3's four corners on scan 6. For the clean replay replace hidden noise by true codes, keeping all control metadata fixed. Repeat with early exits disabled for every perturbation. Report mean, shell and raw weights separately. These are dependence checks. A trained ablation is required before attributing an improvement causally to a component.

## 10. Five attacks for Round 2

1. **Pressure can erase the evidence.** Construct opposite-sign or phase-aliased contexts with equal rotated second moments and identical local neighborhoods at the query. Quantify whether the trained model distinguishes their targets. A pressure-off win or a complementary-field win challenges even the chosen branch of the solve.
2. **The controller can manufacture stillness.** Find a wrong output where the tangent is near zero early, eliminating future correction. Try the reversed-depth null, a sharp change of direction after a short step, and the FP32 rounding boundary. The certificate can be true while predictive quality collapses.
3. **The activation floor can hide low rank.** Make every gate nearly constant, concentrate variation in one channel, or align many unit rows. Attack centered RMS, gradient concentration, code separation and W4 loss. Reject any implication from bounded activations to quantization robustness. Probe whether quantizing the baseline tied table drives the entire apparent advantage.
4. **The comparison can reward leakage or a weak baseline.** Attack cumulative-prefix duplication, repeated JSON scaffolding, partial-noise contamination of scoring, factorized suffix errors and predictable sprite backgrounds. Re-score content-only windows, inspect trajectory concentration, and compare against the trained unigram, nearest-patch null and serial MDLM. Do not infer a coding ability from byte accuracy.
5. **The memory and FLOP model can fail on silicon.** Challenge Gram/solve latency, AVX-512 downclock, transpose traffic, optimizer reductions, eight tapes, deadline slack and small-batch occupancy. Verify disassembly, worker pinning, per-primitive counts and measured cache behavior. If the equal-FLOP checkpoint lacks enough updates or equal-time quality fails, retain the negative result.

## 11. Primary reading and transfer boundaries

* [LPI-239 primitives dossier](REPORT_W21_LPI239_PRIMITIVES_DOSSIER.md), sections A through F and the obstruction checklist. The design uses the Schur operator, rotary transport, synchronous transaction, separate Gate and Value paths and a finite endpoint envelope. It does not inherit prior field or neural speedups.
* [LPI-240 source and dataset dossier](REPORT_W21_LPI240_PORTALS_AND_FABLE_DATASET.md), sections 2 through 5. The paired block factors approximate two-sided Shampoo. The dataset pin, cumulative-prefix issue and attestation caveat govern staging.
* [Deep DSX and HUSTVL report](REPORT_W21_SAVANT_DEEP_DSX_HUSTVL.md), sections 1 and 2. Use independent scalar parity, native tiled decode and invariant observations. The binary image codec replaces a pretrained vision stack for this experiment.
* [Holosphere and dLLM convergence peel](SOP27_WHY_PEEL_W21_HOLOSPHERE_DLLM_CONVERGENCE.md). Preserve the RMS Jacobian, chord identity, suffix convention, projection order and distinction between marginals and a joint law. No inference logit smoothing across changing contexts.
* [Wave 2B BD3-LM report](REPORT_W21_WAVE2B_QWEN3_BD3LM.md), the specified fallback for the absent H128 and masks peel. Use the original spike denominator, explicit unresolved-slot accounting and direct unrotated W4 control. Layerwise energy concentration did not identify the most KL-sensitive layer.
