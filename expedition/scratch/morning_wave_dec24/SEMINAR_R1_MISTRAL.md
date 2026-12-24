# Round 1 Position Paper - Seat 3

**Orthogonal / contrarian theorist: statistical physics, information geometry, and silicon**

## Thesis

The Transformer was not late because its equations were difficult. It was late because sequence modeling was organized around the wrong default: a sequence must be consumed by iterated updates of a fixed-size state. Hardware made that default look natural; benchmarks and software made it sticky. The next equivalent leap will probably not be a better attention variant. It will change one of the primitives we currently treat as immobile: the state, the dependency graph, the learning rule, or the representation of computation itself.

No search protocol can guarantee that we are not missing another leap. We can, however, stop mistaking movement inside the Transformer basin for a search of architecture space.

## 1. Why humans took so long

The mathematical ingredients were available early. Content addressing, softmax normalization, bilinear forms, residual connections, and layer normalization do not require 2017 mathematics. Bahdanau-style attention in 2014 already contained the essential content-addressed lookup; self-attention and fast-weight models had related antecedents. A compact operator

\[
Q=XW_Q,\quad K=XW_K,\quad V=XW_V,\quad
Y=\operatorname{softmax}\left(\frac{QK^T}{\sqrt d}\right)V
\]

could have been written and tested in 1995. Tensor cores were therefore not a mathematical prerequisite. They were an economic accelerator for an operator whose dense matrix multiplications map well onto GPUs.

The genuine hardware constraint was the cost of the all-pairs interaction. For sequence length \(N\) and width \(d\), attention uses \(O(N^2d)\) arithmetic and, if scores are materialized, \(O(N^2)\) score storage and traffic, in addition to \(O(Nd)\) activations. A recurrence uses \(O(Nd^2)\) arithmetic for a dense transition but has \(N\) serial dependency steps. Before large GPUs, distributed training, and substantial datasets, the all-pairs operator was often unattractive at the sizes people could actually train. This is a real hardware/data bottleneck for *scale*, not a proof that the concept was impossible earlier. With square tiles of side \(b\), tiled attention avoids materializing scores; loading Q/K/V tiles costs \(O(N^2d/b)\) HBM traffic (plus \(O(Nd)\)), rather than explicitly writing and reading an \(N\times N\) score matrix. Arithmetic remains \(O(N^2d)\), and arithmetic intensity grows with tile size until SRAM capacity is exhausted; the traffic win therefore depends on using tiles large enough to amortize loads. This is a memory-hierarchy optimization, not a change in the operator's asymptotic FLOPs.

The intellectual bottleneck was more specific. Recurrence was treated as the definition of sequence modeling, while attention was treated as an alignment accessory for machine translation. The field optimized \(h_t=f(h_{t-1},x_t)\), not the dependency graph. In addition, raw attention is not a complete training recipe: residuals, normalization, positional information, feed-forward mixing, initialization, and stable large-batch optimization had to be assembled and validated together. Sociologically, there was little reward for replacing a working recurrent stack with an apparently expensive global router. Framework abstractions, published benchmarks, and career incentives all rewarded local improvements to the existing stack.

Thus the honest division is: **small-scale attention was an intellectual blind spot; large-scale Transformer dominance was also a hardware, data, and systems phenomenon.**

## 2. The hidden default, peeled recursively

The surface answer is "we used recurrence instead of attention." That is T1 vocabulary relabeling unless we identify the assumption that made recurrence seem necessary. The SOP-27 peel is:

1. **Why recurrence?** Because time was modeled as a dynamical system: the past must be compressed into \(h_t\), then advanced by \(h_{t+1}=f_\theta(h_t,x_{t+1})\).
2. **Why a fixed-size compressed state?** Because a finite-dimensional Markov sufficient statistic appeared to be the only scalable way to avoid storing the whole past. This confuses a sufficient statistic for a chosen model class with a necessary representation for prediction.
3. **Why was the alternative invisible?** Because global interactions were assigned to alignment or graphical-model inference, while sequence backbones were assigned to local recurrent transitions. The two literatures shared equations but not an operator-level design space.
4. **Why did the default survive optimization?** Backpropagation through recurrence differentiates through a product of Jacobians,
   \[
   \frac{\partial h_N}{\partial h_t}=\prod_{k=t}^{N-1}J_k,\qquad J_k=\frac{\partial h_{k+1}}{\partial h_k},
   \]
   so \(\|\prod J_k\|\leq\prod\|J_k\|\) can decay or grow exponentially with path length. Attention instead creates direct content-dependent paths, at the price of quadratic pairwise work.

The bedrock is a three-way constraint among **dependency depth, state size, and data movement**. Attention is not magic: it exchanges serial depth and fixed-state compression for parallel pairwise data movement. Saying "attention is all you need" is T2 tautology; saying "scale will eventually fix it" is T3; invoking the brain without an operator is T4. The useful question is which problem class changes the optimal point on that trade-off.

## 3. A falsifiable escape protocol from the Transformer basin

We cannot structurally guarantee completeness of a search over unknown mathematics. We can require every candidate to expose the assumptions that ordinary benchmark comparisons hide.

**Operator audit.** Before training, each proposal must specify: (a) its exact state \(S(N)\); (b) dependency depth \(D(N)\); (c) arithmetic \(C(N)\); (d) HBM traffic \(B(N)\), not merely FLOPs; (e) its invariance or gauge group; and (f) a variational principle, conservation law, or explicit absence of one. A proposal that cannot state these is not yet an architecture candidate.

**Orthogonal search.** At least one axis must change per candidate: discrete program state versus dense activations, event-driven versus synchronous time, local energy minimization versus global feed-forward inference, or non-Euclidean transport versus a shared residual coordinate system. Adding another attention head, positional encoding, or quantization scheme does not count.

**Adversarial, preregistered tests.** Use hidden generators for sparse event streams, program length extrapolation, locally rotated observations, and nonstationary dynamics. Fix kill gates before seeing results. Compare against a strong small Transformer and a simple recurrent baseline at equal wall-clock and memory on the same GPU, with parameter count and data reported separately. Publish negative results.

**Lottery controls.** A result that wins only after adding attention is attention research. A result that wins only at one sequence length is a hardware-lottery result until its measured scaling exponent is confirmed at two larger sizes. A result that wins only on a public benchmark is a benchmark-lottery result until tested on a held-out generator. This protocol cannot prove that no leap is missing; it makes the most convenient forms of self-deception expensive.

## 4. Four candidate primitives and their kill gates

All four experiments use at most one million trainable parameters, fit in 8 GiB of RTX 3080 memory, and have a total data-generation plus training budget below one hour. **SOP-28 orthogonality:** B (program synthesis/MDL), C (reversible event-driven computation), and D (sheaf/gauge transport) are outside standard attention, tokenization, and quantization research; A imports energy-based inference rather than another attention block.

### A. Local free-energy inference with implicit learning

**Hidden default broken:** inference must be a fixed feed-forward pass, and learning must backpropagate through that pass; context must be mixed by global attention.

**Stage-B operator.** Let \(s_0=x\), and let \(f_\ell\) be local predictors on a graph. Define

\[
E_\theta(x,s)=\sum_{\ell=1}^{L}\frac{\|s_{\ell-1}-f_\ell(s_\ell;\theta_\ell)\|_2^2}{2\sigma_\ell^2}
+\lambda\sum_{\ell=1}^{L}\|s_\ell\|_2^2 .
\]

Inference is \(\dot s=-\eta\nabla_sE_\theta\), stopped at \(\|\nabla_sE\|_2\leq\epsilon\), followed by a readout from \(s^*\). Along continuous dynamics,

\[
\dot E=\nabla_sE^T\dot s=-\eta\|\nabla_sE\|_2^2\leq0,
\]

so \(E\) is a Lyapunov function. At a fixed point with invertible \(H_{ss}\), implicit differentiation gives

\[
\frac{\partial s^*}{\partial\theta}=-H_{ss}^{-1}H_{s\theta},\qquad H_{ss}=\nabla^2_{ss}E,
\]

rather than storing a conventional layer-by-layer activation graph. For a sparse graph with \(|E_g|\) edges, one iteration costs \(O(|E_g|d)\); \(T_{\rm fp}\) iterations cost \(O(T_{\rm fp}|E_g|d)\), with state \(O(|V|d)\). Tied local nodes give permutation symmetry; there is no intrinsic \(N^2\) score matrix.

**Silicon physics.** Local errors and sparse updates can remain in SRAM and avoid global score traffic. The catch is iteration latency and synchronization: for a positive-definite Hessian with condition number \(\kappa\), conjugate-gradient convergence scales as \(O(\sqrt\kappa\log(1/\epsilon))\), while poorly conditioned gradient dynamics can be much slower. It wins only if \(T_{\rm fp}|E_g|d\) and its memory traffic beat the dense alternative, not because "energy" sounds physical.

**Stage-1 falsification.** Generate 30,000 length-32 sequences on a 64-site lattice from advection-diffusion with sparse shocks. Train a parameter-matched (within 10%) local energy model and Transformer for 20 minutes each on one RTX 3080; test on unseen shock amplitudes. **Kill** unless the energy model gets at least 15% lower held-out MSE at no more than baseline wall time, with at least 95% of cases converging in eight iterations or fewer.

### B. Program-induction and algebraic compression

**Hidden default broken:** behavior must reside in dense weights and token-level activations; explicit reusable discrete structure is not a scalable latent variable.

**Stage-B operator.** Let \(\mathcal P_K\) be a typed register machine with at most \(K\) instructions. Program \(p\) has state \(z_t\), transition \(z_{t+1}=U_p(z_t,x_t)\), and smoothed next-byte distribution \(q_p\). For a causal online posterior, define \(L_{p,t}=-\sum_{u=1}^{t-1}\log q_p(x_{u+1}\mid z_u)\), code length \(\ell(p)\), and

\[
 w_{p,t}=\frac{2^{-\ell(p)}e^{-\lambda L_{p,t}}}{\sum_{r\in\mathcal P_K}2^{-\ell(r)}e^{-\lambda L_{r,t}}},\qquad
 \hat P_t(x_{t+1})=\sum_p w_{p,t}q_p(x_{t+1}\mid z_t).
\]

The batch objective minimizes the MDL functional \(\ell(p)+\lambda L_{p,N}\); the online weights use only the past. Semantic-preserving rewrites should be quotiented out; for a universal machine, code lengths change only by an additive constant under change of universal machine. A beam of \(B\) programs costs \(O(BNC_{\max})\) time and \(O(BS_{\max})\) state, rather than attention's \(O(N^2d)\).

**Silicon physics.** Interpreting arbitrary programs on a GPU is branchy and memory-bound, so the naive version should lose. The potential win is compilation and caching: repeated program fragments become a small set of dense kernels, while runtime state shrinks from activations for every token to registers for a few programs. If compilation cannot amortize interpretation, this is not a hardware leap.

**Stage-1 falsification.** Use 20,000 byte sequences of length 64 from 12 hidden program families (nested copy, affine recurrence, stack, and loop constructs), with tests at lengths 256 and 1,024. Run beam \(B=64\), \(K=8\), and a byte Transformer for 30 minutes total on the RTX 3080. **Kill the modeling claim** unless exact next-byte accuracy at four times training length is at least 90% and program-plus-residual description length is at least twice as short as the baseline under identical codelength accounting; **kill the hardware claim** if compiled end-to-end latency exceeds twice the baseline.

### C. Reversible, event-driven state updates

**Hidden default broken:** state must be updated synchronously and densely, and sparsity is only a property of weights rather than a schedule of computation.

**Stage-B operator.** Partition state \(s=(a,b)\). For event \(e\), use the additive coupling

\[
R_e(a,b)=(a,\ b+F_e(a)),\qquad R_e^{-1}(a,b)=(a,\ b-F_e(a)).
\]

Its Jacobian has determinant one, so the update is exactly volume preserving before floating-point rounding. A stream applies \(s^{(i+1)}=R_{e_i}(s^{(i)})\) only when an event arrives; readout is \(y_t=W_os^{(i)}\). If an event touches \(k\) local coordinates, \(E\) events cost \(O(Ek)\), with \(O(d)\) state and an event queue, instead of \(O(Nd^2)\) dense recurrent work.

**Silicon physics.** Random sparse updates are often slower than dense tensor cores because indices and scattered memory traffic dominate. Coalescing events into tiles is essential. Reversibility also does not automatically reduce joules on an RTX 3080: Landauer's \(k_BT\ln2\) bound concerns erasure, while real energy is dominated by data movement and imperfect hardware. The claim must therefore be measured, not asserted.

**Stage-1 falsification.** On a synthetic sparse nonlinear stream with \(N=4096\), \(d=256\), and 1% active coordinates per step, train the event operator, a GRU, and a small Transformer for 15 minutes each (45 minutes total). **Kill** unless the event operator gives at least a 5x end-to-end speedup at no more than 1.1x held-out MSE and a forward/inverse round-trip error below \(10^{-6}\). Otherwise it is a sparse-kernel optimization, not a new computing primitive.

### D. Sheaf-consistent transport instead of a shared residual space

**Hidden default broken:** every token and layer can be represented in one globally aligned Euclidean coordinate system, so aggregation is ordinary weighted averaging.

**Stage-B operator.** On graph \(G=(V,E_g)\), let each node have \(s_i\in\mathbb R^d\), observation \(x_i=H_is_i+\epsilon_i\), and restriction maps \(\rho_{ij}:V_i\to V_{ij}\). Define the inconsistency operator \((\Delta s)_{ij}=\rho_{ij}s_i-\rho_{ji}s_j\) and

\[
\mathcal E(s)=\sum_i\|x_i-H_is_i\|_2^2+\lambda\|\Delta s\|_2^2+\mu\|s\|_2^2.
\]

The bare inference operator is

\[
s^*=(H^TH+\lambda\Delta^T\Delta+\mu I)^{-1}H^Tx,
\]

computed by sparse conjugate gradients, not by materializing the inverse. One iteration costs \(O((|V|+|E_g|)d)\) for local sparse maps. Under orthogonal local gauge changes \(s_i\mapsto G_is_i\), \(H_i\mapsto H_iG_i^{-1}\), and \(\rho_{ij}\mapsto G_{ij}\rho_{ij}G_i^{-1}\), the energy is invariant. Curvature is measured by inconsistency around cycles, not by a softmax weight.

**Silicon physics.** Sparse graph solves have irregular access and global synchronization costs; dense \(d\times d\) restriction maps can easily cost more than attention. The candidate wins only when the graph is sparse and the data genuinely contain incompatible local frames, allowing a small global section to replace a large context activation cache.

**Stage-1 falsification.** Build a 64-node sensor graph observing a latent field through random local rotations and permutations; learn maps with at most one million parameters and test on unseen gauge transformations. Give the sheaf solver and Transformer 20 minutes each. **Kill** unless sheaf inference reduces out-of-gauge MSE by at least 20% while using at most 1.5x baseline memory traffic and at most ten CG iterations per case.

## 5. The lab's most likely blind spot

The most likely wrong assumption is that **next-token cross-entropy/BPB is a sufficient scalar proxy for the capability we want to scale**. Cross-entropy averages \(-\log q_\theta(x_t\mid x_{<t})\) over a data distribution. It does not measure dependency depth, runtime state, intervention response, algorithmic length generalization, or joules per useful bit. A model can memorize frequent continuations and improve BPB while remaining unable to recombine structure outside the training distribution.

Static weights, static tokenization, and static quantization are consequently easy objects to optimize while the more important variable - what computation happens per runtime state and per byte moved - remains fixed. BPB should be a constraint and diagnostic, not the sole objective. Report at least \(({\rm BPB},D(N),S(N),B_{\rm HBM}(N),{\rm wall\ time},{\rm OOD\ generalization})\) together.

The uncomfortable implication is that a genuine next leap may initially look worse on current benchmarks. If every orthogonal candidate must immediately beat Transformer BPB under Transformer-shaped serving assumptions, our evaluation protocol guarantees that we will reject the leap before we understand it.
