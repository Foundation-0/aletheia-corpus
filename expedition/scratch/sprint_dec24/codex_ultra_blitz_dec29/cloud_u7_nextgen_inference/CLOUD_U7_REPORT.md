# CLOUD-U7 — A contractive quaternion observer with an exact graph and algebraic co-processor

**Research report · Formal results · Executed reference implementation**

**Cloud verdict — R4 3/3 PASS** under the verification protocol specified below.

The strongest architectural result is that a calibrated quaternion observer admits an associative parallel scan that jointly propagates its estimated state and uncertainty. An exact discrete co-processor can supply the observation frame dynamically, allowing symbolic and relational computation to participate directly in signal recovery.

I implemented this architecture and executed it on three independent synthetic streams. All 1,536 permutation prefixes, 1,536 dynamic graph distance queries, 1,536 reachability queries, and 1,536 additional dynamic min-plus tree updates passed their respective checks.

Several of the requested universal separation claims require corrections. In particular, proving that the \(S_5\) word problem lies outside \(\mathrm{TC}^0\) would resolve an open circuit-complexity problem. Carry arithmetic already belongs to much weaker circuit classes. The report gives the strongest defensible replacements, including unconditional lower bounds for specified recurrent architectures.

---

# 0. Evidence and scope

## 0.1 Evidence convention

I could not locate a project-specific definition of Law 4 or R4 in the available materials. I therefore use the following explicit local conventions.

| Tag | Meaning |
|---|---|
| **N0** | Established mathematical machinery, an elementary consequence, or a result proved here under explicit assumptions |
| **N1** | Architectural synthesis, proposed implementation, or new experimental result in this report |
| **INPUT** | Empirical result supplied by the PI, accepted as an input without independent reproduction |
| **CONDITIONAL** | Result requiring a stated unresolved complexity assumption |

These tags make no claim of historical priority.

The R4 protocol requires three independent seeded trials, with every trial passing the complete positive tests, independent reference comparisons, matched negative controls, numerical tolerances, and growth checks. Any failed check raises an exception. The verifier also checks both source files for Python assertion statements.

## 0.2 Supplied empirical foundation

The following results are **INPUT**, dated 29 December 2026 in the supplied lab record.

| Experiment | Supplied result | Architectural implication |
|---|---|---|
| Door 8B | \(576/576\) exact \(S_4\) compositions at lengths 256 and 1024, \(8.09\)–\(8.32\times\) attention speed, Gram drift below \(10^{-6}\) | Preserve noncommuting associative transitions |
| Door 23, KG-5 | Three-seed improvement of \(0.051\)–\(0.074\) bpb, 75–82 additional steps, zero birth shock | Support function-preserving capacity growth |
| Door 23, SOP-25 | Pure unitary model lost approximately \(0.40\) bpb against DiagLinearSSM | Introduce selective contraction |
| Door 16 | Rigid Fano incidence lost to random sparse relational structure | Use dynamically routed topology |

I did not reproduce the WikiText-2 or RTX 3080 experiments. The cloud experiments below are fresh synthetic tests with different tasks.

## 0.3 Correction to the requested theorem portfolio

| Requested claim | Defensible result |
|---|---|
| Unconditional \(S_5\notin\mathrm{TC}^0\) | Conditional separation, unconditional restricted recurrent lower bound |
| General dynamic graph shortest paths in linear time | Linear work at fixed graph size, near-linear work for bounded-width layered graphs, explicit general-graph cost |
| Carry arithmetic outside diagonal SSMs | False for scalar affine recurrences |
| Quaternion heads strictly contain arbitrary diagonal transitions at identical state size | False for unrestricted independent diagonal coefficients |
| Kalman gain universally beats softmax | False, calibrated attention can reproduce the filter |
| Every newborn parameter receives nonzero gradients | Requires a nondegeneracy condition |
| Exact recovery under arbitrary noise | Impossible without identifiability and additional assumptions |

These corrections determine the precise architecture developed below.

---

# 1. The tri-component architecture

## 1.1 Computational contract

**N1 — proposed architecture**

At sequence position \(t\), the input contains an observation \(y_t\), structured or inferred event information \(e_t\), and optional reliability metadata \(r_t\).

The architecture maintains three kinds of state.

\[
\begin{aligned}
o_t&=\text{observer state and uncertainty},\\
h_t&=\text{contractive quaternion sequence state},\\
G_t&=\text{exact discrete graph and symbolic state}.
\end{aligned}
\]

The computation is organized as follows.

```text
Input tokens, measurements, reliability metadata
                       |
           Typed tokenizer / router
                       |
          +------------+-------------+
          |                          |
     Exact events             Statistical features
          |                          |
  Permutation / graph / KV           |
  arithmetic co-processor            |
          |                          |
    Exact result + certificate ------+
                       |
            Channel identification
                       |
        Calibrated quaternion observer
                       |
       Contractive quaternion backbone
                       |
         Optional attention / fusion
                       |
       Prediction + uncertainty + pointer
```

The exact lane can operate independently when its inputs are already typed, or consume proposed operations from a learned router.

A production output could be

\[
\ell_t=W_hh_t+W_oo_t+W_g\phi(G_t)+W_aA_t,
\]

where \(A_t\) is an optional attention residual.

Exact answers can also bypass the probabilistic decoder through a typed output interface. This is necessary when exactness must survive subsequent neural computation.

The reference implementation deliberately couples the lanes. Each observation is encoded in a frame determined by the current permutation product and shortest-path answer. Incorrect discrete execution therefore corrupts signal recovery.

---

## 1.2 Contractive conformal quaternion algebra

**N0 — algebraic result**

Write \(\mathbb H\) for the quaternions and use scalar-first coordinates.

Define the contraction monoid

\[
\mathcal C=
\{\alpha u:0<\alpha\leq1,\quad u\in\mathbb H,\quad |u|=1\}.
\]

I use \(\mathrm{CSp}(1)_{\leq1}\) in the PI's stipulated sense for this monoid.

For \(a_t\in\mathcal C\) and \(b_t\in\mathbb H\), define

\[
h_t=a_t\otimes h_{t-1}+b_t.
\]

Quaternion multiplication is associative and norm-multiplicative.

An implementation can use

\[
u_t=\frac{\widetilde u_t}{\|\widetilde u_t\|},
\qquad
\alpha_t=\exp[-\operatorname{softplus}(s_t)\Delta_t],
\]

with an explicit unitary mode when \(\alpha_t=1\) is desired.

The normalization requires a nonzero vector or an explicit identity fallback.

### Theorem 1 — Associative affine quaternion scan

For two transitions, define chronological composition by

\[
(a_2,b_2)\circ(a_1,b_1)
=
(a_2a_1,\ a_2b_1+b_2).
\]

This operation is associative, has identity \((1,0)\), and preserves membership of the multiplicative coefficient in \(\mathcal C\).

**Proof.**

Expanding either parenthesization of three transitions gives

\[
(a_3a_2a_1,\ a_3a_2b_1+a_3b_2+b_3).
\]

The quaternion norm satisfies

\[
|a_2a_1|=|a_2||a_1|\in(0,1].
\]

The identity follows by substitution. \(\square\)

A work-efficient parallel prefix scan therefore evaluates all \(L\) states using

\[
W(L)=O(L),\qquad D(L)=O(\log L)
\]

for a fixed number of heads and fixed-dimensional transitions.

A simpler doubling scan uses \(O(L\log L)\) work.

One neural architecture layer can invoke this operation. Its internal parallel arithmetic depth remains logarithmic.

### Theorem 2 — Exact selective-forgetting law

For two trajectories with identical inputs and different initial states,

\[
\|h_t-\widetilde h_t\|
=
\left(\prod_{j=1}^{t}\alpha_j\right)
\|h_0-\widetilde h_0\|.
\]

**Proof.**

The difference recurrence is

\[
h_t-\widetilde h_t
=a_t(h_{t-1}-\widetilde h_{t-1}).
\]

Apply norm multiplicativity recursively. \(\square\)

If \(\alpha_j\leq\bar\alpha<1\), then

\[
\|h_t-\widetilde h_t\|
\leq\bar\alpha^t\|h_0-\widetilde h_0\|.
\]

This provides a direct mathematical mechanism for selective forgetting.

The contribution from a particular historical injection is

\[
h_t=\left(\prod_{j=t}^{1}a_j\right)h_0+
\sum_{i=1}^{t}
\left(\prod_{j=t}^{i+1}a_j\right)b_i.
\]

The order of the quaternion products matters.

### Exactly which diagonal models are contained?

A unit quaternion acts on \(\mathbb R^4\) through an orthogonal matrix \(L(u)\). Consequently,

\[
L(\alpha u)^\top L(\alpha u)=\alpha^2I_4.
\]

Every singular value is identical.

The diagonal transition

\[
D=\operatorname{diag}(0.1,0.3,0.7,0.9)
\]

has four different singular values and cannot equal \(L(\alpha u)\).

The valid inclusion is

\[
\{\alpha I_4:0<\alpha\leq1\}
\subsetneq
\{L(\alpha u):\alpha u\in\mathcal C\}.
\]

The latter also strictly contains the unitary family.

A quaternion head requires four real recurrent coordinates, exactly the same number as its purely unitary counterpart. The contraction parameter increases transition flexibility without increasing that head's recurrent state size.

For unrestricted diagonal dynamics, a practical architecture should retain some independent diagonal channels or use separate quaternion heads.

One additional subtlety concerns Door 8B. An exact classification experiment on \(S_4\) does not establish a faithful subgroup embedding \(S_4\hookrightarrow\mathrm{SU}(2)\). The latter is impossible because \(\mathrm{SU}(2)\) has only one nonidentity involution. Rotation-group representations and double-cover constructions explain how quaternion computation can nevertheless support such tasks.

---

# 2. Exact expressivity and circuit complexity

## 2.1 Computational model

**N0**

Distinguish three quantities.

- Neural architecture depth counts invocations of neural and external operations.
- Arithmetic circuit depth counts dependent primitive operations.
- Work counts total primitive operations.

Whenever a Transformer is described as belonging to \(\mathrm{TC}^0\), the relevant arithmetic, attention approximations, precision conventions, and uniformity assumptions must support such a simulation.

The term “polynomial precision” alone does not specify those details.

For the comparisons below, assume polynomial-size constant-depth threshold circuits, with compatible uniformity conventions for all compared classes. A Transformer upper bound applies to the particular model family for which that simulation has been established.

The separation argument does not cover arbitrary external computation, an unlimited autoregressive scratchpad, or unrestricted recurrent feedback.

---

## 2.2 Exact finite-group computation

**Theorem 3 — N0**

For a fixed finite group \(G\), the exact co-processor computes every prefix product using \(O(L)\) work and \(O(\log L)\) parallel multiplication depth.

**Proof.**

Encode each group element as a fixed-size integer or permutation. Its multiplication table has fixed size. Apply an associative prefix scan. \(\square\)

For \(S_5\), use a five-element image vector

\[
p=(p(0),p(1),p(2),p(3),p(4)).
\]

Chronological composition with \(q\) is

\[
(q\circ p)[i]=q[p[i]].
\]

The state can be encoded in seven bits as one of 120 possibilities, or stored directly in five small integers.

No floating-point decoding is necessary.

### Theorem 4 — \(S_5\) word-problem completeness

**N0, with a CONDITIONAL architectural consequence**

The language

\[
\operatorname{WP}(S_5)
=
\{g_1\cdots g_L:g_L\cdots g_1=e\}
\]

is \(\mathrm{NC}^1\)-complete under the usual sufficiently weak reductions.

**Proof.**

Membership follows from a balanced product tree of constant-size permutation operations.

For hardness, Barrington's width-five branching-program theorem converts a depth-\(d\) bounded-fan-in Boolean formula into a polynomial-length sequence when \(d=O(\log n)\). Every instruction chooses between two permutations based on an input bit. The complete product distinguishes the two Boolean outcomes.

The essential algebraic construction uses commutators. For suitable five-cycles \(a,b\),

\[
aba^{-1}b^{-1}
\]

is itself a five-cycle.

For example, under right-to-left permutation composition,

\[
a=(12345),\qquad b=(12453)
\]

give

\[
aba^{-1}b^{-1}=(15243).
\]

If subprograms produce either identity or the designated cycles, the corresponding commutator produces identity whenever either subprogram produces identity. This realizes conjunction. Conjugation permits relabeling the target five-cycle, and inversion with a constant target implements complement.

Program lengths grow at most exponentially in formula depth, hence polynomially for logarithmic depth. The instruction-selection map is local. \(\square\)

The defensible conclusion is

\[
\boxed{
\mathrm{TC}^0\neq\mathrm{NC}^1
\implies
\operatorname{WP}(S_5)\notin\mathrm{TC}^0.
}
\]

Consequently, under this assumption, the exact scan architecture computes a function unavailable to every model family possessing the specified \(\mathrm{TC}^0\) upper bound.

An unconditional proof of that exclusion is presently beyond established circuit lower bounds.

---

## 2.3 An unconditional diagonal recurrent separation

A useful rigorous result is available for a concrete class of finite-precision diagonal recurrent systems.

### Theorem 5 — Finite ordered triangular trackers cannot recognize the \(S_5\) identity language

**N0**

Let the recurrent state be

\[
X=X_1\times\cdots\times X_d,
\]

where each \(X_i\) is a fixed finite totally ordered set.

Assume every input symbol induces a triangular map \(f\) satisfying

\[
f_i(x)=f_i(x_1,\ldots,x_i),
\]

and, for fixed earlier coordinates, \(f_i\) is monotone or antitone in \(x_i\).

A fixed final-state readout of such a system cannot recognize the \(S_5\) identity language for arbitrary sequence lengths.

This includes fixed-width scalar diagonal affine recurrences with token-local coefficients, monotone rounding and saturation. Certain fixed stacks with triangular dependence are covered as well.

**Proof.**

Let \(M\) be the finite transformation monoid generated by the input symbols.

First, recognizing the identity language implies a surjective homomorphism

\[
\pi:M\longrightarrow S_5.
\]

If two words induced the same state transformation but had different permutation products, append a word representing the inverse of the first product. The resulting words would induce identical final states while requiring different acceptance decisions.

Therefore each transformation determines a unique group product.

Choose a minimum-rank transformation in \(M\). A suitable positive power gives an idempotent \(e\) of minimum rank.

Set \(S=e(X)\).

Every transformation in \(eMe\) restricts to a bijection of \(S\), since a smaller image would contradict minimality of rank. Thus \(eMe\) is a finite group acting faithfully on \(S\).

Since \(\pi(e)\) is idempotent in a group, it is the identity. Therefore

\[
\pi(eMe)=S_5.
\]

Now consider the tree of coordinate prefixes of elements of \(S\). Triangularity ensures that the group preserves this tree. At each node, a group element fixing the parent prefix induces an order-preserving or order-reversing permutation of the finite ordered children.

Such a permutation is either identity or reversal.

The successive kernels of the group action on tree levels therefore have quotients embedded in products of \(C_2\).

It follows that \(eMe\) has order a power of two.

No quotient of a finite group of order a power of two has order 120.

This contradicts \(\pi(eMe)=S_5\). \(\square\)

This is an **unconditional architectural separation**.

The theorem depends on its stated restrictions. It does not cover arbitrary wraparound arithmetic, cross-coordinate nonlinear recurrent gates, precision growing with input length, or unrestricted encodings into real numbers.

### Exact rational diagonal scans

There is also a circuit upper-bound argument for diagonal affine recurrences admitting exact, polynomial-bit arithmetic.

For a scalar recurrence,

\[
h_t=a_th_{t-1}+b_t,
\]

the closed form is

\[
h_t=h_0\prod_{j=1}^{t}a_j+
\sum_{i=1}^{t}b_i\prod_{j=i+1}^{t}a_j.
\]

Polynomially many polynomial-bit integer sums and products admit uniform \(\mathrm{TC}^0\) constructions. Rational coefficients can be handled through common denominators under suitable bit-growth assumptions.

A constant number of such layers with local \(\mathrm{TC}^0\)-computable maps remains within that bound.

Per-step rounding can invalidate the displayed closed-form simulation. The preceding finite-state theorem addresses a separate setting.

---

## 2.4 Reachability and tropical shortest paths

### Theorem 6 — Graph hardness by permutation wiring

**N0, with a CONDITIONAL consequence**

Exact reachability, undirected connectivity, and shortest-path distance are \(\mathrm{NC}^1\)-hard even on suitable constant-width layered graphs.

**Proof.**

Given an \(S_5\) word, construct vertices

\[
(i,j),\quad 0\leq i\leq L,\quad 0\leq j<5.
\]

For each letter \(\sigma_i\), insert five unit-cost edges

\[
(i-1,j)\longrightarrow(i,\sigma_i(j)).
\]

The graph consists of five disjoint directed paths.

Use the restricted Barrington output promise of identity versus a designated five-cycle. Then

\[
(0,0)\leadsto(L,0)
\]

if and only if the product is identity.

The corresponding undirected paths remain disjoint. The distance from \((0,0)\) to \((L,0)\) is either \(L\) or infinity.

The construction is local and has \(O(L)\) vertices and edges. \(\square\)

The same reduction applies to a dynamic graph interface that processes insertions and answers a final query.

Under \(\mathrm{TC}^0\neq\mathrm{NC}^1\), constant-depth threshold circuits cannot solve this full family.

### Theorem 7 — Exact bounded-width dynamic paths in near-linear work

**N0**

Consider \(L\) consecutive directed layers, each having width \(k\). Let \(M_i\) be the integer-valued transition-cost matrix between layers \(i-1\) and \(i\), with infinity denoting absent edges.

Define tropical composition

\[
(A\star B)_{ij}=\min_r(A_{ir}+B_{rj}).
\]

Then a balanced segment tree supports arbitrary replacement of one layer and exact end-to-end distance queries in

\[
O(k^3\log L)
\]

work per replacement and \(O(1)\) work to read an entry of the root matrix.

**Proof.**

For three matrices,

\[
\begin{aligned}
((A\star B)\star C)_{ij}
&=\min_{r,s}(A_{ir}+B_{rs}+C_{sj})\\
&=(A\star(B\star C))_{ij}.
\end{aligned}
\]

Thus each tree node represents the exact shortest-path matrix across its interval.

Changing a leaf affects precisely its ancestors. There are \(O(\log L)\) ancestors, each requiring \(O(k^3)\) work with direct tropical multiplication. \(\square\)

For fixed \(k\), initialization requires \(O(L)\) work. Processing \(L\) replacements costs \(O(L\log L)\).

The same construction works for Boolean reachability using the Boolean semiring.

The reference implementation executes a width-five, length-512 version of this theorem.

### General dynamic graphs

For arbitrary graphs, Bellman–Ford performs the recurrence

\[
d_v^{(j+1)}
=
\min\left(
d_v^{(j)},
\min_{(u,v)\in E}
[d_u^{(j)}+w_{uv}]
\right).
\]

Initialize the source with zero and all other distances with infinity.

Induction on \(j\) establishes that \(d_v^{(j)}\) is the best distance using at most \(j\) edges.

When no reachable negative cycle affects the answer, a shortest path can be chosen simple. The first \(V-1\) rounds therefore suffice.

The straightforward general-purpose cost per snapshot is

\[
O(V(V+E)).
\]

The reference uses positive integer weights and recomputation after updates. Its sequence work is linear in \(L\) when graph size is fixed.

A general growing graph does not inherit the fixed-size asymptotic bound.

### A streaming-memory lower bound

**Theorem 8 — N0**

A deterministic one-pass exact reachability tracker requires \(\Omega(m)\) bits of memory on a family containing \(O(m)\) vertices and edges.

**Proof.**

Encode an arbitrary bit string \(x\in\{0,1\}^m\). For bit \(i\), insert an edge from a fixed source to \(v_i\) if \(x_i=1\), and to a private dummy vertex otherwise.

All prefixes have the same length.

For a requested index \(j\), append an edge from \(v_j\) to a target \(t\), then query reachability.

The answer is \(x_j\).

If two distinct strings produced the same tracker state, choose a differing bit and append its query suffix. The tracker would be required to give two different answers from the same state.

There must therefore be at least \(2^m\) states. \(\square\)

This directly motivates allocating graph memory whose capacity grows with the number of active entities and relationships.

---

## 2.5 Exact arithmetic and verification

**N0**

The requested universal arithmetic separation is false.

For binary addition, define

\[
g_i=x_i\land y_i,\qquad p_i=x_i\oplus y_i.
\]

The carry satisfies

\[
c_{i+1}=g_i\lor(p_i\land c_i).
\]

Since \(g_i\) and \(p_i\) cannot simultaneously equal one, this is also the scalar affine recurrence

\[
c_{i+1}=g_i+p_ic_i.
\]

The associative transition composition is

\[
(p_2,g_2)\circ(p_1,g_1)
=
(p_2p_1,\ g_2+p_2g_1).
\]

Thus exact carries are implementable by a scalar affine scan. Binary addition even admits constant-depth Boolean constructions with unbounded fan-in.

Integer addition, multiplication, and division have established threshold-circuit upper bounds. Modular reduction follows from division.

The architectural argument for explicit arithmetic execution concerns reliability, certification, precision management, and work efficiency.

For univariate integer polynomial verification, let \(P,Q\) have degree at most \(d\). Then

\[
P=Q
\iff
P(i)=Q(i)
\quad\text{for }i=0,\ldots,d.
\]

A nonzero polynomial of degree at most \(d\) cannot have \(d+1\) distinct roots.

The reference uses arbitrary-precision Python integers and Horner evaluation.

---

# 3. Zero-shock expansion of quaternion heads and graph slots

## 3.1 Exact function-preserving morphism

**Theorem 9 — N0 derivation, N1 application**

Let \(F_\theta(x)\) be an existing network.

Let a proposed branch \(B_{\phi,\psi}(x)\) contain:

- A new contractive quaternion head with parameters \(\phi\).
- A new graph-slot readout with parameters \(\psi\).
- Its own isolated state or an identical synchronized copy of a state.

Expand the network as

\[
F^+(x)=F_\theta(x)
+B_{\phi_+,\psi_+}(x)
-B_{\phi_-,\psi_-}(x).
\]

Initialize the two new branches identically, with independent trainable parameter storage.

Then

\[
F^+(x)=F_\theta(x)
\]

for every input and every matched initial state.

For any loss depending only on the output and targets,

\[
\boxed{\Delta\mathcal L_0=0.}
\]

**Proof.**

At birth, both branch functions evaluate identically. Their difference is zero. The existing network's output is preserved pointwise. \(\square\)

The construction should evaluate the difference before adding it to the pre-existing output. This avoids a floating-point rounding perturbation from separately adding and subtracting large numbers.

## 3.2 First-step wake-up theorem

Let \(g=\nabla_F\mathcal L\) and let \(J\) denote the newborn branch Jacobian at initialization.

By the chain rule,

\[
\nabla_{\phi_+,\psi_+}\mathcal L=J^\top g,
\]

and

\[
\nabla_{\phi_-,\psi_-}\mathcal L=-J^\top g.
\]

Therefore, whenever

\[
J^\top g\neq0,
\]

the newborn branches receive equal and opposite nonzero gradients at the first backward pass.

Under an ordinary gradient step with learning rate \(\eta\), their parameter difference becomes

\[
-2\eta J^\top g.
\]

The first-order change in the loss attributable to both branches is

\[
\Delta\mathcal L
=
-2\eta\|J^\top g\|^2+O(\eta^2).
\]

For sufficiently small positive \(\eta\), the loss decreases whenever the gradient condition holds.

A universal nonzero-gradient guarantee is impossible. An already minimized differentiable loss can have zero output gradient.

### Why a single zero gate can fail

For a newly introduced residual

\[
F^+=F+\gamma B_\phi,
\qquad\gamma=0,
\]

the branch's internal gradient is

\[
\nabla_\phi\mathcal L
=\gamma J_\phi^\top g=0.
\]

The paired construction avoids this particular gradient blockage.

## 3.3 Explicit birth implementation

The verifier uses

\[
a_t(\theta)=e^\theta\rho(1-\beta_t)u,
\]

and a new graph-slot read gate

\[
s_t(\psi)=\sigma(\psi)\,\operatorname{read}(t).
\]

Its branch is

\[
B_{\theta,\psi,t}=h_{t,0}(\theta)+s_t(\psi).
\]

At birth, \(\theta=\psi=0\).

The head tangent obeys

\[
\frac{\partial h_t}{\partial\theta}
=
a_t\left(
h_{t-1}+
\frac{\partial h_{t-1}}{\partial\theta}
\right).
\]

The graph gate tangent is

\[
\frac{\partial s_t}{\partial\psi}
=\sigma(\psi)(1-\sigma(\psi))\operatorname{read}(t).
\]

The implementation evaluates both analytically, checks them against centered finite differences, and verifies an actual loss-decreasing update.

For unrestricted training, enforce \(e^\theta\rho(1-\beta_t)\leq1\) through a bounded parameterization. The experiment stays inside the contractive neighborhood.

### Production growth requirements

- Keep newborn routing outside the old routing normalization until the residual is formed.
- Preserve old optimizer states and prediction paths.
- Give paired branches independent parameters and identical initial values.
- Synchronize stochastic masks at birth.
- Isolate graph writes so they cannot alter pre-existing predictions.
- Match any recurrent-state initialization or replay historical events.
- Account separately for auxiliary losses, weight decay and regularization.

Differential learning rates can then be applied to newborn and existing parameters. The PI's Door 23 result motivates this policy. Its language-model advantage still requires independent experimental validation.

---

# 4. The observer signal-deconvolution law

## 4.1 Inference as a causal inverse problem

**N0 foundation, N1 architectural formulation**

Let \(x_t\) be an underlying latent state. An observer receives

\[
y_t=\mathcal H_t(x_{\leq t})+\eta_t.
\]

The causal posterior is

\[
p(x_t\mid y_{\leq t})
\propto
p(y_t\mid x_t,y_{<t})
\int p(x_t\mid x_{t-1})
p(x_{t-1}\mid y_{<t})\,dx_{t-1},
\]

under the corresponding Markov-state assumptions.

Prediction follows by marginalization.

\[
p(y_{t+1}\mid y_{\leq t})
=
\int p(y_{t+1}\mid x_t)
p(x_t\mid y_{\leq t})\,dx_t.
\]

This distinguishes uncertainty about the latent state from uncertainty in the measurement channel.

A possible effective distortion decomposition is

\[
\eta_t=
\eta_t^{\mathrm{quant}}
+\eta_t^{\mathrm{attention}}
+\eta_t^{\mathrm{cache}}
+\eta_t^{\mathrm{distractor}}.
\]

These contributions need not be Gaussian, independent, unbiased, or additive in a real Transformer. Treating them as additive noise is a modeling hypothesis requiring calibration.

For a channel with temporal convolution, perform state augmentation or formulate a block-structured inverse problem. A single memoryless matrix cannot generally invert an arbitrary history-dependent channel.

---

## 4.2 Wiener, Tikhonov, Kalman and LogDet equivalence

Consider a linear observation and a Gaussian predictive distribution,

\[
x\sim\mathcal N(m^-,P^-),
\]

\[
y=Hx+\eta,\qquad \eta\sim\mathcal N(0,R).
\]

Assume \(P^-\succ0\), \(R\succ0\), and independent observation noise.

The negative log posterior, up to an additive constant, is

\[
\mathcal J(x)=
\frac12\|x-m^-\|^2_{(P^-)^{-1}}
+\frac12\|y-Hx\|^2_{R^{-1}}.
\]

Define the information matrix

\[
A=(P^-)^{-1}+H^\top R^{-1}H.
\]

### Theorem 10 — Exact regularized inverse

**N0**

The posterior mean and covariance are

\[
m^+=A^{-1}
\left[(P^-)^{-1}m^-+H^\top R^{-1}y\right],
\]

\[
P^+=A^{-1}.
\]

Equivalently,

\[
m^+=m^-+K(y-Hm^-),
\]

where

\[
K=P^-H^\top(HP^-H^\top+R)^{-1}.
\]

**Proof.**

Set the gradient of \(\mathcal J\) to zero.

\[
(P^-)^{-1}(x-m^-)-H^\top R^{-1}(y-Hx)=0.
\]

Collect the \(x\) terms to obtain the information-form solution. Completing the quadratic yields covariance \(A^{-1}\).

The matrix inversion lemma gives the innovation-form solution. \(\square\)

This is simultaneously a Gaussian posterior update, a generalized Tikhonov inverse, and a Wiener linear estimator.

### Theorem 11 — LogDet precision calibration

**N0**

Define the positive-definite metric optimization

\[
H^*=\arg\min_{M\succ0}
\left[\operatorname{tr}(AM)-\log\det M\right].
\]

Then

\[
\boxed{H^*=A^{-1}.}
\]

**Proof.**

The gradient is

\[
\nabla_M\mathcal J=A-M^{-1}.
\]

The stationary point satisfies \(M=A^{-1}\).

The second directional derivative is

\[
\operatorname{tr}(M^{-1}DM^{-1}D)>0
\]

for every nonzero symmetric direction \(D\). Strict convexity gives uniqueness. \(\square\)

Therefore,

\[
K=H^*H^\top R^{-1}.
\]

The inverse information matrix is a complete calibration law under the stated model.

For non-Gaussian signals with known second moments, the same equations give the optimal affine estimator under the appropriate orthogonality assumptions. They do not always give the full Bayesian conditional expectation.

---

## 4.3 Exact conformal quaternion observer

**Theorem 12 — N0 derivation**

Represent quaternions as real four-vectors. Let \(U_t,V_t\) be orthogonal left-multiplication matrices of unit quaternions.

Assume

\[
x_t=\rho_tU_tx_{t-1}+w_t,
\]

\[
y_t=s_tV_tx_t+e_t,
\]

with

\[
0<\rho_t\leq1,\quad s_t>0,
\]

\[
\operatorname{Cov}(w_t)=q_tI_4,\qquad
\operatorname{Cov}(e_t)=r_tI_4.
\]

Assume an initially isotropic covariance \(p_0I_4\), independent centered innovations, and known exogenous coefficients.

The predictive covariance is

\[
P_t^-=(\rho_t^2p_{t-1}+q_t)I_4.
\]

Write

\[
v_t=\rho_t^2p_{t-1}+q_t.
\]

Then

\[
\beta_t=\frac{s_t^2v_t}{s_t^2v_t+r_t},
\]

\[
p_t=(1-\beta_t)v_t,
\]

\[
K_t=\frac{\beta_t}{s_t}V_t^\top,
\]

and

\[
\boxed{
m_t=
\rho_t(1-\beta_t)U_tm_{t-1}
+
\frac{\beta_t}{s_t}V_t^\top y_t.
}
\]

**Proof.**

Because \(U_tU_t^\top=I\), the predicted covariance remains isotropic.

Substitute \(H_t=s_tV_t\), \(P_t^-=v_tI\), and \(R_t=r_tI\) into the Kalman gain formula.

\[
K_t=
v_ts_tV_t^\top
(s_t^2v_t+r_t)^{-1}.
\]

Thus

\[
K_tH_t=\beta_tI.
\]

The innovation recurrence reduces to the displayed conformal quaternion update, and covariance becomes \((1-\beta_t)v_tI\). \(\square\)

The calibrated selective contraction is

\[
\boxed{\alpha_t=\rho_t(1-\beta_t).}
\]

The corresponding information metric is

\[
H_t^*=
\left(v_t^{-1}+\frac{s_t^2}{r_t}\right)^{-1}I_4.
\]

These two equations link the proposed contractive quaternion sequence mechanism to a classical inference optimum.

The roles of the coefficients are distinct.

- \(\rho_t\) controls physical or latent-state persistence.
- \(\beta_t\) controls measurement assimilation.
- \(\alpha_t\) controls retained previous-state amplitude.

The gain \(K_t\) need not have norm below one when the observation scaling is small.

General anisotropic channels can produce posterior transitions outside the conformal quaternion family. Such channels require additional covariance structure, a more general matrix recurrence, or an approximate projection.

### Covariance-contraction bound

Because \(q_t,r_t,s_t>0\),

\[
0<p_t<v_t,
\]

and

\[
p_t
=\frac{r_tv_t}{s_t^2v_t+r_t}
\leq
\min\left(v_t,\frac{r_t}{s_t^2}\right).
\]

The relative reduction in predictive variance is exactly \(\beta_t\).

---

# 5. A joint parallel scan for signal and uncertainty

This is the most useful additional construction in the report.

The ordinary observer equations apparently require a sequential covariance recurrence followed by a state recurrence. A projective representation combines both recurrences into one associative product.

## 5.1 Lifted observer theorem

**N1 — construction with proof**

Let

\[
z_t=V_t^\top y_t/s_t.
\]

In the observation-normalized frame,

\[
z_t=x_t+\widetilde e_t,
\qquad
\operatorname{Cov}(\widetilde e_t)=R_tI,
\]

where

\[
R_t=r_t/s_t^2.
\]

Use homogeneous coordinates

\[
p=\frac{n}{d},\qquad m=\frac{h}{d},
\]

where \(n,d\in\mathbb R\), \(d>0\), and \(h\in\mathbb H\).

Define

\[
\mathcal M_t=
\begin{pmatrix}
R_t\rho_t^2 & R_tq_t & 0\\
\rho_t^2 & q_t+R_t & 0\\
\rho_t^2z_t & q_tz_t & R_t\rho_tu_t
\end{pmatrix}.
\]

The last row and column use quaternion arithmetic, with real entries embedded as real quaternions.

Then

\[
\begin{pmatrix}
n_t\\d_t\\h_t
\end{pmatrix}
=
\mathcal M_t
\begin{pmatrix}
n_{t-1}\\d_{t-1}\\h_{t-1}
\end{pmatrix}
\]

exactly implements the isotropic observer after division by \(d_t\).

**Proof.**

Set

\[
v_t=\rho_t^2p_{t-1}+q_t.
\]

From the top two rows,

\[
n_t=R_td_{t-1}v_t,
\]

\[
d_t=d_{t-1}(v_t+R_t).
\]

Therefore,

\[
\frac{n_t}{d_t}
=\frac{R_tv_t}{v_t+R_t}=p_t.
\]

The last row gives

\[
h_t=d_{t-1}v_tz_t+
R_t\rho_tu_th_{t-1}.
\]

Divide by \(d_t\).

\[
\frac{h_t}{d_t}
=
\frac{v_t}{v_t+R_t}z_t+
\frac{R_t}{v_t+R_t}\rho_tu_tm_{t-1}.
\]

This is the exact observer recurrence. \(\square\)

## 5.2 Associative implementation

Write a lifted operator in block form as

\[
M=
\begin{pmatrix}
C&0\\
B&a
\end{pmatrix},
\]

with \(C\) a real \(2\times2\) matrix, \(B\) a row of two quaternions, and \(a\) a quaternion.

Then

\[
\begin{aligned}
C_{21}&=C_2C_1,\\
B_{21}&=B_2C_1+a_2B_1,\\
a_{21}&=a_2a_1.
\end{aligned}
\]

This operation is associative by block-matrix multiplication.

Multiplication of the complete operator by a positive real scalar leaves the projective output unchanged. The implementation renormalizes each composed block using the largest entry in its real covariance block.

Consequently,

\[
\boxed{
W(L)=O(L),\qquad D(L)=O(\log L)
}
\]

for joint covariance and state inference with fixed-size lifted operators.

The lifted representation requires additional intermediate storage. Its summary contains 16 real components, compared with eight for an ordinary affine quaternion transition.

For inference with precomputed gains or a streaming observer, only the ordinary state and covariance need to persist between tokens.

---

# 6. Signal-to-noise guarantees and their limits

## 6.1 Exact risk identity

**Theorem 13 — N0**

Let \(m_t\) be the optimal causal affine estimate of \(x_t\) from observations through time \(t\).

For any competing causal affine estimate \(g_t\),

\[
\mathbb E\|x_t-g_t\|^2
=
\mathbb E\|x_t-m_t\|^2
+
\mathbb E\|m_t-g_t\|^2.
\]

**Proof.**

Expand

\[
x_t-g_t=(x_t-m_t)+(m_t-g_t).
\]

The cross term vanishes by the orthogonality principle for the optimal affine estimator. \(\square\)

Under joint Gaussianity, \(m_t\) is the conditional expectation, and the identity holds for arbitrary square-integrable causal estimators.

In four dimensions, with isotropic posterior variance \(p_t\), the per-coordinate risk is

\[
\mathrm{MSE}(g_t)
=p_t+\frac14\mathbb E\|m_t-g_t\|^2.
\]

Hence the exact population SNR improvement is

\[
\boxed{
\Delta\mathrm{SNR}_t
=
10\log_{10}
\left(
1+
\frac{\mathbb E\|m_t-g_t\|^2}{4p_t}
\right).
}
\]

Strict positivity requires that the competing estimator differ from the optimum with positive probability.

This does not guarantee positive empirical gains on every finite random realization.

---

## 6.2 Exact expectation for the benchmark controls

In the benchmark,

\[
F=\rho U,
\]

and an aligned causal estimator takes the form

\[
g_t=\sum_{i=1}^{t}w_{ti}F^{t-i}z_i.
\]

For a deterministic weight schedule and zero initial state, its exact per-coordinate risk is

\[
\boxed{
\mathcal R_t(w)=
\sum_{i=1}^{t}\rho^{2(t-i)}
\left[
r_iw_{ti}^2+
q\left(1-\sum_{j=i}^{t}w_{tj}\right)^2
\right].
}
\]

**Proof.**

Each measurement noise \(e_i\) enters with coefficient \(w_{ti}F^{t-i}\).

Each process innovation \(w_i^{\mathrm{process}}\) enters the actual signal with coefficient \(F^{t-i}\), and enters the estimate with coefficient

\[
F^{t-i}\sum_{j=i}^{t}w_{tj}.
\]

Subtract, square, and use independence and isotropy of all innovations. The squared action of \(F^{t-i}\) is \(\rho^{2(t-i)}\). \(\square\)

The verifier evaluates this expression explicitly for the fixed-gain EMA, inverse-variance positional softmax, and calibrated filter.

The reported `expectedGain` values are calculated from this analytical risk expression.

---

## 6.3 Why calibrated softmax can tie the observer

Unrolling the observer gives

\[
m_t=
\sum_{j=1}^{t}
\beta_j
\left(\prod_{i=j+1}^{t}(1-\beta_i)\right)
F_tF_{t-1}\cdots F_{j+1}z_j
+
w_{t0}F_t\cdots F_1m_0,
\]

where

\[
w_{t0}=\prod_{i=1}^{t}(1-\beta_i).
\]

Define

\[
w_{tj}=\beta_j\prod_{i=j+1}^{t}(1-\beta_i).
\]

The weights are positive and telescope to

\[
w_{t0}+\sum_{j=1}^{t}w_{tj}=1.
\]

Therefore softmax with logits

\[
\ell_{tj}=\log w_{tj}
\]

over appropriately transported values and a prior token reproduces the observer exactly.

This supplies a constructive counterexample to universal strict SNR superiority over all softmax mechanisms.

The observer's advantage is that its structured recurrence realizes these weights with linear work and calibrated uncertainty. An unconstrained attention mechanism has to acquire or otherwise implement the appropriate transport and weighting.

The verifier checks this equality directly.

---

## 6.4 Quantization model

For the cloud experiments, use subtractive uniform dithering with quantization step \(\Delta\).

\[
y=\Delta\operatorname{round}\left(\frac{v+u}{\Delta}\right)-u,
\]

with

\[
u\sim\operatorname{Uniform}[-\Delta/2,\Delta/2].
\]

For an unclipped quantizer with independent dither, the quantization error is uniform and independent of the quantizer input under the standard subtractive-dither model.

Its variance is

\[
r_{\mathrm{quant}}=\Delta^2/12.
\]

With independent Gaussian distractor noise of variance \(\sigma_t^2\),

\[
r_t=\sigma_t^2+\Delta^2/12.
\]

The cloud observer is therefore the exact causal affine minimum-MSE estimator for the supplied second-moment model.

The resulting total noise is generally non-Gaussian. Exact nonlinear Bayesian optimality is a separate question.

---

# 7. Deterministic graph co-processor interface

## 7.1 Typed operations

**N1**

A deployment interface should expose typed operations with explicit validity and overflow checks.

| Operation | Inputs | Result |
|---|---|---|
| `COMPOSE` | Two group elements | Exact product |
| `INSERT_EDGE` | Source, destination, integer weight | Updated graph |
| `DELETE_EDGE` | Source, destination | Updated graph |
| `REACH` | Source, destination | Boolean |
| `DISTANCE` | Source, destination | Integer or infinity |
| `UNION` | Two entity IDs | Component merge |
| `FIND` | Entity ID | Representative |
| `BIND` | Key, value | Versioned binding |
| `LOOKUP` | Key | Value and validity flag |
| `ADD` | Integer operands | Exact sum |
| `POLY_EQ` | Polynomial coefficient lists | Exact Boolean |

A record type can contain

\[
(\text{opcode},u,v,w,\text{version},\text{confidence}).
\]

Use deterministic tie-breaking, for example lexical order of entity IDs.

The co-processor's guarantee is conditional on receiving the intended typed operations. A learned parser can still select the wrong entities or operation.

## 7.2 Differentiable routing

For candidate operations \(j=1,\ldots,k\), let

\[
p_j=\operatorname{softmax}(\ell/\tau)_j.
\]

The hard forward choice is

\[
j^*=\arg\max_j\ell_j.
\]

For frozen candidate results \(v_j\), use the surrogate

\[
\widetilde v=\sum_jp_jv_j.
\]

A straight-through implementation can use the standard stop-gradient construction

\[
v_{\mathrm{ST}}=
\operatorname{stopgrad}(v_{j^*}-\widetilde v)
+\widetilde v.
\]

Given an upstream gradient \(g\), the surrogate logit derivative is

\[
\frac{\partial\mathcal L}{\partial\ell_j}
=
\frac{p_j}{\tau}
\left\langle v_j-\widetilde v,g\right\rangle.
\]

This preserves exact discrete forward execution while supplying a training signal.

The gradient is biased relative to the hard discrete operation. The reference provides the forward choice and explicit vector-Jacobian product.

For state-changing alternatives, candidates must be evaluated against isolated snapshots, or a separate differentiable surrogate must predict their consequences. Executing every hypothetical graph mutation directly against shared state would violate the exact semantics.

## 7.3 Dynamic sparse topology

Candidate edges should be generated from entity identities, relation types, local context, retrieval, or learned proposals.

Use a sparse proposal budget such as

\[
E_t\subseteq\{(u,v):v\in\operatorname{TopK}(q_u^\top k_v)\}.
\]

A dense global search for those candidates can reintroduce quadratic work. A deployment claiming linear or near-linear complexity must also bound candidate retrieval, for example through typed dictionaries, bounded windows, sparse indices, or pre-existing adjacency.

The co-processor imposes no Fano incidence table. Entity identities, endpoint associations, and relation structure are input-dependent.

That directly addresses the Door 16 finding.

## 7.4 Correctness and latency policy

For insertion-only undirected connectivity, union-by-rank with path compression provides amortized inverse-Ackermann operation cost.

For deletions, ordinary union-find cannot maintain connectivity by itself. Rebuild affected components, use an appropriate fully dynamic connectivity algorithm, or recompute the forest on bounded snapshots.

For shortest paths:

- Use Bellman–Ford for general signed-weight snapshots with negative-cycle handling.
- Use Dijkstra for nonnegative weights.
- Use min-plus trees for bounded-width layered structure.
- Use verified integer ranges or arbitrary-precision arithmetic when necessary.

Latency is controlled by restricting graph size, candidate counts, operation types and synchronization frequency. No fixed latency guarantee follows for unrestricted graph programs.

---

# 8. Cloud experimental design

## 8.1 Execution environment

| Property | Observed |
|---|---|
| Processor | Intel Xeon Platinum 8573C |
| Visible logical CPUs | 5 |
| Python | 3.12.14 |
| NumPy | 2.3.5 |
| PyTorch | Unavailable |
| CUDA execution | Unavailable |
| Seeds | 17, 29, 43 |
| Numerical dtype | FP64 for observer and quaternion tests |
| Graph arithmetic | Python integers |
| Workspace | Read-only |

I executed the two source modules in memory using their exact source strings and Python's normal compilation and module machinery. The read-only workspace prevented creating persistent `.py` files or a local Git commit.

The complete source is reproduced below so the saved response contains the runnable artifact.

## 8.2 Simultaneous benchmark

Each seeded trial contains \(L=512\) positions.

At every position:

1. Sample a permutation in \(S_5\).
2. Insert, replace or delete a directed integer-weighted edge.
3. Query a random ordered source and target.
4. Evaluate weak connectivity, directed reachability, and shortest distance.
5. Construct a quaternion measurement frame from the permutation prefix and graph distance.
6. Observe a noisy, quantized four-dimensional latent dynamical signal.
7. Recover the signal using the computed frame and joint observer scan.

The latent signal is generated by

\[
x_t=0.965\,U x_{t-1}+w_t,
\qquad
w_t\sim\mathcal N(0,0.04I_4).
\]

The unit quaternion is

\[
u=(0.5,0.5,0.5,0.5).
\]

The observation-axis index is

\[
j_t=
\left(
P_t[0]+2P_t[1]+d_t
\right)\bmod4,
\]

with unreachable distance represented by \(-1\) in this encoding.

The channel frame is the left action of the selected element of

\[
\{1,i,j,k\}.
\]

Half the positions have distractor standard deviation \(0.12\), and half have standard deviation \(1.25\), randomly permuted.

The quantization step is \(0.48\).

The corresponding per-axis measurement variances are

\[
r_{\mathrm{low}}=0.0336,
\qquad
r_{\mathrm{high}}=1.5817.
\]

The reliability sequence is available to the model. Learning those reliabilities from raw language is outside this experiment.

## 8.3 Independent oracles

| Component | Engine | Independent reference |
|---|---|---|
| \(S_5\) | Associative permutation scan | Sequential Python permutation update |
| Directed distances | Bellman–Ford | Heap-based Dijkstra |
| Weak connectivity | Rebuilt union-find forest | Graph traversal |
| Quaternion scan | Hamilton multiplication | Independent real \(4\times4\) matrices |
| Observer | Joint lifted associative scan | Dense matrix covariance recursion |
| Observer equivalence | Affine quaternion scan | Transported calibrated attention |
| Dynamic layered paths | Min-plus segment tree | Direct path walk |
| Birth derivatives | Analytic tangent recurrence | Centered finite differences |
| Carry | Parallel Boolean prefix scan | Python integer addition |

## 8.4 Matched controls

| Control | Preserved | Altered |
|---|---|---|
| `order` | Letters, length, graph, observer | Permutation composition order |
| `slots` | Graph updates, degree structure, operation count | Update endpoint labels shifted relative to queries |
| `noise` | Measurements and reliability multiset | Reliability schedule reversed |
| `EMA` | Correctly aligned observations and dynamics | Constant gain |
| `att` | Correct frame, temporal transport, per-position reliability | Fixed exponential positional softmax |
| `dot` | Same observations, frame, reliability and transport | Content-dependent dot-product attention |
| `singleJump` | Same newborn feature computation | Removal of cancellation branch |
| Calibrated attention | Same transport and calibrated weights | Alternative dense evaluation of the same estimator |

The dot-product and fixed positional attention baselines are specified synthetic controls. The experiment does not compare against a trained frontier Transformer.

## 8.5 R4 acceptance criteria

Each seed must satisfy all of the following.

- Exact answers for every discrete primary task.
- More than 100 deletion events and both reachable and unreachable queries.
- Exact measurement-frame inversion against the independently constructed frame.
- Maximum affine quaternion scan error below \(10^{-12}\).
- Maximum observer and equivalence discrepancy below \(10^{-12}\).
- Wrong-composition exact prefix accuracy below 10%.
- Misaligned graph reachability accuracy below 90%.
- Positive measured SNR gain against every supplied degradation and baseline.
- Analytical risk below both fixed-gain and positional-softmax risk.
- Measured observer MSE within 25% of the predicted risk.
- Exactly zero loss jump.
- Nonzero newborn head and graph-read gradients.
- Gradient agreement within \(10^{-8}\).
- A loss-decreasing first gradient step.
- A nonzero uncancelled birth shock.
- All arithmetic checks and 512 additional dynamic min-plus replacements.

---

# 9. Complete reference engine

Save the following block as `tri_arch_deconv_graph_csp1.py`.

```python
"""tri_arch_deconv_graph_csp1.py -- NumPy, scalar-first quaternions."""
import numpy as np

U = np.full(4, 0.5)
RHO, Q = 0.965, 0.04


def mul(a, b):
    w, x, y, z = np.moveaxis(a, -1, 0)
    r, i, j, k = np.moveaxis(b, -1, 0)
    return np.stack((w*r-x*i-y*j-z*k, w*i+x*r+y*k-z*j,
                     w*j-x*k+y*r+z*i, w*k+x*j-y*i+z*r), -1)


def prefix(op, *data):
    """Inclusive Brent-Kung scan. op(earlier, later) returns a tuple."""
    v = tuple(np.array(x, copy=True) for x in data)
    n = len(v[0])

    def stage(start, d):
        left = slice(start-d, n-d, 2*d)
        right = slice(start, n, 2*d)
        out = op(tuple(x[left] for x in v), tuple(x[right] for x in v))
        for x, y in zip(v, out, strict=True):
            x[right] = y

    d = 1
    while 2*d <= n:
        stage(2*d-1, d)
        d *= 2
    d //= 2
    while d:
        if 3*d <= n:
            stage(3*d-1, d)
        d //= 2
    return v


def affine(l, r):
    a, b = l
    c, d = r
    return mul(c, a), mul(c, b) + d


def lift(l, r):
    """Bottom row stores two quaternion coefficients and a multiplier."""
    C, B, a = l
    D, E, b = r
    M = D @ C
    F = C.swapaxes(1, 2) @ E + mul(b[:, None], B)
    s = M.max((1, 2))
    return M/s[:, None, None], F/s[:, None, None], mul(b, a)/s[:, None]


def observe(z, r):
    """H already undone. Initial mean and covariance zero."""
    f = RHO**2
    C = np.stack((r*f, r*Q, np.full_like(r, f), Q+r), 1).reshape(-1, 2, 2)
    B = np.stack((f*z, Q*z), 1)
    M, F, _ = prefix(lift, C, B, r[:, None]*RHO*U)
    p = M[:, 0, 1]/M[:, 1, 1]
    m = F[:, 1]/M[:, 1, 1, None]
    return m, p


class Graph:
    """Directed positive integers. Zero deletes. None denotes infinity."""
    def __init__(self, n):
        self.n = n
        self.edges = {}
        self.kv = {}

    def tick(self, event, shift=0):
        u, v, w, s, t = event
        if w < 0 or not all(0 <= i < self.n for i in (u, v, s, t)):
            raise ValueError("bad event")
        key = ((u+shift) % self.n, (v+shift) % self.n)
        if w:
            self.edges[key] = w
        else:
            self.edges.pop(key, None)
        parent = list(range(self.n))

        def root(i):
            while i != parent[i]:
                parent[i] = parent[parent[i]]
                i = parent[i]
            return i

        self.forest = []
        for i, j in self.edges:
            a, b = root(i), root(j)
            if a != b:
                parent[a] = b
                self.forest.append((i, j))
        d = [None]*self.n
        d[s] = 0
        for _ in range(self.n-1):
            old = d.copy()
            for (i, j), cost in self.edges.items():
                if old[i] is not None:
                    h = old[i] + cost
                    if d[j] is None or h < d[j]:
                        d[j] = h
        self.kv[s, t] = (d[t], root(s) == root(t))
        return self.kv[s, t]


def run(n, letters, events, y, r, reverse=False, shift=0):
    def compose(l, h):
        a, b = (h[0], l[0]) if reverse else (l[0], h[0])
        return (np.take_along_axis(b, a, axis=1),)

    perm, = prefix(compose, letters)
    g = Graph(n)
    ans = [g.tick(e, shift) for e in events]
    code = np.array([-1 if d is None else d for d, _ in ans])
    axis = (perm[:, 0] + 2*perm[:, 1] + code) % 4
    inv = np.eye(4)[axis] * np.array([1., -1., -1., -1.])
    z = mul(inv, y)
    m, p = observe(z, r)
    return perm, ans, z, m, p


class PathTree:
    """Power-of-two number of width-k directed layers. Use int and np.inf."""
    @staticmethod
    def join(a, b):
        return np.min(a[:, :, None] + b[None, :, :], axis=1)

    def __init__(self, layers):
        n = len(layers)
        if n == 0 or n & (n-1):
            raise ValueError("layer count")
        self.n = n
        self.tree = [None]*n + [np.array(x, dtype=object) for x in layers]
        for i in range(n-1, 0, -1):
            self.pull(i)

    def pull(self, i):
        self.tree[i] = self.join(self.tree[2*i], self.tree[2*i+1])

    def replace(self, i, layer):
        j = self.n+i
        self.tree[j] = np.array(layer, dtype=object)
        while j > 1:
            j //= 2
            self.pull(j)
        return self.tree[1]


def add_bits(x, y, n):
    if n < 1 or min(x, y) < 0 or max(x, y) >= 1 << n:
        raise ValueError("operand outside width")
    bits = lambda t: np.array([(t >> i) & 1 for i in range(n)])
    a, b = bits(x), bits(y)
    p = a ^ b

    def carry(l, r):
        return r[0] & l[0], r[1] | (r[0] & l[1])

    _, c = prefix(carry, p, a & b)
    return sum(int(t) << i for i, t in enumerate(np.r_[p, 0] ^ np.r_[0, c]))


def horner(coeff, x, modulus=None):
    h = 0
    for v in coeff:
        h = h*x + v
        if modulus is not None:
            h %= modulus
    return h


def same_poly(a, b):
    return all(horner(a, i) == horner(b, i) for i in range(max(len(a), len(b))))


def route(logits, values, adj):
    """Hard forward, softmax surrogate VJP for logits, frozen candidates."""
    p = np.exp(logits - np.max(logits))
    p /= p.sum()
    return values[np.argmax(logits)], p * ((values - p @ values) @ adj)
```

---

# 10. Complete verifier and benchmark suite

Save the following block as `verify_cloud_u7.py` in the same directory.

```python
"""verify_cloud_u7.py -- run with Python 3.10+ and NumPy."""
import ast
import heapq
import inspect
import sys
import numpy as np
import tri_arch_deconv_graph_csp1 as a

L, N = 512, 18
rho, q = a.RHO, a.Q
I = np.eye(4)
H = np.array([I, I[[1, 0, 3, 2]]*np.array([-1, 1, -1, 1])[:, None],
              I[[2, 3, 0, 1]]*np.array([-1, 1, 1, -1])[:, None],
              I[[3, 2, 1, 0]]*np.array([-1, -1, 1, 1])[:, None]])
T = H.sum(0)/2


def check(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def oracle(edges, s, t):
    adj = [[] for _ in range(N)]
    weak = [set() for _ in range(N)]
    for (i, j), w in edges.items():
        adj[i].append((j, w))
        weak[i].add(j)
        weak[j].add(i)
    todo, seen = [s], {s}
    while todo:
        for j in weak[todo.pop()] - seen:
            seen.add(j)
            todo.append(j)
    queue, done = [(0, s)], {}
    while queue:
        cost, i = heapq.heappop(queue)
        if i not in done:
            done[i] = cost
            for j, w in adj[i]:
                heapq.heappush(queue, (cost+w, j))
    return done.get(t), t in seen


def sample(rng):
    letters = np.array([rng.permutation(5) for _ in range(L)])
    p = list(range(5))
    edges = {}
    states, events, truth, x, frames = [], [], [], [], []
    prev = np.zeros(4)
    for perm in letters:
        p = [int(perm[i]) for i in p]
        states.append(p)
        if len(edges) >= 30 or (len(edges) >= 12 and rng.random() < .49):
            u, v = list(edges)[int(rng.integers(len(edges)))]
            del edges[u, v]
            w = 0
        else:
            u, v = map(int, rng.choice(N, 2, replace=False))
            w = int(rng.integers(1, 10))
            edges[u, v] = w
        s, t = map(int, rng.choice(N, 2, replace=False))
        events.append((u, v, w, s, t))
        d, weak = oracle(edges, s, t)
        truth.append((d, weak))
        frames.append(H[(p[0]+2*p[1]+(-1 if d is None else d)) % 4])
        prev = rho*T @ prev + np.sqrt(q)*rng.normal(size=4)
        x.append(prev)
    x, frames = np.array(x), np.array(frames)
    sd = rng.permutation(np.tile([.12, 1.25], L//2))
    delta = .48
    r = sd**2 + delta**2/12
    clean = np.einsum("tij,tj->ti", frames, x)
    y = clean + sd[:, None]*rng.normal(size=x.shape)
    u = delta*(rng.random(x.shape)-.5)
    y = delta*np.rint((y+u)/delta)-u
    z = np.einsum("tji,tj->ti", frames, y)
    return letters, events, np.array(states), truth, x, y, r, z


def serial(z, r):
    m, P = np.zeros(4), np.zeros((4, 4))
    out, var = [], []
    for v, noise in zip(z, r):
        m = rho*T @ m
        P = rho**2*T @ P @ T.T + q*I
        K = np.linalg.solve(P+noise*I, P)
        m = m + K @ (v-m)
        P = (I-K) @ P
        out.append(m)
        var.append(P[0, 0])
    return np.array(out), np.array(var)


def controls(z, r, beta):
    lag = np.arange(L)[:, None] - np.arange(L)
    power = rho**np.maximum(lag, 0)
    rot = np.array([np.linalg.matrix_power(T, i) for i in range(L)])
    aligned = np.einsum("tji,tj->ti", rot, z)

    def output(w):
        return np.einsum("tij,tj->ti", rot, (w*power) @ aligned)

    def score(w):
        tail = np.cumsum(w[:, ::-1], 1)[:, ::-1]
        risk = np.sum(power**2 * (w*w*r + q*(1-tail)**2)*(lag >= 0), 1)
        return output(w), risk.mean()

    p = 0.
    for _ in range(L):
        pred = rho**2*p + q
        k = pred/(pred+r.mean())
        p = (1-k)*pred
    ema = np.tril(k*(1-k)**np.maximum(lag, 0))
    att = np.tril(np.exp(-lag/2)/r)
    att /= att.sum(1, keepdims=True)
    c = np.cumsum(np.log1p(-beta))
    w = np.tril(beta*np.exp(c[:, None]-c[None, :]))
    check(np.max(abs(w.sum(1)+np.exp(c)-1)) < 1e-12, "mass")
    logits = np.where(lag >= 0, aligned @ aligned.T/2 - lag/2 - np.log(r), -np.inf)
    dot = np.exp(logits-logits.max(1, keepdims=True))
    dot /= dot.sum(1, keepdims=True)
    return score(ema), score(att), score(w), output(dot)


def growth(z, beta, m, x, answers):
    # Two identical new branches, each with one head and one graph read.
    slots = [{i: bit for i, bit in enumerate(answers)} for _ in range(2)]

    def branch(slot, t, g):
        reads = np.array([slot[i] for i in range(L)])
        A = (np.exp(t)*rho*(1-beta))[:, None]*a.U
        h = a.prefix(a.affine, A, beta[:, None]*z)[1]
        v = 1/(1+np.exp(-g))
        out = h[:, 0] + v*reads
        dh = a.prefix(a.affine, A, a.mul(A, np.vstack((np.zeros(4), h[:-1]))))[1]
        return out, np.array([dh[:, 0], v*(1-v)*reads])

    def loss(w):
        plus, J = branch(slots[0], *w[:2])
        minus, K = branch(slots[1], *w[2:])
        err = (m[:, 0]+(plus-minus))-x[:, 0]
        return np.mean(err**2)/2, np.vstack((J, -K)) @ err/L

    w = np.zeros(4)
    old = np.mean((m[:, 0]-x[:, 0])**2)/2
    birth, grad = loss(w)
    D = 1e-5*np.eye(4)
    fd = np.array([(loss(d)[0]-loss(-d)[0])/2e-5 for d in D])
    check(birth == old and np.min(abs(grad)) > 1e-9, "birth")
    check(np.max(abs(fd-grad)) < 1e-8, "gradient")
    check(loss(w-.01*grad)[0] < birth, "step")
    single = branch(slots[0], 0., 0.)[0]
    shock = np.mean((m[:, 0]+single-x[:, 0])**2)/2-old
    check(abs(shock) > 1e-5, "uncancelled birth")
    return birth-old, grad[:2], shock


def extras(rng):
    A, B = rng.normal(size=(2, 1025, 4))
    A /= np.linalg.norm(A, axis=1, keepdims=True)
    A[1::2] *= .997
    a1, b1 = a.prefix(a.affine, A, B)
    v, h = I[0], np.zeros(4)
    err = 0.
    for i, (u, b) in enumerate(zip(A, B)):
        mat = np.einsum("i,ijk->jk", u, H)
        v, h = mat @ v, mat @ h + b
        err = max(err, abs(v-a1[i]).max(), abs(h-b1[i]).max())
    check(err < 1e-12, "noncommuting scan")
    for _ in range(64):
        x, y = (int.from_bytes(rng.bytes(16), "little") for j in range(2))
        check(a.add_bits(x, y, 128) == x+y, "carry")
        check(a.horner([x, 3, y], 11, 97) == (121*x+33+y) % 97, "mod")
    check(a.add_bits(2**128-1, 1, 128) == 2**128, "full carry")
    check(a.same_poly([0, 1, 2], [1, 2]) and
          not a.same_poly([1, 0], [0]), "polynomial")
    logits = np.array([0., 1.])
    hard, grad = a.route(logits, I[:2], I[0])
    check(np.array_equal(hard, I[1]) and abs(grad[0]-np.e/(1+np.e)**2) < 1e-14,
          "surrogate")
    return err


def dynamic(rng, letters):
    # Each layer has one outgoing edge per wire.
    perm = letters.copy()
    costs = rng.integers(1, 10, perm.shape)

    def layer(i):
        w = np.full((5, 5), np.inf, dtype=object)
        w[np.arange(5), perm[i]] = costs[i].tolist()
        return w

    tree = a.PathTree([layer(i) for i in range(L)])
    tested = 0
    for i in rng.permutation(L):
        perm[i] = rng.permutation(5)
        costs[i] = rng.integers(1, 10, 5)
        row = tree.replace(int(i), layer(i))[0]
        j, d = 0, 0
        for p, c in zip(perm, costs):
            d += int(c[j])
            j = p[j]
        check(row[j] == d and sum(row != np.inf) == 1, "dynamic min-plus")
        tested += 1
    return tested


def trial(seed):
    rng = np.random.default_rng(seed)
    letters, events, states, truth, x, y, r, ref = sample(rng)
    p, ans, z, m, var = a.run(N, letters, events, y, r)
    def counts(result):
        pairs = list(zip(result, truth, strict=True))
        return (sum((d is None) == (e is None) for (d, _), (e, _) in pairs),
                sum(d == e for (d, _), (e, _) in pairs),
                sum(b == c for (_, b), (_, c) in pairs))

    group = np.all(p == states, 1).sum()
    conn, path, weak = counts(ans)
    check(group == conn == path == weak == L, "exact tasks")
    check(np.array_equal(z, ref), "unmix")
    directed = np.array([d is not None for d, _ in ans])
    check(50 < directed.sum() < L-50 and sum(e[2] == 0 for e in events) > 100,
          "coverage")
    m0, v0 = serial(ref, r)
    beta = var/r
    A = (rho*(1-beta))[:, None]*a.U
    h = a.prefix(a.affine, A, beta[:, None]*z)[1]
    (ema, re), (att, ra), (equal, rk), dot = controls(z, r, beta)
    diff = max(abs(m-m0).max(), abs(var-v0).max(), abs(m-h).max(),
               abs(m-equal).max(), abs(rk-var.mean()))
    check(diff < 1e-12 and np.all((beta > 0) & (beta < 1)), "observer")
    badp, _, _, pm, _ = a.run(N, letters, events, y, r, reverse=True)
    _, badg, _, gm, _ = a.run(N, letters, events, y, r, shift=1)
    _, _, _, rm, _ = a.run(N, letters, events, y, r[::-1])
    hits = np.all(badp == states, 1).sum()
    reach, dist, _ = counts(badg)
    check(hits < L//10 and dist <= reach < .9*L, "routing nulls")
    mse = lambda v: np.mean((x-v)**2)
    db = lambda v: 10*np.log10(v)
    base = mse(m)
    gains = [db(mse(v)/base) for v in (z, ema, att, dot, pm, gm, rm)]
    check(np.all(np.isfinite(gains)) and min(gains) > 0, "SNR")
    check(abs(base/rk-1) < .25 and rk < min(re, ra), "risk")
    jump, grad, shock = growth(z, beta, m, x, directed.astype(float))
    err = extras(rng)
    tested = dynamic(rng, letters)
    check(tested == L, "tree count")
    print(f"seed={seed} S5={group}/{L} reach={conn}/{L} dist={path}/{L} "
          f"weak={weak}/{L} tree={tested}/{L} "
          f"reachable={directed.sum()} nullHits={hits},{reach},{dist}")
    print(f"scan={err:.3e} observer={diff:.3e} jump={jump:.1f} "
          f"grad={grad[0]:+.6e},{grad[1]:+.6e} step=down singleJump={shock:.6f}")
    print(f"mse={base:.6f} risk={rk:.6f} SNR={db(np.mean(x*x)/base):.3f} "
          f"expectedGain={db(re/rk):.3f},{db(ra/rk):.3f}")
    print("gain(raw,EMA,att,dot,order,slots,noise)=" +
          ",".join(f"{g:.3f}" for g in gains) + " PASS")


if __name__ == "__main__":
    for mod in (a, sys.modules[__name__]):
        tree = ast.parse(inspect.getsource(mod))
        check(not any(isinstance(v, ast.Assert) for v in ast.walk(tree)), "assert")
    print("Python", sys.version.split()[0], "NumPy", np.__version__, "asserts=0")
    for seed in (17, 29, 43):
        trial(seed)
    print("R4 3/3 PASS")
```

---

# 11. Reproduction commands and execution receipts

## 11.1 Local execution

With Python 3.12 and NumPy installed, run

```bash
export OPENBLAS_NUM_THREADS=1
export OMP_NUM_THREADS=1

python3 -B verify_cloud_u7.py | tee cloud_u7.stdout

python3 -B -O verify_cloud_u7.py

sha256sum tri_arch_deconv_graph_csp1.py
sha256sum verify_cloud_u7.py
sha256sum cloud_u7.stdout
```

For the exact NumPy version used in the run,

```bash
python3 -m pip install numpy==2.3.5
```

Save both source blocks with UTF-8 encoding, LF line endings and a final newline.

Different CPU vectorization, BLAS libraries or NumPy versions can alter floating-point last digits.

## 11.2 Verbatim execution stdout

The following is the captured verifier stdout from the cloud run.

```text
Python 3.12.14 NumPy 2.3.5 asserts=0
seed=17 S5=512/512 reach=512/512 dist=512/512 weak=512/512 tree=512/512 reachable=99 nullHits=8,361,340
scan=7.994e-14 observer=5.174e-14 jump=0.0 grad=-2.524267e-03,-8.535414e-04 step=down singleJump=0.351140
mse=0.059222 risk=0.054106 SNR=9.706 expectedGain=4.172,0.474
gain(raw,EMA,att,dot,order,slots,noise)=11.270,3.594,0.225,8.353,9.877,5.780,7.904 PASS
seed=29 S5=512/512 reach=512/512 dist=512/512 weak=512/512 tree=512/512 reachable=84 nullHits=14,371,355
scan=9.237e-14 observer=5.584e-14 jump=0.0 grad=-1.010808e-02,-7.262098e-04 step=down singleJump=0.312099
mse=0.049589 risk=0.053390 SNR=10.852 expectedGain=4.230,0.650
gain(raw,EMA,att,dot,order,slots,noise)=11.950,4.298,0.511,9.026,10.845,6.888,8.807 PASS
seed=43 S5=512/512 reach=512/512 dist=512/512 weak=512/512 tree=512/512 reachable=98 nullHits=12,355,323
scan=9.948e-14 observer=7.061e-14 jump=0.0 grad=-3.784431e-02,-1.243335e-03 step=down singleJump=0.370244
mse=0.053408 risk=0.053337 SNR=10.604 expectedGain=4.237,0.250
gain(raw,EMA,att,dot,order,slots,noise)=11.586,4.134,0.284,8.601,10.792,7.402,8.727 PASS
R4 3/3 PASS
```

## 11.3 SHA-256 receipts

These hashes were computed from the executed source strings and captured stdout.

```text
47ffd685621169d171b5d7271a64552f4f01b7606cc984b6b45afa8bc3400355  tri_arch_deconv_graph_csp1.py
60fcdefbc6a9969c2dbf7c8b306624299eaace9ada7f2becd2db209d3c9c4d8c  verify_cloud_u7.py
e1c16b4c852a27c056e0dff506637be08b70853a93124bd960043303988d3f84  cloud_u7.stdout
```

Normal Python and optimized `python -O` produced identical verifier stdout.

I also executed supplementary boundary checks.

```text
nonempty prefix lengths 1..2048 PASS
carry exhaustive widths 1..5 PASS
KV overwrite and delete PASS
```

---

# 12. Results and ablations

## 12.1 Exact computation

**N1 — cloud measurements**

| Task | Seed 17 | Seed 29 | Seed 43 | Total |
|---|---:|---:|---:|---:|
| \(S_5\) prefixes | 512/512 | 512/512 | 512/512 | **1536/1536** |
| Directed reachability | 512/512 | 512/512 | 512/512 | **1536/1536** |
| Shortest distance | 512/512 | 512/512 | 512/512 | **1536/1536** |
| Weak connectivity | 512/512 | 512/512 | 512/512 | **1536/1536** |
| Dynamic min-plus updates | 512/512 | 512/512 | 512/512 | **1536/1536** |

The primary graph benchmark included 281 reachable source-target queries across the three streams. The remaining queries were unreachable.

The weaker graph null therefore benefits from class imbalance. Exact distance agreement and agreement against the independent reference remain the primary tests.

## 12.2 Numerical and growth results

| Metric | Seed 17 | Seed 29 | Seed 43 |
|---|---:|---:|---:|
| Maximum quaternion scan discrepancy | \(7.994\times10^{-14}\) | \(9.237\times10^{-14}\) | \(9.948\times10^{-14}\) |
| Maximum observer discrepancy | \(5.174\times10^{-14}\) | \(5.584\times10^{-14}\) | \(7.061\times10^{-14}\) |
| Birth loss change | **0.0** | **0.0** | **0.0** |
| New head gradient | −0.002524 | −0.010108 | −0.037844 |
| New graph-read gradient | −0.000854 | −0.000726 | −0.001243 |
| Uncancelled birth shock | +0.351140 | +0.312099 | +0.370244 |
| First gradient step | Down | Down | Down |

The maximum measured quaternion scan discrepancy was below one tenth of the requested \(10^{-12}\) tolerance.

The graph gradient concerns its newly allocated read gate. Integer edge identities and discrete pointer choices are not claimed to possess ordinary differentiable derivatives.

## 12.3 Signal-recovery results

All SNR values are in dB. Each gain compares the competing estimator's measured MSE to the observer's MSE.

| Metric | Seed 17 | Seed 29 | Seed 43 |
|---|---:|---:|---:|
| Observer MSE | 0.059222 | 0.049589 | 0.053408 |
| Predicted observer risk | 0.054106 | 0.053390 | 0.053337 |
| Observer output SNR | 9.706 | 10.852 | 10.604 |
| Gain over aligned raw measurement | +11.270 | +11.950 | +11.586 |
| Gain over fixed-gain EMA | +3.594 | +4.298 | +4.134 |
| Gain over positional softmax | +0.225 | +0.511 | +0.284 |
| Gain over dot-product softmax | +8.353 | +9.026 | +8.601 |
| Analytical gain over EMA | +4.172 | +4.230 | +4.237 |
| Analytical gain over positional softmax | +0.474 | +0.650 | +0.250 |

The mean measured gain against EMA was approximately **4.009 dB**.

The mean measured gain against inverse-variance positional attention was approximately **0.340 dB**.

The much smaller advantage against the reliability-aware positional softmax is scientifically informative. A baseline incorporating the correct frame and a substantial portion of the channel model can approach the optimal linear estimator.

The calibrated dense estimator matched the observer within the numerical discrepancies reported above.

## 12.4 Matched null controls

| Null | Seed 17 | Seed 29 | Seed 43 |
|---|---:|---:|---:|
| Reversed-order correct \(S_5\) prefixes | 8/512 | 14/512 | 12/512 |
| Misaligned graph reach answers | 361/512 | 371/512 | 355/512 |
| Misaligned graph distances | 340/512 | 355/512 | 323/512 |
| SNR gain over wrong group order | +9.877 | +10.845 | +10.792 |
| SNR gain over misaligned graph slots | +5.780 | +6.888 | +7.402 |
| SNR gain over reversed reliability | +7.904 | +8.807 | +8.727 |

All three discrete or calibration degradations materially damaged reconstruction.

The coupling was intentional. This establishes that the branches participate in a common computation. It does not establish that the same degree of coupling arises naturally in language.

## 12.5 Fault-injection checks

I separately mutated the in-memory implementation six times and ran the optimized verifier.

| Injected fault | Exit code | Observed failure |
|---|---:|---|
| Reverse normal permutation composition | 1 | `RuntimeError: exact tasks` |
| Add one to every relaxed edge cost | 1 | `RuntimeError: exact tasks` |
| Remove persistence from lifted transition | 1 | `RuntimeError: observer` |
| Reverse min-plus tree operands | 1 | `RuntimeError: dynamic min-plus` |
| Replace binary generate AND with OR | 1 | `RuntimeError: carry` |
| Add the paired birth branches | 1 | `RuntimeError: birth` |

The verifier detected all six intentionally introduced faults.

---

# 13. Hardware roofline and implementation specification

## 13.1 Target hardware assumptions

**N1 — analytical estimates, unmeasured on these devices**

The reference RTX 3080 below is the 10 GB configuration. The M1 Max estimate assumes the 32-core GPU configuration.

| Property | RTX 3080 10 GB | Apple M1 Max 32-core |
|---|---:|---:|
| Nominal FP32 peak | 29.8 TFLOP/s | Approximately 10.4 TFLOP/s |
| Nominal memory bandwidth | 760 GB/s | Up to 400 GB/s shared |
| FP32 ridge point | 39.2 FLOP/byte | Approximately 26 FLOP/byte |
| Preferred programming interface | Triton/CUDA | Metal/MLX |
| FP64 correctness oracle | CPU or CUDA | CPU |

The M1 Max bandwidth is shared with other system workloads.

None of the device throughput numbers below are measured benchmark results.

## 13.2 Affine quaternion arithmetic count

One Hamilton product uses

\[
16\text{ multiplications}+12\text{ additions}=28\text{ FLOPs}.
\]

An affine composition requires

\[
a_{21}=a_2a_1,
\]

\[
b_{21}=a_2b_1+b_2.
\]

Thus

\[
F_{\mathrm{combine}}=28+28+4=60.
\]

Applying a transition to a known state costs

\[
F_{\mathrm{apply}}=28+4=32.
\]

### One-tile scan

A state-only balanced tree with \(B\) tokens can use \(B-1\) affine compositions followed by \(B\) state applications.

\[
F_{\mathrm{tile}}=60(B-1)+32B=92B-60.
\]

In FP32, an ideal fused tile reads eight coefficients and writes four state coordinates per token-head.

\[
M_{\mathrm{tile}}=48B\text{ bytes}.
\]

The large-\(B\) arithmetic intensity is approximately

\[
I_{\mathrm{tile}}\approx\frac{92}{48}=1.92
\quad\mathrm{FLOP/byte}.
\]

### Long sequence with tile summaries

One possible implementation uses:

1. A reduction kernel producing one affine summary per tile.
2. A scan over tile summaries.
3. A second pass reading the original coefficients and producing states.

Ignoring lower-order tile-summary traffic,

\[
F_{\mathrm{long}}\approx152
\]

FLOPs per token-head and

\[
M_{\mathrm{long}}\approx80
\]

bytes per token-head.

Therefore,

\[
I_{\mathrm{long}}\approx1.90
\quad\mathrm{FLOP/byte}.
\]

Both devices are expected to be strongly bandwidth-sensitive for this implementation.

## 13.3 Ideal throughput ceilings

The roofline relation is

\[
T_{\mathrm{token-head}}
\leq
\min\left(
\frac{P_{\mathrm{peak}}}{F},
\frac{B_{\mathrm{peak}}}{M}
\right).
\]

| FP32 scan implementation | RTX 3080 | M1 Max |
|---|---:|---:|
| Ideal one-tile bandwidth ceiling | 15.83 billion token-heads/s | 8.33 billion token-heads/s |
| Ideal two-pass long-stream ceiling | 9.50 billion token-heads/s | 5.00 billion token-heads/s |

These calculations omit coefficient generation, normalization, lifted covariance processing, graph operations, backward propagation, launch overhead, cache effects, register spills and synchronization.

The actual end-to-end token throughput will be lower.

The lifted observer has a larger summary and a different arithmetic count. The preceding estimates apply specifically to the affine quaternion backbone.

---

## 13.4 RTX 3080 Triton port

### Memory layout

Use time-contiguous structure-of-arrays storage.

```text
A:     [batch, heads, 4, length]
B:     [batch, heads, 4, length]
H:     [batch, heads, 4, length]
Gain:  [batch, heads, length]
```

A candidate tile size is 128 or 256 sequence positions.

For each component, contiguous lanes load contiguous times.

Padding transitions must represent the identity.

\[
a_{\mathrm{pad}}=(1,0,0,0),\qquad
b_{\mathrm{pad}}=(0,0,0,0).
\]

Zero-padding the multiplicative coefficient would erase historical state.

### Triton combine contract

A Triton associative scan should receive the eight scalar components of each affine pair.

The combination order is critical.

```text
combine(earlier, later):
    a = Hamilton(later.a, earlier.a)
    b = Hamilton(later.a, earlier.b) + later.b
    return (a, b)
```

Use a tuple-based `tl.associative_scan` correctness implementation first. A customized work-efficient tree can subsequently be benchmarked against the analytical operation counts.

A direct implementation plan is:

```text
Kernel A
    One program per batch/head/time-tile
    Load coefficient streams
    Reduce affine pairs
    Store one tile summary

Kernel B
    Scan tile summaries
    Produce entering state for every tile

Kernel C
    Reload coefficient streams
    Execute local prefix computation
    Apply entering state
    Write four output components
```

Separate kernel launches provide the required inter-tile dependency ordering.

A single-kernel design requires an explicitly correct global coordination mechanism.

### Precision policy

- Begin with FP32 accumulation.
- Keep normalization and gain computation in FP32.
- Evaluate FP16/BF16 storage only after establishing accumulated error.
- Avoid uncontrolled fast-math approximations in the correctness implementation.
- Preserve exact integer storage for group elements and graph distances.
- Compare CUDA output to the supplied CPU FP64 oracle.

The \(10^{-12}\) FP64 threshold should not be carried over unchanged to FP32.

### Backward scan

Given upstream output gradient \(g_t^{\mathrm{local}}\),

\[
g_t=g_t^{\mathrm{local}}+\overline{a_{t+1}}\otimes g_{t+1}.
\]

The local parameter gradients under the real quaternion inner product are

\[
\nabla_{b_t}\mathcal L=g_t,
\]

\[
\nabla_{a_t}\mathcal L=g_t\otimes\overline{h_{t-1}}.
\]

The temporal adjoint is another affine associative scan, evaluated in reverse chronological order.

For normalized quaternion parameters, include the normalization Jacobian

\[
\frac{\partial u}{\partial v}
=
\frac{I-uu^\top}{\|v\|}.
\]

A memory-efficient training implementation can checkpoint tile-boundary states and recompute internal states during backward propagation.

### Graph kernels

For a sparse Bellman–Ford kernel, store incoming edges in CSR by destination.

Use

```text
row_ptr[V+1]
source[E]
weight[E]
distance_old[V]
distance_new[V]
predecessor[V]
```

Each destination performs a reduction over its incoming edges using the preceding distance buffer.

Use a deterministic tie key such as

\[
(\text{distance},\text{source ID},\text{edge ID}).
\]

Use two distance buffers for synchronous relaxations.

The representation must prove that finite distances fit within its selected integer range. With nonnegative weights bounded by \(W_{\max}\), a finite shortest simple path is bounded by

\[
(V-1)W_{\max}.
\]

Guard additions involving infinity. Reserve a wider integer type or host fallback if necessary.

For the 18-vertex cloud benchmark, per-query GPU launches may cost more than the computation. Batch many independent streams or keep such tiny graphs on the host.

---

## 13.5 Apple M1 Max Metal/MLX port

### Kernel organization

Use MLX custom Metal kernels or a small Metal compute library providing the same interfaces as the Triton kernels.

The affine pair is naturally represented with two `float4` vectors.

```metal
struct Affine {
    float4 a;
    float4 b;
};

inline float4 qmul(float4 a, float4 b) {
    return float4(
        a.x*b.x - a.y*b.y - a.z*b.z - a.w*b.w,
        a.x*b.y + a.y*b.x + a.z*b.w - a.w*b.z,
        a.x*b.z - a.y*b.w + a.z*b.x + a.w*b.y,
        a.x*b.w + a.y*b.z - a.z*b.y + a.w*b.x
    );
}

inline Affine compose(Affine earlier, Affine later) {
    Affine result;
    result.a = qmul(later.a, earlier.a);
    result.b = qmul(later.a, earlier.b) + later.b;
    return result;
}
```

This is an implementation specification for the primitive. It was not compiled or benchmarked in the cloud run.

### Execution strategy

- Query the Metal pipeline's `threadExecutionWidth`.
- Perform subgroup scans with SIMD shuffle operations.
- Store subgroup summaries in threadgroup memory.
- Use threadgroup barriers before consuming summaries.
- Dispatch additional kernels for inter-threadgroup prefix propagation.
- Retain FP32 accumulator precision.
- Evaluate CPU graph execution and GPU batch execution separately.

The shared-memory architecture can reduce explicit transfer overhead for small CPU graph workloads. Synchronization and resource contention still matter.

For arbitrary-precision integers and the FP64 oracle, use the CPU.

### Cross-platform acceptance tests

Both ports should first satisfy:

1. Exact permutation and integer graph parity.
2. Identity-padding correctness at arbitrary sequence lengths.
3. Agreement with serial FP32 and FP64 references.
4. Correct chronological and reversed scan ordering.
5. Correct gradients against finite differences on short streams.
6. Measured memory bandwidth and register occupancy.
7. Separate prefill and decode measurements.
8. End-to-end timing including routing and graph synchronization.

---

# 14. Recommended next local laboratory experiment

The highest-value follow-up is a controlled test of whether the theoretical contraction mechanism repairs the natural-language weakness observed in SOP-25.

## 14.1 Factorial ablation

| Arm | Sequence state | Observation calibration | Exact graph |
|---|---|---|---|
| A | DiagLinearSSM | None | No |
| B | Unitary quaternion | None | No |
| C | Contractive quaternion | Learned scalar gates | No |
| D | Contractive quaternion | Predictive variance and measurement variance | No |
| E | Same as D | Same as D | Dynamic sparse |
| F | Same as E | Same as D | Endpoint-misaligned null |

Maintain equal recurrent memory where possible, and separately report parameter count, FLOPs, measured wall time, and achieved training steps.

Use the PI's existing three-seed Door 23 procedure for comparison. Retain the differential-learning-rate growth schedule as a separate experimental factor.

## 14.2 Essential outcome measures

### Language

- Validation bits per byte.
- Equal-wall-clock and equal-update comparisons.
- Long-range recovery after irrelevant distractors.
- Performance versus context length.

### Exact computation

- \(S_5\) product accuracy at lengths up to 16,384.
- Dynamic reachability with insertion and deletion.
- Exact integer carry chains.
- Router accuracy and execution accuracy conditional on correct routing.
- End-to-end answer accuracy.

### Observer calibration

- Negative log likelihood under the specified observation model.
- Innovation covariance error.
- Estimated variance versus empirical squared error.
- Recovery under held-out noise schedules.
- Calibration under correlated and biased interference.

### Capacity growth

- Exact prediction change at birth.
- Training-loss change at birth.
- First-step gradient norms by branch.
- Time until newborn gates contribute materially.
- Additional useful training steps at equal wall time.

The decisive result would be a language-model improvement that persists after matching parameter, memory and execution budgets, while maintaining exact symbolic performance and benefiting from correct graph routing.

The present experiment does not establish that result.

---

# 15. Mathematical and engineering references

The report uses established results from the following sources.

1. **Barrington, D. A. M. (1989).** Bounded-Width Polynomial-Size Branching Programs Recognize Exactly Those Languages in NC¹. *Journal of Computer and System Sciences*, 38(1), 150–164.

2. **Hesse, W., Allender, E., and Barrington, D. A. M. (2002).** Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication. *Journal of Computer and System Sciences*, 65(4), 695–716.

3. **Merrill, W., and Sabharwal, A. (2023).** The Parallelism Tradeoff: Limitations of Log-Precision Transformers. *Transactions of the Association for Computational Linguistics*.

4. **Blelloch, G. E. (1990).** Prefix Sums and Their Applications. Carnegie Mellon University Technical Report CMU-CS-90-190.

5. **Brent, R. P., and Kung, H. T. (1982).** A Regular Layout for Parallel Adders. *IEEE Transactions on Computers*, C-31(3), 260–264.

6. **Kalman, R. E. (1960).** A New Approach to Linear Filtering and Prediction Problems. *Journal of Basic Engineering*, 82(1), 35–45.

7. **Wiener, N. (1949).** *Extrapolation, Interpolation, and Smoothing of Stationary Time Series*.

8. **Tikhonov, A. N., and Arsenin, V. Y. (1977).** *Solutions of Ill-Posed Problems*.

9. **Schuchman, L. (1964).** Dither Signals and Their Effect on Quantization Noise. *IEEE Transactions on Communication Technology*, 12(4), 162–165.

10. **Tarjan, R. E. (1975).** Efficiency of a Good But Not Linear Set Union Algorithm. *Journal of the ACM*, 22(2), 215–225.

11. **Chen, T., Goodfellow, I., and Shlens, J. (2016).** Net2Net: Accelerating Learning via Knowledge Transfer. *ICLR*.

12. **Bengio, Y., Léonard, N., and Courville, A. (2013).** Estimating or Propagating Gradients Through Stochastic Neurons for Conditional Computation. arXiv:1308.3432.

These references establish the relevant foundations. I have not performed an exhaustive prior-art review of the particular joint projective quaternion formulation.

---

# 16. Final research verdict

| Research objective | Verdict |
|---|---|
| Associative contractive quaternion transition | **PROVED** |
| Exact selective-forgetting identity | **PROVED** |
| Exact \(S_5\) state-tracking co-processor | **PROVED AND EXECUTED** |
| Unconditional separation from specified finite triangular trackers | **PROVED** |
| Universal separation from \(\mathrm{TC}^0\) Transformers | **CONDITIONAL** |
| Dynamic bounded-width min-plus paths in \(O(L\log L)\) aggregate work | **PROVED AND EXECUTED** |
| General dynamic graph linear-time guarantee | **UNSUPPORTED** |
| Exact carry arithmetic | **EXECUTED** |
| Zero-shock paired growth | **PROVED AND EXECUTED** |
| First-step newborn gradient | **PROVED UNDER NONDEGENERACY AND EXECUTED** |
| LogDet-calibrated quaternion observer | **PROVED UNDER MODEL ASSUMPTIONS** |
| Joint covariance and quaternion-state associative scan | **PROVED AND EXECUTED** |
| Universal SNR superiority over attention | **FALSIFIED BY CONSTRUCTION** |
| SNR improvement against specified synthetic baselines | **3/3 PASS** |
| RTX 3080 and Apple M1 Max performance | **ANALYTICAL SPECIFICATION ONLY** |
| WikiText-2 improvement from the new architecture | **UNTESTED** |

The central architecture is summarized by

\[
\boxed{
\begin{aligned}
G_t&=\operatorname{ExactExecute}(G_{t-1},e_t),\\
z_t&=\mathcal H(G_t)^{-1}y_t,\\
v_t&=\rho_t^2p_{t-1}+q_t,\\
\beta_t&=\frac{v_t}{v_t+r_t},\\
p_t&=(1-\beta_t)v_t,\\
m_t&=\rho_t(1-\beta_t)u_t\otimes m_{t-1}
+\beta_tz_t.
\end{aligned}
}
\]

Here \(r_t\) is the effective variance in the normalized measurement frame.

The discrete lane supplies exact structural information. The observer estimates the latent state under calibrated uncertainty. Contractive quaternion dynamics preserve noncommuting transport while allowing controlled forgetting.

The strongest conclusion supported by the cloud results is that these mechanisms can execute together, with independently checked exact discrete answers, FP64 scan parity below \(10^{-12}\), exactly zero growth shock, nonzero newborn gradients, and measurable improvement in noisy-channel recovery.

**CLOUD-U7 synthetic reference verdict: R4 3/3 PASS.**