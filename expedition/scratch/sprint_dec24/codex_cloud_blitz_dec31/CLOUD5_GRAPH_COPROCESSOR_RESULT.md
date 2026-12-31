# Exact algebraic separation of soft attention and deterministic graph operators

## Executive verdict

The strongest defensible conclusion is that **deterministic graph operators provide a provable exactness and compositionality advantage under identifiable resource restrictions on soft attention.** A universal computational separation between polynomial-size, constant-depth transformers and deterministic graph operators would require resolving open problems in circuit complexity.

There is nevertheless a substantial collection of unconditional separation theorems, including exponential communication-matrix rank, pointer-chasing communication bounds, softmax dilution, interference bounds, and exact state-preservation laws.

I executed the finite verification suite in the cloud container using Python 3.12.14, with exclusively integer and `Fraction` arithmetic. All assertions passed in under one second.

### Executive verdict table

| Question | Exact result | Status |
|---|---|---|
| \(S_4\times\mathbb Z_2\) word composition | Derived length 3. Constant-depth polynomial-size modular circuits suffice. | Proved |
| \(A_5\) word composition | \(\mathsf{NC}^1\)-complete under local input projections. | Proved |
| Alternating-party group composition | Communication-matrix rank \(2^{L/4}\) for a restricted input family in both groups. | Proved |
| Universal constant-depth transformer obstruction for \(A_5\) | Would encounter the open \(\mathsf{TC}^0\) versus \(\mathsf{NC}^1\) problem under standard circuit abstractions. | Open |
| One-way two-hop pointer retrieval | At least \(N\log_2 N\) bits for arbitrary pointer-valued answers, for power-of-two \(N\). | Proved |
| Round-restricted pointer chasing | Deterministic wrong-starter protocol requires \(C\ge N/8-(k-1)(\log_2N+2)\) bits under the model below. | Proved |
| Sparse graph reachability | \(\Omega(N)\) deterministic communication bits for an explicit depth-two sparse graph family. | Proved |
| Softmax dilution | \(\beta\Delta>\ln((N-1)(1-\epsilon)/\epsilon)\) in the equal-gap worst case. | Exact |
| Uniform averaging with quantization | \(H(2^b-1)\ge L\) for exact parity under the specified monotone-summary model. | Proved |
| Soft averaging of discrete states | Pairwise distinguishability contracts by the Dobrushin coefficient. | Proved |
| Exact group-state transition | A permutation preserves all distinguishability and exact group invariants. | Proved |
| Certified deterministic routing | Zero erroneous state transitions when the certificate is sound. | Proved |
| Posterior-calibrated \(k\)-hop routing | Path success at least \(\prod_t[1+(m_t-1)\delta_t]/m_t\). | Sharp under stated assumptions |
| Abstention | Optimal when \(p_1<1-c\), for unit error loss and abstention cost \(c\). | Exact |
| Dense rank-\(r\) interference | Worst-row squared interference at least \((M-r)/r\). | Proved |
| Orthonormal salience | Squared coherence at least \((M-d)/(d(M-1))\) when \(M>d\). | Proved |
| Exact graph storage | Zero address interference for injective typed addressing. | Proved |
| Universal superiority of the composite architecture | Impossible without restrictions on information, memory, cost, or access. | Disproved |

Here \(M=N_{\mathrm{facts}}\).

The distinction between what is proved and what remains open is essential to a rigorous architecture proposal.

---

# 1. Computational model

We must first specify which resources each architecture receives.

Consider an attention head

\[
A_i(X)=\sum_{j=1}^{N}
\frac{\exp(\beta s_{ij})}
{\sum_{\ell=1}^{N}\exp(\beta s_{i\ell})}v_j.
\]

Its computational power depends on:

- Number of layers \(D\).
- Number of heads \(H\).
- Representation width \(w\).
- Precision \(b\).
- Positional encoding.
- Maximum score range.
- Permitted pointwise operations.
- Whether intermediate tokens can communicate globally.
- Whether recurrent execution or external memory is permitted.

A bounded-depth architecture with polynomially many globally communicating tokens is substantially more powerful than an architecture with one fixed-width summary vector.

Consequently, a communication lower bound on a summary vector cannot automatically be applied to every full-attention transformer.

Throughout this answer, transcendental functions appear only in mathematical identities. Every numerical verification uses exact rational bounds.

---

# 2. T1 — Non-Abelian group word composition

## Theorem 1 — Exact algebraic classification

Let

\[
G_1=S_4\times C_2,\qquad G_2=A_5.
\]

Their derived series are

\[
\begin{aligned}
G_1
&\trianglerighteq A_4\times\{1\}\\
&\trianglerighteq V_4\times\{1\}\\
&\trianglerighteq\{1\},
\end{aligned}
\]

and

\[
A_5'=A_5.
\]

Therefore:

1. \(G_1\) is solvable of derived length three.
2. \(G_2\) is perfect and non-solvable.
3. The word problem for \(G_1\) admits constant-depth polynomial-size circuits with modular counting gates.
4. The word problem for \(G_2\) is \(\mathsf{NC}^1\)-complete.

### Proof of the derived-series claims

Define the commutator

\[
[x,y]=xyx^{-1}y^{-1}.
\]

The derived subgroup is

\[
G'=\langle[x,y]:x,y\in G\rangle.
\]

For a direct product,

\[
(G\times H)'=G'\times H'.
\]

Since \(C_2\) is abelian, its derived subgroup is trivial.

For \(S_4\), every commutator is even, so

\[
S_4'\subseteq A_4.
\]

The commutator of two transpositions sharing one point is a three-cycle. Conjugation supplies every three-cycle, and three-cycles generate \(A_4\). Hence

\[
S_4'=A_4.
\]

The quotient \(A_4/V_4\cong C_3\) is abelian. Thus

\[
A_4'\subseteq V_4.
\]

A nonidentity commutator in \(A_4\), together with its conjugates, generates the three nonidentity double transpositions. Therefore

\[
A_4'=V_4.
\]

Finally, \(V_4\) is abelian.

For \(A_5\), the verification script enumerates all 60 elements, forms their commutators, closes the resulting set under multiplication, and obtains all 60 elements again.

This is a complete finite verification of perfectness.

---

## Theorem 2 — Solvable-group composition admits bounded algebraic depth

For any fixed finite solvable group \(G\) of derived length \(h\), iterated multiplication admits polynomial-size circuits of depth \(O(h)\) using Boolean gates and fixed-modulus counting gates.

### Proof

Proceed by induction through a normal series with abelian quotients.

Suppose \(H\triangleleft G\), with abelian quotient

\[
Q=G/H.
\]

Choose representatives

\[
s:Q\rightarrow G,\qquad s(1)=1.
\]

For input \(g_1,\dots,g_L\), compute the quotient prefixes

\[
q_i=\prod_{j=1}^i\pi(g_j).
\]

Since \(Q\) is a fixed finite abelian group, each prefix can be computed using parallel modular counting.

Define

\[
h_i=s(q_{i-1})g_i s(q_i)^{-1}.
\]

Each \(h_i\in H\), because its quotient image is the identity.

Multiplying gives the telescoping identity

\[
\prod_{i=1}^L h_i
=
\left(\prod_{i=1}^L g_i\right)s(q_L)^{-1}.
\]

Therefore

\[
\boxed{
\prod_{i=1}^L g_i
=
\left(\prod_{i=1}^L h_i\right)s(q_L).
}
\]

The \(h_i\) can be computed by constant-size lookup circuits once the quotient prefixes are available.

Apply the induction hypothesis to their product.

Each derived-series level adds constant circuit depth. ∎

For \(S_4\times C_2\), the relevant abelian factors are

\[
C_2\times C_2,\qquad C_3,\qquad C_2\times C_2.
\]

This gives an algebraic construction with three successive abelian stages.

**It does not establish that three transformer layers are necessary or sufficient.** Circuit stages and transformer layers have different primitive operations.

---

## Theorem 3 — \(A_5\) composition is \(\mathsf{NC}^1\)-complete

### Upper bound

Construct a balanced binary multiplication tree.

Each multiplication in a fixed finite group is a constant-size Boolean operation. The tree has depth

\[
\lceil\log_2L\rceil.
\]

Thus the problem belongs to \(\mathsf{NC}^1\).

### Lower bound

We give the group-program construction underlying Barrington's theorem.

A Boolean variable can select between the identity and a fixed five-cycle.

For any desired five-cycle \(c\in A_5\), there exist five-cycles \(a,b\) satisfying

\[
[a,b]=c.
\]

The script verifies this statement exhaustively for all 24 five-cycles.

Suppose programs \(P\) and \(Q\) compute Boolean formulas \(F\) and \(G\), respectively, with outputs

\[
P(x)\in\{1,a\},\qquad Q(x)\in\{1,b\}.
\]

Construct the program

\[
R=PQP^{-1}Q^{-1}.
\]

If either formula is false, the product is the identity. If both are true, its product is \(c\).

Hence \(R\) computes \(F\land G\).

Negation is implemented by

\[
P_{\neg F}=P^{-1}c
\]

when \(P\) uses target \(c\).

An inverse program is obtained by reversing its instructions and inverting the selected permutations.

A depth-\(d\) bounded-fan-in Boolean formula therefore produces a program of length \(O(4^d)\), using the standard normalization of negations to the leaves.

For \(d=O(\log L)\), the program has polynomial length.

Every instruction depends on at most one original input bit. This establishes the required reduction. ∎

### Consequence for transformers

Under a transformer model whose operations admit polynomial-size, constant-depth threshold-circuit simulation, an exact polynomial-size constant-depth solution to arbitrary \(A_5\) composition would imply

\[
\mathsf{NC}^1\subseteq\mathsf{TC}^0.
\]

Since the reverse inclusion holds under the usual nonuniform definitions, this would establish

\[
\mathsf{TC}^0=\mathsf{NC}^1.
\]

The strict separation is open.

Krohn–Rhodes theory explains the importance of nontrivial group components in finite-state composition. It does not independently establish this missing threshold-circuit lower bound.

---

# 3. Exact communication-rank separation

A stronger unconditional result holds when information must pass through a restricted communication interface.

## Theorem 4 — Exponential alternating-party word rank

For either target group, there exists a length-\(4n\) word family whose identity-test communication matrix has rational rank exactly \(2^n\).

### Explicit witnesses

Use zero-based permutation tuples and composition

\[
(xy)(i)=x(y(i)).
\]

For \(S_4\), take

\[
\begin{aligned}
a&=(0,1,3,2),\\
b&=(2,3,0,1),\\
c&=(1,0,3,2).
\end{aligned}
\]

For \(A_5\), take

\[
\begin{aligned}
a&=(0,1,3,4,2),\\
b&=(0,2,1,4,3),\\
c&=(0,4,3,2,1).
\end{aligned}
\]

In each case,

\[
[a,b]=c,\qquad c^2=1,\qquad c\ne1.
\]

The \(S_4\) example embeds in \(S_4\times C_2\) by fixing the second coordinate.

For \(x,y\in\{0,1\}^n\), define

\[
W(x,y)=\prod_{i=1}^n
a^{x_i}b^{y_i}a^{-x_i}b^{-y_i}.
\]

Each block equals \(c^{x_iy_i}\), so

\[
W(x,y)=c^{\sum_i x_iy_i}.
\]

Thus

\[
W(x,y)=1
\iff
\langle x,y\rangle=0\pmod2.
\]

### Rank proof

Let

\[
H_{xy}=(-1)^{\langle x,y\rangle}.
\]

With \(K=2^n\), character orthogonality gives

\[
HH^\top=KI.
\]

The identity-test matrix is

\[
A=\frac{J+H}{2}.
\]

Suppose \(Av=0\), and put \(s=\mathbf1^\top v\). Then

\[
Hv=-s\mathbf1.
\]

Since

\[
H^{-1}\mathbf1=e_0,
\]

we obtain

\[
v=-se_0.
\]

Summing coordinates gives \(s=-s\), hence \(s=0\) and \(v=0\).

Therefore

\[
\boxed{\operatorname{rank}_{\mathbb Q}(A)=2^n.}
\]

∎

The executed verification checked every one of the \(32^2\) input pairs for each group at \(n=5\), followed by exact rational Gaussian elimination.

Both matrices had rank 32.

### Corollary 4.1 — Communication bottleneck

A deterministic protocol using \(C\) bits partitions its input matrix into at most \(2^C\) monochromatic rectangles.

Each accepting rectangle contributes a rank-one matrix. Thus

\[
2^C\ge \operatorname{rank}(A)=2^n.
\]

Consequently

\[
\boxed{C\ge n=L/4.}
\]

If the architecture exchanges at most \(R\) messages of \(w\) coordinates containing \(b\) bits each, then

\[
\boxed{Rwb\ge L/4.}
\]

For constant \(R,b\), this requires

\[
w=\Omega(L).
\]

For a separable real-valued readout

\[
A(x,y)=\sum_{j=1}^r f_j(x)g_j(y),
\]

the stronger requirement is

\[
\boxed{r\ge2^{L/4}.}
\]

These are distinct lower bounds for two distinct interfaces.

The exponential-rank result applies to both groups. In particular, rank alone cannot establish the solvable versus non-solvable separation.

---

# 4. T2 — Pointer chasing and graph reachability

## Theorem 5 — Exact one-way pointer retrieval

Alice holds an arbitrary function

\[
f:[N]\rightarrow[N].
\]

Bob holds an index \(j\), and must output \(f(j)\) after receiving one message from Alice.

Then an exact fixed-length deterministic protocol requires

\[
\boxed{C\ge\lceil N\log_2N\rceil.}
\]

### Proof

There are \(N^N\) possible functions.

If two distinct functions receive the same message, there exists a position \(j\) where their values differ. Bob cannot distinguish them on that query.

Therefore all functions require distinct messages:

\[
2^C\ge N^N.
\]

Taking logarithms proves the result. ∎

For binary-valued functions, the same argument gives

\[
C\ge N.
\]

This is directly realizable as two-hop pointer chasing where the first pointer, known to Bob, selects Alice's table entry.

The restriction on message direction matters. Bob sending \(j\) first allows Alice to answer in \(O(\log N)\) bits.

---

## Theorem 6 — Round-restricted deterministic pointer chasing

Let Alice and Bob hold functions \(f,g:[N]\to[N]\).

Start at the public vertex \(v_0=0\), alternating applications of \(f\) and \(g\), with Alice owning the first pointer.

Consider deterministic protocols with:

- \(k-1\) alternating messages.
- Bob sending first.
- The party opposite the owner of the final pointer producing the answer.
- Fixed message lengths totaling \(C\) bits.

For \(N\) a power of two, an exact protocol satisfies

\[
\boxed{
C\ge\frac N8-(k-1)(\log_2N+2).
}
\]

This is an unconditional deterministic bound for this particular wrong-starter model.

### Proof

For a set \(S\subseteq[N]^{[N]}\), define its deficiency

\[
D(S)=\log_2\frac{N^N}{|S|}.
\]

For coordinate \(i\), call a possible output \(j\) heavy if

\[
\Pr_{h\in S}[h(i)=j]\ge\frac1{4N}.
\]

Call coordinate \(i\) bad if it has fewer than \(N/2\) heavy outputs.

#### Lemma

The number of bad coordinates is at most \(4D(S)\).

Let there be \(b\) bad coordinates.

At each bad coordinate, choose a set of \(N/2\) outputs containing all heavy outputs.

Under the uniform distribution on \(S\), the probability of belonging to the selected set is at least \(7/8\). Indeed, the remaining \(N/2\) outputs are all light.

Let \(X\) count the selected-set hits. Then

\[
\mathbb E_S X\ge7b/8.
\]

Under the uniform distribution \(U\) on all functions, the coordinates are independent, giving

\[
\mathbb E_U2^X=(3/2)^b.
\]

Also,

\[
2^{7b/8}
\le\mathbb E_S2^X
\le2^{D(S)}(3/2)^b.
\]

The exact integer inequality

\[
3^8<2^{13}
\]

implies

\[
(3/2)^8<2^5.
\]

Therefore

\[
D(S)\ge b/4.
\]

This proves the lemma.

#### Adversarial protocol construction

Maintain rectangular sets of possible Alice and Bob functions consistent with the transcript.

Whenever a message of length \(c\) is sent, retain a largest message class. Its deficiency increases by at most \(c\).

The current pointer owner is the nonsender. Maintain the invariant that its current coordinate has at least \(N/2\) heavy outputs.

If the sender's deficiency is less than \(N/8\), the lemma guarantees fewer than \(N/2\) bad coordinates.

Consequently, the nonsender can select a heavy output which becomes a good coordinate for the sender's next pointer.

Restricting to that heavy output increases deficiency by at most

\[
\log_2(4N)=\log_2N+2.
\]

After \(k-1\) messages, total deficiency is at most

\[
C+(k-1)(\log_2N+2).
\]

If this were below \(N/8\), the final pointer would still have at least \(N/2\) heavy possible values. For \(N\ge4\), at least two answers remain possible while the output party's input and transcript are fixed.

This contradicts exactness. ∎

### Numerical witness

For

\[
N=1024,\qquad k=5,
\]

the lower bound is

\[
C\ge128-4(10+2)=80\text{ bits}.
\]

The script verifies this arithmetic and the exact integer inequalities used in the lemma.

This result concerns deterministic protocols. Extending it to randomized protocols requires additional arguments.

---

## Theorem 7 — Sparse reachability requires linear communication

Construct a graph with vertices

\[
s,t,u_1,\ldots,u_n.
\]

Alice inserts

\[
s\to u_i\iff x_i=1.
\]

Bob inserts

\[
u_i\to t\iff y_i=1.
\]

The graph contains at most \(2n\) edges and \(n+2\) vertices.

Then

\[
s\leadsto t\iff
\exists i:\ x_i=y_i=1.
\]

Its complement is set disjointness, with communication matrix

\[
D_{xy}=\mathbf1[(x\mathbin{\&}y)=0].
\]

This matrix factors as

\[
D=
\begin{pmatrix}
1&1\\
1&0
\end{pmatrix}^{\otimes n}.
\]

The base matrix is invertible. Therefore

\[
\operatorname{rank}_{\mathbb Q}(D)=2^n.
\]

The rectangle argument yields

\[
\boxed{C\ge n=N-2.}
\]

∎

This is a particularly strong witness because the graph has only two-hop paths.

A sparse graph coprocessor can execute the same query through exact Boolean-semiring operations.

---

# 5. Exact softmax dilution and precision

## Theorem 8 — Sharp equal-gap softmax threshold

Suppose the correct key has score \(s_\star\), and the other \(N-1\) keys have scores

\[
s_j\le s_\star-\Delta.
\]

Then

\[
p_\star
=
\frac1{1+\sum_{j\ne\star}
e^{-\beta(s_\star-s_j)}}.
\]

Hence

\[
p_\star\ge
\frac1{1+(N-1)e^{-\beta\Delta}}.
\]

Equality occurs when all distractors have exactly the same gap \(\Delta\).

Demanding incorrect attention mass below \(\epsilon\) gives

\[
1-p_\star<\epsilon
\]

if and only if, in the worst case,

\[
\boxed{
\beta\Delta>
\ln\left(\frac{(N-1)(1-\epsilon)}{\epsilon}\right).
}
\]

∎

This is an exact bound on attention mass. It is also the categorical sampling error when sampling from the attention distribution.

**It is not a necessary condition for correct argmax retrieval.** An arbitrarily small positive score advantage can determine the correct argmax under exact score comparison.

### Exact rational reformulation

Let the unnormalized correct-to-distractor weight ratio be \(R\).

Then

\[
p_\star=\frac{R}{R+N-1},
\]

and the condition becomes

\[
\boxed{
R>\frac{(N-1)(1-\epsilon)}{\epsilon}.
}
\]

No transcendental arithmetic is required in this representation.

For integer weights, the smallest sufficient ratio is

\[
R_{\min}=
\left\lfloor
\frac{(N-1)(1-\epsilon)}{\epsilon}
\right\rfloor+1.
\]

If the largest representable unsigned integer weight is \(2^b-1\), and distractor weights are at least one, then the exact bit requirement is

\[
\boxed{
b\ge\left\lceil\log_2(R_{\min}+1)\right\rceil.
}
\]

### Numerical witnesses

Take \(\epsilon=1/100\).

| Total keys \(N\) | Required ratio \(R>\) | Minimum integer \(R\) | Minimum unsigned bits |
|---:|---:|---:|---:|
| 10 | 891 | 892 | 10 |
| 100 | 9,801 | 9,802 | 14 |
| 1,000 | 98,901 | 98,902 | 17 |
| 1,000,000 | 98,999,901 | 98,999,902 | 27 |

For \(N=100\), the verifier establishes

\[
e^9<9801<e^{10}
\]

by rational Taylor bounds.

Specifically, if

\[
S_m(x)=\sum_{j=0}^m\frac{x^j}{j!},
\]

then for \(0<x<m+2\),

\[
S_m(x)<e^x<
S_m(x)+
\frac{x^{m+1}}{(m+1)!}
\frac1{1-x/(m+2)}.
\]

The remainder bound follows by majorizing successive term ratios with \(x/(m+2)\).

### Adversarial near-duplicate keys

If \(\Delta_N\le1/N\), then

\[
\beta>
N\ln\left(\frac{(N-1)(1-\epsilon)}{\epsilon}\right)
\]

is necessary in the worst case.

For fixed \(\epsilon\), this gives an inverse-temperature requirement of order

\[
\Omega(N\log N).
\]

If \(\Delta_N\le2^{-N}\), the required inverse temperature is exponential.

The magnitude of inverse temperature and the number of bits used to represent it are separate resource measures.

---

# 6. T3 — Exact conservation, parity and spectral collapse

## Theorem 9 — Soft mixing contracts distinguishability

Let \(P\) be a row-stochastic matrix.

Define

\[
\tau(P)=
\frac12\max_{i,j}\sum_\ell|P_{i\ell}-P_{j\ell}|.
\]

Equivalently,

\[
\tau(P)=1-\min_{i,j}
\sum_\ell\min(P_{i\ell},P_{j\ell}).
\]

For any vector \(v\), define its oscillation

\[
\operatorname{osc}(v)=\max_i v_i-\min_i v_i.
\]

Then

\[
\boxed{
\operatorname{osc}(Pv)
\le\tau(P)\operatorname{osc}(v).
}
\]

### Proof

Subtract the minimum entry of \(v\), so that its entries lie in \([0,D]\), where \(D=\operatorname{osc}(v)\).

For any two rows \(i,j\),

\[
(Pv)_i-(Pv)_j
=
\sum_\ell(P_{i\ell}-P_{j\ell})v_\ell.
\]

The maximum possible difference is attained by taking \(v_\ell=D\) where the coefficient is positive and zero elsewhere.

Since the coefficients sum to zero, their positive sum equals half their absolute sum.

Therefore

\[
(Pv)_i-(Pv)_j\le\tau(P)D.
\]

Taking the largest pairwise difference proves the result. ∎

If every entry satisfies

\[
P_{ij}\ge\alpha>0,
\]

then

\[
\tau(P)\le1-N\alpha.
\]

Repeated mixing gives

\[
\operatorname{osc}(P_k\cdots P_1v)
\le
\prod_{t=1}^k\tau(P_t)\operatorname{osc}(v).
\]

### Exact two-state witness

Take

\[
P=
\begin{pmatrix}
3/4&1/4\\
1/4&3/4
\end{pmatrix}.
\]

Then

\[
P
\begin{pmatrix}1\\-1\end{pmatrix}
=
\frac12
\begin{pmatrix}1\\-1\end{pmatrix}.
\]

Thus

\[
P^k
\begin{pmatrix}1\\-1\end{pmatrix}
=
2^{-k}
\begin{pmatrix}1\\-1\end{pmatrix}.
\]

The matrix remains full rank for every finite \(k\).

This example establishes exponential attenuation while also demonstrating why attenuation alone does not prove irreversible information loss in exact arithmetic.

---

## Theorem 10 — Exact permutation transitions preserve distinguishability

Let \(T_g\) be the regular permutation representation of a group element \(g\).

Then

\[
T_g^\top T_g=I,\qquad T_g^{-1}=T_{g^{-1}}.
\]

Consequently,

\[
\|T_gx-T_gy\|_2^2=\|x-y\|_2^2.
\]

For a word \(g_1\cdots g_L\),

\[
T_{g_L}\cdots T_{g_1}
\]

is another permutation matrix.

There is no accumulation of numerical mixing error, and every valid one-hot state remains one-hot.

The same result holds for any finite-state action by bijections.

---

## Theorem 11 — Quantized averaging obstruction for parity

Consider a restricted architecture with \(H\) scalar summaries, each:

1. Monotone in the Hamming weight \(s\in\{0,\dots,L\}\).
2. Quantized to at most \(2^b\) distinct values.
3. Passed to an otherwise arbitrary deterministic decoder.

If this architecture computes parity exactly, then

\[
\boxed{H(2^b-1)\ge L.}
\]

### Proof

Exact parity changes between every consecutive pair

\[
s,s+1.
\]

Thus at least one summary must change at every one of the \(L\) boundaries.

Each monotone summary can change at most \(2^b-1\) times.

The union of all summary-change boundaries has size at most

\[
H(2^b-1).
\]

Therefore this quantity must be at least \(L\). ∎

For one scalar,

\[
b\ge\lceil\log_2(L+1)\rceil.
\]

For fixed precision,

\[
H=\Omega(L).
\]

### Counterexample to universal parity impossibility

Let uniform attention compute

\[
a=\frac1L\sum_i x_i.
\]

A length-dependent ReLU network can compute exact parity through the identity

\[
\boxed{
\operatorname{Parity}(x)=
La+2\sum_{j=1}^{L-1}
(-1)^j\operatorname{ReLU}(La-j).
}
\]

At each integer \(La\), this piecewise-linear function alternates between zero and one.

The script verifies the identity for every possible Hamming weight for lengths 1 through 64.

Thus exact soft averaging can support parity with sufficient precision and width. The lower bound identifies the resources consumed by this construction.

---

# 7. Minimal typed sparse graph-operator coprocessor

Define a deterministic layer

\[
\boxed{\mathcal G=(V,E,\Sigma,\Phi)}
\]

where

\[
E\subseteq V\times\mathcal T\times V\times\mathcal A.
\]

An edge carries a source, relation type, destination, and optional payload.

The state space is

\[
\Sigma=V\times Q\times\mathcal M,
\]

where \(Q\) is the algebraic control state and \(\mathcal M\) is exact external memory.

A selected edge

\[
e=(u,\tau,v,a)
\]

induces a partial deterministic transition

\[
\Phi_e(u,q,M)=
(v,\rho_\tau(q,a),U_e(M)).
\]

The transition is undefined on invalid source or type combinations.

## Primitive operations

| Task | State | Transition |
|---|---|---|
| Group word composition | \(g\in G\) | \(g\leftarrow ga\) |
| Parity | \(b\in C_2\) | \(b\leftarrow b\oplus x\) |
| Mod-\(m\) tracking | \(q\in C_m\) | \(q\leftarrow(q+x)\bmod m\) |
| Pointer chasing | \(v\in V\) | \(v\leftarrow f(v)\) |
| Reachability | \(S\subseteq V\) | \(S\leftarrow S\cup\operatorname{Post}(S)\) |
| Shortest paths | Distance vector | Exact min-plus relaxation |
| Relational lookup | Typed key | Exact dictionary retrieval |

The probabilistic backbone proposes queries and candidate edges. The graph layer executes validated transitions.

### Semiring formulation

For sparse adjacency \(A_\tau\), one can write

\[
s_{t+1}=A_\tau\otimes s_t
\]

using the appropriate semiring.

| Semiring | Addition | Multiplication | Application |
|---|---|---|---|
| Boolean | OR | AND | Reachability |
| Tropical | Minimum | Integer addition | Shortest paths |
| \(\mathbb Z_m\) | Modular addition | Modular multiplication | Modular invariants |
| Natural numbers | Addition | Multiplication | Path counting |

For noncommutative group composition, use a group action or the associated permutation matrices.

---

## Theorem 12 — Exact length generalization

Suppose:

1. The initial state is correct.
2. Every required transition is available.
3. Each committed edge is correct.
4. The arithmetic is exact.
5. Sufficient memory and execution steps are available.

Then the graph layer computes the correct state for every finite length \(L\).

### Proof

The base state is correct by hypothesis.

Assume \(s_t\) is correct. The selected edge is the required edge, and its deterministic transition implements the specified relation. Hence

\[
s_{t+1}=\Phi_{e_t}(s_t)
\]

is correct.

Induction establishes correctness for arbitrary finite \(L\). ∎

The guarantee is zero transition error, stronger than a constant error guarantee.

Its execution cost remains explicit:

- Group composition requires \(L\) sequential updates, or logarithmic parallel composition depth.
- Pointer chasing requires \(k\) dependent lookups without preprocessing.
- Boolean reachability stabilizes after at most \(|V|-1\) expansion rounds.
- Nonnegative integer shortest-path relaxation can use exact integers and a distinguished infinity symbol.

An external recurrent execution loop is a computational resource. Allowing it changes the comparison with fixed-depth attention.

---

## Theorem 13 — Minimal state for group composition

Every deterministic streaming machine recognizing the identity word problem for a finite group \(G\), with group elements available as symbols, requires at least \(|G|\) distinguishable states.

### Proof

Consider distinct accumulated elements \(g\ne h\).

Append the continuation \(g^{-1}\).

Then

\[
gg^{-1}=1,\qquad hg^{-1}\ne1.
\]

The two prefixes must therefore occupy distinct states.

There are \(|G|\) possible products, so at least \(|G|\) states are necessary.

The group accumulator uses exactly \(|G|\) states, attaining the bound. ∎

| Task | Minimum abstract states | Minimum binary storage |
|---|---:|---:|
| Parity | 2 | 1 bit |
| Mod-\(m\) | \(m\) | \(\lceil\log_2m\rceil\) bits |
| \(S_4\times C_2\) | 48 | 6 bits |
| \(A_5\) | 60 | 6 bits |
| Arbitrary current pointer | \(N\) | \(\lceil\log_2N\rceil\) bits |

An interesting outcome is that both target group problems need only six bits of sequential algebraic state.

Their parallel composition complexity differs substantially.

---

# 8. Exact router–state interface

The crucial architectural property is that **probabilities may select proposed operations while the deterministic transition algebra controls committed state changes.**

Let

\[
q_t\in\Delta(E_t)
\]

be the candidate posterior.

Let \(e_1,e_2\) denote the highest- and second-highest-ranked candidates, with

\[
p_1=q_t(e_1),\quad p_2=q_t(e_2),
\quad\delta=p_1-p_2.
\]

Introduce a sound certificate

\[
C(s,e)\in\{0,1\}.
\]

Define the commit gate

\[
\Gamma(s,q)=
\begin{cases}
\Phi_{e_1}(s),&
p_1-p_2\ge\theta,\ C(s,e_1)=1,\\
s,&\text{otherwise}.
\end{cases}
\]

A separate status register reports whether the operation committed, abstained, or requested branching.

## Exact algebraic contract

| Law | Formal requirement |
|---|---|
| Type safety | \(\Phi_e(s)\) defined before commit |
| Abstention | \(\Phi_\bot(s)=s\) |
| Conservation | \(I(\Phi_e(s))=I(s)\) for required invariants |
| Valid-state closure | \(\Phi_e(\Sigma_{\rm valid})\subseteq\Sigma_{\rm valid}\) |
| Atomicity | One accepted transaction induces one complete transition |
| Address isolation | Writes affect only authorized addresses |
| Replay protection | Processing the same transaction ID twice has the effect of processing it once |
| Branch isolation | Unverified branches cannot modify committed state |
| Soundness | \(C(s,e)=1\Rightarrow e\) is semantically valid for the requested operation |

### Idempotence needs careful qualification

Group multiplication generally fails idempotence:

\[
(ga)a\ne ga.
\]

Requiring every graph transition to be idempotent would exclude most group operations.

Instead, introduce a transaction ledger \(D\):

\[
\widehat\Phi_{(i,e)}(s,D)=
\begin{cases}
(s,D),&i\in D,\\
(\Phi_e(s),D\cup\{i\}),&i\notin D.
\end{cases}
\]

Then

\[
\boxed{
\widehat\Phi_{(i,e)}^2=
\widehat\Phi_{(i,e)}.
}
\]

This is exact replay idempotence while preserving non-idempotent group actions.

---

# 9. Noise isolation and abstention

## Theorem 14 — Certified noise isolation

Assume the certificate is sound for the intended operation.

Then arbitrary probabilistic-router errors cannot induce an incorrect committed transition.

### Proof

There are two cases.

If the gate rejects, the committed state remains unchanged.

If the gate accepts, certificate soundness establishes that the committed edge is correct.

Induction over every transaction proves that all committed states represent correct accepted histories. ∎

This establishes **safety**.

It does not establish **liveness**. A router that never supplies a valid candidate may abstain indefinitely.

A type check alone is insufficient to certify semantic correctness. Two different valid destinations can have the same type.

---

## Theorem 15 — Sharp posterior bounds from top-two margin

Suppose \(m\ge2\) candidates have ordered probabilities

\[
p_1\ge p_2\ge\cdots\ge p_m.
\]

Set

\[
\delta=p_1-p_2.
\]

Then

\[
\boxed{
\frac{1+(m-1)\delta}{m}
\le p_1\le
\frac{1+\delta}{2}.
}
\]

### Proof

Since every remaining probability is at most \(p_2=p_1-\delta\),

\[
1\le p_1+(m-1)(p_1-\delta).
\]

Rearranging gives the lower bound.

Also,

\[
1\ge p_1+p_2=2p_1-\delta,
\]

which gives the upper bound.

The lower bound is attained when all remaining probabilities equal \(p_2\).

The upper bound is attained when all probabilities after \(p_2\) are zero. ∎

### Conditional calibration requirement

To interpret this probabilistically, require

\[
\Pr(E_t=e\mid\mathcal H_t,q_t)=q_t(e),
\]

where \(\mathcal H_t\) includes relevant history and the conditioning needed for the previous steps to have been correct.

Ordinary aggregate confidence calibration does not guarantee this stronger property.

---

## Theorem 16 — Exact \(k\)-hop propagation

Suppose every correct-prefix history has top-candidate conditional success probability at least \(a_t\).

The probability that all \(k\) selected edges are correct satisfies

\[
\boxed{
P_{\rm path}\ge\prod_{t=1}^k a_t.
}
\]

Consequently,

\[
P_{\rm failure}\le1-\prod_{t=1}^k a_t.
\]

### Proof

Let \(F_t\) denote the event that the first \(t\) edges are correct.

The chain rule gives

\[
\Pr(F_k)
=
\prod_{t=1}^k\Pr(F_t\mid F_{t-1}).
\]

Apply the assumed conditional lower bounds. ∎

No independence assumption is necessary.

Using the margin theorem gives

\[
\boxed{
P_{\rm failure}
\le
1-
\prod_{t=1}^k
\frac{1+(m_t-1)\delta_t}{m_t}.
}
\]

With constant \(m,\delta\),

\[
\boxed{
P_{\rm failure}
\le1-
\left(\frac{1+(m-1)\delta}{m}\right)^k.
}
\]

This is sharp when the lower-bound posterior is realized at every step and incorrect paths cannot recover.

### Exact numerical examples

| \(p_1\) | Hops \(k\) | All-correct probability under constant conditional success |
|---:|---:|---:|
| \(3/4\) | 2 | \(9/16\) |
| \(3/4\) | 4 | \(81/256\) |
| \(3/4\) | 8 | \(6561/65536\) |
| \(99/100\) | 4 | \(96059601/100000000\) |
| \(99/100\) | 10 | \(99^{10}/100^{10}\) |

The verifier enumerates all 16 paths for the four-hop binary example.

It also verifies that final parity correctness can equal

\[
\frac{17}{32}
\]

even though the all-correct path probability is only

\[
\frac{81}{256}.
\]

Two incorrect parity transitions can cancel. Path correctness and final-answer correctness therefore require separate evaluation.

### Infinite-length consequence

For any fixed per-step conditional success probability \(p<1\),

\[
p^k\to0.
\]

To guarantee all-path failure at most \(\eta\), one needs

\[
p^k\ge1-\eta.
\]

A purely rational sufficient condition is

\[
\boxed{1-p\le\eta/k,}
\]

by the union bound.

Thus a constant-confidence router cannot guarantee arbitrary-length exact execution without verification, recovery, or a stronger error-control mechanism.

---

# 10. Exact abstention and branching thresholds

## Theorem 17 — Bayes-optimal abstention

Normalize incorrect commitment loss to one and correct commitment loss to zero.

Let abstention cost \(c\in[0,1]\).

Then

\[
R_{\rm commit}=1-p_1,\qquad
R_{\rm abstain}=c.
\]

Therefore abstaining is strictly preferable precisely when

\[
\boxed{p_1<1-c.}
\]

For binary candidates,

\[
p_1=\frac{1+\delta}{2},
\]

so abstention is optimal precisely when

\[
\boxed{\delta<1-2c.}
\]

For \(m\) candidates, the sufficient margin for committing with worst-case risk no greater than \(c\) is

\[
\boxed{
\delta\ge1-\frac{mc}{m-1}.
}
\]

This follows directly from the sharp lower bound on \(p_1\).

### Example

With \(c=1/10\) and two candidates, commit when

\[
\delta\ge4/5.
\]

With four candidates, a margin of at least

\[
13/15
\]

guarantees that the worst-case commitment risk is at most \(1/10\).

---

## Theorem 18 — Optimal verified branching

Suppose the top \(B\) candidates can be evaluated by a sound and complete verifier.

Define

\[
Q_B=\sum_{i=1}^B p_i.
\]

Suppose branching incurs additional normalized cost \(\lambda_B\), and failure to include the true edge incurs loss one.

Then

\[
R_B=1-Q_B+\lambda_B.
\]

Branching strictly improves on single-candidate commitment exactly when

\[
\boxed{
\sum_{i=2}^B p_i>\lambda_B.
}
\]

The marginal benefit of adding candidate \(B+1\) is positive precisely when

\[
\boxed{
p_{B+1}>\lambda_{B+1}-\lambda_B.
}
\]

### Example

For

\[
q=(2/5,7/20,1/4),
\]

single-candidate success is \(2/5\).

Verified top-two coverage is

\[
2/5+7/20=3/4.
\]

The gain is

\[
7/20.
\]

Branching improves expected utility when its additional cost is below \(7/20\).

### Why a universal soft-mixing crossover is impossible

Expected accuracy depends on the decoding rule.

Consider three edges with posterior

\[
(2/5,7/20,1/4).
\]

Suppose the first maps to answer \(A\), and the other two map to answer \(B\).

The most probable edge gives \(A\), whose probability is \(2/5\).

Aggregating probabilities by answer gives

\[
\Pr(B)=3/5.
\]

In this case probabilistic aggregation achieves greater answer accuracy than hard top-one edge selection.

Conversely, when outputs must remain valid one-hot states, a nontrivial convex mixture of distinct one-hot vectors is invalid.

A universal threshold depending only on \(\delta\) cannot distinguish these situations.

For zero-hallucination reliability, the required condition is sound certification or a posterior guarantee of certainty. A positive but imperfect confidence margin alone is insufficient.

---

# 11. Exact external-memory interference laws

We now compare four storage primitives under explicit mathematical models.

Let \(M\) denote the number of facts.

For linear retrieval, define the effective response matrix

\[
A\in\mathbb R^{M\times M},
\]

where \(A_{ij}\) denotes the response of query \(i\) to fact \(j\).

Normalize

\[
A_{ii}=1.
\]

Define worst-row squared interference

\[
W(A)=\max_i\sum_{j\ne i}A_{ij}^2.
\]

This normalization makes the following comparisons meaningful.

---

## 11.1 N-gram hash memory

Suppose \(M\) keys are independently and uniformly assigned to \(B\) buckets.

### Exact collision law

For \(M\le B\),

\[
\boxed{
P_{\rm no\ collision}
=
\frac{B(B-1)\cdots(B-M+1)}{B^M}.
}
\]

For \(M>B\), the probability is zero.

Consequently,

\[
P_{\rm collision}
=
1-\prod_{i=0}^{M-1}\left(1-\frac{i}{B}\right).
\]

For a given stored key,

\[
\boxed{
P_{\rm isolated}=
\left(1-\frac1B\right)^{M-1}.
}
\]

The expected number of colliding pairs is

\[
\boxed{
\mathbb E C=\frac{M(M-1)}{2B}.
}
\]

These follow from sequential placement and linearity of expectation.

### Exact interference

For the bucket-sharing response

\[
A_{ij}=\mathbf1[h(i)=h(j)],
\]

if bucket \(b\) contains \(n_b\) keys, then

\[
W(A)=\max_b(n_b-1).
\]

The best balanced allocation therefore satisfies

\[
\boxed{
W_{\rm hash}^{\star}
=
\left\lceil\frac MB\right\rceil-1.
}
\]

This floor applies to unresolved bucket sharing.

A conventional hash table with stored keys, equality checks, and collision resolution can provide exact retrieval. Hashing alone does not imply unavoidable factual interference.

### Finite witness

For \(M=4,B=5\),

\[
P_{\rm no\ collision}
=
\frac{5\cdot4\cdot3\cdot2}{5^4}
=
\frac{24}{125}.
\]

The script exhaustively verifies all \(5^4=625\) allocations.

---

## 11.2 Low-rank dense latent memory

Let

\[
K\in\mathbb R^{d\times d},
\qquad \operatorname{rank}(K)\le r.
\]

For linear query and readout matrices \(U,V\),

\[
A=UKV^\top
\]

has rank at most \(r\).

## Theorem 19 — Exact rank interference floor

If \(A_{ii}=1\) and \(\operatorname{rank}(A)\le r\), then

\[
\boxed{
W(A)\ge\frac{M-r}{r}
}
\]

for \(r\le M\).

### Proof

The trace satisfies

\[
\operatorname{tr}(A)=M.
\]

Let \(P\) be the orthogonal projection onto the column space of \(A\).

Then \(PA=A\), and the Frobenius inner product gives

\[
M=\langle P,A\rangle_F.
\]

By Cauchy–Schwarz,

\[
M^2\le\|P\|_F^2\|A\|_F^2
\le r\|A\|_F^2.
\]

Therefore

\[
\|A\|_F^2\ge\frac{M^2}{r}.
\]

Subtracting the \(M\) unit diagonal contributions gives

\[
\sum_{i\ne j}A_{ij}^2
\ge\frac{M(M-r)}{r}.
\]

The largest row sum is at least the average row sum. Hence

\[
W(A)\ge\frac{M-r}{r}.
\]

∎

### Consequences

Exact linear recall of arbitrary independent facts requires

\[
\boxed{r\ge M.}
\]

For zero off-diagonal interference, \(A=I_M\), whose rank is \(M\).

For \(M\) divisible by \(r\), balanced repeated-coordinate codes attain the energy bound exactly.

The claim concerns linear superposition and readout. Nonlinear decoding, external indices, and arbitrary-precision real encodings require different capacity analyses.

---

## 11.3 Orthonormal-salience sparse projection

Let

\[
u_1,\dots,u_M\in\mathbb R^d,
\qquad \|u_i\|_2=1.
\]

Define

\[
A_{ij}=\langle u_i,u_j\rangle.
\]

Then \(A\) is a Gram matrix with diagonal one and rank at most \(d\).

## Theorem 20 — Welch coherence floor

Define the maximum coherence

\[
\mu=\max_{i\ne j}|\langle u_i,u_j\rangle|.
\]

When \(M>d\),

\[
\boxed{
\mu^2\ge
\frac{M-d}{d(M-1)}.
}
\]

### Proof

Apply the rank interference bound:

\[
\sum_{i\ne j}A_{ij}^2
\ge\frac{M(M-d)}d.
\]

Every off-diagonal squared entry is at most \(\mu^2\).

Therefore

\[
M(M-1)\mu^2\ge\frac{M(M-d)}d.
\]

Rearranging proves the claim. ∎

Similarly,

\[
\boxed{
W_{\rm salience}\ge\frac{M-d}{d}.
}
\]

When \(M\le d\), orthonormal vectors give zero interference.

### Exact rational simplex witness

For \(M=d+1\), define the Gram matrix

\[
A_{ij}=
\begin{cases}
1,&i=j,\\
-1/d,&i\ne j.
\end{cases}
\]

Equivalently,

\[
A=\frac{d+1}{d}I-\frac1dJ.
\]

Its eigenvalues are zero on the all-ones direction and \((d+1)/d\) on its orthogonal complement.

Hence

\[
\operatorname{rank}(A)=d.
\]

Furthermore,

\[
\mu^2=\frac1{d^2},
\qquad
W(A)=\frac1d.
\]

Both lower bounds are attained.

The script verifies the rational Gram matrices up to \(M=12\).

### Important capacity distinction

A nonzero coherence floor does not imply that exact nearest-neighbor retrieval is impossible.

Distinct unit vectors satisfy

\[
\langle u_i,u_i\rangle=1>
\langle u_i,u_j\rangle
\]

for \(i\ne j\).

Thus noiseless self-query argmax retrieval can remain exact even for \(M>d\).

The Welch bound governs geometric separation and interference.

---

## 11.4 Typed sparse graph storage

Let the address function

\[
\iota:\mathcal K\rightarrow\mathcal A
\]

be injective over the stored keys.

Define

\[
A_{ij}=\mathbf1[\iota(k_i)=\iota(k_j)].
\]

Then

\[
A=I_M.
\]

Consequently,

\[
\boxed{
W_{\rm graph}=0,\qquad
\mu_{\rm graph}=0.
}
\]

There is no address-level interference.

### Storage cost

A graph with \(M\) edges and \(N\) possible destinations requires at least

\[
M\log_2N
\]

bits to represent \(M\) independently selectable destinations from known source slots.

More generally, storing \(M\) independent facts from an alphabet of size \(Q\) requires

\[
\boxed{
B_{\rm storage}\ge M\log_2Q.
}
\]

This follows by counting the \(Q^M\) possible assignments.

Exact graph memory pays for its separation through explicit storage, indexing, and edge traversal.

---

# 12. Exact regime crossover map

A universal crossover map in only

\[
(M,d,r,k,\sigma)
\]

cannot exist. Hash bucket count, query distribution, decoder, update policy, and information available to the router also matter.

We can derive an exact map after fixing a common noise experiment.

## 12.1 Common interference experiment

At each hop, suppose a correct binary decision has unit signed margin.

Let \(a_t\) be the vector of off-diagonal retrieval coefficients at hop \(t\).

The final signed decision margin is

\[
Y=1+\sum_{t=1}^k a_t^\top z_t,
\]

where the adversary has global energy budget

\[
\sum_{t=1}^k\|z_t\|_2^2\le\sigma^2.
\]

Define

\[
S=\sum_{t=1}^k\|a_t\|_2^2.
\]

## Theorem 21 — Exact robust crossover

The decision is strictly correct against every allowed perturbation if and only if

\[
\boxed{\sigma^2S<1.}
\]

### Proof

By Cauchy–Schwarz,

\[
\left|\sum_t a_t^\top z_t\right|^2
\le
S\sigma^2.
\]

Therefore \(\sigma^2S<1\) guarantees a positive margin.

Conversely, if \(\sigma^2S\ge1\), choose

\[
z_t=-\frac{a_t}{S}.
\]

Its total squared norm is

\[
\sum_t\|z_t\|_2^2=\frac1S\le\sigma^2.
\]

It produces

\[
Y=1-\frac SS=0.
\]

Hence strict robustness fails. ∎

For repeated worst-row queries,

\[
S=kW,
\]

giving the exact boundary

\[
\boxed{k\sigma^2W<1.}
\]

All comparisons use squared quantities, allowing exact rational execution.

---

## 12.2 Architecture-specific map

Write

\[
x=k\sigma^2.
\]

| Architecture | Interference \(W\) | Exact robustness condition or necessary capacity |
|---|---:|---|
| Balanced unresolved hash | \(\lceil M/B\rceil-1\) | \(x(\lceil M/B\rceil-1)<1\) |
| Rank-\(r\) dense linear memory | \(\ge\max(0,(M-r)/r)\) | Necessarily \(r>Mx/(1+x)\) |
| Dimension-\(d\) salience projection | \(\ge\max(0,(M-d)/d)\) | Necessarily \(d>Mx/(1+x)\) |
| Injectively addressed graph | \(0\) | Always robust to this interference channel |

For dense and salience architectures, the necessary conditions become sufficient whenever an implementation attains the corresponding energy bound.

### Derivation

For \(r<M\),

\[
x\frac{M-r}{r}<1.
\]

Multiplication by \(r\) gives

\[
xM<r(1+x).
\]

Hence

\[
\boxed{r>\frac{xM}{1+x}.}
\]

The salience result follows by replacing \(r\) with \(d\).

If \(r<d<M\), a regime in which an optimal-energy salience representation is robust while every rank-\(r\) linear representation fails worst-case robustness is

\[
\boxed{
\frac r{M-r}\le k\sigma^2<
\frac d{M-d}.
}
\]

This interval assumes the salience bound is attained.

---

## 12.3 Exact numerical crossover witness

Choose

\[
M=4,\quad B=2,\quad r=2,\quad d=3,
\quad \sigma=\frac34.
\]

Use:

- Balanced bucket sharing for hashing.
- A rank-two balanced repeated-coordinate representation.
- The four-point simplex in dimension three.
- Injective graph addressing.

Then

\[
W_{\rm hash}=1,\qquad
W_{\rm dense}=1,\qquad
W_{\rm salience}=\frac13,\qquad
W_{\rm graph}=0.
\]

The robustness condition is

\[
\frac{9k}{16}W<1.
\]

| Hops \(k\) | Hash | Dense rank 2 | Salience dimension 3 | Graph |
|---:|---|---|---|---|
| 1 | Pass | Pass | Pass | Pass |
| 2 | Fail | Fail | Pass | Pass |
| 3 | Fail | Fail | Pass | Pass |
| 4 | Fail | Fail | Pass | Pass |
| 5 | Fail | Fail | Pass | Pass |
| 6 | Fail | Fail | Fail | Pass |

For salience,

\[
\frac{9k}{48}<1
\iff 3k<16.
\]

Thus the exact last robust integer horizon is five.

The graph remains robust against this specified interference channel because its off-diagonal coefficients vanish.

This result does not protect the graph against an incorrectly proposed address, physical storage corruption, or an invalid semantic interpretation.

---

# 13. Composite probabilistic–salience–graph architecture

The proposed composition is

\[
\boxed{
\text{Probabilistic query}
\longrightarrow
\text{Sparse candidate retrieval}
\longrightarrow
\text{Deterministic verification}
\longrightarrow
\text{Exact state transition}.
}
\]

A suitable implementation is:

```text
Input
  │
  ▼
Probabilistic backbone
  │  candidate relations and query distributions
  ▼
Orthonormal-salience retriever
  │  top-B typed candidate addresses
  ▼
Certificate and consistency checker
  ├── Reject / abstain / request additional candidates
  └── Accept
        │
        ▼
Exact typed graph operator
        │
        ▼
Committed algebraic state and external memory
```

## Theorem 22 — Composite coverage guarantee

Suppose candidate retrieval contains the correct edge with conditional probability at least \(c_t\) at step \(t\).

Assume a sound and complete verifier on the candidate set.

Then

\[
\boxed{
P_{\rm erroneous\ commit}=0
}
\]

and

\[
\boxed{
P_{\rm complete\ correct\ traversal}
\ge\prod_{t=1}^k c_t.
}
\]

The proof combines the certificate theorem and the conditional probability chain rule.

If every required candidate is guaranteed to be present,

\[
c_t=1,
\]

then arbitrary finite traversal lengths are supported with zero error.

---

## Strict complementarity witness

Let \(X,Y\) be independent fair bits.

The required output is the ordered pair

\[
Z=(X,Y).
\]

Suppose the probabilistic component observes only \(X\), and the graph component carries only \(Y\).

The best single-component accuracy for either component is

\[
\frac12,
\]

because the unobserved bit remains uniformly distributed.

Their composite recovers

\[
(X,Y)
\]

with accuracy one.

This establishes strict improvement when the components carry complementary information.

### Impossibility of universal strict dominance

Consider a graph already containing a known, exact key-to-answer mapping with a correct query address.

Its retrieval accuracy is one.

No composite architecture can achieve accuracy strictly above one.

Similarly, a perfect hash table with collision resolution can solve an exact static lookup query with no interference.

Therefore a universal theorem asserting strict superiority against every component on every workload is false.

The mathematically sound architectural objective is to attain:

- Higher semantic candidate coverage from the probabilistic backbone.
- Efficient geometric retrieval from salience memory.
- Zero committed transition error from deterministic verification.
- Exact relational composition from graph-state execution.

---

# 14. Executed cloud verification

The exact execution produced:

```text
4 (0, 1, 3, 2) (2, 3, 0, 1) (1, 0, 3, 2) rank 32
5 (0, 1, 3, 4, 2) (0, 2, 1, 4, 3) (0, 4, 3, 2, 1) rank 32
pointer bits at least 80
exp threshold between 9 and 10
path success 81/256
k 1 robust [True, True, True]
k 2 robust [False, True, True]
k 3 robust [False, True, True]
k 4 robust [False, True, True]
OK
```

The three robustness columns in the execution represent interference energies \(1,1/3,0\), respectively.

The suite covers:

- Enumeration of \(S_4\) and \(A_5\).
- Derived subgroup closure.
- Every five-cycle commutator target in \(A_5\).
- Explicit alternating-party group words.
- Exact communication-matrix ranks.
- Exhaustive small pointer-function evaluation.
- Disjointness matrix rank.
- Rational exponential enclosures.
- Parity reconstruction.
- Spectral attenuation.
- Margin inequalities.
- Multi-hop probability enumeration.
- Hash allocation counting.
- Low-rank interference.
- Simplex Gram matrices.
- Robustness crossovers.
- Boolean graph reachability on all 512 directed three-vertex graphs, including self-loops.

These are finite computational verifications accompanying the general proofs. They do not constitute a machine-checked proof of an unresolved circuit-complexity separation.

The cloud workspace was mounted read-only, so the script was executed through standard input. The complete runnable source follows.

# 15. Complete exact Python verification script

Save as `verify_cloud5_graph_coprocessor.py` and run with Python 3.10 or later.

```python
from fractions import Fraction as F
from itertools import permutations, product
from math import prod, comb


def rank(A):
    B = [list(map(F, row)) for row in A]
    i = 0
    for j in range(len(B[0])):
        h = next(
            (t for t in range(i, len(B)) if B[t][j]),
            None
        )
        if h is None:
            continue
        B[i], B[h] = B[h], B[i]
        a = B[i][j]
        B[i] = [x/a for x in B[i]]
        for t in range(i+1, len(B)):
            a = B[t][j]
            if a:
                B[t] = [
                    x-a*y for x, y in zip(B[t], B[i])
                ]
        i += 1
    return i


def mul(x, y):
    return tuple(x[i] for i in y)


def inv(x):
    return tuple(x.index(i) for i in range(len(x)))


def comm(x, y):
    return mul(mul(x, y), inv(mul(y, x)))


def word(w, e):
    for x in w:
        e = mul(e, x)
    return e


def derived(P, e):
    D = {comm(x, y) for x in P for y in P} | {e}
    while True:
        T = D | {mul(x, y) for x in D for y in D}
        if T == D:
            return T
        D = T


def groups():
    for n in (4, 5):
        e = tuple(range(n))
        P = {
            p for p in permutations(e)
            if n == 4 or
            sum(
                x > y
                for i, x in enumerate(p)
                for y in p[i+1:]
            ) % 2 == 0
        }

        D = derived(P, e)

        if n == 4:
            V = derived(D, e)
            assert [
                len(P),
                len(D),
                len(V),
                len(derived(V, e))
            ] == [24, 12, 4, 1]

            # The C2 coordinate accumulates independently by XOR.
            for bits in product(range(2), repeat=6):
                z = 0
                for b in bits:
                    z ^= b
                assert z == sum(bits) % 2

        else:
            assert D == P and len(P) == 60

            # The nonidentity elements whose fifth power is
            # the identity are exactly the five-cycles.
            C = {
                x for x in P
                if x != e and word([x]*5, e) == e
            }

            assert len(C) == 24
            assert C <= {
                comm(x, y) for x in C for y in C
            }

        # Find an explicit nonidentity involutory commutator.
        a, b, c = next(
            (x, y, z)
            for x in sorted(P)
            for y in sorted(P)
            for z in [comm(x, y)]
            if z != e and mul(z, z) == e
        )

        A = []
        for x in range(32):
            row = []
            for y in range(32):
                w = []
                for i in range(5):
                    u = a if x >> i & 1 else e
                    v = b if y >> i & 1 else e
                    w.extend([u, v, inv(u), inv(v)])

                t = (x & y).bit_count() % 2
                assert word(w, e) == (c if t else e)
                row.append(1-t)

            A.append(row)

        assert rank(A) == 32
        print(n, a, b, c, "rank", rank(A))


def pointers():
    n = 4
    rows = set()

    for f in product(range(n), repeat=n):
        rows.add(tuple(f[j] for j in range(n)))

    assert len(rows) == n**n

    # Exhaustive four-hop pointer evaluation.
    for f in rows:
        for g in rows:
            v = 0
            for h in (f, g, f, g):
                v = h[v]
            assert v == g[f[g[f[0]]]]

    # Exact inequalities in the deficiency proof.
    assert F(3, 2)**8 < 2**5

    for b in range(1, 65):
        assert sum(
            comb(b, i)*2**i for i in range(b+1)
        ) == 3**b

    n, k = 1024, 5
    print(
        "pointer bits at least",
        n//8-(k-1)*(10+2)
    )

    # Exact disjointness communication rank.
    A = [
        [int((x & y) == 0) for y in range(32)]
        for x in range(32)
    ]
    assert rank(A) == 32


def exp_bounds(x, m):
    # Exact strict lower and upper rational enclosures for exp(x).
    x = F(x)
    term = s = F(1)

    for j in range(1, m+1):
        term *= x/j
        s += term

    assert 0 < x < m+2

    return (
        s,
        s + term*x/(m+1)/(1-x/(m+2))
    )


def mixing():
    eps = F(1, 100)
    R = 99*(1-eps)/eps

    assert exp_bounds(9, 40)[1] < R
    assert R < exp_bounds(10, 40)[0]

    # Exact parity reconstruction from a uniform average.
    for L in range(1, 65):
        for s in range(L+1):
            a = F(s, L)
            y = L*a + 2*sum(
                (-1)**j * max(0, L*a-j)
                for j in range(1, L)
            )
            assert y == s % 2

    # Full rank does not preclude exponential attenuation.
    P = [
        [F(3, 4), F(1, 4)],
        [F(1, 4), F(3, 4)]
    ]

    assert rank(P) == 2

    v = [1, -1]
    for k in range(1, 21):
        v = [
            sum(a*b for a, b in zip(row, v))
            for row in P
        ]
        assert v == [F(1, 2**k), -F(1, 2**k)]

    print("exp threshold between 9 and 10")


def gate():
    # Exhaustive margin inequalities on denominator-eight
    # probability simplices.
    for m in range(2, 6):
        for c in product(range(9), repeat=m):
            if sum(c) != 8:
                continue

            if list(c) != sorted(c, reverse=True):
                continue

            q = [F(x, 8) for x in c]
            d = q[0]-q[1]

            assert (
                (1+(m-1)*d)/m
                <= q[0]
                <= (1+d)/2
            )

    # Exact four-hop path enumeration.
    q = [F(3, 4), F(1, 4)]
    paths = list(product(range(2), repeat=4))

    mass = {
        p: prod(q[i] for i in p)
        for p in paths
    }

    assert sum(mass.values()) == 1
    assert mass[(0,)*4] == F(81, 256)

    # Even numbers of parity errors can cancel.
    assert sum(
        w for p, w in mass.items()
        if sum(p) % 2 == 0
    ) == F(17, 32)

    print("path success", mass[(0,)*4])


def energy(A):
    return max(
        sum(
            x*x for j, x in enumerate(row)
            if i != j
        )
        for i, row in enumerate(A)
    )


def memory():
    for m in range(2, 13):
        for s in range(1, m+1):
            # Balanced unresolved bucket-sharing matrix.
            H = [
                [
                    int(i % s == j % s)
                    for j in range(m)
                ]
                for i in range(m)
            ]

            assert rank(H) == s
            assert energy(H) == (m-1)//s
            assert energy(H) >= F(m-s, s)

        # Rational regular-simplex Gram matrix.
        A = [
            [
                1 if i == j else -F(1, m-1)
                for j in range(m)
            ]
            for i in range(m)
        ]

        assert rank(A) == m-1
        assert energy(A) == F(1, m-1)

    # Exact hash occupancy calculation.
    m, B = 4, 5

    assert sum(
        len(set(h)) == m
        for h in product(range(B), repeat=m)
    ) == 120

    assert F(120, B**m) == prod(
        1-F(i, B) for i in range(m)
    )

    # Rank-two balanced memory, dimension-three simplex,
    # and injective graph addressing.
    W = [F(1), F(1, 3), F(0)]

    for k in (1, 2, 3, 4):
        print(
            "k", k, "robust",
            [k*w*F(3, 4)**2 < 1 for w in W]
        )


def graph():
    # Exhaustive Boolean reachability for every directed
    # graph on three vertices, including self-loops.
    for edges in range(1 << 9):
        E = [
            (i, j)
            for i in range(3)
            for j in range(3)
            if edges >> (3*i+j) & 1
        ]

        S = {0}

        for t in range(3):
            brute = {0}

            for h in range(1, t+1):
                for path in product(range(3), repeat=h):
                    if all(
                        e in E
                        for e in zip((0,)+path, path)
                    ):
                        brute.add(path[-1])

            assert S == brute

            S |= {
                j for i, j in E if i in S
            }

    # Hard edge selection versus aggregated answer mass.
    q = [F(2, 5), F(7, 20), F(1, 4)]

    assert q[0] > q[1]
    assert q[1]+q[2] > q[0]

    # Exact verified-branching cost thresholds.
    assert sum(q[:2])-q[0] > F(1, 5)
    assert sum(q[:2])-q[0] < F(2, 5)

    # Two independent fair bits.
    # Either component sees only one bit.
    # Their composition sees the ordered pair.
    pairs = list(product(range(2), repeat=2))

    assert all(
        sum(a == i for a, b in pairs) == 2
        for i in range(2)
    )

    assert len(set(pairs)) == 4


if __name__ == "__main__":
    groups()
    pointers()
    mixing()
    gate()
    memory()
    graph()
    print("OK")
```

---

# 16. Final research conclusion

The most consequential separation established here is between three computational responsibilities.

| Responsibility | Appropriate primitive | Mathematical guarantee |
|---|---|---|
| Statistical inference | Probabilistic backbone | Conditional prediction quality |
| Candidate discovery | Sparse salience retrieval | Geometric separation and coverage |
| Algebraic execution | Typed deterministic graph state | Exact composition, conservation and address isolation |

The strongest general interface theorem is

\[
\boxed{
\begin{gathered}
\text{Sound verification}\\
+\ \text{exact deterministic transitions}\\
+\ \text{atomic state updates}
\\[2mm]
\Longrightarrow
P(\text{incorrect committed transition})=0.
\end{gathered}
}
\]

The strongest accompanying completion guarantee is

\[
\boxed{
P(\text{complete correct traversal})
\ge\prod_{t=1}^k c_t,
}
\]

where \(c_t\) is conditional verified-candidate coverage.

Together, these identify exactly where probabilistic uncertainty remains and where it can be eliminated.

**The architectural recommendation is to expose deterministic relational execution as a first-class coprocessor with typed addresses, independently verifiable transitions, exact algebraic state, protected writes, and explicit abstention.** This yields rigorous length-independent state correctness under the stated interface contract, while retaining the probabilistic backbone for inference and retrieval.