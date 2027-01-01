# Stateful conjugacy from unary simultaneous renaming

**The effective stateful theorem follows from the unary theorem.** Present
each machine separately, use the unary theorem once and keep its permutation
unchanged. The [stream construction](HarnessLisp/UnaryStreamIso.lean#L50)
fixes every serialized snapshot. It represents one stateful call by a finite
sequence of unary applications on each successful run.

Section 10 of the [preprint](paper/main.pdf) extends Proposition 11.
The [one-call obstruction](#one-call) and the [multi-call reduction](#several-calls)
apply to different representations. The [alternating-path proof](CONJUGACY.md)
works independently of the reduction.

## The question about witnesses

[Vereshchagin and Shen, *Computable Functions*, Theorem 30, p. 53](https://moodle.umontpellier.fr/pluginfile.php/1652584/mod_folder/content/0/Shen%2C%20Vereshchagin%20-%202003%20-%20Computable%20Functions.pdf?forcedownload=1#page=61)
give a computable permutation $h$ for two unary Gödel evaluators such that

$$
U(p,x,y) \iff V(h(p),h(x),h(y)).
$$

Here $U(p,x,y)$ means that program $p$ on input $x$ returns $y$.
The theorem guarantees existence and leaves the choice of $h$ open.
A proof that uses only this guarantee and reuses the witness directly
must work for every such $h$.

The [numerical statement](HarnessLisp/UnaryNumerical.lean#L22) is over
natural numbers. For this formalization, partial computability means
realizability by first-order recursive circuits on the fixed
[enumeration of binary trees](HarnessLisp/TreeOrder.lean). A Gödel evaluator
is effective and admits a total compiler for each parameterized partial
computation. [Numerical.theorem30_iff](HarnessLisp/UnaryNumerical.lean#L125)
transports both hypotheses and the conclusion to the tree calculus. A
[search for preimages](HarnessLisp/UnaryTheorem30.lean) recovers a computable
inverse. No equivalence with a separate library such as Mathlib's partial
recursive functions is assumed or formalized here.

[Reduction.from_naturals](HarnessLisp/UnaryReduction.lean#L41) takes the
numerical statement as its only theorem premise. The repository also
[proves the tree version](HarnessLisp/UnaryCentralizer.lean#L34) separately
so that [both versions can be checked](ConjugacyCheck.lean) without adding
an axiom.

## One call

Fix two acceptable stateful evaluators $R,S$ in numberings witnessing the
paper's completeness conditions. Write $R(s,p,x,y,t)$ for a call from state
$s$ to state $t$. Choose a [coding](HarnessLisp/UnaryEncoding.lean) on each
side, independently, even after seeing **both** machines. On the source side
the required equation is

$$
R(s,p,x,y,t) \iff U(C_A(p),I_A(s,x),O_A(y,t)).
$$

The program numbering $C_A$ is a bijection. The input and output maps
need only satisfy this equation. They can leave some unary codes unused.
None of these maps need be computable. The target uses its own $C_B,I_B,O_B$
and $V$. Both unary graphs must satisfy the hypotheses of the unary theorem.

Direct reuse fixes the value map $f_h=C_B^{-1}\circ h\circ C_A$.
The state map $g$ can depend on $h$ and need not be computable or bijective.
Write $L(h,g)$ for the conjunction of preservation of the initial state
$g(\epsilon)=\epsilon$ and the forward implication

$$
R(s,p,x,y,t) \Longrightarrow S(g(s),f_h(p),f_h(x),f_h(y),g(t)).
$$

[Unary.no_direct_lift](HarnessLisp/UnaryDirect.lean#L45) proves

$$
\forall R,S\;\forall (U,A),(V,B)\;\exists h\;\forall g\;\neg L(h,g)
$$

with the hypotheses above. [Unary.no_direct_reduction](HarnessLisp/UnaryDirect.lean#L68)
states the equivalent impossibility of choosing encodings that work for
every witness. [Unary.system_failure](HarnessLisp/UnaryDirect.lean#L100)
returns to the original systems. They are isomorphic, yet the particular
value map fails even for a homomorphism.

Proposition 11 starts with fixed pairings and constructs two machines.
It puts no effectiveness condition on the flattened graphs. Here we start
with arbitrary machines and quantify over every coding to which the unary
theorem applies. [Unary.canonical_failure](HarnessLisp/UnaryDirect.lean#L87)
supplies such a coding for every pair. The [self-comparison](ConjugacyCheck.lean)
checks that the reference machine has both a good witness (the identity)
and a bad one for the very same encoding.

### Proof

1. **Test one input.** Write $A_s(z)=I_A(s,C_A^{-1}(z))$ and define $B_s$
   analogously. A unary program defined only on $A_s(z)$ can return a
   represented output there. Since every unary index names a source program,
   the forward call law and the unary equivalence force
   $h(A_s(z))=B_{g(s)}(h(z))$. A program returning its input state as a
   value forces $g$ to be injective by determinism.
   See [intertwines and state_injective](HarnessLisp/UnaryEncoding.lean#L43).
2. **Fix the initial slice.** Suppose every $h$ lifted. Comparing one $h$
   with $k\circ h$ for any target automorphism $k$ shows that $B_\epsilon$
   commutes with all such $k$. If program $d$ is undefined everywhere,
   [move_other](HarnessLisp/UnaryPoint.lean) supplies an automorphism fixing
   $d$ and moving any prescribed other value. Hence $B_\epsilon(d)=d$.
3. **Detect the initial state.** Run the encoded target state reader and
   test for the encoded result $(\epsilon,\epsilon)$. Its success set $P$
   is semidecidable. On represented inputs it detects exactly the initial
   state. By step 2, it includes every everywhere-undefined target index.
4. **Force a collision.** [Unary.reach](HarnessLisp/UnaryCentralizer.lean#L108)
   sends any chosen source index into such a $P$ by a simultaneous renaming.
   Its proof wraps a target program in a test of its own index for membership
   in $P$. A failed test would make that index everywhere undefined and
   therefore a member of $P$. Padding forces the chosen source index to
   match a wrapper. Applying this to $A_s(z)$ with $s\ne\epsilon$ gives a
   witness with $g(s)=\epsilon=g(\epsilon)$, contradicting injectivity.

## Several calls

The [protocol](HarnessLisp/UnaryProtocol.lean) reads a pair $(a,b)$ from
a code $z$ by finding $r$ with $U(z,z,r)$, $U(r,z,a)$ and $U(r,r,b)$.
A [computable constructor](HarnessLisp/UnaryProtocolIso.lean) can always
produce such a code. Padding makes the selector $r$ distinct from $z$.

One stateful call first reads two continuations from the result of applying
$p$ to $x$. The initial state chooses the first. A nonempty state chooses the
second and supplies its payload. Two more pair observations recover the
return value and final state. The protocol uses equality to distinguish an
empty state from a state carrying a value. Every unary renaming respects
these observations. The induced state map fixes $\epsilon$ and sends
$\operatorname{next}(x)$ to $\operatorname{next}(h(x))$.

[Evaluation](HarnessLisp/UnaryProtocolEval.lean) and
[compilation](HarnessLisp/UnaryProtocolCompile.lean) prove that this
interpretation yields an acceptable stateful evaluator for every unary
Gödel evaluator. A [circuit construction](HarnessLisp/DataCircuit.lean)
establishes the paper's evaluation condition directly in the same numbering.
[Protocol.lift](HarnessLisp/UnaryProtocolIso.lean#L128)
turns **every** unary witness into an isomorphism of the resulting machines
with exactly the same value map. This part does not require a stateful
matching between the two machines.

### Constructing the presentation without matching

For an arbitrary acceptable $R$, [Protocol.presentation](HarnessLisp/UnaryPresentation.lean#L14)
proves $\exists U,\ \mathrm{Godel}(U)\land\mathrm{run}(U)=R$.
All five coordinates agree, including the program index. For a complete
unnumbered harness, [present_system](HarnessLisp/UnaryPresentation.lean#L29)
uses exactly the two numberings witnessing completeness. Neither construction
requires the unary theorem.

The main difficulty is that the unary evaluator must be universal, yet every
program index already has a prescribed stateful behavior. The
[reserved-row construction](HarnessLisp/UnaryReserve.lean#L115) resolves
these obligations together.

1. By [padding](HarnessLisp/DataPad.lean) choose a field $A$ for $R$ that
   can recover the parameter of a specialized program. Let
   $e_d(v)=A.\mathrm{pack}(d,(d,v))$. Recover a candidate $v$ and rebuild
   $e_d(v)$ to recognize these indices.
2. For each tentative header $d$, give $U_d$ a copy of a fixed unary Gödel
   evaluator $E$ on the reserved indices, with $U_d(e_d(v),x)=E(v,x)$.
   This alone supplies universality. At every other index $p$, return a
   [first reply](HarnessLisp/UnaryProtocolRows.lean) whose subsequent calls
   use reserved indices to simulate $R(s,p,x)$. No result at a different
   state is needed to construct this reply.
3. The protocol evaluator is [uniform in the header](HarnessLisp/UnaryProtocolEval.lean#L109).
   Compile the single computation that takes $(d,v)$ as parameter and
   interprets $U_d$ at index $e_d(v)$. Let $k$ be the resulting header in
   $R$. Specializing it at $(k,v)$ gives, for all $s,v,x,y,t$,

$$
 R(s,e_k(v),x,y,t)
 \iff \mathrm{run}(U_k)(s,e_k(v),x,y,t).
$$

This handles every reserved index. Step 2 handles all others. The proof
produces $U_k$ from one machine, before seeing the other machine or any
witness. It is an existence theorem given a completeness witness, with no
algorithm for discovering suitable numberings in a runtime.

### Fixing every snapshot

The finite protocol above sends nonempty states through a permutation
derived from $h$. Recovering the paper's stronger fixed-numbering statement
requires a different interpretation. The [stream protocol](HarnessLisp/UnaryStream.lean)
represents a state by a position or a length.

* **Input.** If the initial snapshot of a call is the $n$th tree in the
  enumeration, skip $n$ stream nodes and invoke the selected continuation.
  A node splits into a code for the current result and a code for the tail.
  Skipping a node leaves its result unevaluated.
* **Output.** Split the result into a value and a counter code. Repeatedly
  apply the counter to itself until its output equals its input. The number
  of nonstationary steps gives the final snapshot index. The
  [compiler](HarnessLisp/UnaryStreamRows.lean) uses distinct indices for
  distinct counter values, so a chain cannot stop early.

A bijection preserving unary application preserves equality, every finite
path and its length. [Stream.lift_calls](HarnessLisp/UnaryStreamIso.lean#L40)
therefore fixes both snapshots. The reverse direction uses the inverse
renaming, so divergence is preserved as well. There is no uniform bound on
the number of unary applications in this version. [Partial iteration](HarnessLisp/PartialLoop.lean)
makes the [uniform stream evaluator](HarnessLisp/UnaryStreamEval.lean) effective.

Apply the reserved-row construction separately to $R$ and $S$, obtaining
$U$ and $V$ with $\mathrm{run}_{\mathrm{stream}}(U)=R$ and
$\mathrm{run}_{\mathrm{stream}}(V)=S$. For **every** witness $h$ furnished
by the unary theorem,

$$
 R(s,p,x,y,t) \iff S(s,h(p),h(x),h(y),t).
$$

[Reduction.effective](HarnessLisp/UnaryReduction.lean#L13) transports this
statement back through the original numberings. Choosing the reference
machine as target gives the forward implication of the main theorem.
The converse pulls back its numberings along an isomorphism.

### Verification

Run `make check`. The [dependency audit](scripts/Audit.lean) follows the
constants used by elaborated proofs, including private helpers. It checks
that the parameterized reduction avoids the original stateful matching
theorems, the alternating-path construction and the separate proof of the
unary theorem. That separate proof can reuse alternating paths and is
checked for dependencies on the original stateful matching theorems.
