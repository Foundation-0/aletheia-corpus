# How much information must survive between calls?

A harness sends its current input and snapshot through a channel. Only one readable datum survives. The channel may replace its concrete representation and overwrite the entire intermediate snapshot. How many choices must an external caller remember to let the machine restore both the original input and the original snapshot?

**One fixed pair of programs suffices on the reference software Lisp machine.** Within the effective comparison class below, every machine attaining this minimum is isomorphic to the reference. The result holds even when the machine has no designated instructions for reading, writing, interpreting or binding code.

## The experiment

Write $R(s,p,x,y,t)$ when calling $p$ on $x$ in snapshot $s$ returns $y$ and leaves snapshot $t$. The only observable structure of a machine is this deterministic partial relation and its initial snapshot. The same values serve as programs, arguments and results.

Choose a reading $d$ from values onto finite binary trees. A reading qualifies when every first-order partial recursive tree circuit can run on the data it exposes, from every snapshot. More precisely, for each circuit $b$ some program $p$ satisfies

$$
b(d(x)) \downarrow z \quad\Longleftrightarrow\quad
\exists y,t.\ R(s,p,x,y,t) \land d(y)=z
$$

for every $s,x,z$. This is exactly [the earlier data universality condition](HarnessLisp/WidthClass.lean). The reading may conflate values, the program may change the snapshot and the choice of program may depend on the circuit in an arbitrary way.

A [recovery scheme](HarnessLisp/Relay.lean) of size $k$ consists of $k$ pairs of ordinary values $(p_i,q_i)$. For every $(s,x)$ there must exist a tag $i$ and a successful call $R(s,p_i,x,y,t)$ such that

$$
\forall u,z.\quad d(z)=d(y) \Longrightarrow R(u,q_i,z,x,s).
$$

The caller can choose the tag with full knowledge of the initial configuration. It need not compute that choice. The same tag selects both calls. The receiver gets neither $s$ nor $x$ as an extra argument. It must return the original value exactly and restore the original snapshot, even when $u$ and the representation $z$ are chosen adversarially.

Minimize $k$ over all qualifying readings and schemes. In the one-route case the tag is constant and conveys zero bits. With no finite scheme the machine has no finite minimum. The cost counts external choices only. A transmitted datum can itself be arbitrarily large.

## Comparison class and theorem

[Software](HarnessLisp/RelayCost.lean) asks for lossless numberings of values and snapshots by finite binary trees, with the initial snapshot mapped to the empty tree. These numberings need not agree with the channel reading. Two effectiveness requirements apply in these coordinates.

1. One partial recursive circuit computes the call graph on well-formed requests.
2. For each fixed program $q$ there is a total computable transformation $f_q$ of program codes. Running $f_q(p)$ has exactly the behavior of running $p$ followed by $q$, passing on both the result and the snapshot. No uniform choice of the transformations in $q$ is required.

The second requirement follows for the previous [candidate class](HarnessLisp/WidthClass.lean) given effective evaluation. Its existing image operations install $p$ and then build its composition with $q$. The [extraction proof](HarnessLisp/SerialCode.lean) uses these two calls to compute a code.

The definition of global optimality compares the finite cost of a machine against every feasible cost of every machine in this class. A machine with no finite cost cannot win. Bijections preserving the initial snapshot and the entire call graph transport [the costs](HarnessLisp/RelayCost.lean) and [the comparison class](HarnessLisp/RelayComplete.lean).

The following statements are checked in [RelayMinimum.lean](HarnessLisp/RelayMinimum.lean) and [RelayJoint.lean](HarnessLisp/RelayJoint.lean).

```lean
theorem complete_iff : Optimal M ↔ UniversalHarness.Complete M
theorem characterization : Optimal M ↔ Nonempty (Iso M T)
theorem joint_iff : JointMinimum M ↔ Nonempty (Iso M T)
```

The [joint comparison](HarnessLisp/RelayBudget.lean) measures generation, scheduling and recovery separately. Each can use its own witnesses. Its componentwise least budget is **one seed, three live slots and one route**. The route count alone already forces the isomorphism class at its optimum. All optimal machines therefore admit [the autonomous loop](WIDTH.md), including its requirement that the running controller changes behavior on every cycle.

## Why a round trip gives a stateful computation

1. **Compute the reading.** The reading was introduced as an arbitrary surjection. Two programs succeed on complementary kinds of data, the empty tree and nonempty trees. Search for a [finite certificate](HarnessLisp/FlowCertificate.lean) of either success. Exactly one test can succeed. Lift the two child selectors to operations on values and traverse the resulting tree. [RelayRead.lean](HarnessLisp/RelayRead.lean) proves the reading is total computable in the chosen numbering.
2. **Recover the configuration.** A single route makes the first call total. Its readable result defines a computable encoding $E(s,x)$. Two inputs with the same encoding must agree, since the receiver on the same argument in the same arbitrary snapshot must recover both. Enumerating pairs and testing their encodings gives a [partial inverse](HarnessLisp/RelaySearch.lean) on the range. No decision procedure for range membership is needed.
3. **Insert a computation.** Given a partial computation mapping $(s,x)$ to $(y,t)$, apply the inverse of $E$, compute the requested result, then send $E(t,y)$ to the receiver. The receiver must return $y$ and restore $t$, regardless of any intermediate changes. Malformed outputs are rejected. The [lifting proof](HarnessLisp/RelayLift.lean) uses serial composition to obtain a single program with this exact call graph, including absence of results.
4. **Obtain uniform specialization.** The previous step gives individual programs. Start with a program that prefixes the empty tree to an input. Another program advances that prefix by one step in the tree enumeration. Repeatedly applying its computable postcomposition builds a total table of programs that prefix arbitrary parameters. One further fixed suffix interprets the packaged code, parameter and input. [SerialCode.lean](HarnessLisp/SerialCode.lean) proves that this supplies a uniform compiler. This yields the internal specialization condition of Section 2 of the [preprint](paper/main.pdf).
5. **Prove the converse.** Stateful completeness lets a machine send a pair containing the snapshot and input, and decode it while ignoring any intervening snapshot. It also supplies effective postcomposition. [RelayComplete.lean](HarnessLisp/RelayComplete.lean) supplies both implications for [the equivalence proof](HarnessLisp/RelayMinimum.lean#L29) at the level of a single machine. The [existing classification theorem](HarnessLisp/UniversalIso.lean) then identifies the isomorphism class.

The generic data proofs reuse the verified compiler and evaluator to [factor data programs into ordinary circuits](HarnessLisp/RelayData.lean). This is a proof about the power of the benchmark language. Competing machines are never required to use the reference instruction table, implement named primitives or provide a translation to the reference.

## What separates the examples?

| Software system | Least number of routes | Reason |
| --- | ---: | --- |
| [Reference machine](HarnessLisp/RelayReference.lean) | 1 | A single pair of programs preserves both the input and the snapshot. |
| [Reference with an extra bit](HarnessLisp/RelayFinite.lean) | 2 | Each program returns its own bit. A fixed receiver can recover only one possible input bit. |
| [Two synchronized copies](HarnessLisp/RelayProduct.lean) | No finite number | Every qualifying reading ignores one whole infinite coordinate. |

The last system meets the same [effective presentation requirement](HarnessLisp/ProductFormat.lean) and matches the reference on both previous minima. Its success sets at a fixed snapshot are rectangles. For any tree there is a data circuit rejecting just that tree. Applying these tests to a reading of the product forces every corner of a rectangle to agree in reading with at least one of the two adjacent corners. A nonconstant row then forces every column to be constant, and conversely. To restore the ignored coordinate after substitution, a fixed receiver can produce at most one answer in that coordinate from a fixed replacement. A finite set of receivers cannot recover infinitely many possible answers.

Even with finite factors, [no synchronous product with two nontrivial value sorts](HarnessLisp/PointTest.lean) is optimal. A rectangular success set cannot omit just one argument. The reference can perform this test at every snapshot.

## Scope and verification

The channel is a modeling choice. The theorem prices the side information needed to preserve a complete configuration while the stored representation and the intervening snapshot may change. Keeping a private copy, restricting the allowed substitutions, counting bytes or charging for execution time would change the problem. The theorem does not decide how to provide persistence, permissions or host isolation. Uniqueness concerns the isomorphism class, and multiple isomorphisms can exist.

Run `make check` at the repository root. [The import audit](scripts/audit.py) checks the definitions against a restricted set of modules. [The proof audit](scripts/Audit.lean) checks that neither objective depends on the reference machine or the earlier completeness predicates, and that `complete_iff` uses neither classification proof nor a machine isomorphism. [ConjugacyCheck.lean](ConjugacyCheck.lean) checks the statements and reports the axioms of every public theorem.
