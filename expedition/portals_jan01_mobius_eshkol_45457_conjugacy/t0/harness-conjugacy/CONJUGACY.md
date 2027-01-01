# How to match programs that can run their own results

[Preprint](paper/main.pdf) · [Main theorem](HarnessLisp/UniversalIso.lean#L85) · [Completeness](HarnessLisp/UniversalHarness.lean#L57) · [Lean checks](ConjugacyCheck.lean)

Suppose a program returns a value $q$. A caller stores it, retrieves it later, and runs $q$ on itself. Which translation should the caller use for $q$ at each step?

The classification theorem gives **one bijection for all three roles**. The same map sends the earlier return value to $f(q)$, the new program to $f(q)$, and its argument to $f(q)$. The theorem also supplies a bijection $g$ on snapshots that preserves the initial state.

$$
R_H(s,p,x,y,t) \iff R_K(g(s),f(p),f(x),f(y),g(t)).
$$

Here $p$ runs on argument $x$ in state $s$, returns $y$ and leaves state $t$. The [machine interface](HarnessLisp/Unmarked.lean#L7) allows at most one result and final state for each call. Failure and divergence both appear as the absence of a result. The [isomorphism](HarnessLisp/Isomorphism.lean#L8) covers all values and snapshots, including programs that happen to have the same behavior.

## What qualifies a machine?

The [reference machine](HarnessLisp/RichTree.lean) $T$ represents programs as tree data. It supports dynamic application, conditional evaluation and a mutable image. A [verified compiler](HarnessLisp/RichLambda.lean#L148) implements an untyped call-by-value lambda calculus with lexical closures on this machine.

The criterion for a candidate $H$ can be stated independently. It uses [Flow](HarnessLisp/Flow.lean#L9), a first-order language of recursive computations on finite binary trees. A circuit can copy data, form constants and pairs, project children, compose, branch and recur on its fixed body. A snapshot travels as ordinary data. Flow has no built-in instruction for executing an arbitrary tree.

| Requirement | What the candidate must provide |
| --- | --- |
| [Lossless numberings](HarnessLisp/UniversalHarness.lean#L12) | Independent bijections from values and snapshots onto all finite binary trees. The initial snapshot maps to the empty tree. |
| [Effective evaluation](HarnessLisp/UniversalHarness.lean#L35) | A single circuit describes the entire call relation in these coordinates. |
| [Coverage](HarnessLisp/UniversalHarness.lean#L52) | For every circuit $b$ and parameter $a$, one program realizes its exact partial transformation from $(s,x)$ to $(y,t)$ for all snapshots and arguments. A missing result must agree too. |
| [Internal specialization](HarnessLisp/UniversalHarness.lean#L40) | One program, run from the initial snapshot on $(p,a)$, returns code $q$ whose action on $x$ agrees with that of $p$ on $(a,x)$ from every snapshot. The act of generating $q$ may leave any final snapshot. |

The theorem requires the existence of suitable numberings. It gives no algorithm for finding them in a particular implementation. Given witnessing numberings for two complete machines, [both directions of the value translation are total data computations](HarnessLisp/Conjugacy.lean#L17), and the serialized snapshots stay fixed.

### An equivalent condition without a designated binder

Keep the numberings and effective evaluation. Replace the last two requirements by [uniform code generation](HarnessLisp/UniformHarness.lean). There is a total generator $U$ such that for every circuit $b$ one can choose a header $k$ for which $U(k,a)$ realizes the entire action of $b$ with parameter $a$. The choice of $k$ must work for every subsequent $a$.

The generator may discard its argument or return the same code for different requests when their actions agree. [The equivalence proof](HarnessLisp/UniversalIso.lean#L88) constructs an internal binder from this condition. Neither definition imports the reference instruction set or evaluator. Both share the tree benchmark and the same observation interface.

### Which Lean definitions to use

Start with [`UniversalHarness.Complete`](HarnessLisp/UniversalHarness.lean#L57) and [`UniversalIso.characterization`](HarnessLisp/UniversalIso.lean#L85). [`Recovery.Iso`](HarnessLisp/Isomorphism.lean#L8) specifies what an isomorphism preserves. The numberings and binder predicates live in `UniversalHarness.lean` so their definitions depend only on the benchmark.

The proof uses several intermediate conditions. [`DataCriterion.Acceptable`](HarnessLisp/DataCriterion.lean#L14) gives a uniform generator for data programs. [`DataFlow.Complete`](HarnessLisp/DataFlow.lean#L61) additionally asks for a recoverable parameter field. [Padding](HarnessLisp/DataPad.lean) supplies it. The corresponding existential conditions on whole machines are `DataCriterion.Complete` and `DataModel.Sufficient`. Results in `DataMain` concern this intermediate construction. Use `UniversalIso` for the theorems in the paper.

## Four steps in the proof

### 1. Verify that the reference machine belongs to the class

[Compile a circuit into a program](HarnessLisp/FlowCompile.lean#L194) that leaves the current snapshot untouched. In the other direction, [one circuit evaluates the reference machine](HarnessLisp/FlowEval.lean#L250). A [wrapper](HarnessLisp/DataField.lean#L55) passes the parameter, current snapshot and argument to the compiled circuit. It commits the new snapshot only when the result is a pair.

These translations also give a [normal form for auxiliary data computations](HarnessLisp/UniversalIso.lean#L22). This is where the proof uses the reference evaluator to justify the extra data operations needed below.

### 2. Recover parameters even when the generator discards them

For a fixed request and size bound, construct [a family of candidate programs](HarnessLisp/DataFresh.lean#L57) indexed by a tree $i$. Each candidate receives enough information to compute its own code. If that code exceeds the bound, it performs the requested action. Otherwise it returns $i$ and leaves the empty snapshot.

Suppose every candidate were too small. Only finitely many trees fit below the bound, so two different indices would yield the same program. Running it on the same snapshot and argument would then give different answers. Determinism rules this out. Hence [searching for a large enough candidate terminates](HarnessLisp/DataFresh.lean#L92).

Process requests in a [fixed enumeration](HarnessLisp/TreeOrder.lean#L101). At each step choose a representative larger than both the request and the preceding representative. Given an output, scan the table until its entry size reaches or exceeds the output size. Strict growth lets the algorithm [recover the original request](HarnessLisp/DataPad.lean#L57) on the range. Re-encoding decides membership. This proof of termination places no practical bound on the search cost.

### 3. Match the two sets of programs

Treat the pair of interpreter headers $d=(k,m)$ as a variable for now. In either direction, pack $d$ and a source program into a target program using the recoverable generator. Each arrow strictly increases size. Each vertex has exactly one outgoing arrow and at most one predecessor.

[Follow predecessors](HarnessLisp/DataRoute.lean#L33) until the size can decrease no further. Pair adjacent vertices starting at that end. This yields [mutually inverse maps](HarnessLisp/DataRoute.lean#L64) between the two sets of programs. The algorithms [terminate for every descriptor](HarnessLisp/DataTotal.lean#L69), even before choosing the two actual interpreter headers.

### 4. Make the matching preserve execution

Construct two [interpreters](HarnessLisp/DataWrap.lean#L55). Each uses the matching to translate the local argument into the foreign coordinates, evaluates the foreign program and translates the result back. The snapshot passes through unchanged in serialized coordinates.

The interpreters take $d$ as an ordinary parameter. Their construction therefore needs no advance knowledge of their own headers. Once the headers $k,m$ exist, set $d=(k,m)$. Every matched pair uses one of the two interpreter arrows. The [conjugacy proof](HarnessLisp/DataIso.lean#L20) checks both cases and obtains the same call equivalence.

Finally [transport the maps](HarnessLisp/DataModel.lean) back to the original domains. For the converse, use an isomorphism to pull the reference numberings back to the candidate. This proves

$$
\operatorname{Complete}(H) \iff H \cong T.
$$

## Consequences and limits

* **The correspondence need not be unique.** An [automorphism](HarnessLisp/UniversalSymmetry.lean#L17) can fix every snapshot and move every value. No value is uniquely identifiable from the unmarked call relation and initial state alone.
* **Code layout can change.** One [alternative evaluator](HarnessLisp/UniversalRedundancy.lean#L51) runs just the left child of every nonempty program but keeps the whole tree when used as data. Even with this many-to-one addressing scheme, a separate bijection matches the full call relations. [Every such isomorphism moves the value encoding `save`](HarnessLisp/UniversalRedundancy.lean#L65).
* **Encoding pairs can hide a state change.** For any two bijective pairings, swap the codes of outputs $(y,s_0)$ and $(y,t)$ with $t \ne s_0$. Apply that same swap to each of the three positions in the flattened graph. After decoding, a [constant program](HarnessLisp/Flattening.lean#L133) that used to leave $s_0$ now leaves $t$. The [counterexample](HarnessLisp/Flattening.lean#L167) proves both machines complete and supplies a state-fixing isomorphism, but the chosen swap cannot serve as its value map. The [concrete pairing](HarnessLisp/Pairing.lean#L30) makes room for the empty tree by shortening unary chains.
* **Reflection alone falls short.** Completeness [implies reflection, composition and dynamic installation](HarnessLisp/UniversalFeatures.lean#L83). The [synchronous product](HarnessLisp/Product.lean) has all three capabilities. At any fixed program and snapshot its successful inputs form a rectangle. A rectangle can isolate one point but cannot omit exactly one point. Coverage requires the latter test.
* **Coverage constrains protected state.** A constant circuit can write any requested snapshot from any starting snapshot. Thus a [state predicate preserved by every successful call](HarnessLisp/State.lean) must have the same truth value everywhere. An immutable bit with two possible values in the modeled state violates coverage. The theorem does not justify removing host isolation or storage.

## Check the formalization

From the repository root, run `make check` for the [executable example](Demo.lean), theorem checks and dependency audit. To see the axiom report directly, use the pinned Lean 4.24.0 toolchain.

```sh
lake build
lake env lean ConjugacyCheck.lean
```

The [checks](ConjugacyCheck.lean) expose the quantifiers of both formulations. The [paper source](paper/main.tex) and [declaration index](paper/artifact.tex) connect the proof steps to their Lean statements.
