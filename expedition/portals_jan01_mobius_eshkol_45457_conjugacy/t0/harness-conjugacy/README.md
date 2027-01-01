# Any Sufficiently Complete Harness Is Necessarily Isomorphic to a Software Lisp Machine

**Ryan Kung** · lispmachinelab · [ryan@lispm.ai](mailto:ryan@lispm.ai)

[Read the preprint](paper/main.pdf) · [LaTeX](paper/main.tex) · [Main theorem](HarnessLisp/UniversalIso.lean#L85) · [Lean checks](ConjugacyCheck.lean) · [Proof guide](CONJUGACY.md)

A harness returns a program. Its caller stores it, reads it back, and runs it on itself. What must a translation preserve for all three uses to agree?

In Lean 4 we prove that **any two complete harnesses are isomorphic**. The software Lisp machine in this repository is one verified representative. A harness may use an entirely different implementation. The theorem preserves calls and the initial state, leaving instruction names and tree constructors open.

Given numberings that witness completeness, **one computable permutation translates programs, arguments and returned values together while fixing every serialized snapshot**. The numberings themselves need not be computable. In the original coordinates we obtain a value bijection $f$ and a snapshot bijection $g$.

$$
R_H(s,p,x,y,t) \iff R_K(g(s),f(p),f(x),f(y),g(t)).
$$

Here $p$ runs on $x$ in snapshot $s$, returns $y$, and leaves snapshot $t$. A missing result represents failure or divergence. The equivalence includes the next call when the output becomes the program.

**Scope.** Coverage makes the entire modeled snapshot [overwritable](HarnessLisp/State.lean). A host policy that can vary but cannot be changed by programs must stay outside that snapshot. The result leaves host isolation, storage and implementation costs open.

## The theorem

The [reference machine](HarnessLisp/RichTree.lean) $T$ has tree-encoded programs, dynamic application, branching and a mutable image. It can execute [compiled lexical closures](HarnessLisp/RichLambda.lean). The main result is an equivalence.

```lean
theorem characterization : Complete M ↔ Nonempty (Iso M T) :=
  ⟨necessity, fun ⟨f⟩ => invariant f reference⟩
```

The forward direction [constructs the matching](HarnessLisp/Conjugacy.lean) for two complete machines and applies it to the [verified representative](HarnessLisp/UniversalIso.lean#L67). The converse [pulls back its numberings](HarnessLisp/DataModel.lean#L64) along the given isomorphism. The isomorphism class is unique even though [an automorphism can move every value while fixing every snapshot](HarnessLisp/UniversalSymmetry.lean#L17).

### What “sufficiently complete” means

A [harness](HarnessLisp/Unmarked.lean) has two sorts, values and snapshots. Choose a bijection from each onto all finite binary trees, sending the initial snapshot to the empty tree. The [definition](HarnessLisp/UniversalHarness.lean) asks for some such numberings satisfying three conditions.

1. **Effective evaluation.** A single first-order recursive tree circuit describes the entire call relation.
2. **Coverage.** For every circuit and fixed parameter, a program realizes its exact partial transformation of argument and state. It must work on every snapshot and agree on the absence of results.
3. **Internal specialization.** A program run from the initial state can bind a parameter to any program. The resulting code must work on every snapshot.

An [equivalent formulation](HarnessLisp/UniformHarness.lean) uses a total generator of specialized code and designates no program inside the harness. Both definitions use the [same mathematical benchmark](HarnessLisp/Flow.lean). Neither imports the reference instruction table or its evaluator. The theorem assumes that suitable numberings exist and supplies no procedure for discovering them in an arbitrary runtime.

### Where the hypotheses matter

* [The synchronous product](HarnessLisp/Product.lean) of two reference machines can reflect, extend its image, compose programs and isolate any state–argument pair by a success test. It cannot implement a test that fails on exactly one argument at a fixed state. Its success sets are rectangles. The obstruction survives every renumbering.
* [A change in code layout](HarnessLisp/UniversalRedundancy.lean#L51) preserves completeness while forcing [every isomorphism to move the code of `save`](HarnessLisp/UniversalRedundancy.lean#L65).
* The [pair-encoding counterexample](HarnessLisp/Flattening.lean#L167) in Section 9 works for any fixed input and output pairings. One computable permutation preserves every encoded call but cannot be the value map of a stateful isomorphism. A different isomorphism fixes every snapshot.
* [A second proof via Vereshchagin and Shen, Theorem 30](DIRECT_REDUCTION.md) uses several unary applications to represent one stateful call. Every simultaneous renaming of the resulting evaluators fixes the serialized snapshots under this interpretation. Separate one-call encodings cannot give the same guarantee.

## Internal generation and minimum width

A [separate Lean result](WIDTH.md) measures the number of live value slots at the call interface. One seed generates every value and snapshot of the reference machine. Three slots suffice for a fixed loop that represents all requests, executes every successful call and changes its controller on every cycle. Two slots cannot do this for any machine universal on readable data.

The [synchronous product](HarnessLisp/WidthMinimum.lean) attains the same minimum and is not isomorphic to the reference. Values and snapshots may be arbitrarily large. This result concerns the interface and gives no ranking of runtime speed, memory use or host isolation.

## Exact recovery and completeness

A [finer comparison](RECOVERY.md) asks how much information the caller must retain between two calls to recover the original input and snapshot. Only the readable datum survives. The channel may replace its representation and erase the entire intermediate snapshot.

For machines with effective evaluation and computable composition with each fixed suffix, the [unique optimum up to isomorphism](HarnessLisp/RelayMinimum.lean) is the reference machine. One fixed pair of programs suffices, so the caller sends zero extra bits. A second example needs two choices. The synchronized pair requires more than any finite number.

[Theorem 13](paper/recovery.tex) gives the exact equivalence. In the software class, each of the following conditions implies the other two.

* Some reading supports every partial data circuit. One fixed pair of programs saves the input and snapshot and recovers both from any representative of the saved datum, starting in any intervening snapshot.
* The harness satisfies the [three completeness conditions](HarnessLisp/UniversalHarness.lean).
* The harness is isomorphic to the reference software Lisp machine.

The [first equivalence](HarnessLisp/RelayMinimum.lean#L29) uses neither isomorphism proof. It follows by inserting a data computation between saving and restoring. [Classification](HarnessLisp/UniversalIso.lean#L85) gives the last equivalence. The [joint minimum](HarnessLisp/RelayJoint.lean) is one seed, three live slots and one recovery route, with separate witnesses for each measurement.

## Reproduce the proofs

Install [Elan](https://github.com/leanprover/elan), Make, and Python 3.9 or later. Make looks for `lake` on your `PATH` and then in `~/.elan/bin`. The repository pins Lean 4.24.0 and imports only its standard library. The first invocation may download the toolchain.

```sh
make check
```

This builds the library, runs the [executable example](Demo.lean), checks [the theorem signatures](ConjugacyCheck.lean), and compares the axiom reports for 307 public theorems against the allowlist `propext`, `Classical.choice`, `Quot.sound`. See `verification.log` for individual reports.

The [audit](scripts/audit.py) checks the unary reduction for transitive dependencies on the original matching proof. It uses [Lean's declaration and import metadata](scripts/Audit.lean) to check the theorem list and the dependencies of both completeness definitions. It also checks the imports of the width and generation definitions and verifies that the main width results are independent of both isomorphism proofs. The recovery definitions exclude the reference evaluator and the preprint's completeness predicate. The audit checks that the equivalence proof uses neither classification theorem. Every source file under `HarnessLisp/` must be reachable from `HarnessLisp.lean`. The audit also checks for `sorry`, `admit` and new axioms, including in unused private declarations.

To inspect the statements directly without the Python audit, run these commands with `lake` on your `PATH`.

```sh
lake build
lake env lean ConjugacyCheck.lean
```

Run `make demo` for just the small example. It stores the right projection, fetches it, and invokes it on a pair. The bounded interpreter can establish a successful run. A timeout alone cannot establish divergence.

## Follow the construction

| Paper | Formalization |
| --- | --- |
| §§2–3 · Interface and reference | [Isomorphism](HarnessLisp/Isomorphism.lean), [tree evaluator](HarnessLisp/RichTree.lean), [runner](HarnessLisp/RichRunner.lean) |
| §4 · Exact translations | [Compilation](HarnessLisp/FlowCompile.lean), [evaluation](HarnessLisp/FlowEval.lean), [commit](HarnessLisp/DataField.lean) |
| §5 · Uniform specialization | [Internal binder](HarnessLisp/DataInternal.lean), [uniformity](HarnessLisp/UniversalIso.lean#L44), [system equivalence](HarnessLisp/UniversalIso.lean#L95) |
| §6 · Recoverable parameters | [Fresh representatives](HarnessLisp/DataFresh.lean), [padding](HarnessLisp/DataPad.lean) |
| §7 · Matching | [Alternating paths](HarnessLisp/DataRoute.lean), [totality](HarnessLisp/DataTotal.lean) |
| §8 · Simultaneous conjugacy | [Interpreters](HarnessLisp/DataWrap.lean), [matching calls](HarnessLisp/DataIso.lean), [transport](HarnessLisp/DataModel.lean) |
| §9 · Scope | [Product obstruction](HarnessLisp/Product.lean), [state invariants](HarnessLisp/State.lean), [redundant encodings](HarnessLisp/UniversalRedundancy.lean), [flattened calls](HarnessLisp/Flattening.lean) |
| §10 · Unary reduction | [Single-call obstruction](HarnessLisp/UnaryDirect.lean), [stream presentation](HarnessLisp/UnaryStreamIso.lean), [reduction](HarnessLisp/UnaryReduction.lean) |
| §11 · Recovery and completeness | [Reading](HarnessLisp/RelayRead.lean), [stateful computation](HarnessLisp/RelayLift.lean), [specialization](HarnessLisp/SerialCode.lean), [equivalence](HarnessLisp/RelayMinimum.lean) |
| §12 · Costs and joint minimum | [Two routes](HarnessLisp/RelayFinite.lean), [products](HarnessLisp/RelayProduct.lean), [width](HarnessLisp/WidthMinimum.lean), [joint bound](HarnessLisp/RelayJoint.lean) |

## Build and cite the paper

The [preprint](paper/main.pdf) uses George Kour's [arxiv.sty](https://github.com/kourgeorge/arxiv-style) community template. The [local copy](paper/arxiv.sty) includes its MIT license.

To rebuild the PDF, use a TeX Live installation with pdfLaTeX, BibTeX and latexmk. On Ubuntu the packages used in [CI](.github/workflows/check.yml) are `latexmk texlive-latex-extra texlive-fonts-recommended texlive-pictures tex-gyre lmodern`.

```sh
make paper
```

Running `make paper` also records the SHA-256 digests of the sources and PDF in [paper/SHA256SUMS](paper/SHA256SUMS). Commit these together. Before rebuilding, CI runs `make verify-paper` to detect changes to the published files. Different TeX versions can produce different PDF bytes.

Run `make arxiv` to build `harness-conjugacy-arxiv.zip` for source submission. It contains the TeX sources, the style file and the compiled bibliography (`main.bbl`). To preview the submission, unpack it into an empty directory and run pdfLaTeX on `main.tex` until references stabilize.

`make all` runs both checks and typesetting. See [CITATION.cff](CITATION.cff) for citation metadata.

```bibtex
@unpublished{kung2026harness,
  author = {Kung, Ryan},
  institution = {lispmachinelab},
  title  = {Any Sufficiently Complete {Harness} Is Necessarily
            Isomorphic to a Software {Lisp} Machine},
  year   = {2026},
  note   = {lispmachinelab preprint with Lean 4 formalization}
}
```

[MIT license](LICENSE) · Copyright 2026 Ryan Kung
