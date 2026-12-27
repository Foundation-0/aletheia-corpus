# P, NP and PSPACE in paraconsistent modal logic

A Lean 4 audit of *Proving P=NP=PSPACE Through Relativization in Paraconsistent Logic*.

**Can at least one paraconsistent system derive the article's conclusion?** Yes. The library constructs a modal calculus that collects reports from other worlds. It derives the proposed conjunction and also derives an objection to P = NP. It still cannot derive Pᴮ = NPᴮ. Lean checks soundness and completeness for this calculus under its own semantics.

**Does the argument establish P = NP = PSPACE for ordinary machines?** This remains open. In the report semantics, a positive report at the ordinary world can come from a different oracle. The mathematical claim requires a statement about machines that operate without oracle access.

The article leaves the logic unspecified. The audit uses Kripke semantics with independent positive and negative support, compares two proof systems and also quantifies over arbitrary object languages. It makes no assumption that the intended logic is LP. Lean's own logic checks the definitions and proofs about these systems.

[Interactive three-world explorer](docs/Explorador.html) · [Main theorems](Audit/Verdict.lean) · [Full theorem statements](docs/enunciados.txt)

The explorer is a self-contained HTML file. Download it and open it locally to inspect the 4,096 assignments evaluated by Lean.

## Main results

| Question | Kernel-checked result | Lean entry points |
| --- | --- | --- |
| What follows in the base modal logic? | The premises yield the equality at A. Neither the ordinary equality nor its negation follows. | [`Verdict.inference`](Audit/Verdict.lean), [`Argument.no_negative_transfer`](Audit/Argument.lean) |
| Does any paraconsistent system work? | A syntactic witness has nontrivial modality and three distinct world names. | [`Reports.syntactic_witness`](Audit/Logic/ReportAdequacy.lean) |
| What if the interpretation must respect class equality? | Under the explicit conditions of `Reading`, existence is equivalent to P = NP ∧ P = PSPACE, even with a custom syntax. | [`Arbitrary.unknown_iff`](Audit/Arbitrary.lean) |
| What if the interpretation allows contradictions? | Soundness of positive support alone still requires the ordinary equalities. | [`Positive.positive_iff`](Audit/Positive.lean) |
| What is proved for the concrete oracles? | Pᴬ = NPᴬ = PSPACEᴬ = PSPACE. The constructed B satisfies Pᴮ ≠ NPᴮ and Pᴮ ≠ PSPACEᴮ. | [`Verdict.relativized_results`](Audit/Verdict.lean) |
| What does the article's program do? | One TQBF query decides SAT within `5(n+1)` steps. The same program fails with 0. | [`QBF.exactly_one_query`](Audit/Query.lean), [`Verdict.oracle_algorithm`](Audit/Verdict.lean) |

The complexity results concern the [formal two-stack machine model](docs/Modelo.md). Lean verifies SAT completeness for NP and TQBF completeness for PSPACE under polynomial-time many-one reductions in that model. **The audit leaves both ordinary equalities and their negations open.**

## Technical notes in Spanish

1. [Argument audit and outstanding obligations](docs/Auditoria.md)
2. [Modal semantics, calculi and arbitrary systems](docs/Modal.md)
3. [Machines, reductions, oracles and resource bounds](docs/Modelo.md)
4. [Verification and kernel scope](docs/Verificacion.md)
5. [Theorem index](docs/Indice.md) and [full `#print axioms` output](docs/axiomas.txt)

## Reproduce the audit

The [toolchain](lean-toolchain) pins Lean 4.37.1. The mathematical library uses Lean's `Init` and has no external Lake dependencies. With the pinned version available, run these commands from the repository root.

```sh
lake build
lake env lean scripts/Statements.lean
lake env lean Axioms.lean
lake env lean --run scripts/Demo.lean
bash scripts/verify.sh
```

The last command compares the recorded output, inspects all project declarations and replays the library with `leanchecker`. The only axiom dependencies found are `propext`, `Classical.choice` and `Quot.sound`.

To inspect individual results, import [`Audit`](Audit.lean).

```lean
import Audit

#check Audit.Verdict.modal_audit
#print axioms Audit.Verdict.modal_audit
#check Audit.Arbitrary.unknown_iff
#check Audit.Verdict.relativized_results
#print axioms Audit.Verdict.relativized_results
#check Audit.Verdict.open_obligations
```

The [executable examples](docs/ejemplos.txt) include four-valued truth tables and an exhaustive TQBF evaluation. The example with 16 variables visits 65,536 search leaves. The 105-step bound for that input applies to the machine **with** the oracle.
