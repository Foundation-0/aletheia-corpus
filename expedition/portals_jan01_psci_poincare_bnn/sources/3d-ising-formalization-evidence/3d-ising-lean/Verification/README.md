# Comparator inputs

Each profile pairs **statements** with **proofs**. Load these sides in separate Lean sessions because they declare the same theorem names.

| Scope | Statement module | Proof imports | Profile |
| --- | --- | --- | --- |
| Both papers · 20 | [Statements](Statements.lean) | [Proofs](Proofs.lean) | [Combined](../comparator.json) |
| Paper I · 10 | [Statements.PaperI](Statements/PaperI.lean) | [Proofs.PaperI](Proofs/PaperI.lean) | [Paper I](paper-I.json) |
| Paper II · 10 | [Statements.PaperII](Statements/PaperII.lean) | [Proofs.PaperII](Proofs/PaperII.lean) | [Paper II](paper-II.json) |

Every module in this table has the prefix `Verification.`. The [reading guide](../Challenges/README.md) and [definition index](../Challenges/DEFINITIONS.md) explain the statements. The [theorem index](../THEOREMS.md) gives the full names and links to the proofs. The combined profile lists the ten targets from Paper I followed by the ten from Paper II.

## Where to edit

1. Read or edit the independent specifications in [Challenges/PaperI.lean](../Challenges/PaperI.lean) and [Challenges/PaperII.lean](../Challenges/PaperII.lean). Part I gives the definitions and Part II gives the ten statements in each file.
2. From the repository root run `python3 -I tools/split.py --write`. The [splitter](../tools/split.py) reads those two specifications and writes [Statements/](Statements/). It copies the theorem sections intact. The separate definition modules preserve the boundaries Lean uses when naming auxiliary proofs.
3. The files in [Proofs/](Proofs/) contain only imports from the [proof library](../Ising/README.md). Keep the statements independent of these imports.
4. Run `python3 -I tools/check.py` to verify the generated files, proof dependencies, theorem headers and JSON profiles. It also checks the scope of the formal conclusions in C69 and the power-law premise in C106. When matching a theorem header to its proof, the script removes only empty lines and indented whole-line comments beginning with `-- `. It preserves the other lines, including indentation. It compares every generated file with the exact expected bytes, including comments. You can run the check without regenerating files.

The 27 generated files include the Mathlib import, 21 definition modules for Paper I, three for Paper II and both theorem sections. Paper II separates the [model](Statements/PaperII/Model.lean), [pressure germ](Statements/PaperII/PressureGerm.lean) and [three-term expressions](Statements/PaperII/ThreeTerms.lean). The two outer entry points simply join their respective inputs.

## Check the files with Lean

In an ordinary build checkout with the dependencies available, run

```sh
LEAN_NUM_THREADS=2 lake build Challenges.PaperI Challenges.PaperII
LEAN_NUM_THREADS=2 lake build Verification.Statements Verification.Proofs
python3 -I tools/check.py --axioms
```

The two standalone specifications and the two generated theorem sections each contain ten explicit placeholders. Building all four from source produces 40 expected placeholder warnings for the same 20 targets. The default proof build stays independent of all statement modules.

## Compare a single paper

Use a separate clean Linux checkout for each line, following the [comparator instructions](../README.md#run-the-comparator).

```sh
LEAN_NUM_THREADS=2 lake comparator --config Verification/paper-I.json --json > ../paper-I.json
LEAN_NUM_THREADS=2 lake comparator --config Verification/paper-II.json --json > ../paper-II.json
```

For all 20 in one run, use [comparator.json](../comparator.json). All three profiles have an empty list of definition holes and the same three allowed axioms.
