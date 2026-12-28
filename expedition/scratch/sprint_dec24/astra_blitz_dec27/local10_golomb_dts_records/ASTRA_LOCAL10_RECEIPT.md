# Twelve improved diameter bounds

For multiplicity 2 the new diameters at 20 and 21 marks are **148 and 166**. For multiplicity 3 at 19 through 28 marks they are **83, 94, 105, 117, 130, 145, 159, 177, 191 and 209**, in that order.

Each set improves the best published entry located by 27 December 2026. The largest change is 116 to 94 at 20 marks with multiplicity 3. The [comparison table](deliverable/FINDINGS.md) and [source review](deliverable/REPORT.md) separate the printed values from two stronger computed benchmarks. The claims concern single rulers with bounded differences. Global optimality remains open.

* The two independent Python verifiers passed all three modes. They checked 3,085 pairs and 1,460 vacant positions. All 60 damaged inputs were rejected.

* Lean 4.37.1 with `Init` proved each construction, its interval translation and the obstruction to every insertion. All 26 dependency checks reported zero axioms. Both `lake build` and the fresh check of `Rulers` returned 0.

* All twelve seeds replayed. All 16 manifest entries matched. The three documents passed the strict prose gate with zero warnings.


[Verification instructions](deliverable/README.md) · [Marks](deliverable/data/rulers.txt) · [Proof](deliverable/lean/Rulers.lean) · [Archive](thin-sidon-rulers.zip)

Archive SHA-256
```text
c48f0b713cd54a9155a32029bc10fc828dd480ca7b541fcbf7ae82bbc246686b
```
