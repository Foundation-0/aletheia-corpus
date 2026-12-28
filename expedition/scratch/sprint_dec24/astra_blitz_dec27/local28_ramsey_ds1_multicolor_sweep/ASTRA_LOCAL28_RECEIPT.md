# Four Ramsey lower bounds from two colourings

[DS1 revision 18, §3.3.1(k), page 23](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf#page=23) gives lower bounds only for all four entries. No numerical upper endpoints appear there.

| Ordinary two-colour number | DS1 lower | Certified lower | Matrix |
| --- | ---: | ---: | --- |
| $R(K_{3,8},K_{3,8})$ | 43 | 50 | Peisert 49 |
| $R(K_{4,5},K_{4,5})$ | 42 | 50 | Peisert 49 |
| $R(K_{4,6},K_{4,6})$ | 43 | 50 | Peisert 49 |
| $R(K_{4,7},K_{4,7})$ | 54 | 62 | Paley 61 |

The third result follows by deleting a right vertex from a hypothetical copy. The [search through 27 December 2026](deliverable/SOURCES.md) found no matching or stronger result. Priority remains unconfirmed.

The [17 multicolour probes](deliverable/screen.txt) produced no improvement. For three squares and a four-clique, the [37-vertex test](deliverable/WHY_PEEL.md) leaves one possible cyclic clique colour up to relabelling. It gives neither a witness for 38 nor an impossibility proof.

- [Lean 4.37.1](deliverable/lean/Bicliques.lean) imports only `Init`. All four public theorems print zero axioms. The warnings-as-errors build and fresh replay of `Bicliques` both exit 0.

- The C++17 verifier and two independent Python verifiers in three modes give seven byte-identical outputs over 1,504,310 sets counted by colour.

- All seven runs reject six symmetric edge changes and six format corruptions, 84 rejections in total. Matrix and proof inputs agree bit for bit.

- [Verification log](deliverable/verification.txt) records a maximum sampled resident set of 1,054,292 KiB. The computations used at most two CPU cores.

- The strict duplicate and prose check with `verify_apros_gate.py` passes all three public Markdown files with zero failures and zero warnings.

- After build cleanup, all 22 checksums pass in place and after [archive extraction](biclique-ramsey-49-61.tar.gz).

[SHA256SUMS](deliverable/SHA256SUMS) digest
`d61e24881446b5d6c46531dde6dbadda6af05c0d4f37ab0360d682bb983b14fc`

Archive SHA-256
`eec8ce67fa94b5b7d6e5f36b223df09753c7231827398d59b8b44c4b4b8d6ee3`

[Study and replay](deliverable/README.md)
