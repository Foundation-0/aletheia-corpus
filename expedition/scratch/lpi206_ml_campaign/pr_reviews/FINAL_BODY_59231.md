## Summary

Assuming the abc conjecture, this proves upper bounds for the product of the powerful parts of consecutive integers (Erdős Problem 367, with $r$-full parts for two factors) and for the powerful part of their product (Erdős Problem 935). It also proves that the least width of a factorization of $n!$ into at least two distinct positive factors tends to infinity (Erdős Problem 393).

Two lower bounds, 935 (ii) and 367 (ii), are proved unconditionally from solutions of the Pell equation $x^2 - 8y^2 = 1$. Every conditional theorem takes `MetaMathlibExt.AbcConjecture` as a hypothesis. Nothing imports the `WantedExt` target, so the abc page stays unproved.

Graph: new
Place: MathlibExt/NumberTheory/AbcConjecture -> NumberTheory/diophantine-equations/higher-degree-equations | abc conjecture
Place: MathlibExt/NumberTheory/AbcGap -> NumberTheory/diophantine-equations/higher-degree-equations | abc conjecture

Place: MathlibExt/NumberTheory/ErdosPowerfulBlocksFromAbc -> NumberTheory/arithmetic-functions/special-integer-classes/powerful-and-power-free-numbers | Powerful and k-full numbers
Place: MathlibExt/NumberTheory/ErdosFactorialWidthFromAbc -> NumberTheory/special-numbers/binomial-coefficients | Factorizations of factorials

The adapted material comes from Formal Conjectures at revision `052e41081fc7cd924311c33dbde51b56b2d6dd40` (`ErdosProblems/367.lean`, `ErdosProblems/935.lean`, `ErdosProblems/393.lean` and `Wikipedia/ABC.lean`), under Apache-2.0, with the notice kept in each file header.

It consists of the statements and, for 393, the width definitions and the short elementary proofs on factors and on attainment of the minimum (`ErdosFactorialWidthFromAbc.lean`, lines 121 to 147). The other Lean proofs are written here.

The declaration docstrings repeat the credits Formal Conjectures gives. It credits van Doorn with the Pell construction and the negative answer to 367 (ii), and cites de Weger and van de Woestijne (1999, Prop. 3.3) (not read; unverified) only for the case $r = 2$, $Q_2(N)\operatorname{rad}(N)^2 \le N^2$, and for $r$-full parts of two consecutive integers.

It credits Luca (2002) (not read; unverified) with the finiteness under abc of the solutions of $P(x) = n!$ for each fixed $P \in \mathbb{Z}[x]$ of degree at least 2.

The general inequality $B_r(N)^{r-1}\operatorname{rad}(N)^r \le N^r$ for every $r \ge 2$ is derived here. Formal Conjectures notes, following erdosproblems.com, that Luca's result implies the divergence of the width; the endpoint proof of that divergence is derived here and does not use Luca's result.

| Module | Contents |
|---|---|
| `MathlibExt/NumberTheory/AbcConjecture` | Three forms of abc, proved equivalent: `AbcConjecture` (signed integers with a constant, the statement of the `WantedExt` target), `AbcConjectureNat` (positive integers with a constant) and `AbcConjectureFinite` (positive integers with finitely many exceptions). The file is byte for byte the one in #59229 and #59233. |
| `MathlibExt/NumberTheory/AbcGap` | `abc_gap_bound`: under abc, $c \le K \operatorname{rad}(ac)\, b\, c^\delta$ for all positive $a + b = c$. |
| `MathlibExt/NumberTheory/KFull` | Adds `Nat.kFullPart` and its valuation lemma. `Nat.powerfulPart` is now `kFullPart 2`, with its name, docstring and `powerfulPart_factorization` unchanged. |
| `MathlibExt/NumberTheory/ErdosPowerfulBlocksFromAbc` | Problems 367 and 935. |
| `MathlibExt/NumberTheory/ErdosFactorialWidthFromAbc` | Problem 393. |

## Checks

- Rebased on `main` at `696b1189be`.

- `lake build` of the five modules above, their three test modules and all 16 direct importers of `KFull` (14 existing modules, the new block module and the `KFull` test): no errors. The touched files have no warnings; three `WantedExt` files this PR does not touch keep their existing long-line warnings.

- `#print axioms` on all 14 public theorems and 3 public lemmas of the two Erdős modules, and on `abcConjecture_iff_finite`, `abc_gap_bound`, `kFullPart_factorization` and `powerfulPart_factorization`: only `propext`, `Classical.choice` and `Quot.sound`. No `sorry` or `native_decide`.

- `scripts/check.sh preflight`: passes.

- `scripts/graph/fragments.py check --base main`: no problems.

- `scripts/checks/check_public_references.py` on the commit range with this title, body and branch: passes.

- Not run locally: `scripts/check.sh build`, which builds all five libraries including `PhyslibExt` and `CSLibExt`. CI runs it.

> Automated posting by agentic team with human oversight.
