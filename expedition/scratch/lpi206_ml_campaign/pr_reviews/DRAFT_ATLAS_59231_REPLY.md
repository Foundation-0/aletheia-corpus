Proposed title: Prove Erdős Problems 367 and 935 powerful-part bounds and 393 factorial widths from abc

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

---

Reply to the review:

The branch is rebased on current `main`. The three earlier commits carry over unchanged apart from the bibliography, and a fourth commit moves source credits into the declaration docstrings.

1. **Powerful-part API.**

   - `Nat.kFullPart r` generalises the existing definition. `Nat.powerfulPart` is `kFullPart 2` by `rfl`, so `powerfulPart`, `powerfulPart_factorization` and their pages keep their names and docstrings.

   - There is no `blockProduct`. A block is `n.ascFactorial (ℓ + 1)`, and the 367 statements keep the product over `Finset.Ico n (n + k)`.

   - Every conditional theorem assumes `MetaMathlibExt.AbcConjecture`, whose statement is that of the `WantedExt` target. `abcConjecture_iff_nat` and `abcConjectureNat_iff_finite` prove it equivalent to the positive form with a constant and to the positive form with finitely many exceptions.

   - In `AbcGap.lean`, `abc_gap_bound` passes to the finite-exception form through `habc.finite`. The docstrings of the two Erdős modules say that each conditional theorem assumes the signed form, that Formal Conjectures assumes the finite-exception form, and that the two are equivalent by `abcConjecture_iff_finite`.

2. **Graph placement and credit.**

   - The description has `Graph: new` and four `Place:` lines. No planned page states these results.

   - The abc modules sit with the `WantedExt` abc target, the block results with `KFull` under powerful and k-full numbers, and the width result with the factorization results for Problems 391, 392, 401 and 646.

   - Each header and `Source:` line for adapted material pins Formal Conjectures to `052e4108`. The declaration docstrings, which become the pages, now carry the credits Formal Conjectures gives, limited to the cases it cites, and mark the Lean proofs as derived here, apart from the adapted elementary proofs for 393.

   - The two bibliography entries are now files under `graph/references/`, since `main` split `docs/references.bib`. No generated graph files are included.

3. **Quantifiers and boundaries.**

   - `erdos_935.variants.parts_i_of_abc` quantifies $\varepsilon$ and $\ell$ before the eventual threshold, its docstring names the threshold $N(\ell, \varepsilon)$, and a test extracts an explicit $N$ from it.

   - `erdos_393.variants.luca` takes the abc hypothesis, and its docstring says so. `finite_width_of_abc` fixes a width $m$ and states that its fibre is finite; the fibre at $m = 0$ is the indices 0 and 1.

   - The tests check `kFullPart 3 48 = 16` and `kFullPart 4 48 = 16` (the whole exponent of $2^4$ is kept), and the block 2, 3, 4, whose powerful parts multiply to 4 while the powerful part of 24 is 8 (the prime 2 is shared).

   - They also check `factorialWidth 0 = factorialWidth 1 = 0` through `factorialWidth_eq_zero_iff`.
