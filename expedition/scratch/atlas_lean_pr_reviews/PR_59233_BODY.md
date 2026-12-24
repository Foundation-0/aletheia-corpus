# PR description (replace the current one)

Under the Masser–Oesterlé abc conjecture, one estimate shows that only finitely many triples of powers solve the Fermat–Catalan equation, and hence that only finitely many solve Beal's equation in positive integers with $\gcd(A, B) = 1$. The abc conjecture itself now enters as a shared proposition rather than a definition local to this file, so that conditional results across `MathlibExt` assume the same hypothesis.

### What is formalised

`library/MathlibExt/NumberTheory/AbcConjecture.lean` states three usual forms of abc as propositions in `MetaMathlibExt` and proves them equivalent: `AbcConjecture` (coprime integers of any sign, word for word the statement of the `WantedExt` target `abc_conjecture`), `AbcConjectureNat` (coprime positive integers) and `AbcConjectureFinite` (finitely many exceptions, the Formal Conjectures form). `AbcConjecture.finite_le` gives the non-strict exception form that `goormaghtigh_primes_finite_of_abc` already assumes. Nothing here proves abc, and nothing imports `WantedExt`.

`library/MathlibExt/NumberTheory/FermatCatalanBealFromAbc.lean` takes `AbcConjecture` as a hypothesis:

- `fermat_catalan_of_abc`: for coprime $a^m + b^n = c^k$ with $\frac1m + \frac1n + \frac1k < 1$, a finite case split gives $\frac1m + \frac1n + \frac1k \le \frac{41}{42}$ (attained at $(2, 3, 7)$); since $\operatorname{rad}(a^m b^n c^k) \le abc$ and each base is at most the corresponding root of $c^k$, $\operatorname{rad}(a^m b^n c^k) \le (c^k)^{41/42}$, and abc at $\varepsilon = \frac1{84}$ bounds $c^k$.
- `beal_finite_of_abc`: for positive $A, B, C$ with $\gcd(A, B) = 1$ and $A^x + B^y = C^z$, $x, y, z > 2$, Euler's case `fermatLastTheoremThree` excludes exponents $(3, 3, 3)$, so every remaining solution has $\frac1x + \frac1y + \frac1z \le \frac{11}{12} < 1$; its triple of powers therefore lies in the Fermat–Catalan set and inherits the $\varepsilon = \frac1{84}$ bound. The inclusion needs the coprimality, since $2^3 + 2^3 = 2^4$ while $(8, 8, 16)$ is not a Fermat–Catalan triple. There is no separate $\varepsilon = \frac1{12}$ estimate.

Both sets count triples of powers $(a^m, b^n, c^k)$, not tuples $(a, b, c, m, n, k)$, and the Beal result bounds counterexamples without ruling them out.

### Sources

Both papers below now have entries in `docs/references.bib` (`granville2002abc`, `chan2023powerful`), and the docstrings cite them by key with their locators.

- A. Granville and T. J. Tucker, [*It's As Easy As abc*](https://dms.umontreal.ca/~andrew/PDF/abc.pdf), Notices of the AMS 49 (2002), 1224–1231, p. 1227. They deduce from abc that $x^n + y^n = z^n$ with $n \ge 4$ has only finitely many coprime positive solutions, and leave the trinomial equation (10), $Ax^p + By^q = Cz^r$, as an exercise; ruling out every Fermat solution this way would, as they say, also need an explicit abc and a computation up to the resulting bound. `fermat_catalan_of_abc` carries their argument out for $A = B = C = 1$ with $\frac1p + \frac1q + \frac1r < 1$. The same page gives the positive form `AbcConjectureNat`.
- T. H. Chan, [*Arithmetic Progressions Among Powerful Numbers*](https://cs.uwaterloo.ca/journals/JIS/VOL26/Chan/chan33.pdf), Journal of Integer Sequences 26 (2023), Article 23.1.1, Conjecture 5, p. 2: the signed form `AbcConjecture`, already the statement of the `WantedExt` target.
- Formal Conjectures, commit `052e41081fc7cd924311c33dbde51b56b2d6dd40`: `FormalConjectures/Wikipedia/FermatCatalanConjecture.lean`, `FormalConjectures/Wikipedia/BealConjecture.lean` (the two solution sets) and `FormalConjectures/Wikipedia/ABC.lean` (theorem `ABC.abc`, the finite-exception form). Both files keep the Apache-2.0 notice in a "Portions of this file are adapted from" block.

### Verification

Lean `v4.36.0` against Mathlib `v4.36.0` with the repository's `leanOptions`, no warnings. `leanchecker` replays all four modules (the two above and their tests in `MathlibExtTest`) with exit 0; every public theorem depends only on `propext`, `Classical.choice` and `Quot.sound`; no `sorry`, `admit`, `axiom` or `native_decide`. Copyright-header, import-policy, quoted-passage, public-reference and health checks pass. #59229 and #59231 will carry a byte-identical copy of `AbcConjecture.lean` and the same two `docs/references.bib` entries, so whichever lands first brings them and the others' diff for them empties.

Written with AI assistance; the Lean kernel checks every proof.

Graph: new

Place: MathlibExt/NumberTheory/AbcConjecture -> NumberTheory/diophantine-equations/higher-degree-equations | Equivalent forms of the abc conjecture

Place: MathlibExt/NumberTheory/FermatCatalanBealFromAbc -> NumberTheory/diophantine-equations/higher-degree-equations | Fermat-Catalan and Beal finiteness from abc

---

# Reply to the review

Thanks, all three points are addressed in the new head.

1. **Shared hypothesis.** `MathlibExt.NumberTheory.AbcConjecture` now defines `AbcConjecture` with the exact statement of the `WantedExt` target, plus the positive form used here and in #59229 and the finite-exception form used in #59231, with all three proved equivalent (`abcConjecture_iff_nat`, `abcConjecture_iff_finite`). The wanted target stays in `WantedExt`, nothing imports it, and both theorems here take `AbcConjecture` as a hypothesis. The other two PRs will switch to the same file.
2. **Proof route and sources.** The description and docstrings now say what the Lean does: positive Beal solutions with $\gcd(A, B) = 1$ sit inside the Fermat–Catalan set once `fermatLastTheoremThree` removes $(3, 3, 3)$, and inherit its $\varepsilon = \frac1{84}$ proof; the $\varepsilon = \frac1{12}$ claim is gone. Granville–Tucker are credited for what p. 1227 does, finiteness for the Fermat equation with equation (10) left as an exercise, and both papers are cited through `docs/references.bib` with locators. The adapted Formal Conjectures files are named at commit `052e41081fc7cd924311c33dbde51b56b2d6dd40` with their Apache-2.0 notice in each header.
3. **`Graph:` and `Place:`.** No planned page states Fermat–Catalan or Beal finiteness, and assuming abc does not prove `abc-conjecture`, so the line is `Graph: new`, with a `Place:` line for each new module under `NumberTheory/diophantine-equations/higher-degree-equations`.
