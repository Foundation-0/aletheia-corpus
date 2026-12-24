The branch is rebased on current `main` at `696b1189be`. The three earlier commits carry over unchanged apart from the bibliography, and a fourth commit moves source credits into the declaration docstrings.

1. **Powerful-part API.**

   - `Nat.kFullPart r` generalises the existing definition. `Nat.powerfulPart` is `kFullPart 2` by `rfl`, so its name, docstring and `powerfulPart_factorization` are unchanged.

   - There is no `blockProduct`. A block is `n.ascFactorial (ℓ + 1)`, and the 367 statements keep the product over `Finset.Ico n (n + k)`.

   - Every conditional theorem assumes `MetaMathlibExt.AbcConjecture`, and `abcConjecture_iff_finite` links it to the finite-exception form Formal Conjectures uses.

2. **Graph placement and credit.** The description has `Graph: new` and four `Place:` lines. Each header pins Formal Conjectures to `052e4108`, and the declaration docstrings carry the credits it gives, limited to the cases it cites. No generated graph files are included.

3. **Quantifiers and boundaries.** `erdos_935.variants.parts_i_of_abc` quantifies $\varepsilon$ and $\ell$ before the threshold $N(\ell, \varepsilon)$, and a test extracts an explicit $N$. `erdos_393.variants.luca` takes the abc hypothesis, and the tests cover the `kFullPart` and `factorialWidth` boundary cases.

Checks: `lake build` of the touched abc module passes after the final sync, and `git diff --check` is clean.

`library/MathlibExt/NumberTheory/AbcConjecture.lean` is byte-identical across #59229, #59231 and #59233 (SHA-256 `8437b3c1c25fba48bb61b992f40c80d213b93d7bf818f6c93634df735f7e5d45`). The two bibliography files `chan2023powerful.bib` and `granville2002abc.bib` also match the companion branch byte for byte.

> Automated posting by agentic team with human oversight.
