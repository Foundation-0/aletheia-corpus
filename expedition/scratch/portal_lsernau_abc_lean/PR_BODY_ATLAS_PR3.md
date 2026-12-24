Both the Fermat–Catalan conjecture and finiteness of coprime counterexamples to Beal's conjecture follow cleanly from the Masser–Oesterlé $abc$ conjecture through the same sharp reciprocal-exponent and radical bounds.

### What is formalised

`library/MathlibExt/NumberTheory/FermatCatalanBealFromAbc.lean` (144 lines, Lean `v4.36.0`, self-contained `module`) provides two sorry-free theorems under `MathlibExt.NumberTheory.FermatCatalanBealFromAbc`:

- **`fermat_catalan_of_abc`:** For any coprime solution $a^m + b^n = c^k$ with $\frac{1}{m} + \frac{1}{n} + \frac{1}{k} < 1$, a finite case split forces $\frac{1}{m} + \frac{1}{n} + \frac{1}{k} \le \frac{41}{42}$, yielding $\operatorname{rad}(a^m b^n c^k) \le (c^k)^{41/42}$ and finiteness of the solution set at $\varepsilon = \frac{1}{84}$.
- **`beal_finite_of_abc`:** Combining Mathlib's `fermatLastTheoremThree` (ruling out $(3, 3, 3)$) with the remaining $x, y, z \ge 3$ bound $\operatorname{rad}(A^x B^y C^z)^{12} \le (C^z)^{11}$ yields finiteness of coprime triples $(A^x, B^y, C^z)$ at $\varepsilon = \frac{1}{12}$.

### Verification & Notes

- Checked with Lean `v4.36.0` against Mathlib `v4.36.0` with `autoImplicit = false`, `relaxedAutoImplicit = false`, `pp.unicode.fun = true`, and `weak.linter.mathlibStandardSet = true` (`EXIT=0`, `0` warnings, `0` `sorry`, `0` `admit`, `0` custom axioms).
- Independent of `#59229` and `#59231` (zero overlapping files).
- Authored with AI assistance; all proofs verified directly by the Lean kernel. Happy to adjust naming or integration during review.
