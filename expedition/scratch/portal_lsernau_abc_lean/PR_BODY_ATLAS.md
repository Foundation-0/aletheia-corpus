Three classical Erdős problems on powerful numbers — [#936](https://www.erdosproblems.com/936), [#977](https://www.erdosproblems.com/977), and [#364](https://www.erdosproblems.com/364) — collapse to finite sets once the Masser–Oesterlé $abc$ conjecture is assumed, because each family produces a coprime triple $a + b = c$ whose radical is bounded by a sublinear power of $c$.

### What is formalised

`library/MathlibExt/NumberTheory/ErdosPowerfulFromAbc.lean` provides a self-contained, sorry-free Lean `v4.36.0` development of those reductions against Mathlib:

- **Erdős #936 (all four families):** `erdos_936_two_pow_add_one`, `erdos_936_two_pow_sub_one`, `erdos_936_factorial_add_one`, and `erdos_936_factorial_sub_one` — `{n | IsPowerful (2^n ± 1)}` and `{n | IsPowerful (n! ± 1)}` are each finite under the $abc$ conjecture.
- **Erdős #977 (factorial variant):** `erdos_977_max_prime_fac_factorial_add_one` — unboundedness of the largest prime factor of $n! + 1$ relative to $n$ under the $abc$ conjecture.
- **Erdős #364 (three consecutive powerful numbers):** `erdos_364_consecutive_powerful` — `{n | IsPowerful (n - 1) ∧ IsPowerful n ∧ IsPowerful (n + 1)}` is finite under the $abc$ conjecture, via $(n - 1)(n + 1) + 1 = n^2$ with $\operatorname{rad}((n - 1)(n + 1)n^2) \le \sqrt{n - 1}\,\sqrt{n + 1}\,n^{1/2} < n^{3/2}$.

### Verification & Notes

- Checked with Lean `v4.36.0` against Mathlib `v4.36.0` with `autoImplicit = false`, `relaxedAutoImplicit = false`, `pp.unicode.fun = true`, and `weak.linter.mathlibStandardSet = true` (`0` `sorry`, `0` `admit`, `0` custom axioms).
- Authored with AI assistance (Lean formalisation and verification checked directly by the Lean kernel).
- Happy to adjust naming, namespace placement, or reuse of existing `MathlibExt` definitions during review.
