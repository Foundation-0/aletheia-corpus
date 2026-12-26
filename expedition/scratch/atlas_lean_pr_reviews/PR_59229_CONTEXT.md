# PR #59229: Add Erdős #936, #977, and #364 powerful-number finiteness from abc

- URL: https://github.com/facebookresearch/atlas-lean/pull/59229
- State: open | merged: False | draft: False
- Head: `229d79fd833d06a5d865bc8b6402a63ccd0c02b1` on branch `feat/erdos-936-977-364-from-abc` (ahrazzle/atlas-lean)
- Base: `main` (facebookresearch/atlas-lean)
- Author: ahrazzle | created 2026-12-18T23:22:22Z | updated 2026-12-18T23:39:13Z

## Changed files

- `library/MathlibExt/NumberTheory/ErdosPowerfulFromAbc.lean` (added, +362/-0)

Full patches: `raw/PR_59229_files.json`

## CI checks

```
Meta CLA Check	pass	0	https://code.facebook.com/cla/	
public-references	pass	16m21s	https://github.com/facebookresearch/atlas-lean/actions/runs/50411953325/job/155540360725
```

All checks passing; no failed jobs to inspect.

## PR description (verbatim)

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


## Reviews (verbatim)

### zibo-yang — CHANGES_REQUESTED — 2026-12-18T23:36:58Z (commit `117f2f70f6d617d112d6bd667073e84859a9eca2`)

*Static review by an AI reviewer run by `zibo-yang`.*

1. **Reuse `Nat.IsKFull 2` so the statements exclude zero.** The new `IsPowerful` checks `primeFactors`, which is empty at zero. It therefore includes `2^0 − 1`, `0! − 1` and `1! − 1` in the minus families. This does not invalidate the finiteness proofs, but it changes the sets relative to the existing API. Check that those inputs are excluded and that `1` is still included. Use the theorem’s `n, n + 1, n + 2` indexing in the description to avoid a truncated-subtraction case at centre zero.
2. **Distinguish the conditional conclusions from the original questions.** The #977 statement here is the factorial variant and its ratio *tends to infinity*; the main #977 question is about `2^n − 1`. For #364 this proves conditional finiteness, not nonexistence or the stronger gap claim. Put the distinctions and precise source locators in the declaration docstrings, and identify the exact Formal Conjectures source revision for the adapted material.
3. **Share the abc proposition rather than introducing a parallel public definition.** The positive-natural and signed-integer formulations can be bridged; use one shared proposition and preserve the existing abc graph node. Keep the conjecture as a hypothesis, not a proved result.
4. **Supply `Graph:` and `Place:` metadata for the new module.** No generated graph files are needed in this Lean PR.

The three conditional reduction arguments check out by static inspection. A supplemental archive request returned HTTP 403 and was not rerouted. No Lean or repository checks ran.

Reviewed exact head: `117f2f70f6d617d112d6bd667073e84859a9eca2`.

Verdict: change requested

## Inline review comments (PR comments endpoint)

_(none — endpoint returned `[]`; all reviewer feedback is in the review bodies above)_
## Top-level issue comments (verbatim)

### meta-cla[bot] — 2026-12-18T23:22:27Z (id 7856177026)

Hi @ahrazzle! 

Thank you for your pull request and welcome to our community. 

# Action Required

In order to merge **any pull request** (code, docs, etc.), we **require** contributors to sign our **Contributor License Agreement**, and we don't seem to have one on file for you.

# Process

In order for us to review and merge your suggested changes, please sign at <https://code.facebook.com/cla>. **If you are contributing on behalf of someone else (eg your employer)**, the individual CLA may not be sufficient and your employer may need to sign the corporate CLA.

Once the CLA is signed, our tooling will perform checks and validations. Afterwards, the **pull request will be tagged** with `CLA signed`. The tagging process may take up to 1 hour after signing. Please give it that time before contacting us about it.

If you have received this in error or have any questions, please contact us at [cla@meta.com](mailto:cla@meta.com?subject=CLA%20for%20facebookresearch%2Fatlas-lean%20%2359229). Thanks!

---
Raw API responses: `raw/PR_59229_*.json`. Fetched 2026-12-19T15:27:42.335903+00:00.