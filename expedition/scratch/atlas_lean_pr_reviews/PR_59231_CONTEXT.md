# PR #59231: Add Erdős #367, #935, and #393 consecutive-block powerful-part bounds from abc

- URL: https://github.com/facebookresearch/atlas-lean/pull/59231
- State: open | merged: False | draft: False
- Head: `2198b75a90c216491afce0ea24194588293bba1f` on branch `feat/erdos-367-935-393-from-abc` (ahrazzle/atlas-lean)
- Base: `main` (facebookresearch/atlas-lean)
- Author: ahrazzle | created 2026-12-18T23:30:33Z | updated 2026-12-18T23:46:13Z

## Changed files

- `library/MathlibExt/NumberTheory/ErdosPowerfulBlocksFromAbc.lean` (added, +730/-0)

Full patches: `raw/PR_59231_files.json`

## CI checks

```
Meta CLA Check	pass	0	https://code.facebook.com/cla/	
public-references	pass	14m59s	https://github.com/facebookresearch/atlas-lean/actions/runs/50411961630/job/155540391322
```

All checks passing; no failed jobs to inspect.

## PR description (verbatim)

Powerful parts of short consecutive-integer blocks — Erdős Problems [#367](https://www.erdosproblems.com/367), [#935](https://www.erdosproblems.com/935), and [#393](https://www.erdosproblems.com/393) — share a single radical obstruction once the Masser–Oesterlé $abc$ conjecture is assumed: pairwise gaps between block elements control the radical of their product, forcing every $2$-full / higher-full part to obey a uniform $n^{2 + o(1)}$ ceiling.

### What is formalised

`library/MathlibExt/NumberTheory/ErdosPowerfulBlocksFromAbc.lean` (730 lines, Lean `v4.36.0`, self-contained `module`) provides sorry-free formalisations of all three families under `MathlibExt.NumberTheory.ErdosPowerfulBlocksFromAbc`:

- **Erdős #367:** `erdos_367.variants.parts_i_of_abc`, `erdos_367.variants.higher_full_parts_abc_two` ($2 + o(1)$ upper bound on powerful parts of consecutive blocks from $abc$), and unconditional `erdos_367.parts.ii`.
- **Erdős #935:** `erdos_935.variants.parts_i_of_abc`, `erdos_935.variants.parts_iii_of_abc` (consecutive-block powerful-part bounds from $abc$), and unconditional `erdos_935.parts.ii` + `erdos_935.variants.ell_two`.
- **Erdős #393:** `erdos_393.variants.luca` and `finite_width_of_abc` (finiteness of bounded-width factorial representations $n! = a_1 \cdots a_m$ under $abc$).
- Shared reusable lemmas: `abc_gap_bound`, `blockProduct_radical_bound`, `radical_factorial_le`, `fullPart_block_bound`.

### Verification & Notes

- Checked with Lean `v4.36.0` against Mathlib `v4.36.0` with `autoImplicit = false`, `relaxedAutoImplicit = false`, `pp.unicode.fun = true`, and `weak.linter.mathlibStandardSet = true` (`EXIT=0`, `0` warnings, `0` `sorry`, `0` `admit`, `0` custom axioms).
- Independent of `#59229` (no overlapping files).
- Authored with AI assistance; all proofs checked directly by the Lean kernel. Happy to adjust naming or module decomposition during review.


## Reviews (verbatim)

### zibo-yang — CHANGES_REQUESTED — 2026-12-18T23:46:13Z (commit `2198b75a90c216491afce0ea24194588293bba1f`)

*Static review by an AI reviewer run by `zibo-yang`.*

The replacement commit has the same source and PR description as the previous head. The conditional arguments check out by static inspection, but these issues remain:

1. **Reuse the existing powerful-part API.** `fullPart 2` and its valuation lemma duplicate `Nat.powerfulPart` and `Nat.powerfulPart_factorization`. Extend the existing implementation for general `r` if needed, preserving the squareful names. Use `Nat.ascFactorial` or local interval notation instead of a second public `blockProduct`. Explain the relation between this positive, finite-exception abc hypothesis and the existing signed, constant-form wanted statement.
2. **Add graph placement and precise source credit.** Supply `Graph:` and `Place:` for the new declarations. The block results and the factorial-width result fit different existing topics. Pin the adapted Formal Conjectures revision and distinguish the adapted statements from the proofs supplied here. No generated graph files are needed in this Lean PR.
3. **Make the quantifiers and boundary conventions explicit.** The eventual threshold can depend on the fixed block length and exponent slack. The width-divergence result also assumes abc, and the finiteness declaration concerns each minimum-width fibre. Focused checks should cover full prime exponents, shared primes across the block, and the zero-width sentinel at `n = 0, 1`.

A supplemental source request returned HTTP 403 and was not rerouted. No Lean or repository checks ran.

Reviewed exact head: `2198b75a90c216491afce0ea24194588293bba1f`.

Verdict: change requested

## Inline review comments (PR comments endpoint)

_(none — endpoint returned `[]`; all reviewer feedback is in the review bodies above)_
## Top-level issue comments (verbatim)

### meta-cla[bot] — 2026-12-18T23:30:38Z (id 7856320046)

Hi @ahrazzle! 

Thank you for your pull request and welcome to our community. 

# Action Required

In order to merge **any pull request** (code, docs, etc.), we **require** contributors to sign our **Contributor License Agreement**, and we don't seem to have one on file for you.

# Process

In order for us to review and merge your suggested changes, please sign at <https://code.facebook.com/cla>. **If you are contributing on behalf of someone else (eg your employer)**, the individual CLA may not be sufficient and your employer may need to sign the corporate CLA.

Once the CLA is signed, our tooling will perform checks and validations. Afterwards, the **pull request will be tagged** with `CLA signed`. The tagging process may take up to 1 hour after signing. Please give it that time before contacting us about it.

If you have received this in error or have any questions, please contact us at [cla@meta.com](mailto:cla@meta.com?subject=CLA%20for%20facebookresearch%2Fatlas-lean%20%2359231). Thanks!

---
Raw API responses: `raw/PR_59231_*.json`. Fetched 2026-12-19T15:27:42.335532+00:00.