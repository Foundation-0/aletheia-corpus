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
