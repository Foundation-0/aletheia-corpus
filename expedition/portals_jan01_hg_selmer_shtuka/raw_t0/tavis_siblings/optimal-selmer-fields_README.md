# Optimal Fields for Signed-Permutation Selmer Representations

[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.24989954-blue.svg)](https://doi.org/10.5281/zenodo.24989954) · Originally published 2026-12-08 ([10.5281/zenodo.24989955](https://doi.org/10.5281/zenodo.24989955))

Tavis Rudd · December 2026

[Manuscript (PDF)](https://tavisrudd.github.io/optimal-selmer-fields/optimal_selmer_fields.pdf) · [TeX source](optimal_selmer_fields.tex) · [Verification script](verify_optimal.py)

**We prove that a full signed-permutation Galois representation acquires at least $`a`$ fixed dimensions and $`b`$ independent quadratic characters over a field of minimum degree $`2^a c_H(a+b)`$, where $`c_H(r)`$ is the least index of a pointwise stabilizer of $`r`$ coordinates in the permutation group $`H`$.**

The minimum is unchanged if we count arbitrary nontrivial linear constituents with multiplicity. For the full monomial group with scalars of order dividing $`d\ge2`$, the corresponding subgroup index is $`d^a c_H(a+b)`$. Ratios of characters on one orbit bound the index needed to fix several coordinates there. We evaluate $`c_H`$ for the mod-$`3`$ Borel preimage acting on $`\mathbf Z/3^n\mathbf Z`$. For the $`3`$-isogeny tower of symmetric-fifth Fano cycles, the known Selmer embedding gives rank at least $`r+2`$ over extensions of $`\mathbf Q`$ with solvable normal closure and degree at most $`(27/4)\,2^r r^3`$ for $`r\ge2`$. The constant is sharp for the full-group construction. Exact minimality concerns the specified representation with full image.

## Verification

| Claim | Status | How to check |
| --- | --- | --- |
| Full monomial minimum (Theorem 1.1), optimality of coordinate fields (Theorem 1.2), invariant-subset version (Proposition 1.3), Galois obstruction (Corollary 1.4), three-point stabilizer formula (Lemma 2.1), exact capacity and closed formula (Lemma 3.1, Theorem 3.2), mixed degree (Corollary 4.1), two-sided block minimum (Corollary 5.1) | proved unconditionally in the manuscript for all $`n, r`$ | reading |
| Direct permutation-enumeration minima via full intersection closure for all 120 nonzero ranks across $`n = 1, 2, 3, 4`$; exhaustive subset checks for $`n \le 2`$; all 98 subgroups of the order-48 signed group at $`n = 1`$; 290 capacity transition cases ($`r \ge 2`$) through $`n = 10`$; sharp ratio check $`\le 27/4`$ for $`2 \le r \le 729`$ | exact computation (Python 3 standard library) | `make check` |
| Conditional Selmer rank lower bounds (Corollaries 4.2 and 4.4) | conditional on explicit Galois-image and Selmer-embedding hypotheses; imports the rank-2 seed of `176c2` | manuscript Section 4 |
| Actual tower degree upper bound (Corollary 4.5) | uses the integral Selmer injection of [sym5-griffiths-tower](https://doi.org/10.5281/zenodo.24886193), Theorem 5.12, including its computational inputs. No full-image assumption or claim of minimality here. | manuscript Section 4 |
| Statement map, import and evidence registries, ledes, disclosures, vocabulary | source consistency only, no mathematics | `make check` |

Run from this directory with Python 3.10 or newer:

```sh
make check
```

`replay.sh` verifies `SHA256SUMS`, reruns `verify_optimal.py` in a temporary directory, and compares `results/minima_through_n6.csv` and `results/certificate.json` byte for byte; `check-claims.py` checks the formal-annotation map and registries. Build the PDF with `make manuscript`.

## AI assistance

This project was developed with extensive assistance from OpenAI Codex and Anthropic Claude. Under the author's direction, the systems assisted with proof exploration, literature research, exact computation, verification, and manuscript drafting and revision. The author checked the resulting arguments, computations, code, and cited sources, reviewed and edited all AI-assisted material, and assumes responsibility for all content. Exact computations used Python.

## Citation

Tavis Rudd, *Optimal Fields for Signed-Permutation Selmer Representations*, December 2026, DOI
[10.5281/zenodo.24989954](https://doi.org/10.5281/zenodo.24989954). The repository
is `tavisrudd/optimal-selmer-fields` on GitHub.

## License

Creative Commons Attribution 4.0 International. [License text](LICENSE)
