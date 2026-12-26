# Lean formalization

Modules: [`Erdos349Completeness.lean`](../../lean/Conjectures/Erdos349Completeness.lean)
(statements) and [`Erdos349Completeness/`](../../lean/Conjectures/Erdos349Completeness/)
(proofs). Namespace `Erdos349`. This formalizes the partial theorem in the
[landing page](README.md). It does not resolve Erdős–Graham 349.

## Conventions

- `term t α n` is $`\lfloor t\alpha^{n+1}\rfloor`$ for $`n\ge 0`$.
- `FS a I` is the set of sums of `a n` over finite sets of indices in `I` (distinct indices).
- `IsComplete' S` means that `S` contains every sufficiently large integer.
- `α ^ 3 < α + 1` with `1 < α` says that `α` is below the plastic constant (`lt_plastic_iff`).
- `height P` is $`D`$ and `modulus P` is $`\mathrm{lcm}(1,\ldots,D)`$.

## Theorems

| Name | Statement |
| --- | --- |
| `erdos349_algebraic` | For each algebraic `α` below the plastic constant there is `M > 0` such that for every `t > 0`, every large integer is a sum of distinct-index terms if and only if a finite prefix represents all residues modulo `M`. |
| `algebraic_complete_iff` | The same with the explicit modulus `modulus P`, where `P` is an irreducible integer polynomial with root `α`, for every cofinite set of indices. |
| `algebraic_ultimately_periodic` | Every large integer in a residue class modulo `modulus P` met by the subset sums is a subset sum, for every cofinite set of indices. |
| `exists_irreducible_int` | Every algebraic real is a root of an irreducible integer polynomial. |
| `distinct_values`, `distinct_values_deleted` | The sums of distinct values of the sequence, also restricted to a cofinite set of indices, are `FS (term t α) I` for a cofinite `I`, so `algebraic_complete_iff` and `algebraic_ultimately_periodic` also cover the distinct-values convention. |
| `distinct_values_strong` | Completeness after deleting any finite set of values is equivalent to completeness after deleting any finite set of indices. |
| `rational_base`, `rational_complete_iff` | For a reduced rational base `p / q` the modulus is `lcm (1, …, p - 1)`, and below the plastic constant the prefix criterion holds with it for every cofinite set of indices. |
| `five_quarters_complete_iff` | At the base `5 / 4` the criterion holds modulo 12. |
| `strong_complete_iff_of_ratio` | For strictly increasing positive integers with eventual ratios at most `r`, where `r ^ 3 < r + 1`: complete after every finite deletion if and only if no nonzero angle has `‖a n θ‖` summable. |
| `real_bases_mod_six` | Outside a countable set of pairs `(α, t)`, ultimate periodicity and the prefix criterion hold modulo 6, for every cofinite set of indices. |
| `fixed_base`, `fixed_multiplier` | With one parameter fixed, outside a countable set of the other, completeness of any cofinite set of indices is the presence of an odd term there, and strong completeness is the presence of infinitely many. |

## External theorems, proved here

- Fan, Theorem 2.2, in the case of a countable square spectrum (`complete_of_three`).
  Griesmer's sumset theorem is replaced by `thick_add`, proved with a correspondence principle
  and the spectral measure from the continuous functional calculus.
- Fan's Lemmas 3.1 and 3.2 and the selection in his Theorem 1.2 (`countable_inSpec`,
  `exists_selection`, `exists_sparse`).
- Siegel's theorem that no Pisot number lies below the plastic constant (`no_small_pisot`).

The algebraic argument differs from the written one in three places. Integrality comes from a
finitely generated module of complex numbers stable under multiplication by the base. The
errors are shown to be summable, which replaces the Cesàro mean-square argument. That no
coefficient vanishes follows from divisibility by the minimal polynomial, in place of Galois
automorphisms.

## Not formalized

These statements of [single-ray.md](single-ray.md) are not on the landing page:

- the modulus 2 outside a countable set of pairs when $`\alpha\le 6/5`$;
- the Hausdorff dimension bound $`\log 31/\log 32`$;
- the remark that the three-set criterion cannot reach past the plastic constant.

## Checks

The modules are imported in `lean/Conjectures.lean`, audited in `lean/ProofAudit.lean` and
registered in `scripts/verify_lean.sh`. Each module compiles with `-DwarningAsError=true`.
`#print axioms` on the theorems above lists only `propext`, `Classical.choice` and
`Quot.sound`. The sources contain no `sorry`, `admit`, `native_decide`, `axiom` or `unsafe`,
and no `import Mathlib`. An agent reviewed the Lean statements adversarially against the
written results. This is not an independent human review.
