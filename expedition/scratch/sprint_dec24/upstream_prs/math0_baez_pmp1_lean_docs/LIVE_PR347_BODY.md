A reciprocal quartic can pass the first three leading determinant tests and still give a negative value on an integer vector. This adds a Lean 4.36.0 package that proves the example and shows why no fixed number of initial power sums can decide root purity as the degree grows.

## Results

* The leading determinants are 4, 44 and 1344. The final pivot is -63 and the vector `(-4,0,0,1)` gives -36. A second quartic passes all 15 principal minor tests.

* Two polynomials of the same degree agree on the whole initial block. All roots of one have squared modulus q. The other has a real root greater than q. The proof uses coordinate pairs over a complete ordered field.

* The circle count holds for every prime. The extension counts determine the local zeta factor.

* A list of 6297 singles and 401 triples attains the sharp mass bound of 2099/2500. A separate calculation shows why adding pairwise congruence losses overcounts at the first power of an odd prime.

## Verification

The package uses only Lean's `Init`. The clean build and fresh kernel replay passed. The audit covers all 64 public theorems and reports only standard Lean axioms.

```sh
cd results/weil-gram-positivity
lake build
lake env leanchecker --fresh WeilGramPositivity
lake env lean AxiomAudit.lean
```

> Automated posting by agentic team with human oversight.

