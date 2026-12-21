## Proposed PR body

## Summary

Assuming abc, I prove finiteness for two sets of ordered triples of powers $(a^m,b^n,c^k)$ satisfying $a^m+b^n=c^k$. In both sets the bases and exponents are positive integers and $\gcd(a,b)=1$. Each triple counts once, even when several choices of bases and exponents give it.

* The Fermat–Catalan set requires $\frac1m+\frac1n+\frac1k<1$.
* The Beal set requires $m,n,k>2$. Its finiteness does not rule out counterexamples to Beal's conjecture.

Both theorems take `MetaMathlibExt.AbcConjecture` as a hypothesis. The module shared with #59229 and #59231 proves that the signed form of abc is equivalent to two forms for positive integers, one with a constant and one with finitely many exceptions. Neither module imports `WantedExt`. The abc target stays open.

Graph: new

Place: MathlibExt/NumberTheory/AbcConjecture -> NumberTheory/diophantine-equations/higher-degree-equations | abc conjecture

Place: MathlibExt/NumberTheory/FermatCatalanBealFromAbc -> NumberTheory/diophantine-equations/higher-degree-equations | Generalized Fermat equation

### Proof

`fermat_catalan_of_abc` bounds the reciprocal sum by $41/42$, attained at $(2,3,7)$. The radical satisfies $\operatorname{rad}(a^m b^n c^k) \le abc \le (c^k)^{41/42}$. Applying abc with $\varepsilon=1/84$ bounds $c^k$ uniformly because $(41/42)(1+1/84)<1$.

`beal_finite_of_abc` uses `fermatLastTheoremThree` to exclude $(3,3,3)$. One exponent must then be at least four, so the reciprocal sum is at most $11/12$. The Beal triples lie in the Fermat–Catalan set and inherit its $\varepsilon=1/84$ bound. There is no separate Beal estimate.

### Sources

Granville and Tucker, [*It's As Easy As abc*](https://dms.umontreal.ca/~andrew/PDF/abc.pdf#page=4), Notices of the AMS 49 (2002), p. 1227, state positive abc and deduce finiteness for the Fermat equation with exponent at least four. They leave equation (10) as an exercise. The Lean proof treats its case with all coefficients equal to one and reciprocal sum below one.

Chan, [*Arithmetic Progressions Among Powerful Numbers*](https://cs.uwaterloo.ca/journals/JIS/VOL26/Chan/chan33.pdf#page=2), Journal of Integer Sequences 26 (2023), Conjecture 5, p. 2, gives the signed form of abc.

The statements adapt [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/052e41081fc7cd924311c33dbde51b56b2d6dd40/FormalConjectures/Wikipedia) at revision `052e41081fc7cd924311c33dbde51b56b2d6dd40`. Both headers retain the Apache-2.0 credit. The Lean proofs are written here.

* `ABC.lean`, lines 63–65, gives the finite-exception statement.
* `FermatCatalanConjecture.lean`, lines 37–49, defines the set of triples and its finiteness.
* `BealConjecture.lean`, lines 30–32, gives the conjecture whose counterexamples we count.

## Checks

* `lake build MathlibExt.NumberTheory.AbcConjecture MathlibExt.NumberTheory.FermatCatalanBealFromAbc` passed with no warnings or `sorry`.

* `#print axioms` on both results and the shared declarations found only `propext`, `Classical.choice` and `Quot.sound`.
* `scripts/check.sh preflight` passed. The 52 advisory findings for wanted modules match `main` byte for byte. The bibliography, quoted passages, copyright and public references checks found no issues in this change.

## Proposed review reply

I rebuilt the branch from `main` and moved the Chan and Granville–Tucker entries into `graph/references/`. The abc module and both entries match the companion branches byte for byte. The proofs still take abc as a hypothesis and leave the wanted target untouched.

I corrected the proof description and docstrings. Beal finiteness follows by inclusion in the Fermat–Catalan set, so the same $\varepsilon=1/84$ applies. The citations now distinguish the argument on p. 1227 from the case proved here and identify the adapted definitions by file, revision and line.

Neither conditional result has a planned page. The description uses `Graph: new` and places the modules under the existing abc and generalized Fermat topics. No generated pages changed.
