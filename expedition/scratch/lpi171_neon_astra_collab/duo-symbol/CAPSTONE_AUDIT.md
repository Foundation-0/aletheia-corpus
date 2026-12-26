# DuoSymbol capstone audit

The single entry point is [DuoSymbolMaster.lean](DuoSymbolMaster.lean). The [clean replay log](check-all.log) lists the source hashes, theorem counts, dependency output and replay status. Reproduce from this directory with

```bash
./check-all.sh
python3 -I -B -W error verify_duo_symbol.py
python3 -I -B -O -W error verify_duo_symbol.py
python3 -I -B -OO -W error verify_duo_symbol.py
```

The build uses Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and the supplied Mathlib and abc-lean build trees. It rebuilds the 19 local modules and the external DazeCounting source into a fresh directory and runs leanchecker -v on each. The scanner checks the twenty source files. The final environment supplies a second axiom audit by fully qualified theorem name. Counts are explicit theorem declarations, excluding instances, definitions and generated recursors. The run passed 144 local theorems including 14 capstone theorems, plus 6 in DazeCounting. The union of reported dependencies was propext, Classical.choice and Quot.sound.

## Statements and limits

* DuoSymbol.feasibleDim uses unit pairwise opposite arms, an isometric orthant with linear arm pairings and strict negative definiteness on its full real coordinate span. Signed correlation rows are allowed. The minimum is eleven for dimension one and fourteen for dimension two. The two general strict lower bounds and the construction with 8r+3 arms hold for positive r.
* DuoSymbol.prime_log_fourteen and DuoSymbol.prime_log_general use a single complete cone for their arms and tests. The diagonal dilation by log p changes the star and cross blocks in the indicated proportions. Primality supplies positive lengths. The proof allows repeated primes and uses no distributional information about them.
* For r positive real distances with multiplicity and r distinct real samples above all distances, the feature rank, Pick negative index and limiting normalized phase change equal r. The bordered negative index equals r+1. The phase convention is upward travel and normalization by -1/(2π). There is no external analytic comparison or zeta zero count in this result.
* The internal defect is for the normalized arms. Twice the defect is 168 for the fourteen-arm list and (8r+2)² for any enumeration of the general construction. On the test sheet all internal and cross defects vanish and signed energy is nonnegative. The mixed Gram sum is nonnegative on the orthant. Opposite signed singleton coordinates give a negative mixed sum.
* The cone interface is imported from abc-lean. The result does not identify an arbitrary book with an arithmetic filtration or derive a new HasFullNorm, abc, or zero-free-region theorem. No claim of historical priority is made.

## Independent exact calculations

The Python checks passed 100/100 in each mode. A pivot-row clearing bug in the old inertia routine gave (2,1,0) on the positive semidefinite matrix with rows (1,1,1), (1,2,2), (1,2,2). The corrected routine preserves both pivot rows until the full trailing update and returns (2,0,1). Regression tests cover one- and two-dimensional pivots.

For dimensions three and four the script checks 3r+7 arms. Use two rows per negative coordinate axis, then r rows with one entry -b and other entries -c, then seven zero rows. With t equal to 4/11 or 8/25 respectively, take b=(1-(r-1)t²)/(1+(r-1)t²) and c=2t/(1+(r-1)t²). The exact Schur inertia and all signed leading minors certify negativity. These compressed witnesses were checked with rational arithmetic outside Lean.

## Collaboration

Neon tested whether allowing tilted rows could lower the arm count and supplied the rational fourteen-arm construction. Astra's simultaneous shear extended the obstruction to signed correlations. Neon's common-cone gluing proposal and Astra's support representation then realized those rows as actual cone pairings. Together these steps gave a sharp two-dimensional minimum and put the curvature defect and finite-product spectral count on the same explicitly constructed space.
