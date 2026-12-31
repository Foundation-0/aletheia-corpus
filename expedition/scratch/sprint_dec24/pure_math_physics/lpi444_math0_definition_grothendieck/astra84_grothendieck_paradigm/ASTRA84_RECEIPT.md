# ASTRA-84 verification receipt

This receipt follows the final write and check runs. It is outside the manifest to avoid a self-reference. The eight sealed files include a separate arithmetic implementation. Execution used CPU only with two jobs. No remote repository writes occurred. All scratch files made for this study were removed. No temporary directory under /tmp was created for the study.

## Results and implications

1. **N2_prov. Squared Glennie reconstruction.** Manuscript Theorem 5 gives a determination formula on every compact real Albert triple. On the regular chart the coefficient determinants are −512h³ and −8192h³. On the remaining loci the invariant vanishes. The inverse products retain a complex Gram form and real volume. Their difference of squared volumes gives the missing imaginary square after scaling. The 84 entries cannot recover sign. Four entries suffice on the stated collision span. This is a proposed resolution of the reconstruction question, subject to mathematical review.
2. **N1_prov. Four point feasibility.** Theorem 4 gives switching counts 177705, 921510 and 116235 at (7,30,75). All three averaged primitive eigenvalues are positive. The harmonic checks include two anchors and a uniform tail estimate. A diagonal subset contradiction with margin 630 excludes the chosen spectrum. The implication is that a separating certificate must add constraints beyond this averaged system. The full bound of 74 is credited to math0 #527.
3. **N1_prov. Primitive cone boundary.** Theorem 6 classifies the 51 possible rays on the integer coordinate lattice with the specified trace functional. Their hull spans 27 dimensions. All 196608 facets admit the numerical Wilson type I update. Hessian rank excludes divisorial walls. The next geometric issue is whether actual contractions and adjacent chambers can realize these data.
4. **N1_prov. Local comparison.** Theorems 1 and 2 combine the lattice ray and kernel height models with fusion and an exact integral extension quotient over the unramified quadratic ring at 3. This identifies which isomorphism problem a flag solves and which still requires Frobenius.
5. **N1_prov. Simultaneous torsion.** Theorem 3 computes all elementary valuations for a tensor product of the divided power comparison and cyclotomic evaluation. Its stabilization depths add. The elliptic multiplicity realization doubles the Smith list.
6. **N0.** Smith reduction, modularity, the split character recurrence, the special identities, the local point count, and the marked cover balance are standard or supplied ingredients. Novelty labels are provisional and imply no priority certification.

## Refutations and limits

Total length, Gram data, first residue flags and underlying lattices all lose information under the equivalences specified in the paper. The rational inverse need not be integral. The reverse norm can overstate the loss. Marked branch weights do not recover a cover. The full positive cone fails the primitive fibre condition. The ordinary cubic table loses even the square.

The four point result concerns averaged primitive and anchored positivity. It gives no configuration and leaves arbitrary pair moment extensions open. The cone result is numerical and local at each facet. There is no claim of a threefold, an absolute global shtuka, a realization theorem for all motives or a general anabelian reconstruction. The scripts certify arithmetic witnesses, proof coefficients, finite cases and file integrity. They do not formally prove the general mathematical arguments. Mutation testing covers certificate fields, interior entries, document edits and malformed inputs. The named counts record checked outputs.

## Commands

```
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --write --jobs 2
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2
sha256sum -c SHA256SUMS.txt
find . -name __pycache__ -o -name "*.pyc"
```

The checksum command reported OK on all eight entries. The find command returned no paths. PYCACHE=0.

## Exact check output

```
PASS four=33 albert=23 cone=12 local=23 integral=35 motives=15 text=2 total=143 independent=PASS
mutants=181 killed=181 survivors=0 misattributions=0 exception_only=0
modes=3 usage=7 AST=PASS clean_room=PASS PYCACHE=0
R4 CHECK PASS files=8
```

## Verbatim SHA256SUMS.txt

```
1140a1d9e51c202aa0194e8cf5fa9c7392f24a04b90a9bc6b041d2e74721f36e  MANUSCRIPT.md
be0afc8a6806854fd7859fbfd996e05885613696f36a1e841da021241afdd6ba  R4_RECEIPT.json
ec3ff0cafb981d3018e10d1c1d8afcf110e85bb833c42c2afc12d380e777a7db  STUDY_REPORT.md
e948cdc87ccf3553f9b14e8d87b7d9e7e5082b19752498ef4163ed5115d8d909  grothendieck_certificates.json
5e3f478898de0d2445a5f6ac1b4e1ffeba94a50748b86a6ce270dab06b0b5a24  independent_checks.py
e2c9fe9cc93eeffd88626f549248f81c7f5814ffb91741a0ce79dbc01c32369d  mutate_grothendieck_bridge.py
bbefa861e8779cc1f308449a9ec3b982ff1e50e70064e7f3bea342530ba1486e  run_r4.py
9a29ca9a1c89bf13e2454d95ad839df3389fc3fdc97b0027c1d6a94554c8e0bd  verify_grothendieck_bridge.py
```
