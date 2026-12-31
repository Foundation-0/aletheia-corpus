# Local receipt for the filtered operator study

The release in `lpi448_langlands_shtuka_x_hg` contains two mathematical texts, two independent calculations, the exact certificate, mutation tests, a release runner and its machine receipt. The manifest covers those eight files. This parent receipt is outside it.

## Conclusions

* **A.** The connecting map of a triangular presentation measures the exact loss of truncated length. Pairing with the torsion of the transpose cokernel gives a central commutator modulo the valuation ring. With a marked scalar lift the loss is $I_T(r)-I_T(\min(r,v(t)))$. A unit reads all Smith exponents at fixed rank. Triangular traces alone miss even the rank one by rank one change $(1,1)$ to $(0,2)$. Equal apartment tips with ratios $1/9,2/9$ give distinct coupled types $(0,3,3),(0,2,4)$, first possible at constant diagonal depth two with unit corner. At three the two fused profiles are $(3,6,6,6),(2,4,5,6)$, while the degree three, order three tensor has $(8,10,10,10)$. These statements assume the specified marking and do not recover an archimedean height.
* **B.** The three pure imaginary slots of the cubic give $-2\varphi$. Split and compact metrics have different inertia. The metric alone fails to determine the compact tensor, whose 240 signed forms need 15 fixed basis tests. For the regular compact normal chart, exactly 29 continuous readings recover all 84 cubic entries, or 19 for a known pair. The determinants are $-512h^3,-8192h^3$. A Hermitian multiplier explains why the imaginary determinant can change sign without changing the table. Singular chart recovery is outside this theorem.
* **B, integral part.** The coordinate order and seven orders from exchanged binary codes give 16 and 240 units per slot, hence 51 and 723 eligible rays. The coordinate hull has 196608 facets by the signed supporting inequalities. Three fixed half-unit tests detect enlargement and four identify the order. Exactly 140 four-subsets work. Neither the common cubic table nor the mixed Cartan gcd 345600 determines the order. Single-block real invariants miss coordinate membership.
* **C.** The finite quaternion model has a unique low short trace self-dual lattice. With two compatible turns the sign test is agreement of quaternion block signs. The smallest failure up to sign has real dimension eight with inertias $(8,0),(4,4)$. The model is associative and is a discrete analogue of the generic uniqueness axiom. At $(7,30,75)$ the count vector $(177705,921510,116235)$ gives positive averaged primitive eigenvalues although the raw diagonal vanishes. A separate global subset contradiction has margin 630 on the proposed spectrum. It does not refute positivity of the averaged primitive form.
* **D.** For symmetric tables with margins, total weights and position the first ambiguity with extra integer slopes $S$ occurs at width $4+\sum_{s\in S}(s+1)$. The kernel is generated within symmetric polynomials by $(1-x)(1-y)(1-xy)(y-x)^2\prod_{s\in S}(1-x^sy)(1-xy^s)$. The threshold rank is half the coefficient one-norm. Known tensor calibration preserves the criterion via the unit losses. The four nested experiments have widths $(2,3,4,7)$ and minimum ranks $(3,4,8,12)$ there. The last two examples give first distinguishing depths $(0,2,2,0,0,5)$ at slopes one through three, with zero for equality. Pure fixed weight already determines the bidegree from position.

N0 denotes supplied or standard results. The calibrated comparisons, compression and probe bounds, finite period construction and sharp width theorem are tagged N1_prov after a local prior-art review only. General arguments are written proofs. Exact computations verify finite examples including the 512 basis identities, one 29-reading reconstruction at the calibration pair, code closure, averaged eigenvalues and threshold kernels. No global shtuka construction or worldwide priority claim is made.

## Release checks

```text
python3 -I -B run_r4.py --write --jobs 2
python3 -I -B run_r4.py --check --jobs 2
sha256sum -c SHA256SUMS.txt
```

Write and check passed. The ordinary isolated, optimized isolated and warning-strict isolated runs gave byte parity with bytecode disabled. Both independent implementations agreed on 62 arithmetic fields across 8 sections. Both documents passed full rendering comparison and separate digest checks. The printed formulas, statements and qualifications are sealed even on a fresh write.

Each mode killed 98 of 98 mutations. These comprise 62 data edits and 36 fresh writes with 12 calculation changes and 24 document changes. Survivors, misattributions and exception-only kills were all zero. Malformed baselines failed cleanly in separate tests. The AST-folded cleanliness check passed, including string concatenation and literal joins. The structural scan uses generic format checks. No cache files or directories were found. PYCACHE=0. All eight manifest entries passed.

## Full SHA256SUMS.txt

```text
40b9eca2aa2ba1ecde67bdc657ea4b7fdb33263700fc9a9238aa9281f76f63fe  MANUSCRIPT.md
6afe73b46c7d65575d288e104cb028cdc9fde0a96062a2983a10265e3f1130a8  R4_RECEIPT.json
dd484fb2245dcdb13bdfd33aae07323ab77a038e77524d4b5cf95bd84b40bc28  STUDY_REPORT.md
4993271a1447f30b0e742fece58bb989a8479614259fca7f63c71b9104f5b5bd  independent_checks.py
ff1401714538f70d3e2982d268df64c8eb9de526e6b2d4a145d88daf0c7da0c7  langlands_hg_certificates.json
ef7f150cdcff187148e43b370f6bc65e310f6b376f594bd107d1668f22c356e8  mutate_langlands_hg.py
423d27e9a6ec608e8be11bd78ddcad4907b5f3ad22a556dd35612b82d64f0602  run_r4.py
5f0ccbb448df8c48cf4860f87139ee341ddeae09c4881fc5d58cd93ab80ed88f  verify_langlands_hg.py
```
