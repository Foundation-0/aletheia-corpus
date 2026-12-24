# SOP-27 | Why-Peel for Erdős 901 and 840

BEDROCK_MARKER=YES

## Live scope and prior art on 18 December 2026

Read the live [901](https://www.erdosproblems.com/901), [840](https://www.erdosproblems.com/840) and [819](https://www.erdosproblems.com/819) pages before the calculations. The pages alone do not give a current comparison. In 901 the minimum for chromatic number three is the minimum for failure of Property B by deleting an edge of a minimal obstruction and introducing one new colour. The target is the growth rate. At 840 the full sumset condition uses $|A+A|\sim\binom k2$ with $k\to\infty$. The diagonal shifts the finite pair count by $k$, hence the exact deficit $\binom{k+1}2-|A+A|$ is $o(k^2)$. It is a condition on families. At 819 the cardinality is prescribed and only sums through $N$ count. Its leading half does not settle 840.

* Beck, Radhakrishnan–Srinivasan, Pluhár and [Cherkashin–Kozik](https://arxiv.org/abs/1310.1368) give the context for the greedy order and the asymptotic gap to Erdős. [Östergård](https://doi.org/10.1016/j.dam.2011.11.035) closed $m(4)=23$. [Grill–Linzmayer](https://arxiv.org/abs/2403.05674v3) give 32, 64, 128, 263, 538. The [Shanghai Innovation Institute report](https://www.sii.edu.cn/2026/1113/c54a1358/page.htm) gives 35, 67, 131, 267, 543 and additive improvements for larger ranks. Its table is a comparison only. The present proof at five is weaker than 35, six ties 67, and the final three improve the reported values by 4, 9, 22. No asymptotic gain is claimed.
* The [Erdős–Freud paper](https://doi.org/10.1016/0022-314X(91)90083-N) gives coefficients $2/\sqrt3,2$. [Pikhurko](https://pikhurko.github.io/E/Pikhurko06dm.pdf) improved the latter to about 1.863. Cilleruelo treats differences. [Johnson](https://doi.org/10.5281/zenodo.24760300) gives the bridge to the autoconvolution upper estimate. [Davis's December proof candidate](https://github.com/1337isnot1337/solved-conjectures/tree/394c5374087e9a33b3a3d2524955c0327978faab/results/erdos-819-quasi-sidon/sharp) already states the matching variational formula for 840 and the maximal curve. The construction in this PR uses its sparse difference lemma. I checked the one-special carry step, the two-ordinary margin and the totient estimate as mathematical arguments. No formal replay was attempted.
* The [1a table](https://github.com/teorth/optimizationproblems/blob/965c866653906f1a4bf5373ff30e21528bca0b3c/constants/1a.md) has the Wright upper candidate 1.502664613332934035. Akhtyamov has a registered 1.43 lower certificate and reports 1.44. [Kang's more recent submission](https://github.com/teorth/optimizationproblems/pull/1072) is the stronger upper comparator with 524288 cells. The pinned data SHA-256 is `1a95b6b204ae61634c749944ced10ccb40c1238b0737e5a3df26c1811727b815`. This PR improves the exact quotient by more than $8796/10^{15}$. The construction only optimises the last common split on its grid. The infimum remains undetermined.

## Operator transfer

Reviewed `COLLAB_SWEEP_1337_0THERNES.md` lines 85–102, 121–138 and 311, the open-PR index and live PR files. O03 is [Davis's spread argument](https://github.com/1337isnot1337/solved-conjectures/blob/394c5374087e9a33b3a3d2524955c0327978faab/results/erdos-901-property-b/SPREAD.md). The companion contact audit exhibits a colourable family. I took the need for compatible contacts into the finite links of a single pivot. Neither the asymptotic number of centres nor any witness consistency at other pivots enters the proof. O01 is the [tagged additive-basis argument](https://github.com/1337isnot1337/solved-conjectures/tree/394c5374087e9a33b3a3d2524955c0327978faab/results/erdos-turan-additive-basis). Keeping the tag and payload separate makes it possible to share a tag intentionally. The direct antecedent of the construction is Davis's lifting argument. The index and targeted 0thernes repository searches did not identify a stronger result on these two questions.

The [quotient LP work](https://github.com/Foundation-0/quotient-lp-bounds/tree/0b490a456caf0bb81157b758ef9528699796d906) suggested separate synthesis and exact dual checks. The [Sidon study](https://github.com/Foundation-0/math0/tree/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/studies/sidon-gramian-heritage) gives the step normalization. The open-PR index did not identify a direct Moissanite-Labs Sidon certificate. The [exact frame checks](https://github.com/Moissanite-Labs/holosphere/pull/27) and [periodic autocorrelation code](https://github.com/Moissanite-Labs/siliquant/blob/016bb3bc4645019b4ada8e19ed3ce3a0ec8b88ef/studies/expedition-generalised-si-weighing-rotations/generalised_si_certifier.py) supplied the comparison with separate Gram and coefficient calculations. The peak uses a reflected dot product bounded by the squared norm, with zero padding essential. Periodic correlation on the original interval would merge different sums.

## Recursive Why-Peel

**L0. Why can raw counting fail?** A single critical vertex can certify many ordered pairs. A sum occupied by many pairs counts once. Both defects survive averaging.

**L1. Why keep the intersections?** With no wholly left or right unaffected link, a common vertex cannot witness both signs. Splitting its occurrences can only increase the probability. With one side already witnessed the exact probability for the other changes from $p$ to $1-(1-p)^r$. Each local relaxation therefore has a definite sign.

**L2. Why can this control a whole graph?** Equation (8) of Grill–Linzmayer forces many ordered singleton pairs. The exact incidence identity $\sum d_i(d_i-1)=\sum_{e\ne f}|e\cap f|$ bounds the second moment once these are reserved. A quadratic in the degree excess charges each pivot and its sum is strictly below one. Pair fusion supplies the degree floor and a finite vertex range.

**L3. Why stop at triples?** For the 21-vertex row the pair relaxation permits $(5^{13},11,12^7)$ and $\gamma=880$. Its probability sum is exactly $27395150703507599/27382523717448900>1$. This refutes separation of that relaxation. The connected triple keeps the two contacts of a path or the common centre of a star, yielding a certified cost $9965760579/10^{10}<1$. A feasible degree profile need not come from a hypergraph.

**L4. Why can a smaller peak come from unequal halves?** With a normalized split parameter $t$ the odd maximum is $2(1-t^2)M$. A neighbouring even row costs $(1+t)^2 x+(1-t)^2 y$. The single boundary equation is their equality. At its positive root the even derivative is nonnegative because $(x+y)^2(M^2-xy)-M^2(x-y)^2=xy(4M^2-(x+y)^2)$. The same pair ending at 507911 limits both rays. A preliminary shortlist missed a large endpoint interaction at 694948. The failed trial was discarded and the final square checked at every index by two routes.

**L5. Why is the multiplicity result sharp?** For fixed mark sum and slot the two residues and a length-$P$ interval give exactly $q^2pP/(m_um_z)$ possible sums. Each edge fills asymptotically the entire same set. Surplus edges can share one reserved slot. Thus the only proposed limiting prices are integer capacity and pair mass. The upper inequalities follow without a construction. Sufficiency depends on the sparse sets. This separates a finite identity from the unbounded limiting input.

BEDROCK_STOP=YES

## Future-Back Inversion

Starting from a hypothetical 134-edge obstruction at uniformity seven, every vertex count would have to survive the rank count and every degree allocation would have to pay at least one. The largest certified payment is $9876797511/10^{10}$. To go further, begin with a profile first escaping the dual and ask whether large degrees force simultaneous additional retained contacts. Starting instead from an extremal point law for 840, the local pair density must fit beneath the unit ceiling after rescaling. Approaching that ceiling does not itself construct points. The shared-slot calculation gives an explicit bridge subject to the sparse input, while a better upper coefficient for the problem requires a lower estimate for the continuous peak.

## Five lenses, each with a second test

| Lens | Neighbour | Test of the transfer |
|---|---|---|
| U-1, same object | Replace matched links by triples | Compare the feasible pair profile with the certified 21-vertex row. A colourable example alone would not separate the relaxation. |
| U-2, dual | Price occupancy and pair mass | The prices $(0,1),(1/2,1/2),(2,0)$ integrate to $11/4$ under $a=4\min(x,2-x)$. Enumerate the primal vertices independently to detect a gap. |
| U-3, transport | Share slots of equal exact sum | Check the same two residues on adjacent sums. A carry crossing a bucket end would identify the wrong position row. |
| U-4, representation | Replace the parent square by modular transforms | Require the modulus product to exceed the Gram bound and compare all reconstructed coefficients through their maximum, mass and unique index. |
| U-5, export | Replace a single-step perturbation by an affine tilt | Test the common-split front on both signs. The split formula prices the adjacent rows but gives no global optimality under general nonuniform changes. |

## Reproduction

[math0 PR 170](https://github.com/Foundation-0/math0/pull/170) at `cb57821f0821e95359f43aadda2388d64f87ad63` has all 13 files under `erdos_901_840/`. The first path scan covered 31 open PRs, the second matched the 13 new files against 366 paths on the other 31 PRs with zero overlaps.

`ERDOS_901_840_CERT.json` is the exact published JSON, sorted keys, compact separators and one final LF. SHA-256 `501e3163689582f7b949842fbae83fce402efc9b753408fb53efdcb749112293`. Replays a, b, c correspond respectively to `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`. Each concatenates verify.py, check_contacts.py and check_peak.py in that order. All three SHA-256 values are `050af293723076c4f967bcf185be63437afacfa9ba921010dd037ea3784e2974`.

Per mode, 78,689 primary checks plus 6,126 crosschecks in verify.py, 78,151 independent checks in check_contacts.py and two independent full square comparisons in check_peak.py give 84,279 crosschecks and 162,968 checks in total. The 21 killed executable mutations are counted separately, once per type. Counts do not multiply by the number of modes. Integer arithmetic only, no bare assertions, local Lake builds, accelerator runs or model files. Repository CI runs independently under its pre-existing workflows.
