# Planar unit equilateral triangle avoidance

The new certified upper bound is **0.546303906949**. The decrease from the displayed number in [#1041](https://github.com/teorth/optimizationproblems/pull/1041) is **0.000206256396**. The comparison below also separates the exact roots.

## Frontier and provenance

At 07:45 UTC on 18 December 2026, [main](https://github.com/teorth/optimizationproblems/blob/965c866653906f1a4bf5373ff30e21528bca0b3c/constants/100a.md) still recorded $[1/2,9/16]$ with the unrefereed upper bound 0.546510900175. The initial and final open-PR searches for 100a returned only Wright’s #1041. The changed-file check on all 102 open PRs likewise found only [that head](https://github.com/teorth/optimizationproblems/pull/1041/commits/43011ea571f05797bca589a57d69022d4a9037b9) touching the page.

The [replay archive](https://github.com/d3lefts/d3lefts/blob/c4a09998212a07bbb7987c238721220c8c4ca531/research/optimization-constants/2026-12-17/replays/100a.zip) had SHA-256 `eb77b9f4a7ad142dff8e56f8e6af1c41a654cf0290f43f5583857b3de1f1cbc1`. All listed file hashes passed. Both [Tiruviluamala inputs](https://github.com/theslyprofessor/planar-triangle-free-c100a/tree/1b563af360e710635cf1f474f2b5e21d6bea6426) matched their pinned hashes. Applying Wright’s patch reproduced 132 triangles, 329 transfers with 183,071 nonzero entries, nine hypermetric rows and 111 spectral terms. The exact maxima were 17521670560, 17463920746 and 16104115348.

The integer and Arb replays each covered $[0,4096]$ with 17,460 intervals. The Arb lower bounds exceeded $-5297160864.046$ on the compact interval and $-4950058348.488$ on the tail, both above $A=-5297160869$. The integer verifier rejected all seven negative controls. The recovered coefficients $K=98780703855$, $G=-5297159842$, $B=51089706654$ give

$$
1027d^2+93483542986d\le51089706654.
$$

The simple floor $B/(K+G)=51089706654/93483544013$ applies when the finite rows and their maxima are fixed, since $A\le H(0)=G$. Hypermetrics with sign sum one contribute zero to $K+G$.

## New certificate

The [proof](https://github.com/Foundation-0/math0/blob/db92f404c697264ea192a74334d05b8296d43e06/teorth_c100a/proof.md) covers periodisation with a gap of two, averaging over translations and both orientations, Parseval, and the Bessel estimates. The [code and patch](https://github.com/Foundation-0/math0/tree/db92f404c697264ea192a74334d05b8296d43e06/teorth_c100a) rebuild a complete certificate from the pinned predecessor.

The discovery search used numerical LP proposals. The spectral support was reconstructed by a 20 by 20 exact rational solve and a matching positive dual, using 19 rational frequency cuts and a conservative tail row. The integer unit increment 61,899,000 is below the restricted solution rounded down to 61,939,350. No global LP optimum is claimed. The three changes to unit-pair totals were 20,633,000, 22,169,500 and 19,096,500. All other finite pair totals by radius and the total singleton weight are unchanged.

The ordered matching search used the exact dot product and oriented area in algebraic coordinates. Every new transfer extends to an isometry. The 31 added tables contain 261 entries, including seven tables between D36 and D19_refl33. A seven-point spindle was tested and had 20 full embeddings in D36 and eight in D19_refl33. The fourth probe was therefore omitted. All 111,920 binary assignments across the 19 auxiliary rows passed. Unit edges can be occupied at both ends. Only complete unit triangles are forbidden.

| Probe | Unit edges | Unit triangles | Witness | Maximum |
|---|---:|---:|---:|---:|
| X36 | 104 | 48 | 64619385785 | 17526406012 |
| D36 | 109 | 46 | 48836857963 | 17469176851 |
| D19_refl33 | 99 | 38 | 8352277983 | 16108658132 |

The finite total is 51104240995 and the 158 spectral terms give $G=-3836040669$. With $K=97381483682$ and $A=-3836040670$, the fixed-score floor is now $51104240995/93545443013$. The unmodified integer verifier certified 34,802 intervals on $[0,8192]$ and the analytic tail. It compares full scaled integers, then rounds the worst reported bound down to the same integer as $A$. Its seven controls were rejected.

The independent implementation shares no code with that verifier or the builder. It enumerates both wings explicitly and joins them using the mixed triangle signatures. Its 144-bit Arb check used 8,055 intervals, with minimum secant bound above $-3836040669.524$ and tail above $-3781924429$. The tail uses the decreasing energy of $\sqrt{x}J_0(x)$. The two checks independently certify the final polynomial.

For $q=546303906949/10^{12}$ the cleared margins are

$$
10^{24}(q^2+93545443012q-51104240995)=29078249135741650488601,
$$

$$
10^{24}(1027q^2+93483542986q-51089706654)=-19281578807360756355324948206773.
$$

Both polynomials increase on $[0,1]$. Their positive roots begin 0.546303906948689 and 0.546510163344082 respectively. Reducing the proposed bound by one unit in the final place fails the new clearing.

## Reproduction and controls

Use Python 3.12, python-flint 0.9.0, a C++17 compiler, curl and sha256sum. Run `bash replay.sh --both` in the pinned directory. The expanded canonical JSON has SHA-256 `2bca2d3f1a31e843f0bcc3a73d41f46b14d54944222c9d8b2fc99d7ae739f344`. The downloaded patch was byte-identical to the tested copy.

The rebuild, restricted basis, orbit enumeration, independent verifier and mutation suite passed in isolated normal, optimised and warnings-as-errors modes (`-I -B`, `-I -O -B`, `-I -B -W error`). The independent replay outputs agreed byte for byte. The pinned predecessor verifier ran with warnings as errors separately. The 23 mutations all failed for their expected reasons, including a correctly scored suboptimal witness, an early tail cutoff and an overstated floor. The exact core has zero binary floating-point calculations and zero bare assertions. The discovery search is outside this core.

## Publication and review

[Foundation-0/math0 PR #175](https://github.com/Foundation-0/math0/pull/175) changes only `teorth_c100a/`. The [fork commit](https://github.com/ahrazzle/optimizationproblems/commit/390a4e95d4ee5221b99ebed91f96008999c93ed4) is one commit ahead of main and zero behind. Both commits list Ahraz Arifuddin as author and committer. The fork incorporates #1041’s bound, reference, progress entry and disclosure, then appends the new claim. Only README.md, constants/100a.md and progress.md changed. Applying [the patch](diff.patch) to the base index reproduced the pushed tree.

The page checker produced identical results on main and the branch, with zero errors, one existing warning on 13a and three unrelated notes. The prose audit flagged zero rows. No upstream PR was opened. The [draft](body.md) is for human review under the [contribution policy](https://github.com/teorth/optimizationproblems/blob/965c866653906f1a4bf5373ff30e21528bca0b3c/CONTRIBUTING.md#ai-use-policy). The automated replays are on the submitter’s side and do not establish external review.

Both temporary clones and their working directory were removed with `shutil.rmtree`. No Python bytecode caches remain in the review bundle.
