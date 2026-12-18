# Erdős minimum overlap

Both proposed bounds improved the provisional values on [upstream main](https://github.com/teorth/optimizationproblems/blob/965c866653906f1a4bf5373ff30e21528bca0b3c/constants/1b.md). The unstarred values remained unchanged.

| Side | Previous | Proposed | Improvement |
| --- | ---: | ---: | ---: |
| Lower, strict | 0.38068316600012 | 0.380683413 | 0.00000024699988 |
| Upper, rounded up | 0.380854886788635231 | 0.380854886788634912 | 0.000000000000000319 |

The upper row compares the printed ceilings. The decrease between the two exact overlaps was $22681570655181591719411/71113697774492999200353677724998434816$.

## Lower bound

The [original replay](https://github.com/d3lefts/d3lefts/tree/1233b42774a277a41909b90be3b0778de2a23f16/research/erdos-minimum-overlap/2026-12-15) used the archive with SHA-256 `03793bd85456e22db47a2938a85085bf9899ffb1c9a415df9ca8eb97ad2b588b`. The preliminary branches, common budget and all 149 comparison rows passed. The geometric checker and direct secant calculation reproduced the original 141 replacements and 65,191 positive leaves at 0.38068316600012.

The [new calculation](https://github.com/Foundation-0/math0/tree/4b53d42b35128ee8666859c6c12f44403a685fad/teorth_c1b/lower) kept those coefficients. It used the [Fourier reduction](https://isitsolved.com/journal/2612.01406/a-lower-bound-of-0-380681-for-the-erdos-minimum-overlap) for complementary functions on $[-1,1]$ with $\int f=1$ and [Wright’s charged lift](https://github.com/d3lefts/d3lefts/tree/346324475893b9800ecf53270be2b237eca5156f/research/erdos-minimum-overlap/2026-12-14-lower). Both implementations bounded the lift on every comparison cell and charged it at 0.380685. The comparison used a common budget of $77/10^6$. All frequencies were finite. Rational Taylor remainders, accumulated rotation errors and interpolation errors covered the whole cells.

The replacement tree had SHA-256 `0e0911bf3080310eec9e711c280a2ee52ff439f9d75c0bdb33017456c9cdbda3`. Of 59,041 starting boxes, 144 changed row without subdivision and 19 accounted for 3,841 splits. The 62,882 leaves used 148 guard rows and the preliminary low row. All margins were strictly positive. There were zero uncovered pieces.

* The primary verifier checked containment, disjoint interiors and volume conservation. Its minimum margin multiplied by $10^{45}$ and rounded upward was 155538505690335547959311088239112.
* The independent verifier used signed corners to check the partition, packed integer sums of cosine samples, its own cubic remainder estimate and unexpanded secants. All 844 pivots of the 149 comparison matrices were positive under fraction-free elimination. Its minimum margin exceeded $13705525492193185785480121462778532/10^{45}$. The two rigorous interpolation allowances differed.

## Upper bound

The [starting data](https://github.com/d3lefts/d3lefts/tree/211239ad097ed1bfa2ee3556dffde23b696d262f/research/optimization-constants/2026-12-16/1b) were rebuilt from [Samar’s pinned witness](https://github.com/jsamar/erdos36-1b-ub-3506176/tree/bd57d00a276e3f29561bb8abfc0f79bd6da7a8b1), the split corrections and Wright’s 174 changes. The raw file matched SHA-256 `2a27c99792f4c5c5f230dc9797959133a0e9cc620ee79e974a923e2bc36bda2d`.

The [new construction](https://github.com/Foundation-0/math0/tree/4b53d42b35128ee8666859c6c12f44403a685fad/teorth_c1b/upper) changed 157,649 heights. The increments summed to zero. Both files had 7,012,352 integers in $[0,2^{53}]$ summing to 31580825854190752366592. The final raw file had SHA-256 `f91931a694ae53cdf4f02fc85144e3266afd0b4d189bc2cb4ac091035c2e8f9b`.

For $T(k)=\sum_i H_i(2^{53}-H_{i+k})$, omitting terms outside the grid, the denominator of the overlap is $284454791097971996801414710899993739264$. The shift in the integral with $g(t+x)$ is $x=2k/N$.

| Construction | Unique maximizing lag | Peak integer |
| --- | ---: | ---: |
| Starting | 1116174 | 108335997260103009388467743579042406793 |
| New | −726642 | 108335997260102918662185122852675529149 |

Carry-free GMP multiplication and an independent five-prime NTT with Chinese remainder reconstruction agreed on both maxima and both runner-up values. Each scanned all 14,024,703 interior shifts and summed the maximizing terms again. A separate Python integer sum also reproduced the new peak. The overlap is affine between grid shifts. Floating-point linearisation and FFTs guided the search only.

## Reproducibility

The [source commit](https://github.com/Foundation-0/math0/tree/4b53d42b35128ee8666859c6c12f44403a685fad/teorth_c1b) includes both sets of replay commands. Each program produced identical standard output across `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`. For the first lower run the programs read the same target from standard input while the cover was being finalised. The other runs passed it as an argument.

| Program | SHA-256 of standard output in all three modes |
| --- | --- |
| `lower/check.py` | `a67bcb84b633527c5ffaad3b7cdb4c48775c4a657327508560b42db75b7d8d2b` |
| `lower/oracle.py` | `6605cf687076c4a557bbe7b7b1781391ec27a5ec28f69f53179a9d32c2c4db4f` |
| `upper/verify.py` | `d97144f58dc90cc690d67821fc8275919c39c42d158d9f2dd977fb4248db6034` |

All 40 negative controls were rejected in each mode. The lower 20 included missing and duplicate boxes, invalid secants, Taylor errors and singular or indefinite comparisons. The upper 20 covered the changes, peak claims, file length, range and mass. The shipped checks used no floating-point assumptions or bare assertions. No bytecode caches were present.

## Submission

At 08:14 UTC on 18 December 2026, the search for open PRs mentioning 1b returned none. The changed files of all 105 open PRs showed no edits to the constant page. GitHub reported the [fork commit](https://github.com/ahrazzle/optimizationproblems/commit/147485db277941bffc788863dc6d13c3fc12bb57) one commit ahead of main and none behind. Its local merge tree equalled the branch tree. The [patch](diff.patch) changed only the 1b README row, the constant page and the top of the progress list. The page checker gave zero errors and the same pre-existing 13a warning and three unrelated notes as main. All 64 tests passed with SymPy installed. The prose audit flagged zero rows.

[Foundation-0/math0 PR 178](https://github.com/Foundation-0/math0/pull/178) contained only files under `teorth_c1b/`. No PR was opened on teorth/optimizationproblems. OpenAI Codex assisted with the research, checks and writing. These were automated replays by separate implementations. The [upstream policy](https://github.com/teorth/optimizationproblems/blob/965c866653906f1a4bf5373ff30e21528bca0b3c/CONTRIBUTING.md#ai-use-policy) requires the human contributor to review and verify the claims and references before submitting the [proposed text](body.md).
