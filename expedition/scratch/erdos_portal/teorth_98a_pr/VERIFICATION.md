# 98a verification

The proposed strict lower bound is **1.56811607689366**. The upper bound remains 2 and the unstarred lower bound remains 1.56400215. All replays reported here are automated checks from the submitter’s side. Human review is pending.

| Comparison | Lower bound or mass |
| --- | --- |
| [Upstream main](https://github.com/teorth/optimizationproblems/blob/965c866653906f1a4bf5373ff30e21528bca0b3c/constants/98a.md) | 1.56400215 (1.5681120125276\*) |
| [#1074](https://github.com/teorth/optimizationproblems/pull/1074) | $>1.5681135342728$ |
| [#1116](https://github.com/teorth/optimizationproblems/pull/1116) | $1284600327457781631104340656853/819200000000000000000000000000$ |
| [#1119](https://github.com/teorth/optimizationproblems/pull/1119) | $1284600334185212250076625813103/819200000000000000000000000000$ |
| [New certificate](https://github.com/Foundation-0/math0/tree/46ddfa8134799151ed3e362c7733efcd3458a4e8/teorth_c98a) | $160575086273911499361104291091/102400000000000000000000000000$ |

The new mass starts $1.5681160768936669859482840926855\ldots$. The **exact gain over #1119** is $4556877820733596269/10485760000000000000000000$, approximately $4.345777340634915\times10^{-7}$. The mass exceeds the displayed strict decimal by $715361104291091/102400000000000000000000000000$.

## Replaying the inputs

The first check was `gh pr list --repo teorth/optimizationproblems --state open --search "98a"`. A file-level check of open PRs gave the same three results. The prepublication check at 2026-12-18 07:56:53 UTC found the same leader. Main was `965c866653906f1a4bf5373ff30e21528bca0b3c`.

| Input | Replay detail |
| --- | --- |
| [Prellberg archive](https://raw.githubusercontent.com/ThomasPrellberg/no-three-in-line-wavefront-certificate/f5f2d29f87bae765af7a29034f4604774667ece4/Sweep98a.zip) | PR head `d2dcd45475f344302de42602f4b5b7c65397316a`. SHA-256 `55d196ba2f00bd1d8a468ca96c8c81db3ef122261b77b6c74aaca68a3e02e300`. |
| [Wright archive](https://github.com/d3lefts/d3lefts/blob/7573062e87a1ffc93d0eda4b496ea5ffb09b6691/research/optimization-constants/2026-12-17/replays-j/98a.zip) | PR head `a5e2568e450220b4b568faf3e45cb05de4eb5958`. SHA-256 `f6bce99053efc38fdbb5fda4d4d328e1a33f5f9b16d13dbb9a31adb6a92aa85a`. |
| [Tiruviluamala inputs](https://github.com/theslyprofessor/no-three-in-line-c98a/tree/48557d072e1b41fdf676e5b7a3856cfcd0dcb4df) | Checked the table, support and verifier against the three digests in both archives. |
| New `certificate.json` | SHA-256 `ba50a5bc3d51fed33601afe316f8df31f4c95ca90c167b5b94d9376153f38a01`. |

Prellberg’s `checkstripe.py` reproduced 2,091 tested boxes and maximum coefficient $0.999999715415361392\ldots$ in group 52. Wright’s `replay.py` reproduced 2,103 tested boxes, including 499 subdivided parents. The 1,604 accepted boxes cover 2,780 with mirrors. The independent angular replay returned the same worst group 61 with coefficient at most $0.999999732786572795$.

| Zero-based group in #1119 | Local box $(i,j,d)$ | Slack, truncated |
| ---: | --- | ---: |
| 61 | (1,0,4) | 0.000000267213427205033 |
| 45 | (1,0,2) | 0.000000657766531557494 |
| 83 | (0,2,4) | 0.000000696523091777013 |
| 100 | (1,3,4) | 0.000000822354171567295 |
| 79 | (0,0,8) | 0.000001114311778842606 |

The base height sum is 1,445,165,795. The active row and column are 95 with sum 19,198,078, giving the global base load $9599039/4800000$. The local maximum on lines meeting the affected block is $7781257/4800000$. The base heights under the patch are 6065, 67247 and 219631 in units of $10^{-5}$. The largest integer excess was 172185 in group 80. The 18 smallest were 3 in groups 1, 5, 7, 8, 11, 12, 17, 19, 21, 24, 26, 33, 37, 38, 56, 69, 75 and 103.

## Reweighting and cover

Both scales are unchanged. With $\lambda=100000073/10^8$, the inherited exterior test accepts $s=100000000942659/10^{14}$ and excludes the next tick on that grid. Even a finer change of $9\cdot10^{-15}$ fails this test. The improvement comes from raising the mirror-weighted excess sum from 8,716,661 to 9,126,780. A numerical linearisation suggested the weights. An exact integer bisection on the last two coordinates added 204 units to group 105. The complete replays below check the resulting witness without relying on the search. An exact interpolation with downward integer rounding gives 2,048 increasing mass steps between the endpoint vectors.

The new cover keeps 903 old leaves, with 2,470 children and 1,336 grandchildren replacing the rest. The geometry and all orientation codes agree with #1119. The tight group 61 parent would give $1.000103009590661107\ldots$ at the new weights. Its four children give at most $0.999995677990520452$. These are bounds on the integral over whole boxes.

| Check | Result |
| --- | --- |
| Representative leaves for $d=2,4,8,16,32$ | 150, 668, 1,313, 1,610, 968 |
| Including mirrors | 287, 1,215, 2,180, 2,701, 1,740 |
| Exact coverage | 4,709 representative leaves, 8,123 with mirrors, $194\cdot32^2=198656$ elementary cells, zero missing or repeated |
| Heights | Minimum excess 1, maximum 209828. No negative residuals or future differences. |
| Clocks | 87 simultaneous pairs and 20 single squares. Checked every mirrored strip and all four vertices on singles. |
| Worst patch | Group 106, $(31,31,32)$, at most $0.999999987033970782$ |
| Worst exterior | At most $0.999999999999983919$ |
| Limiting line load | $31996820325949137006465614391/16000000000000000000000000000<1.999802$ |

Both implementations check the transposed boxes by symmetry. In a separate run the independent verifier also integrated every distinct mirror directly. For each pair the two squares were exchanged and every $(i,j,d)$ was replaced by $(j,i,d)$. The largest upper bounds over the 1,176 starting and 3,414 new mirror boxes were $0.999999732786572795$ and $0.999999310635678977$ respectively. All 499 internal nodes of the starting cover were also checked with the original resolution. The smallest rejected parent enclosure was $1.000001171255416377\ldots$.

## Hypotheses and exterior computation

The [proof](https://github.com/Foundation-0/math0/blob/46ddfa8134799151ed3e362c7733efcd3458a4e8/teorth_c98a/README.md) gives the density, omitted boundaries, total order, simultaneous transpose clocks, tie treatment and uniform polygonal reduction. [Gu, Sections 3 and 5](https://github.com/FireflySentinel/optimization-constants-llm-experiment/blob/c9a9682a9bdf9cbc73a839953d35ef35eee84a81/no-three-in-line/PROOF.md) give the earlier-pair reduction and convex vertex majorant. All sites have mass $O(1/n)$. The stated bounds leave room for $\varepsilon=10^{-15}$ after the uniform $O(1/n)$ line and $O(1)$ pair errors for sufficiently large $n$. [Prellberg’s Theorem 2](https://arxiv.org/pdf/2612.12629v1#page=2) then gives expected size $nM-o(n)$.

The two full Python checks use the same eleven exterior maxima as #1119, with rational Machin enclosures. The separate exterior audit checked all 18,432 base triangles for nonconstant affine clocks. The two tables have identical clocks. The minimum vertex time in the 299 modified cells is 1,901,028, above the cutoff of 1,900,000. The original six levels are inherited. Their individual maxima, visit counts and score digests match [Gu’s archived replay](https://github.com/FireflySentinel/optimization-constants-llm-experiment/blob/c9a9682a9bdf9cbc73a839953d35ef35eee84a81/no-three-in-line/replay96.log) and [Alswek123’s transcript](https://github.com/Alswek123/no-three-in-line-ordered-sweeps/blob/6f3ba42d80ff699ed89c235f805bc44698fad0d1/angular96.txt). This audit did not regenerate those 5,380,940 scores. The five [Kawane tail levels](https://doi.org/10.5281/zenodo.25248575) were regenerated here using the pinned C++ source with signed overflow traps. All 236,444 visits, 199,403 accepted triangles and five score digests agree, with zero unresolved triangles.

| $D$ | Bins | Accepted | Largest numerator | Digest |
| ---: | ---: | ---: | ---: | ---: |
| 16 | 2560 | 64430 | 8422049506752382 | 11653407482977102785 |
| 32 | 5120 | 84442 | 16844099228711172 | 7350633455011560625 |
| 64 | 10240 | 43902 | 33688197573709737 | 425210178429219713 |
| 128 | 16384 | 6333 | 53900938126127996 | 16184371889287015927 |
| 256 | 16384 | 296 | 53872652149808660 | 16831653121476801209 |

## Reproduction and controls

In the pinned certificate directory, run `python3 -I -B inputs.py` followed by `python3 -I -B check.py 6`, `python3 -I -B oracle.py 4`, `python3 -I -B exterior.py`, `python3 -I -B refine.py` and `python3 -I -B mutations.py`. To regenerate both historical sweeps, use `python3 -I -B exterior.py --regenerate all` with a C++20 compiler.

The independent implementation imports no code from the primary replay or the search. It tiles the patch with nonnegative pieces, projects the line profiles directly, and integrates on two slope half-lines with integer logarithm enclosures. The primary implementation uses signed corrections, four bounded slope charts and the pinned Tiruviluamala kernel. The checks use integers and rational numbers. Source inspection found zero floating-point operations in the verification core and zero bare assertions. No bytecode caches were created in the deliverables.

All 30 mutations were rejected, including an equal-area gap and overlap, a missing diagonal cover, a mismatched mirror clock, a reversed sweep, an unsplit parent, a four-unit mass-preserving transfer and an excessive common scale. Each script passed in three modes with byte-identical standard output under Python 3.14.8, using `-I -B`, `-I -O -B` and `-I -B -W error`.

| Program | SHA-256 of output |
| --- | --- |
| `check.py` | `74da84e7e69d526eb2bb9bd3c580a4858f335513a6d5a4b665081bb4f728ce11` |
| `oracle.py` | `279636e2c9d743ce9872451e8742dad027757d6add8af5f142934199ed065132` |
| `mutations.py` | `a249e865a67aade9eec843a1853e5c0334db9182828e6be2385a86dd53f58a1b` |
| `refine.py` | `fbb371b8813c700fd11e6c1be579af79d8247fdba3c19f7b1e48aa1e1ab7855d` |
| `exterior.py` | `56018b3d6ab6e58c7f1f97adf2bbb027f75f3c719783173c4a952e12f9ae3377` |
| `inputs.py` | `05eae25a080ed5172488bb570e19f449f4d19e21c77c4474438cdec0991b2cb4` |

## Submission status

- [Math0 PR](https://github.com/Foundation-0/math0/pull/177) at `46ddfa8134799151ed3e362c7733efcd3458a4e8` changes only `teorth_c98a/`.
- [Fork branch](https://github.com/ahrazzle/optimizationproblems/tree/98a-lower-bound-improvement) at `c8d272a38b2c0da303e3ddb06e40aec265c09d94` changes only `README.md`, `constants/98a.md` and `progress.md`. Applying [diff.patch](diff.patch) to main reproduces the commit tree exactly.
- `scripts/check_pages.py` gave identical output before and after. Zero errors, the existing 13a warning and the three existing notes on 104a, 106a and 36b.
- [Proposed upstream body](body.md) is for human review. No upstream PR was opened.
