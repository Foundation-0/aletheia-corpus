# Round 4 B · Independent audit and final handoff

**PASS for Track 1B.** The exact ten-row theorem at every width, universal lower bound and residue obstruction satisfy the requested alternative. The commit also proves sharpness at twelve rows for every width at least 12 and at fourteen rows for widths 14 through 16 and every width from 18 onward. All results apply to every target size at least two. Width 17 at fourteen rows is excluded. This audit makes no claim of general attainment, publication priority or a world record.

## Local disposition

- Repository `Foundation-0/math0`, staging directory `scratch/pr_stage/pr_math0_pp4_opus_astra_extremal`.
- Branch `feat/pp4-extremal-ramsey-multiplicity`, base `b56aa33e5e28923e05b657d18fb3a74ed3ab3abb`, amended commit `7e9ef369610ddd38fbf349c55b5936ae073904c2`. Author and committer are both Ahraz Arifuddin <ahraz.arifuddin@gmail.com>.
- Four tracked files under `studies/even-row-bipartite-ramsey-multiplicity/`. No push, PR or external submission. The adjacent `PR_BODY.md` is a draft. Track 1B requires no optimization draft.
- `SUMMARY.md`, `COMBO_SCORECARD.json` and `HEADLINER_ENTRY.json` agree on the final revision. The launcher recorded a timeout in Round 3 after its report and initial commit existed. All four handoffs are present. The audit below uses new builds.

## What the kernel proves

A grid is a list of columns, each a function from natural row indices to Booleans. Only the first $2k$ rows are read. `P` enumerates pairs of positions, including distinct positions holding equal entries. `L` appends the two colour lists. `copies k t` sums the Pascal-recursive binomial $B(x,t+2)$ on their loads. Throughout this report $t$ is the mathematical target size, hence $t\ge2$. The two-vertex side is on the rows. See `r4/final/statements.log` for the actual types and definitions.

Write $K=k(k-1)$, $N=2k(2k-1)$, $P=4k-2$, and $nK=Nq+s$ with $0\le s<N$. The lower bound $L$ begins with $N\binom qt+s\binom q{t-1}$. Add a term only for $n=Pu+4j+1$ with $1\le j\le k-2$. Put $m=(k-1)u+j$. The term is

$$
\big(k\min(j,k-1-j)+[k,j\text{ both odd}]\big)\binom{m-1}{t-2}.
$$

- `plainBound` gives the ordinary bound. `residueBound` proves the displayed correction explicitly for all interior residues, with $d=k-1$. The proof computes $nK-Nm=k(k-1-2j)$. Thus $m=q$ for $2j\le k-1$ and $m=q+1$ otherwise. The indicator is identical to testing odd $k,m$. A nonzero coefficient can multiply a zero binomial.
- `oddBound` handles arbitrary majorities. At equality without the extra two, every column is balanced, the majority split is equal, and every crossing load is $m$. For odd $k,m$ the crossing red total $mk^2$ is odd but each column contributes an even $u(k-u)$. The unincremented inequality has even sides. This settles both halves of the residue range.
- `formulaBound` uses anchor $a=q-1$ with truncated subtraction when $n$ is odd and $s<K$, and $a=q$ otherwise. Its hinge excess is zero for even widths and $\max(0,((n+1)K+2[k,a+1\text{ odd}]-N(a+1))/2)$ for odd widths. The formula is $N\binom at+(nK-Na)\binom a{t-1}+e\binom a{t-2}$. The README derives the residue form, including endpoints. For $k=1$ all loads in the target are zero. For $k\ge2$ and $n$ odd the case $q=0,s<K$ is impossible. No upper bound on $t$ enters the theorems.
- `iffProfile` and `all_iff_rectangles` need a positive anchor for the converse. `optimal_of_sharp` uses a sharp witness to turn equality into minimization. Each of the three `optimal_iff` theorems checks positivity in its own range. The stronger converse is not asserted at short ten-row widths.
- `transposeBound` is a general rectangle bound for arbitrary width and slope. `boundaryGap` gives a minimum gap at $n=2k-1$ of $h(h-1)$ for $k=2h$ and $h^2-(h\bmod2)$ for $k=2h+1$. `boundaryObstruction` proves strictness for every $k\ge4$. This rules out a uniform onset below $2k$ without assuming sharpness at $2k$.
- `period` and `extendLaw` prove the general block propagation rule, including the $q=0$ issue. They require a suitable block for the construction. There is no assumption that one exists for every $k$.
- `Ten.exactTenAll` covers all widths, including zero. The rectangle sequence through width nine is 0, 0, 0, 4, 8, 20, 30, 54, 72, 104. All higher minima there vanish except $M_{10}(9,3)=12$, forced by `nextBound`. At $n\ge10$ the answer is $L$. `Twelve.exactTwelve` gives $L$ at $n\ge12$. `Fourteen.exactFourteen` gives $L$ at $n\ge14$ with $n\ne17$. The witnesses depend on width alone. The three long-width laws now invoke `formulaBound` directly.

## Independent catches and repairs

1. I read the three handoffs, the original four-file study at `4098a4b` and the draft. I rebuilt the 53-theorem baseline with warnings as errors, checked its 53 axiom lists, replayed the kernel and ran the original verifier three times. The original stdout digest was `eb1734b0572b7d3608103faef88d29c0d04aec0cff0df41f6ca3b8845e5a6156`. The original block perturbation exchanged two bits. The final verifier checks a genuine one-bit flip and a separate weight-preserving swap.
2. The unfinished fourteen-row code contained a false finite lemma. At residue 1 it required $79\le1+52$. A 26-column block plus mask 127 works at 27. The old lists also skipped a valid width-38 result. Widths 46 and 52 already followed from 20 and 26 by block addition. The original 11,873 numerical cases passed independently. The limitation of the initial Lean attempt was more than elaboration cost.
3. I let the pair loads vary within their admissible ranges under row permutations. This supplied seeds at 14, 15, 16, 21, 22 and 23. A bit-mask row-intersection search supplied 18 and 19. Permuting the rows of the width-18 seed and adjoining the width-21 seed gave 39. The resulting 39-column grid has 22 loads of 8, 138 of 9 and 22 of 10, so its rectangle minimum is 6,574. The new seeds and recovered data reduce the proposed all-larger-width threshold from 54 to 18. For residue 17 we retain the width-43 seed. Induction subtracts 26 only outside the seed cases. No failure of a restricted search is used as a lower bound.
4. The solver scripts in `r4/` are discovery aids. The committed file checks every mask using `decide +kernel`. It needs neither a solver nor data files. I removed the separate arithmetic case analyses for the individual row counts by proving the shift once in general. This also eliminates a possible mismatch between the scalar lower bound and the exact theorems.
5. I removed the unsupported threshold and literature-priority claims from the draft. The earlier polynomial eventual-construction argument remains outside the public study. Its signed-design and cancellation tests succeeded again. They supply no additional Lean theorem.

## Reproduction receipts

Everything below was built under `r4/` outside the git repository. `r4/final/` started without any compiled module and used its own directory as `LEAN_PATH`. Lean 4.36.0 reported commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.

| Check | Result | Evidence under `r4/` |
| --- | --- | --- |
| `lean -j3 -DwarningAsError=true -o EvenRowBipartiteRamsey.olean EvenRowBipartiteRamsey.lean` | Exit 0, 66 s, zero warnings | `final/receipt`, `final/build.log` |
| All `#print axioms` | 68/68 clean | `final/Audit.lean`, `final/axioms.log` |
| `leanchecker -v EvenRowBipartiteRamsey` | Exit 0, 65 s | `final/replay.log`, `final/receipt` |
| `leanchecker --fresh -v EvenRowBipartiteRamsey` | Exit 0, 117 s | `final/fresh.log`, `final/receipt` |
| `python3 -I -B`, `-I -O -B`, `-I -B -W error` | Each exit 0, empty stderr, identical 206-byte stdout | `final/audit.log`, `final/verify-*.stdout` |
| AST and source review | Zero floating or complex literals, float calls, true divisions and bare assertions. Only `import Init`, no custom axioms, proof holes or native decision procedure | `audit.py` |
| Publication scan | Clean four-file study, PR body and commit message. No private paths, internal run identifiers, model, CLI or vendor labels, attribution trailers or compiled artifacts in the repository | `hygiene.py`, `hygiene.log` |

Among the 68 public theorems, 10 depend only on `propext`, 21 on `propext` and `Quot.sound`, and 37 on those two plus `Classical.choice`. Names were collected from source namespaces, independently of the manifest. The manifest list matches the outputs in order.

The verifier processed 54,264 pair cases, 230,242 comparisons of hinge inversion, anchor and residue forms for $k=1,\ldots,66$, 497 boundary gaps and 22,940 constructed triples. It tests each long seed with zero through four blocks and all short seeds. The controls include both mirrors and the odd middle coefficient. These tests supplement the unbounded kernel results.

`r4/independent.py` imports no study code. Its 91,350 comparisons include all widths below 1,200 and large representatives near $10^{18}$ for $k=3,\ldots,7$. Direct scalar load counts across six periods gave 7,074, 10,494 and 14,567 checks at 10, 12 and 14 rows respectively. Literal subset enumeration recounted the ten short grids. `independent.log` records the result.

The prior checks in `prior.log`, `design.log` and `exhaustive.log` include 5,976 ten-row and 924 twelve-row cases, 5,305 graph targets, the prime blocks through 139, lattice index one for $k=2,\ldots,7$, 326,215 small column multisets and signed constructions through $k=20$. I reused the saved data and did not rerun the old search sweeps.

## Source checks

The [six-row PR](https://github.com/Foundation-0/math0/pull/250) already uses crossing parity, and the [eight-row PR](https://github.com/Foundation-0/math0/pull/264) gives two correction classes. I checked their stated formulas and counting convention. The contribution here generalizes that obstruction and adds the exact ranges above. [Alm and Miller, Table 2](https://arxiv.org/pdf/2611.19635#page=4) covers dimensions 3 through 8. It cannot establish priority for the larger widths or row counts. The [optimization index](https://github.com/teorth/optimizationproblems) listed the Ramsey multiplicity entries through 89d at this check. No comparison with an 89e record is claimed.

## SHA-256

| Item | Digest |
| --- | --- |
| Lean | `93b091a28836e8979233cd0f7bb6c61bbf7b038c0857e365590f75895fbaba2d` |
| Python | `72d27d9e9a69f08395f2b2457b886eba4172e7d712181b091291e409acbe047a` |
| Python stdout in each mode | `2bb3c62f419a33a3d0c8c246b05f16ac8fbed11340adc385e53ac319259cae82` |
| Axiom log | `a1a08cd42efb7c590b440e50bb8879901c081e355fe69d97fce17101ce55e22e` |
| README | `7fd0815dd02b94bc11a21d22622219bd7982480beea28d02746030a044d08bbd` |
| Manifest | `08e340ecdfcb90b03cc391178ed37b2657c0c8879113c491e2c95b83c9dc33f0` |
| PR body | `9b728382670923150014186d6f4671dd1b128c3066dd543bfa483b2dc494b2af` |

## Independent perturbation check

I copied the verifier and its input outside Git and changed one mask in each of four separate experiments. Each swap preserved the number of red rows. With Python optimization enabled, the verifier rejected all four copies, at widths 10 and 9 for the ten-row tables, 17 for twelve rows, and 43 for fourteen rows. See `r4/mutations.log`. No altered input was used for the hash or proof receipts.

## Final consistency check

I extracted the README command block and ran it from the study directory in a second empty build directory under `r4/reproduction/`. The complete run exited 0. It produced a byte-identical module (SHA-256 `8fe066f01606e30d3e530b12c7bca5223ded4a9cc191e6c762bf00cf4b3f12ca`), the same 68 theorem queries and the same three Python outputs. Both replays passed again. See `r4/reproduction.log`. The final worktree is clean. The four committed blobs, summary, scorecard, manifest, headliner entry, and PR draft hashes agree with the records above.
