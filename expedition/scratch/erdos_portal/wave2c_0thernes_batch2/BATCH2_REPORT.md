# Three independent checks for 0thernes

18 December 2026 · Batch 2 · SOP-23

## Upstream record

| Repository and PR | Upstream main before editing | Fork head | New checks | Mutants rejected |
|---|---|---|---:|---:|
| [erdos142-mrst-all-prime #1](https://github.com/0thernes/erdos142-mrst-all-prime/pull/1) | `bc1decf57c303804575d6f3299f13d32f3135555` | `9e5c6cf591f3f98bd232f6907daff8ddaed5285c` | 710 | 20 |
| [fuglede-spectral-tiling-frontier #1](https://github.com/0thernes/fuglede-spectral-tiling-frontier/pull/1) | `36078ecb4c2707ea04b0736091eb09300eaf5b74` | `eb7f6ad0243673ea92fa06f5709b779ecbbd5cf8` | 477 | 70 |
| [octonionica #1](https://github.com/0thernes/octonionica/pull/1) | `ca1c8d892a558f8e5d9386edf75f6e8098655285` | `1f514c3771ff2c6b0637c3d92fdb75089de6f426` | 2,727 | 21 |

The 3,914 checks count one verification pass, excluding repetitions, upstream suites, and mutations. MRST contributes 704 profiles plus five lower witnesses and one counterexample. Fuglede contributes 30 order reductions, 15 order products, 288 evaluations and 144 products in the full character calculation. The lattice test contributes 2,727 calls to its exact equality guard. The 111 mutations include local, out-of-tree tests. The PRs contain the verifiers and selected regressions.

I read the three local briefs including §4 of the convergence matrix and used the apros research register. I checked live main, all branches, `gh pr list --state open --limit 1000`, existing implementations, licenses, AGENTS, CONTRIBUTING and workflows before edits. Each repository had only main and zero open PRs. Each invited independent checks. MRST uses Apache-2.0. The others use Apache-2.0 for code and CC BY 4.0 for documentation. MRST runs verify.yml, Fuglede CI and release, octonionica CI, Pages, Palomar preflight and release. None of the workflow files changed. I repeated the main, branch and open-PR checks immediately before publication. Each PR uses a separate branch of the corresponding ahrazzle fork, one unsigned commit by Ahraz Arifuddin <shahid@askaconsult.com>. The three Batch 1 repositories were outside this run.

## MRST and the sharp starting prime for rigidity

The five previously external thresholds now have an in-repository exact Python replay. Earlier [Deldor14 certificates](https://github.com/Deldor14/open-math-agents/pull/1) and [the atlas](https://github.com/0thernes/erdos-142-atlas/tree/main/lab/prime_thresholds) retain independent evidentiary value. The atlas already had a finite threshold search. The new argument checks complete-class rigidity with the full budget of $p+1$ points on shorter intervals. Its LCM bounds retain the location of each surplus block. There is no DRAT input, solver dependency or assumed completeness of a supplied tree. The JSON holds witnesses and per-profile node counts. The script reconstructs the trees.

| Prime | Starting offset | Profiles | All branches closed by singleton enumeration and LCM | Search nodes | Without LCM | Threshold |
|---:|---:|---:|---:|---:|---:|---:|
| 11 | 2 | 66 | 29 | 36,978 | 47,744 | 113 |
| 13 | 0 | 78 | 26 | 86,354 | 124,730 | 159 |
| 17 | 0 | 136 | 114 | 101,619 | 516,567 | 275 |
| 19 | 0 | 171 | 77 | 83,917 | 943,383 | 345 |
| 23 | 0 | 253 | 253 | 0 | 2,556,312 | 509 |

### SOP-27 Why-Peel

**L0. Which statement got stronger?** Write $m=p(p-1)$. For every prime $p\ge13$ and $s=0,1,2,3$, every $p$-AP transversal of $[1,m+s]$ with at most $p+1$ points contains a complete class modulo $p$ in that interval. The new finite calculations for 13, 17, 19 and 23 combine with the upstream Lean result for $p\ge29$. At 11 the property holds at offsets 2 and 3. At offset 1, $\{10,15,26,37,44,48,59,67,70,81,92,103\}$ is a counterexample. This makes 13 the sharp uniform starting prime for the stated range of offsets. No priority claim or fixed-length asymptotic result follows.

**L1. Why do the shorter intervals suffice?** Restrict a putative transversal to each translated window of the checked length. Two different absolute residue classes in two windows cost at least $2(p-1)>p+1$ sites. The windows cover the interval, so their full classes agree and give a full class throughout. At $s=3$, a class of size $p$ covers one of the three step-$p$ progressions, and a class of size $p-1$ covers none. Either alternative costs at least $p+2$ hits. At $s=2$, the positive multiples of $p$ and the last two sites meet all progressions.

**L2. Why are two surplus blocks enough?** If every class has a hole, reserve one per class before padding to $p+1$ points. The remaining capacity is at least $m-p\ge p+1$. The first $p-1$ disjoint intervals of length $p$ each require a point. Every padded set therefore has exactly one unordered pair of surplus locations including repeats and the tail when present. Within a singleton run each new AP is checked as its last site enters. The remaining options cover bits for hits and for class holes. A requirement no future block can meet must be met now.

**L3. Why does the LCM test exclude a constant run?** Choose a nearest missing site of that residue on one side, in block $k$. Let $B$ be its block distance to the farther end of the run. For $1\le d\le B<p$, the progression starting there and directed toward the run remains in the intervening blocks since $(p-1)d\le pB$. Primality rules out every other site of that residue. Each $d$ must divide a positive distance to a hit off the class. There is one ordinary distance below $p$ in a full missing block, none in the tail, and a distance below $(|k-b|+1)p$ per surplus hit in an intervening block $b$, including $k$.

**L4. What makes the exclusion exact?** Assigning several steps to the same blocker forces their least common multiple to divide its distance. The checker tries each possible assignment with strict bounds. This uses divisibility directly, without assuming the coarse binomial lower bound is sharp. A surviving assignment only leaves a branch open. The search closes every case even with this cut disabled, using 4,188,736 nodes instead of 308,868. The off-class witness at 11 prevents extending the uniform prime range by one further prime.

Run `python3 -I -B scripts/intermediate_primes.py`, `python3 -B scripts/oracle_verify.py` and `sha256sum -c CHECKSUMS.sha256`. All five rows, the six upstream oracle groups and 52 checksums passed. Local controls also verified 17,303 divisor cases by direct enumeration, 28 AP sets by independent loop bounds, 21 single-edge omissions and four positive counterexamples. Twenty implementation mutations failed, including the non-strict LCM boundary against the small divisor control.

The cached project pins Lean 4.35.0 with an empty dependency list. A 59-second build reached SmallPrimesCert5 and timed out before SmallPrimesCert7 completed. VerifyAxioms then lacked Solution.olean, and the optional six-kernel wrapper invokes a Windows-only lake.exe path. The fallback was the requested exact Python route. No Lean declaration, comparator target, paper or registry claim changed. The five cases are outside the local Lean proof.

## Fuglede at order 144

The quickstart prints values stored in the atlas, while the previous test independently recomputed the intended values. Corrupting any of the two prime-power lists, two masses or three nonzero violations passed the old calculation and failed the new one. The change adds three pytest cases to the existing suite and updates the file index and affected checksums.

The transfer uses the reflection and trace substitution from [continuum #83](https://github.com/Foundation-0/continuum/pull/83) at `964c1d8a` and [#85](https://github.com/Foundation-0/continuum/pull/85) at `df96ae66`, and simultaneous character separation from [math0 #158](https://github.com/Foundation-0/math0/pull/158) at `eac854e1`. For a cyclically reciprocal mask $P$ and $z^{144}=1$, write $2P(z)=P(z)+P(z^{-1})$ in $t=z+z^{-1}$. The recurrence $C_{j+1}=tC_j-C_{j-1}$ starts at $2,t$. For a divisor $d>2$, take $r=3,4,6$ according as $d$ is a power of three, a power of two or mixed. Then $z^{d/r}(C_{d/r}(t)-s_r)=\Phi_d(z)$ with $s_r=-1,0,1$ respectively. The two real orders use $t=2,-2$. The resulting residues agree with every Ramanujan sum for $10f$ and $24g$.

The intersection of the two character kernels singles out the frequency of least positive index with that kernel, $144/d$. Distinguishing frequency from order is essential. The two products for $f$ give $12/5$ at order 36 and $6/5$ at 72. The two products for $g$ give 6 at order 6 and zero at 48. Local independent checks built full cyclotomic factors from $x^d-1$ and separately reduced every character evaluation modulo $x^{48}-x^{24}+1$. No change to the lower-modulus search or claim of minimality.

`pytest -v tests/test_fuglede_frontier_suite.py` went from 14 to 17 passed with one unchanged skip for Windows-only Eshkol. Linux C11/ASM ran with temporary Windows ABI declarations, 180,003 comparisons and 8/8 witnesses. Sanitized C++23, the demo, axiom sync, static syntax check and TeX/BibTeX passed. Offline Rust test had zero cases and clippy reported 23 existing warnings. PowerShell audit remained 73 pass, one partial A19, no failures. The baseline had 18 root-manifest discrepancies attributable to line endings. Updating the two changed entries left 17 unrelated differences. The functional witness passed the normal Lean checker and its nine relevant axiom reports. The optional fresh witness replay timed out at 150 seconds. The full 4.35.0 atlas completed 33 jobs, including all eight tile and four non-tile modules. After a bounded-concurrency build, the unchanged `lake --wfail build` command passed again. Fresh axiom output covered 40 declarations and matched all nine relevant declarations. Twelve unrelated tile and Hajós entries dropped Classical.choice relative to the stored log. The Windows-specific six-kernel runner was unavailable locally. Its stored report passed the repository test.

## Octonionica and the three coordinate sections

The new test exports the actual Golay generators, doubled roots, $E_4$ and $\tau$ from the Lean specification into a standard-library counter. It runs under `just verify` and `just reproduce`. I used [incentre-lattices #106](https://github.com/Foundation-0/incentre-lattices/pull/106) at `3675c281` and [siliquant](https://github.com/Moissanite-Labs/siliquant/tree/016bb3bc4645019b4ada8e19ed3ce3a0ec8b88ef) for the endpoint, support and spectral comparisons.

**L0.** The checks give 240, 4,320 and 196,560 minimal vectors. The Leech coefficient at degree 60 is 3,441,709,144,229,461,822,080. This is a finite comparison of coefficients and a check of one fold endpoint.

**L1.** For the Sylvester matrix $H$, $H^2=8I$, hence $(4I-H)(4I+H)=8I$. Reducing $(4I-H)x$ modulo eight labels the period cosets exactly. Each of the 16 centres $\pm2e_i$ has 16 root contacts to each other centre and none to its own translates. The matrix $X$ of the 240 doubled roots satisfies $X^TX=240I_8$, so $XX^T$ has nonzero eigenvalue 240 with multiplicity eight. The transformed support histogram has 16 roots of size one and 224 of size four.

**L2.** Each of the 759 octads splits the code into two shortened sections. On the octad just zero and the all-ones word survive. On the complement there are 30 balanced words, zero and the all-ones word. Four independent generators modulo the all-ones word have balanced nontrivial combinations. Binary character orthogonality then forces all 16 columns once each, the RM(1,4) description of the Barnes–Wall section.

**L3.** Given common parity $a$ and Golay bit $c$, a coordinate lies in $a+2c$ modulo four. The count tracks squared norm and coordinate sum modulo eight, grouping words by weight. Zero coordinates force even parity for the sections. The octad at norm $32n$ agrees with $E_4$ and the full lattice at $16n$ agrees with $E_4^3-720\Delta$ through $n=60$. This tests all stored tau values without importing external code or training data.

`(cd lean && lake build OctonionicaProofs.Spec)` then `python3 -I -B -O -W error test/lattice_shells.py` reproduces the check. The full warning-free build completed 18 jobs. The axiom output matched byte for byte, all four negative kernel tests passed, and the library and Palomar solution passed fresh replay, including paranoid replay of the solution. I stopped the two optional six-kernel wrappers on time grounds during export checks. The interrupted child processes produced rejection lines in their wrapper logs. Direct paranoid replay of the identical 114,908,396-byte comparator export (SHA-256 `053b1051fc3e4ca06bda6fab79b7eef57005e737df541315e5d83a742f35b297`) then completed successfully. The full six-kernel runs remain incomplete locally. The original lean/ tree is unchanged. The upstream [six-kernel job](https://github.com/0thernes/octonionica/actions/runs/49229931191/job/151451222526) is separate evidence.

Rust check, strict clippy, eight release tests, audit and 512 fuzz trials passed. Node with Rust parity passed the 12 core tests, 2,400 properties, 12 mutations, golden snapshot and eight server tests. Examples, stats, benchmarks, Pages, exact Python, manifest regeneration, checksums, integrity, both timestamps, 35 citations and PDF build passed. The optional branch audit reported 79/80 solely because the fork uses a feature branch.

## Reproducibility and cleanup

Three cycles each ran `-I -B`, `-I -O -B`, `-I -B -W error` and `-I -O -B -W error`. The new exact checks produced byte-identical output per repository. Fuglede used a local pytest harness to invoke the new checks and the independent reductions. The count of floats and bare assertions covers the additions. Existing upstream code, historical datasets and generated timing logs were outside that count.

| Verification output | SHA-256 |
|---|---|
| MRST replay | `0c12796635c24f3be057275cb7ecb7c838f992c4ed43de60e09ec8475997f6bb` |
| MRST mutation and control run | `24bd2d4a0013e5fbd74e203e1d3f59927957f1fcc9907fc8b801c41892cc7f53` |
| Fuglede 53 input changes and order checks | `8ef2c608ee04597a81cc0661d3c050cb7bfaf28b4ccfcc81ccad39faae70c24d` |
| Fuglede 17 code changes | `a714dab322423e3a9ea06683fed0926e5806a2bc7efb05f8865d373f5d5d1273` |
| Fuglede character checks | `dcb0e0108b52936ab3cc1891b72c080fc1bbaf82b017a1114532b72ce457675c` |
| Octonionica replay, 12 code and 9 input changes tested separately | `b92846f8381394378cc34b78710b276a927a96171a6547d00112cf7fac33fbb4` |

Public additions, paths, branch names, commit subjects, PR titles and bodies passed the supplied denylist, secret-pattern grep and Gitleaks. GitHub readback confirmed fork, head, author, contents and PR state. No GPU, weights, Mathlib download or Python bytecode in the clones. Python shutil.rmtree removed the three verified clones. A second glob returned zero paths.
