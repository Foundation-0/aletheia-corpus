# Portfolio mathematics and independent verification · 16 December 2026

The strongest local results are the **exact last gap exception**, the infinite family **\(\mu(\{1,3,4,7t\})=2t/(7t+1)\)** and a **sharp singular-value inequality for the second permanental compound**. A directed example rules out the same quantitative Perron bound. The weighted Saxton–Yu theorem also gives a capacity version with deletion resilience and sharp mixed-grid examples.

[Mathematical statements and full arguments](SHARE_WITH_1337_PORTFOLIO_UNLOCKS.md) · [Verifier](verify_1337_portfolio_unlocks.py) · [Finite certificate](PORTFOLIO_1337_UNLOCKS_CERT.json) · [Operator inventory](PORTFOLIO.tsv). The separate [internal analysis](ALETHEIA_PROCESS_LESSONS_FROM_1337.md) contains the method autopsy, commit chronology, adjacent-source comparisons, publication conventions and Aletheia recommendations. Only the mathematical note is intended for discussion with 1337isnot1337. No submission or public message was made.

## K-11 inventory and scope

The unit of account is a unique linked result directory in the root ranked tables. A row can resolve multiple questions, cite earlier work, depend on an explicit hypothesis or have a limited formal endpoint. The [catalogue](https://github.com/1337isnot1337/solved-conjectures/blob/dadaaae8c4a91f953740c790566281c5850c27d4/CONTENTS.md) includes supplements and open problems. **343** is the publication count by this definition. It does not certify 343 original or independently validated solutions.

|Surface|Directories|Ranked|Interpretation|
|---|---:|---:|---|
|[main](https://github.com/1337isnot1337/solved-conjectures/tree/dadaaae8c4a91f953740c790566281c5850c27d4/results)|560|343|217 outside the current ranking. Reported badges are 89 full, 26 partial, 8 partial plus computer assistance and 220 without shared formal verification.|
|[research](https://github.com/1337isnot1337/solved-conjectures/tree/31b04f4f4be3e6b5796200fa24d802bc22fbe113/results)|96|76|All ranks already on main. Only `erdos-moser` adds a directory. The separate research campaigns are outside the ranked census.|
|13 review branches and 24 open PRs combined with both tips|569|352|901 distinct directory trees. Two proposed new ranks and seven inherited older ranks account for the difference.|
|Merged and closed history|599 historical path labels including the 569 above|—|30 additional path names touched by history, retained in [HISTORY](HISTORY.tsv). Moves, abandoned work and prior versions carry no automatic solve credit.|

[Refs](REFS.tsv) record 1,470 refs, including 15 heads, 6 tags, 1,398 pull heads, 23 pull merge refs and 28 auxiliary refs. All 1,398 head SHAs matched the paginated API list. [PULLS](PULLS.tsv) includes 1,114 merged, 260 closed unmerged, 15 open against main and 9 against research. The 13 review heads coincide with open PR tips. The second heads and open-PR queries agreed with the first snapshot. [Commit subjects 1](COMMITS_1.tsv), [2](COMMITS_2.tsv) and [3](COMMITS_3.tsv) record all 17,131 distinct reachable commits and branch reachability. [HISTORY](HISTORY.tsv) joins on twelve-digit prefixes and tracks Git path history under `results/`. Earlier top-level paths before `56b5895f5` require the commit index.

### Reading the evidence

- [RANKS](RANKS.tsv) identifies every exact linked title, first badge, numeric placement and all memberships by ref. [SURFACES](SURFACES.tsv) gives each tip, base, counts and differences. [VERSIONS](VERSIONS.tsv) maps every distinct results subtree to its surfaces. [CHANGES](CHANGES.tsv) uses three-dot diffs, so inherited differences do not masquerade as proposals.
- [PORTFOLIO](PORTFOLIO.tsv) assigns a primary reduction to each of the 569 packages. The stage descriptions are concise interpretations of arguments. They are neither claims of uniqueness nor a proof validity score. Primary rows prefer main and then research. A PR's additional theorem is listed separately below. [ARGUMENTS](ARGUMENTS.tsv) gives 3,854 document occurrences across tree versions with section anchors. [EVIDENCE](EVIDENCE.tsv) includes file counts, theorem and diagnostic line locations. Its two scores are weighted textual cues for finding passages, separate from the curated reduction. [SCRIPT_INDEX](SCRIPT_INDEX.tsv) gives 2,781 script occurrences and function anchors. Tree hashes disambiguate revisions.
- The static pass traversed 6,127 unique blobs under results, including 4,150 Markdown and 1,210 Python blobs. Binary and data files were inventoried by object, with text extraction on proof and source formats. [Lean 1](LEAN_1.tsv), [2](LEAN_2.tsv) and [3](LEAN_3.tsv) index 8,933 distinct source blobs across the repository tips, with line-pattern declaration counts and examples. [PR_SOURCE](PR_SOURCE.tsv) indexes 2,316 changed source or proof files present at open tips. The inventory is exhaustive at ref and package level. Close reading concentrated on the six families below, supporting examples and deltas. Whole-corpus text extraction and section review do not amount to independently checking every line, binary, citation or upstream computation. There was no compilation or execution of upstream programs.
- Of 343 main-ranked entries, 293 have script files under their result directory. The one whose primary argument is itself `README.md` is `erdos-634-double-angle`, with a dissection and exact checker. Formal statuses are upstream claims. For instance `oravcova-sotak` retains the four spectrum inputs. The declarations in `lean/Conjectures/HaralambisTheorem.lean` and `DistanceGraphClassification.lean` expose different scopes, arbitrary positivity versus gap five and seven. [Upstream license](UPSTREAM_LICENSE.txt) covers the public source material including the numerical witness data.

### All open proposals

Exact tips, submission credits, target branches and filenames are in the linked tables. A proposal here has no additional publication credit.

|PR|Base|Mathematical content at the tip|
|---|---|---|
|2569|research|Triangular pair extension, seed heights \(T<p^{20}\) and bounded exclusions.|
|2567|main|Erdős–Nešetřil component sizes and colouring extensions.|
|2566|main|Proposed rank. farilyaz’s eight weights, 35 flippable pairs and at least 35 facets. Independent N0 below.|
|2565|main|Caccetta–Häggkvist deficient in-neighbourhood criterion and cyclic support descent.|
|2563|main|Erdős–Szekeres substitutions with arbitrary slopes and weighted obstructions.|
|2562|main|Berge–Fulkerson hardness for a prescribed pair.|
|2561|main|Erdős–Hajnal sparse reduction via iterated lifts.|
|2560|main|Property B, marked centres and repeated exact intersections.|
|2558|main|Rota, Hall repairs and completion of two prescribed rows.|
|2556|main|Erdős–Turán numeral grammar, reflected patterns and prefix complexity.|
|2555|main|Reed substitution, blockers and a cutoff at bounded quotient size.|
|2550|main|Lonely Runner subtraction closure and residue stability with bounded majority.|
|2534|main|Chvátal pairing extension with scaffold or spectral input.|
|2490|research|Majority tournament proof, retained as prior Wave 2 scope.|
|2411|research|Chu–Fujita prescribed-edge removable matching proposal.|
|2405|research|Triangular pairs, split prime factors and Pell orbits.|
|2378|main|Féray metadata only, `integrations/prove2me/inventory.json`.|
|1324|research|Erdős 1100, seven small maxima by strict divisor orders. Older tree also carries `erdos-straus`.|
|1311|research|Binary block plus two weights, restricted Fibonacci bound. Its domain differs from #2566.|
|1309|main|Bressoud–Goulden resource-limited formal check.|
|1237|research|Two distinct donors in coupled diamond networks, Tutte three-flow.|
|1236|research|Independent edge prescriptions in cyclic-width-eleven displays, Tutte five-flow.|
|1235|research|Counting integer cube pairs in prime-period ideals.|
|1105|main|Proposed rank. Atharvsinh Jadav’s even-order sign law and real-rooted slices. The tip’s interval arithmetic was not independently rerun.|

The seven inherited ranks on #1236 and #1237 are Alexandersson Fuss–Catalan, CUT family B, Han–Sabag–Kostina–Hassibi, Stern half-plane, tight six and seven speeds and Zhang deletion values. They are unrelated to the current flow submissions. All nine directories absent from main are listed by exact slug in `SURFACES.tsv`. The only research delta since the previous Wave 2 pin adds [uniform depth at shortest cycle](https://github.com/1337isnot1337/solved-conjectures/blob/31b04f4f4be3e6b5796200fa24d802bc22fbe113/research/kelly-ulam-colored-anchors/MIDDLE-LAYER-SHARP-UNIFORM-DEPTH.md). Credit that overlap upstream. The previous order, site and exact round refinements require separate comparison before any eventual joint submission. No repeat singleton claim for Černý, trifference, selectors, walks or majority colouring.

## Six mathematical peels

These six ranked entries expose a common exact scalar or matrix on each side of a proposed transfer. This selection favours checkable implications over topical similarity. N0 includes the published inputs, countertests and routine identities. N1 means a local extension relative to these pinned results with an argument in the companion note and independent finite evidence. Priority is unresolved. No N2 or formal certification is claimed.

|Source|L0 target → L1 inherited restriction|L2 question → L3 reduced object|L4 permissible change → L5 sharp limit|
|---|---|---|---|
|Haralambis, rank 10|Equality of upper density and circle clearance → three pair sums|Must all multipliers be scanned? Integrate signed empty-edge defects into one odd vector. In the unit-step chart the three intervals depend on two integers.|Eliminate the common real coordinate. A winding \(w\) costs at least \(w/(s+2)\) because its two endpoint errors total at most \(2E\).|
|Distance graphs, 314|Two gap tables → a fixed strip width|Must the small exceptional lists grow by hand? At fixed winding only the two parity neighbours of \((k-1)w/(s+2)\) compete.|Bound the competing winding by parity. Strict wins at the last exception disprove moving the cutoff earlier. A change of active term within a winding is a different event.|
|Nonmixed gaps, 204|Optimal density → one short and one long block|Can adding a remote difference preserve density? The two lift counts leave a strict loss on one branch.|A new forbidden multiple caps consecutive optimal blocks. The periodic \(7t+1\) witness saturates the bound in a four-distance family.|
|Malek, 215|Sum of permanents → compare with the reflected matrix|What disappears on summing? Degree two exposes all pairwise row and column inner products.|Separate their mean and variance. Permutations force the leading coefficient.|
|Compound Perron root, 10|Growth of the positive transfer → iterated traces|Is the constant-direction bound enough? Compress the ordered tensor square to unordered distinct pairs and use a symmetric dilation.|The perpendicular norm of the reflected tensor is small. The directed \(3\times3\) witness blocks the same sharp estimate for eigenvalues.|
|Saxton–Yu, 5|One surviving squarefree coefficient → unit capacities|What information survives repeated columns? Polarisation turns a bounded exponent into labelled slots.|Delete any slack-sized set, count surviving minors and evaluate the footprint. The signed two-row example fails exactly one slot below the support condition.|

### U-1 to U-5 with exact outcomes

|Source|U-1 threshold|U-2 primal and dual|U-3 modes and constants|U-4 exceptional case|U-5 opposite test|
|---|---|---|---|---|---|
|Haralambis|Scan every gap 1–40, both parities and \(K,K+1\) where applicable.|Pair crossings versus three interval inequalities, with explicit inverse \(t=(1-x)/2\).|The continuous minimum at fixed \(w\) is \(w/(s+2)\).|At \((2,7)\) the single winding gives \(3/11\), the full answer \(3/10\).|Odd speeds give zero loss. Multiple admissible pair sums require the sumset guard.|
|Distance graphs|First allowed winding and the next, last exceptions tested through \(s=1001\).|Maximise the physical clearance, minimise \(F_w\).|Odd \(s\) splits modulo six, even \(s\) by parity of \(s/2\).|At 41 two constraints tie, at 50 the old prediction misses by \(1/2958\).|The missing higher winding and the equal lower-neighbour tie at \(k=14,s=7\) have different causes.|
|Nonmixed|Cut at \(r=m,m+1\), forbid \(tp\).|Block counts versus feasible potentials on the word graph.|Exact loss at least the smaller of \(h/[p(tp+1)]\) and \((hq-pc)/[p(tp+q)]\).|Two ratios tie at \(t=1\).|Adding 8 preserves \(2/7\), adding 7 gives \(1/4\).|
|Malek|Orders 3–7, scalar equality and nonuniform inputs.|All permanents summed versus the uniform Rayleigh quotient.|Mean excess scales by \(\ell^2\), variance by \(\ell^4\).|Smallest tested order has \(1/2-\ell^4/(1-1/n-\ell)=1/8\).|Gram-isotropic positives saturate the leading term. Nonconstant sums give a strict improvement.|
|Perron|Diagonal, permutation and directed inputs.|Schur upper bound versus integer power-vector bounds.|Constant tensor and its orthogonal complement.|\(13/16-79/112=3/28<1/8\).|Symmetric matrices recover the eigenvalue result. Qualitative monotonicity for directed matrices is undecided here.|
|Saxton–Yu|Unit and mixed capacities, excess and one-slot deficit.|Leibniz coefficient versus mixed finite differences.|The exponent factorial relates grid and multilinear coefficients.|The signed \(2\times2\) permanent vanishes. Factorials may vanish in positive characteristic.|Private points give equality on a ternary coordinate and \(2k+1\) Boolean ones.|

### Exact transfers and scope

- **Haralambis × distance graphs · EXACT_ISOMORPHISM at the objective level, N1.** The inverse interval construction gives exactly the clearance, with no claim that individual avoiding sets are rotations. For \(s=2m\) the last strict exception is \(\max(0,m(m-(m\bmod 2))-2)\). For \(s=6a+1\ge7\) it is \(s(a-1)+2\). For \(6a+3,6a+5\) with \(a\ge1\) it is \(sa-2\). For \(1,3,5\) none. The general minimisation and signs are proved in the note. The two published tables are N0.
- **Nonmixed × Haralambis · EXACT_ISOMORPHISM of the block-count recurrence, N1.** Take an equality step of length at most \(M\), or a strict step \((q,c)\). The reset bound is \((tM\delta+c)/(tM+q)\). For a primitive triple forbid the entire \(t\)-fold sumset of the pair sums integral at density \(\delta\). A single forbidden sum suffices when there is only one admissible length. Example upper bound \(71/165\) on \(\{1,50,57,58\}\). For \(\{1,3,4,7t\}\) the two counts give equality \(2t/(7t+1)\). The recurrence applies to the two systems by the same run-count map. No equivalence of packing spaces is required.
- **Malek × compound Perron · EXACT_ISOMORPHISM of the scalar functional, N1.** For \(N=\binom n2\), the uniform Rayleigh quotient is \(\sigma_2(A)/N\). With \(\ell=1/(n-1)\), the sharp universal norm gain is at least \((1-\ell^2)\|A-J\|_F^2/(2N)\), with the explicit positive variance correction in the note. The symmetric Perron consequence follows. The directed analogue with that constant is **STRUCTURAL_ANALOGUE_WITH_OBSTRUCTION**, N0 as a proposed transfer and N1 as the explicit quantitative counterwitness.
- **Saxton–Yu × compound projection · EXACT_ISOMORPHISM of labelled coefficients, N1.** A surviving slot set is exactly a nonzero permanent of the repeated-row and repeated-column matrix. For \(B\) slots, \(D\) rows and support slack \(c\), at least \(\max(c+1,\lceil\binom Bc/\binom{B-D}c\rceil)\) labelled sets survive. Combine with the standard grid footprint for a lower bound on missed points. Essential covers using all coordinates need \(\lceil B/2\rceil+1\) planes, attained on \(3\times2^{2k+1}\) with \(k+3\) planes. A positive spectral lower bound for the full signed compound from mere perfect matchability is **REJECTED_VOCAB_SMUGGLING**, N0. The full signed two-by-two support permits a zero permanent. No Perron algorithm for signed matrices follows.

For historical context compare [Liu–Robinson](https://arxiv.org/abs/1611.03940), [the gap conjectures](https://arxiv.org/abs/1401.7183), [the two-gap packing formulation](https://arxiv.org/abs/2407.01101), [Minc’s compound problem](https://yair-lavi.com/mincs-list/problem-18/index.html), [Yu’s weighted condition](https://doi.org/10.20944/preprints202603.0035.v1) and the [finite-grid polynomial bounds](https://cage.ugent.be/geometry/Files/421/AlonFuredi.pdf). The support theorem, grid footprint, numerical upstream cases, and existing formal endpoints are not claimed as new. The limited prior-art search cannot rule out other derivations of any of these consequences.

## Independent evidence and limitations

The verifier uses integers and rational numbers, no imports from either project and no upstream executable code. General proofs rely on the stated upstream theorems. The finite calculations independently test the deductions, without reproving those inputs universally.

|Entry point|Exact finite coverage|
|---|---|
|`gap_checks`|6,483 parameter pairs. For \(1\le s\le40\) take \(1\le k\le\max(125,K(s)+5)\). Evaluate every pair crossing independently. For \(k+s\le12\), 66 binary word graphs, 6,363 states, integer difference potentials plus tight cycles. Additional boundary tests through 1001, including all small odd exceptions and signed polynomial identities.|
|`bans`, `blocked_sums`|768 anchored configurations, 57 extra-distance graph bounds and 62 triple-sumset bounds including 22 with multiple eligible periods. The latter bound vertex differences on all legal transitions. Sharp periodic examples checked through \(t=128\). A feasible potential proves an upper bound alone.|
|`spectral`|199 distinct doubly stochastic inputs, including 57 symmetric and 26 with constant sums. Exact lower and upper bounds for squared norms by a Rayleigh quotient and a positive vector for \(P^\top P\). Directly checks the two directed inequalities.|
|`expansion`|6,688 eligible signed instances, 27,136 surviving coefficients checked by mixed differences, 26,752 affine assignments, 1,628 footprint equalities and 1,024 extra three-row deletion tests. Boolean examples through dimension nine and mixed examples through four pairs.|
|`searles_control`|N0 [PR 2566](https://github.com/1337isnot1337/solved-conjectures/pull/2566), numerical data from [farilyaz’s table](https://github.com/1337isnot1337/solved-conjectures/blob/5b5d3ef7d80a9c5c6e4fd2938e6227fe660576cd/results/searles-counterexample/witnesses.csv). For each normal intersect the two weight rays with its wall and check every other oriented normal strictly. 3,280 positive normals, 35 facets witnessed, 35 flippable pairs accounting for 185 adjacent translates. No general eight-atom maximum asserted.|

For replay use `verify_1337_portfolio_unlocks.py` under `-I -B`, `-I -O -B` and `-I -B -W error`. It writes the same certificate next to itself and prints its SHA-256. [SHA256SUMS](SHA256SUMS) covers all directory files except itself. No new Lean statement was checked.

## Local targets for the later joint pass

Everything below is local and marked PI_APPROVED_JOINT_WORK_READY. This is a queue status. All targets are relative to `1337isnot1337/solved-conjectures` at the pinned **main** tip, with no remote mutations.

|Result directory under `results/`|Existing file and suggested mathematical supplement|
|---|---|
|`distance-graph-densities`|`CLASSIFICATION.md` and `PROOF.md`. Add the all-gap formula and cutoff. The historical statement about the general triple being open in the sources merits a cross-link to the later theorem.|
|`haralambis-three-differences`|`PROOF.md`, finite interval inequality. Add the sumset-of-periods corollary.|
|`nonmixed-gap-packing`|`PROOF.md`, upper bound. Add the forbidden-multiple estimate and sharp four-distance family.|
|`malek-subpermanent` and `perron-root-permanental-compounds`|`proof.md` in both, one shared supplement linked from both landing pages. State singular norms generally and symmetric Perron separately.|
|`saxton-yu`|`PROOF.md`, consequences. Add the capacity, multiplicity, footprint and mixed-grid results.|

**N0 implementation issue, internal only.** [UPSTREAM_GUARDS](UPSTREAM_GUARDS.tsv) records static Python syntax trees for main `results/`. Of 1,095 scripts, 804 contain 8,083 optimisation-sensitive assertion statements. That is a syntactic count. Some programs can reject optimisation themselves. The six selected directories have 50 such sites across seven files. In particular `distance-graph-densities/counterexample.py` lines 109–122 loses calls to its search under optimisation. `haralambis-three-differences/verify.py` lines 84–91 loses the period and intersection checks. The other affected paths are `nonmixed-gap-packing/verify.py`, `malek-subpermanent/verify.py`, `perron-root-permanental-compounds/verify.py` and `permanent_helpers.py` there, and `saxton-yu/check.py`. For these certificates, use explicit failure branches and test a deliberately false input under both interpreter modes. This finding concerns the scope of an optimized replay. It supplies no mathematical counterexample to those results. Keep the code note out of the joint mathematics.
