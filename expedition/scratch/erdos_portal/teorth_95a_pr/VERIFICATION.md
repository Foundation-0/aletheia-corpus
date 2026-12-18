# Ring loading verification

The working proof gives $C_{95}\le24895/19996$ for arbitrary finite sequences of nonnegative real splits with $u_i+v_i\le1$. Its gain over the previous provisional value $249/200$ is $1/999800$. This is a proposed improvement for human review. No submission was made to the upstream catalogue. The existing unstarred upper bound remains $19999/16000$.

## Review material

* [Proof and certificate](https://github.com/Foundation-0/math0/tree/2cdaf2961323da375650f5f7c950214650600249/teorth_c95a) and [review PR](https://github.com/Foundation-0/math0/pull/176). Only the proof directory changed. The updated PR was mergeable, and a file-level comparison with the other 38 open math0 PRs found zero overlapping files. A local copy is in [proof](proof/README.md).
* [Catalogue base](https://github.com/teorth/optimizationproblems/blob/965c866653906f1a4bf5373ff30e21528bca0b3c/constants/95a.md) and [fork commit](https://github.com/ahrazzle/optimizationproblems/commit/d91783237a32cc4f018a012dcd7e0cf84202bca2). The base is the branch point for the two fork commits. A file-level check across 105 open catalogue PRs found none touching the page. The fork changes only README.md, constants/95a.md and progress.md.
* [Patch](diff.patch) and [draft submission](body.md). Applying the patch to the base index reproduced the fork tree exactly. SHA-256 of the patch is `cb825121aeb78632f1d9033d01d80b4c1ebfa51dd6bd1d8ec7e79ea33da1aeb5`. The [page check](logs/check_pages.txt) was identical before and after, with zero errors, a pre-existing warning on 13a and notes for 104a, 106a and 36b.

## Upper proof

The assumption for contradiction is that **every** signing fails at some cut. Scaling the maximum nonzero demand to $N=4Q$ gives target cost $N+Q-1$. The zero sequence is immediate. A single word works for all cuts when the assumption is contradicted. No feature of the lower search enters this proof.

The two consecutive maximum-row cuts and common rule are due to [Qian](https://github.com/Civitasmass/ring-loading-19999-16000/tree/0e56915bec39fc3b897e75741e1ed1579b70dfee). The winding argument and paired tests follow [Xu](https://github.com/kryptonite309/ring-loading-249-200/tree/1afd7f6fb730e2bd20ca6e2954052c04d800def7). The earlier formal proofs establish the earlier bounds. The new proof is mathematical prose with exact arithmetic checks. A blinded read-only audit reported no critical gaps and identified five minor fixes. All five were addressed. The work remains unrefereed and the full path argument awaits human review. AI assisted with the work. A human contributor must review the argument, references and information before submitting upstream under its [contribution policy](https://github.com/teorth/optimizationproblems/blob/965c866653906f1a4bf5373ff30e21528bca0b3c/CONTRIBUTING.md).

The most consequential checks for a reader are these.

1. At $Q=4999/100$ the short-side exclusion first obtains a gap above $d+Q-6$. Both inward steps are then legal. The smaller label gives the needed stronger $d+Q-4$.
2. At $k=42$ the old anchor cost $46+4(k/2+3)=142$ exceeds $W=141.98$. The new local cost is at most $141.94$. The residual full-period overrun is bounded by $1/100$. A displaced landing excludes the wrong sign, and the other sign contributes a retained descent.
3. With the nearby inset label the two separation bounds sum to $74.98$, above the available $73.99$. In the grid proof only retained edges require interpolation. The common test gap at the junctions has twice its value at least $61.98$, above the step bound $61.8$.
4. The implications for the two extreme counts enter the final 36 systems as already proved hypotheses. The checks are exact consequences of their stated hypotheses. They do not replace review of the hypotheses or the two-reference construction.

From the proof directory run

~~~sh
export PYTHONDONTWRITEBYTECODE=1
sha256sum -c SHA256SUMS
python3 -I -B verify.py
python3 -I -O -B verify.py
python3 -I -B -W error verify.py
z3 margins.smt2
~~~

All 12 hashes passed. The [normal](logs/normal.txt), [optimised](logs/opt.txt) and [warnings](logs/warnings.txt) outputs agreed byte for byte. Each run verified 1,656 checks, including one schema check, 12 anchor conditions, 99 rational descent contradictions and 36 antipodal systems. All 22 adverse parameter changes failed verification, with the failing mathematical or structural condition recorded in the output. The separate [linear checks](logs/smt.txt) returned 45 unsatisfiable negations with Z3 5.5.0 using exact real arithmetic. The Python core contained zero floating point literals and zero bare assertions. The proof replay produced zero bytecode cache directories.

The continuous anchor check used exact rational arithmetic. For $2\le x\le y\le48.99$ with $y-x\le22.90$, clamping the smaller coordinate to the anchor interval and rounding to the nearest hundredth gives diameter at most $\max(22.90,24.90-2)=22.90$ on the left, $22.90+0.005=22.905$ in the interval, and $48.99-26.10=22.89$ on the right. Each is below $22.96$. Three exact endpoint inequalities therefore cover all real pairs in the comparison domain.

The descent classification used the proved advance bounds independently of the long-edge threshold. With the mutated threshold $W+5$, at $W=H+T=7099/50$ the advance $a=9/2$ and signed edge $z-p=W+a=3662/25$ satisfy the ordinary advance and strip-gap bounds. The edge is a short increase under the mutant, yet has multiplier one in $z-p=a+jW$, which contradicts (D3). The elimination rejected this control as a feasible negation of (D3). The extra negative overrun was also aligned with the orientation estimate, $0<\epsilon\le1/100$ at $k>41.9$, which implies $\tau>0$. The statement explicitly identifies the catalogue convention $u_i+v_i\le1$ with Xu's normalization by the maximum pair sum.

## Lower side

The definition includes $k=m$. Cut zero has the same magnitude. Omitting both risks accepting a signing that violates the actual bound. For the [published examples](https://github.com/google-deepmind/alphaevolve_repository_of_problems/issues/12), the exact number of words attaining $9/8$ is 32 of 4,096 at length 12 and 52 of 16,384 at length 14. Each such word disqualifies the instance as a strict improvement.

For the search, [the summary](lower/results_new.txt) records 2,106 sweeps, 162 at each length 12 through 24, across 19 denominators from 16 through 127. There were 127,737,636 score calls, including repeats, initialisations and searches stopped at a disqualifying word. The moves include single-coordinate changes, fixed-demand transfers, reversal with exchange of entries, repeated blocks and reflected configurations. Of the winners 74 tied $9/8$ and the best strictly below it was $142/127$. There is no exhaustive claim over lengths or denominators. [Däubel, Theorem 2](https://arxiv.org/pdf/1904.02119) reports the small-instance bounds through seven split demands with a numerical tolerance. [Maks23](https://github.com/google-deepmind/alphaevolve_repository_of_problems/issues/12) reports numerical local evidence. Neither is used as a rational exclusion at lengths 12 through 24.

The C++ search uses the spread of visited prefix sums as a lower bound for a partial word. [The bitset verifier](lower/audit.py) independently composes integer path relations. A score at most $h$ in numerator units is equivalent to some walk in $[-h,h]$ by moves $-2u_i,2v_i$ finishing opposite its start. It checks feasibility at the reported value and infeasibility one unit below. [The second replay](oracle/check_winners.py) independently computes the minimum and number of minimisers from the binary tree and counts words meeting $9/8$. Search winners are not assumed distinct.

The direct signed-cut computation in [local.py](oracle/local.py) also gives a local theorem. At either the 12- or 14-term example let $\Delta$ be a feasible change with $\sum_i\max(|\Delta u_i|,|\Delta v_i|)<1/8$. Each signed cut moves by at most this sum. On a tight word with a unique active signed cut (identifying the two end cuts), every inactive cut has slack at least $1/8$. Maintaining the minimum at or above $9/8$ therefore requires the active gradient to have nonnegative pairing with $\Delta$. Include the inward normals of saturated triangle faces. The supplied nonnegative integer weights sum these rows to zero, so each positively weighted row must have zero pairing. Their ranks are respectively 24 and 28, forcing $\Delta=0$. These examples are strict isolated local maxima. This conclusion applies only in the stated neighbourhoods.

Run the lower checks here with the same three interpreter modes as above.

~~~sh
python3 -I -B oracle/oracle.py
python3 -I -B oracle/local.py
python3 -I -B oracle/check_winners.py
(cd lower && python3 -I -B audit.py)
~~~

For discovery replay, compile each C++ file with GNU C++17. The arguments are run index, number of sweeps and steps per round. Indices 0–2 use seek_old.cc with 130 and 2500, indices 3–6 use seek.cc with 390 and 15000, and index 7 uses dyadic.cc with 156 and 7500. The stored integer winners suffice for verification.

All 2,106 values and minimiser counts agreed. The [binary tree replay](logs/winner_replay.txt) matched in all three modes, as did the [published examples, local certificates and bitset replay](logs/lower_normal.txt). The initial mixed-denominator searches and the dyadic follow-up did not yield a strict lower witness.
