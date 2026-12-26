# Review of the eight-atom Searles certificate

[Original submission](https://github.com/1337isnot1337/solved-conjectures/pull/1312) · [Integer witnesses](witnesses.csv) · [Independent wall check](check_walls.py)

## Statement and attribution

[@farilyaz](https://github.com/farilyaz) submitted the example, the proof and the
[original checker](https://github.com/1337isnot1337/solved-conjectures/blob/2d1ced07c07e7500dcd3c3911287368f01046e0d/research/searles-counterexample/verify.py).
This review covers that initial certificate alone.

[Chevyrev, Searles and Slinko, *Order* 30 (2013), pp. 752–754](https://doi.org/10.1007/s11083-012-9274-0)
give Definitions 4 and 5, Proposition 1 and
[Searles’ Conjecture in Section 3](https://www.pure.ed.ac.uk/ws/portalfiles/portal/153145907/Chevyrev2013_Article_OnTheNumberOfFacetsOfPolytopes.pdf#page=7).
The [preprint](https://arxiv.org/pdf/1103.3938v1#page=6) states the same
Fibonacci prediction. The maxima concern facets of closed regions in the
probability simplex and flippable pairs in **representable** strict orders.
The witness has both counts equal to 35. Thus both maxima exceed $F_9=34$.
This contradicts the conjectured formula for each function. Their equality
to each other and their exact values are separate questions. The paper's
lower bound in Theorem 3 survives.

## Independent mathematical reading, 15 December 2026

I checked the proof in the initial submission against the final paper.
This was an internal Codex review, independent of the contributor.
It was not external refereeing. No Lean run was part of this review.

* In the subset sums, doubling the list at step $i$ appends the sums
  using atom $i$, so the index is the subset mask with the first atom
  at bit zero. Distinctness is checked before sorting. Positivity gives
  the least subset and additivity gives translation invariance.
* Every critical pair occurs in the adjacent scan. The decreasing submask
  loop visits all nonempty subsets of the unused bits once. The empty
  translate is included separately. Translating a disjoint pair preserves
  its signed difference. Conversely, cancelling common atoms in any
  comparison with that difference gives that same pair.
* I checked the exact key match between the 35 rows and the surviving
  pairs, disjointness of the swapped rank positions within each orbit,
  and equality with the complete sorted orders from the new weights.
  The replays therefore certify representable neighbors. The possible
  boundary contribution in Proposition 1 is absent because the empty
  set and the lightest singleton fail the translation test.
* I also checked the separating hyperplanes directly, without generating
  adjacencies, translating pairs or sorting subsets. For the submitted
  vector $w$, orient each nonzero ternary vector $d$ up to sign by
  $d\cdot w>0$. There are $(3^8-1)/2=3280$ such vectors. For each
  submitted neighbor $u$, exactly one changes sign, with no tie. Its
  negative and positive supports agree with the two masks. The positive
  integer point

```math
p=-(d\cdot u)w+(d\cdot w)u
```

lies on that wall. Every other oriented comparison is strictly positive
there. Normalizing $p$ by its coordinate sum therefore gives a relative
interior point of a facet. Indeed the wall cuts the simplex transversely
and the remaining finitely many inequalities stay strict in a neighborhood.
Two such walls could agree on the simplex only if their homogeneous
hyperplanes agreed by scaling, hence their primitive oriented normals
would be identical. The 35 normals are distinct.

On the homelab, Python 3.12 with assertions enabled reproduced all 256
distinct subset sums, 35 flippable pairs and 35 distinct representable
flips from the original checker. The independent check verified all 3280
oriented comparisons at each of 35 crossings. Run the following in the
certificate directory.

```sh
python3 -I -B verify.py
python3 -I -B check_walls.py
```

No optimization search is needed. The expanded research version of the
first script also checks two other vectors. This review makes no claim
about minimal weights, an exhaustive seven-atom census or the contributor's
[later even-dimensional extension](https://github.com/farilyaz/MathProofs/blob/7293a306b3277111babca1e22065650519a3de9c/conjectures/searles-counterexample/EVEN.md).

## Date and prior work

The contributor pushed [the original certificate](https://github.com/1337isnot1337/solved-conjectures/commit/2d1ced07c07e7500dcd3c3911287368f01046e0d)
to their fork at 12:44:37 UTC on 10 December 2026 and opened
[#1312](https://github.com/1337isnot1337/solved-conjectures/pull/1312)
here at 12:44:55 UTC. GitHub's activity records date the same author's
[first MathProofs copy](https://github.com/farilyaz/MathProofs/commit/61082fc8258430363ce9f41dd2bdd6e5c6b07da9)
to 18:41:09 UTC that day. These are two records of the same discovery.
The [binary block problem](https://github.com/1337isnot1337/solved-conjectures/pull/1311)
restricts the weights and does not decide the unrestricted formula.

On 15 December I checked both permanent branches, issues and pull requests
including closed submissions. Only this submission and notes tracking it
matched the counterexample. For earlier work I used the paper's DOI and
arXiv identifier, Searles, comparative probability orders, Maclagan numbers,
Boolean term orders, flippable pairs and variants of the Fibonacci prediction.

* I checked the source versions, authors' papers and indexed web results,
  OpenAlex, Semantic Scholar's journal citations and DataCite, including
  Zenodo, figshare and ResearchGate records. The two indexed citation
  matches concern [weak order polytopes](https://arxiv.org/abs/2008.03799)
  and [stable belief revision](https://arxiv.org/abs/2509.02495).
  [He’s capacity bound](https://doi.org/10.5281/zenodo.25147433)
  and [result on flip components](https://doi.org/10.5281/zenodo.25148063)
  were deposited on 13 December. They address an upper estimate and
  connectivity, respectively.
* I checked indexed code and discussions in the Omega Institute tracker,
  Principia Math, Lee Marshall's collection and releases, formal-conjectures,
  Mathlib, open-math-agents, Formalpedia, the Justin Sun Prize, graph-theory-AI,
  open-problems-catalog, count-ex-machina and personal proof repositories.
  I also screened Hexagon, Palomar, Conjectures.io, Math Discoveries, the
  OpenAI manuscripts and indexed forum, social, Wikipedia and preprint results.
* This bounded search found no earlier disproof. Search engines can omit
  new or unindexed work. Semantic Scholar rate-limited the arXiv-ID request,
  so I used the journal DOI and OpenAlex. The Prove2Me front page was
  unavailable from the homelab. Its public Formalpedia archive was searched.
