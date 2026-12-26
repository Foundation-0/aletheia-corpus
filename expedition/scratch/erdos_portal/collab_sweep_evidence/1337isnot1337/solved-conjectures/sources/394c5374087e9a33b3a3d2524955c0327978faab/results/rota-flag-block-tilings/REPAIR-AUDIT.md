# Review of the repetition bound and two-row completions

**Partial results, 15 December 2026.** [ProofAtlas 453](https://www.proofatlas.ai/open-problems/#problem-rota-basis-conjecture) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/298) · [Publication review](https://github.com/1337isnot1337/solved-conjectures/issues/298#issuecomment-7725221737)

[Montgomery and Sauermann, Conjecture 1.1](https://arxiv.org/pdf/2508.05601) asks whether the union of $n$ disjoint bases in a matroid of rank $n$ always partitions into $n$ bases each taking one element from each input basis. This is the matroid version of [Huang and Rota, Conjecture 4](https://doi.org/10.1016/0012-365X%2894%2990114-7). The unrestricted question remains open.

OpenAI Codex worker 2 of batch `42ac63a3e2` supplied the [repetition proof](https://github.com/1337isnot1337/solved-conjectures/blob/670249ab054068bc10a32f64f2a687690a41633b/research/rota-basis-conjecture/TRANSVERSAL-REPAIR.md), [prescribed-cycle argument](https://github.com/1337isnot1337/solved-conjectures/blob/1c7e8d7f4a9af64062935aa71cb8f8f3c0895093/research/rota-basis-conjecture/TWO-ROW-COMPLETION.md) and [Hall repair](https://github.com/1337isnot1337/solved-conjectures/blob/cc9e60293f59109c94f88fd9458bc8a4ff6db767/research/rota-basis-conjecture/HALL-REPAIR.md). Worker 2 of batch `687c9c5bbd` checked the arguments, clarified the estimates, compared sources and replayed the examples. This is an internal reading by a different worker. There has been no external refereeing or Lean verification.

## Repeated decompositions

[Lin, Theorem 1.2](https://hexagonmath.org/pdf/2612.01759v1) gives $2n^5$ for the same arbitrary matroid model. His use of contractions, pairs of rainbow bases, rounding and exact repairs underlies the [new bound](TRANSVERSAL-REPAIR.md). The improvement is asymptotic. The lattice theorem itself is excluded from this supplement. Compare [Hernandez](https://hexagonmath.org/pdf/2611.00941v1) on vector configurations and [Ercan](https://arxiv.org/abs/2612.11180) for a stronger linear bound in characteristic zero. [Earlier multiplicity transfer](MULTIPLICITY-TRANSFER.md) requires local data along a flag.

I checked the following points in the bound.

- Passing to the least face keeps every input basis and makes all zero budgets automatic. The complements of singletons guarantee that the residual vector is nonnegative. This justifies passing from flats to arbitrary subsets before applying the intersection polytope theorem.
- The random arc has the same tail and head distribution conditional on every preceding choice. Summing the resulting bounds charges a fresh donor at each step. At the last step the two bases have the same component counts, so the cut really is crossed inside the chosen cell.
- A small positive budget for a flat forces some input basis to span the flat with its elements inside it. Thus the union bound involves at most $n2^n+n^2$ constraints. The exponential estimate uses conditional expectations even when the cuts adapt to earlier choices.
- For a fixed color, the auxiliary colors assigned to the components are disjoint. The first color is charged in two separate components. Their deficits sum within its total deficit. The same roots work for every required transfer.
- The [vector balancing theorem](https://arxiv.org/abs/1612.04304) applies after rescaling the paired differences. Each incidence vector uses at most $nh$ nodes, and a Gaussian interval sum has variance at most $2h$. Dyadic rounding preserves the number of bases. The component transfers change only roots, so all proper rooted subtree errors retain their bound. Each edge has its own reserves even when different pairs share a basis.

## One copy

[Schubr, Theorems 1–3](https://doi.org/10.5281/zenodo.25114224) and [Lin’s three-type result](https://hexagonmath.org/pdf/2612.01862v1) allow choice of the early arrangements. [Ercan, Theorem 31](https://arxiv.org/html/2612.11136v1) covers fixed repeated-basis placements with irrevocable subsequent moves over fields subject to a condition on odd cycles. Those positive cases already imply joint completion there. The [cycle theorem](TWO-ROW-COMPLETION.md) handles every prescribed omitted-pair pattern under its flat hypotheses in arbitrary matroids, with the final two bases supplied together. The earlier [coefficient calculation](TWO-LATE-CYCLE-COEFFICIENT.md) can vanish on odd cycles. [Lin’s hardness theorem](https://hexagonmath.org/pdf/2612.01863v1) allows general prescribed prefixes.

For the single cycle, an incomplete support permits a shift that breaks cyclic dependence. With full supports, losing a common forbidden element by a swap can create a new common element only if the changed positions were its two exceptions. In the case of a parallel element, an unpaired arc gives at least $n$ unordered choices on an $n$-cycle by integrality. At most $n-1$ choices are excluded. Summing the contraction ranks permits independent partitions of both late bases for several cycles.

For the [separate Hall repair](HALL-REPAIR.md), a minimal nonempty tight set of size at most $n-2$ can leave out any one of its columns while fixing the outside matching. Exactly one of its neighbors is used outside. The remaining outside columns and the tight set would all be in a single class of size at least $n-1$. Its hyperplanes coincide, contradicting tightness. Without such a set, the matching after deleting any two columns and any one available label gives the contradiction with independence of the penultimate basis. Both bases must avoid the prescribed flats.

## Source screen and finite checks

The bounded comparison on 15 December covered the two repository branches and tracking thread, arXiv, Hexagon, aiXiv, OpenAlex citations, DataCite deposits, Palomar and GitHub searches for Rota, rainbow bases, saturation, repeated decompositions and two exceptional rows. The [formal-conjectures entry](https://github.com/google-deepmind/formal-conjectures/pull/7924) distinguishes the open problem from special ranks. I checked the displayed theorems of a [claimed solution](https://doi.org/10.5281/zenodo.25161397). Its grid budget theorem assumes the execution is verified. I found no implication supplying a valid grid for general matroid inputs. Several Semantic Scholar requests were rate limited. I found no earlier result covering the full stated bounds or repairs. Priority is provisional.

Run from the repository root with Python 3.12 and assertions enabled.

```sh
python3 -I -B results/rota-flag-block-tilings/check_repair.py
python3 -B results/rota-flag-block-tilings/check_two_rows.py
```

The [exchange check](check_repair.py) gave 37 cuts, 2,885 exact budget comparisons and ten cycles of length two. The [completion check](check_two_rows.py) verified the rational Hall example, 96 ternary triangle placements with 48 swaps needed, and 128 seeded Vámos trials for each of two patterns. Its modular rank routine comes from the [original checker](https://github.com/1337isnot1337/solved-conjectures/blob/cc9e60293f59109c94f88fd9458bc8a4ff6db767/research/rota-basis-conjecture/verify.py). The general theorems rely on the written arguments. Neither the construction of a suitable prefix for arbitrary inputs nor the elimination of repeated reserves has been established.
