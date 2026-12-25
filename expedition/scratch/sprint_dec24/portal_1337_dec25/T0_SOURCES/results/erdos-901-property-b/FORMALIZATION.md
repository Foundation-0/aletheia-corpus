# Lean formalization: Erdős–Lovász Property B (partial result)

[FarzanAhmedHossain](https://github.com/FarzanAhmedHossain) contributed the Lean proof with Claude Sonnet 5.6 in [PR #2876](https://github.com/1337isnot1337/solved-conjectures/pull/2876). The [submitted revision](https://github.com/1337isnot1337/solved-conjectures/commit/11474c2057673933e91c5c8fc7a109db0d1e8b4a) passed the [Lean audit and kernel replay](https://github.com/1337isnot1337/solved-conjectures/actions/runs/51587397892/job/159444244826).

This covers the internal codegree theorem, one part of the repository's partial result for Erdős Problem 901. The order of the minimum size stays open. The theorems use only `propext`, `Classical.choice` and `Quot.sound`.

## Formalized

The internal codegree theorem of `CODEGREES.md`, for finite vertex types and
uniform families with no proper two-colouring (`PropertyB.NotTwoColorable`).

- `PropertyB.codegree` in `lean/Conjectures/PropertyBCodegree.lean`: the finite
  ordered-prefix form, for every `n ≥ 512` and `0 < β < 1`. The subfamily `J` has
  at least `2^n / (1024 n^a)` edges, `a = 1/(2-β)`. Each of its edges has a list
  of `k = ⌊β n⌋` distinct vertices such that, for all `1 ≤ t ≤ j ≤ k`, every
  `t`-subset of the first `j` lies in at least `2^(n-j) / (n^5 (N choose t))`
  edges of `J`. Here `N = n + ⌈8 k R / τ⌉`, `R = 2 |H| / 2^n` and
  `τ = n^(-a) / (128 √(log n))`, as in `CODEGREES.md`. No bound on `|H|` is
  assumed, but `N` grows with `|H|`, so the degree bound weakens.
- `PropertyB.deg_of_goodList` in
  `lean/Conjectures/PropertyBCodegreeAsymptotic.lean`: for at most `2^n n^α`
  edges, those bounds give the exponential codegree bound at any scale `c > 0`, so the same subfamily and
  lists serve all scales.
- `PropertyB.codegree_asymptotic`: the asymptotic statement for families with
  at most `2^n n^α` edges, `α ≥ 0`, with the `o(1)` written as an arbitrary
  `ε > 0` for large `n`.
- `PropertyB.codegree_example`: the case of at most `n 2^n` edges, `β = 1/2`,
  `c = 1/5`, exponent `1/6 - ε`.
- `PropertyB.two_edges_large_intersection`: two different edges meet in at
  least `(1/(α+1/2) - ε) n / log₂ n` vertices.

By the known lower bound in [AUDIT.md](AUDIT.md), no family satisfies the asymptotic hypotheses for `α < 1/2` and large `n`. None is known for `1/2 ≤ α < 2`. The degree exponent is positive only for `c < (1-β)/(α+a)`.

Supporting modules: `PropertyBProb.lean` (finite product measures and the
asymmetric local lemma), `PropertyBExposure.lean` (deletion witnesses and
adaptive exposure), `PropertyBCompletion.lean` (completion of the colouring).

One change of method: the written completion uses independent continuous
ranks in `[0,1]`. The Lean proof uses independent uniform ranks in a large
finite set and adds events excluding ties between two free vertices.

## Not formalized

- `DENSE-CONTACTS.md`: many separate collections of neighbours at one centre.
- `CROSS-CENTERS.md`: distinct neighbours and agreement among the centres.
- `SPREAD.md`: the bound on how often a vertex is used as a contact.
- Consequently the whole "Exact intersections at many edges" section of the
  landing page is not formalized.
- The examples of `CONTACT-AUDIT.md` and the Python finite checks.

## Credit

Erdős and Lovász (1975, p. 610) suggested the order `n 2^n`. The written theorem is from Cinna Davis's project, with author checks by Astra ([audit](AUDIT.md)). The completion step adapts the first/last conflict and
central interval method of Cherkashin and Kozik (arXiv:1310.1368).

An agent reviewed the statements adversarially against the written proofs; this is not independent human review.
