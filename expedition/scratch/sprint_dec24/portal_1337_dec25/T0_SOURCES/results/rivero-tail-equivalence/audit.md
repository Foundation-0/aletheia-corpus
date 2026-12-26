# Rivero audit, 12 December 2026

## Scope and source versions

- Víctor Rivero, [2009 preprint](https://arxiv.org/pdf/0905.2401v1#page=3)
  and [Annales de l'IHP 48 (2012), 1081–1102](https://www.numdam.org/item/AIHPB_2012__48_4_1081_0.pdf#page=2),
  [DOI](https://doi.org/10.1214/12-AIHP477). Both state (3) for the
  right tail of the log integral and the supremum with the same real
  threshold. The process drifts to minus infinity. Our example also
  has the later unbounded positive jumps and is nonarithmetic. The
  convolution-equivalent hypothesis belongs to a positive theorem.
- Jonas Arista and Víctor Rivero, [2023 paper](https://doi.org/10.1016/j.spa.2023.06.004),
  [full author version v2, 22 June 2023](https://arxiv.org/pdf/1510.01809v2#page=9).
  Section 2.3 excludes the negative of a subordinator and restates the
  conjecture at (2.5). Theorem 2.7 gives equivalence of regular variation
  of the tails of $I$ and $`e^M`$, with asymptotic proportionality if
  either is regularly varying. This explains why irregular tails are
  important here. Their Theorem 2.5 gives a factorization in distribution.
- Martin Minchev and Mladen Savov, [v2, 28 May 2026](https://arxiv.org/pdf/2510.19114v2#page=26),
  equation (3.50), Theorem 3.45 and Remarks 3.46–3.47. Replace their
  process by $-X$ and their threshold by $`e^x`$. The survey explicitly
  distinguishes the conjecture from established cases.
- [Earlier repository work](https://github.com/1337isnot1337/solved-conjectures/blob/42b59b7ca54f53e61695d6edd7d730565ec3bc51/research/2026-11-21-special-functions-rivero/SCOPE.md)
  identified a lattice obstruction, where the maximum tail has jumps.
  That observation and its earlier review are credited to the original
  campaign. The present example has a Brownian component and Gaussian
  smoothing of the jumps. Its proof separates limiting profiles without
  using jumps in a tail function. The [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/195)
  records the transition. This is one conjecture.

## Bounded priority screen

Searches used Rivero, Arista, Minchev, Savov, the identifiers above,
tail equivalence, comparison, oscillation, exponential functionals,
perpetuities, maxima of random walks, exponential sums, the Lévy
supremum and counterexamples. This is a dated negative search, with
no assertion that every proof has been indexed.

- Checked the source papers, [Rivero's publications](https://sites.google.com/view/victor-rivero/research),
  [Arista's publications](https://jonasarista.wordpress.com/research-publications/),
  arXiv, DataCite (including Zenodo, figshare, ResearchGate and Valency
  Hub coverage), Crossref and web searches. Semantic Scholar returned
  45 distinct citing titles across the three sources, with 32 abstracts
  available. The OpenAlex records were available but cited-by lists
  returned HTTP 429. The journal text checked for Arista–Rivero was
  the full revised author version.
- [Rivero, Counterexample 1 (2007)](https://arxiv.org/pdf/0711.4442#page=5)
  concerns recurrent extensions under a Cramér condition, with a
  slowly varying correction, as also discussed by
  [Kevei](https://arxiv.org/pdf/1512.07262#page=4). A nonconstant
  slowly varying multiplier of a power tail does not refute (3).
  Searches also covered [Bernstein-gamma asymptotics](https://arxiv.org/abs/2308.11363),
  [Markov-modulated Ornstein–Uhlenbeck tails](https://arxiv.org/abs/2601.09314),
  [moments of self-similar processes](https://arxiv.org/abs/2611.36691)
  and [iterated random functions](https://arxiv.org/abs/1706.03876).
  I found no failure of the ratio in this literature.
- Searched both repository branches, issue and PR records, and GitHub
  issues and repositories. The Boudabsa–Simon and stable-infimum work
  refers to different questions. Checked the Omega tracker and problem
  files, Principia Math and Marshall's results and releases, the
  formal-conjectures, Atlas, open-math-agents and Justin Sun Prize
  trackers, and relevant formal-library paths including Mathlib.
  The Omega hit concerning Bertoin–Minchev concerns killed Markov
  chains with preferential relocations. The Atlas Wiener–Hopf tasks
  concern factorization. Neither addresses (3).
- Checked Hexagon, Palomar, OpenAI's mathematical manuscripts, the
  available indexes for mathdiscoveries, the graph-theory-AI collections,
  open-problems-catalog, count-ex-machina, aixiv and erdosproblemaday,
  the Wikipedia solved-problem list and indexed social results.
  Repository snapshots, search results and index or path checks
  have limited coverage. This problem has no corresponding Erdős,
  OEIS or Kourovka number identified.

## Verification and credit

This is a written counterexample and a general comparison by the
repository's Cinna Davis / Codex research campaign. No independent
review of these arguments, external refereeing or Lean verification
is claimed for the written arguments. The earlier arithmetic review does not cover these proofs. A later [Lean proof](FORMALIZATION.md) disproves the conjecture with a simpler process.

The [main argument](proof.md) uses a cutoff on the **marks**, before
adding Gaussian noise. It bounds the entire path up to the first such
mark at a slightly larger exponent. Thus overshoots by the Brownian
part, noise or sums of smaller marks are included. After the selected
jump the independent copy includes every later mark. The infinite
sum over possible earlier intervals has a geometric bound. The proof
passes first to the limit in the jump level with fixed process and
fixed offset. It uses continuity to remove the small early integral.
The transform argument only uses positive exponents. Formula (7)
also gives a direct separation for a specified process.

For the [general estimate](comparison.md) the stopping time uses
accumulated occupation, avoiding a count of crossings by a continuous
path. Endpoints of the occupied interval are allowed at the stop.
The spatial comparison costs an exponential factor in the level,
absorbed by the much faster decay in the occupation estimate.

Run [the exact arithmetic check](check.py) with Python 3. It verifies
the constants for $`d\ge8`$ in (2) and $`d\ge512`$ in (7) by rational
bounds and the decreasing majorants in the proof. It does not
establish the probabilistic lemmas or simulate rare events.
