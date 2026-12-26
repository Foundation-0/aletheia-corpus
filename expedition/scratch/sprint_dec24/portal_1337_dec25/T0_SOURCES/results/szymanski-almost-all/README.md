# Almost every request in an arbitrary hypercube permutation

[Proof](PROOF.md) · [Audit and sources](REVIEW.md) · [Finite checks](verify.py) · [Issue 1479](https://github.com/1337isnot1337/solved-conjectures/issues/1479)

Give every binary word of length $`n`$ a different destination. A step
changes one bit. Two paths may travel in opposite directions on an edge,
but they may never share the same directed step.

[Szymanski's conjecture](https://dwest.web.illinois.edu/regs/szymanski.html)
asks whether all requests can always travel together.
[Gu and Tamaki](https://doi.org/10.1006/jpdc.1997.1358) showed that
one can always route half of them simultaneously.

**Partial theorem.** For every permutation one can route a fraction
$`1-O(n^{-\gamma})`$ of the requests at once, where
$`\gamma=10^{-6}`$. The same guarantee holds for the fraction of
total weight with arbitrary nonnegative request weights. In fact one
distribution on routings gives each individual request that probability
of service. Paths have length at most $`4n/3`$.

The argument assigns each request many possible routes through a random
intermediate vertex. These routes initially share each arc with total
weight at most one. A random process turns this fractional assignment
into a set of disjoint paths. The main estimate controls how much weight
can build up on routes using the same pair of resources.

The exponent was chosen for the proof. The estimate is asymptotic and
can leave many requests unrouted. This argument improves on one half only when $`n`$ has more than 370,000 digits. The exact conjecture remains open here.

[Endpoint-switch limit](ENDPOINT-SWITCH.md): when routing is restricted to switching into and out of one half at the two endpoint ports, the certificate is exponentially rare. This does not obstruct unrestricted paths.

[Residual rematching](RESIDUAL-REMATCHING.md): the unused arcs after a partial routing can realize a Boolean family of matchings for the remaining requests. The theorem counts alternatives; it does not force a prescribed matching. [Exchange distance](EXCHANGE-DISTORTION.md) can double when every intermediate matching must be feasible.

[Antipodal repair](ANTIPODAL-REPAIR.md) handles every change on at most three starting vertices and every two disjoint transpositions. The same frozen-route method fails on some longer cycles in every support size from four upward.

[Four-start routing](FOUR-START.md) uses repeated-coordinate lifting and exact routing certificates to handle every perturbation on at most four starts in any dimension, releasing at most seven additional baseline paths.

[Repetition cosets](REPETITION-COSETS.md) can instead route independent, arbitrarily large patches of requests when their coordinate blocks share a compatible order.

**Lean status:** partial. The almost-all routing theorem, with its weighted
and partial-permutation forms, is formalized; the side notes are not.
[Lean scope](FORMALIZATION.md)

No independent mathematical review is claimed. Run `python3 -I -B verify.py` in this
directory with Python 3.12 or later.
