`SmallPolynomial.mass` previously interleaved the divergence of $\sum \log q / q$ with the `Finset.cons_induction` overshoot bound inside a single `by_contra!`, which makes it harder to see why the selected finite set lands in $[L^2, L^2 + 1]$.

This refactor separates the two steps in `OAI/NumberTheory/BSD/RADCOM/C15/SmallPolynomial.lean`:

- first deduce existence of a finite set $T$ of primes satisfying $P$ with $\sum_{q \in T} \frac{\log q}{q} > L^2$ from `Nat.Primes.not_summable_one_div`;
- then apply a local `stop` lemma by induction on $T$, using $\frac{\log q}{q} \le 1$ so the first step crossing $L^2$ cannot overshoot $L^2 + 1$.

Also adds the missing upstream modification header to match `CONTRIBUTING.md` (which accounts for 1 of the +3 net lines).

Closes #1

**Verification**
- `scripts/check-imports.sh main`: RC=0, all tracked modules reachable (`+3` lines / `+663` bytes vs `7dea51c0`)
- `lake build OAI.NumberTheory.BSD.RADCOM.C15.SmallPolynomial` plus direct callers `BinaryForm` and `ChargeBlocks`: 0 errors, 0 warnings
- `#print axioms exists_many`: `[propext, Classical.choice, Quot.sound]`
