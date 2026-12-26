# Formal verification of the rank projection and counting argument

Use the Lean release pinned in `lean-toolchain`. The Lake package refers to the installed mathlib checkout through `lakefile.toml`. The package cache in this workspace links to the matching dependencies in that checkout's parent directory. To replay the verification from this directory, run

```sh
timeout -k 5 150 lake build
timeout -k 5 800 lake env leanchecker --fresh -v Projection
timeout -k 5 800 lake env leanchecker --fresh -v Selection
```

The verification uses the following declarations in the `Projection` namespace.

* `rank_spec` gives the rank criterion for every positive modulus. The permutation and existence proofs adapt the prior investigation. `one_root` gives uniqueness of a root below the rank for a prime and a coprime seed pair.
* `projection` applies to any positive integer modulus m and every j coprime to Q. Some n coprime to Q satisfies an exact equivalence simultaneously for all primes p dividing m. The prime p divides aₙ if and only if `Hits a Q p j` holds. A hit requires a root r below z(p), gcd(z(p),r) coprime to Q, e = z(p)/gcd(z(p),r) dividing some power of Q, and j congruent to r modulo e.
* `necessary_finset` projects a finite prime cover of any tail onto the units. It assumes that every prime in the initial term has rank sharing a factor with Q. `yes_of_avoidance` proves the target conditionally for a coprime all-composite sequence with this property that escapes every finite projected cover.
* `lift_count` shows that if the projected classes with e dividing qᵈ miss t unit residues modulo qᵈ for a prime q and d ≥ 1, a tail cover contains at least tq primes of rank divisible by qᵈ⁺¹.
* `square_count` deduces the bound (q − 1 − |B|)q for ranks divisible by q² when B contains all first-level primes. Subtraction is truncated at zero.
* `Selection.lean` imports `Projection.lean`. Its `hit_rigidity` shows that a projected hit at a surviving unit j forces all actual zeros for that prime into j modulo qᵈ. The theorem `selection` chooses one term for every member of a finite set of surviving units modulo qᵈ, in any positive tail. Distinct members yield pairwise coprime terms, each avoiding a prescribed finite set Z of primes. Survival excludes all shallower hits and, at depth d, also the residues projected from deeper hits by primes in Z.

The numerical example, first-level estimate, algebraic factorization and quantitative constants in the report are outside the scope of these files. The formalization does not prove the existence of a seed escaping all finite prime covers.
