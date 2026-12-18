# Finite sieve for Erdős problem 461

The Lean file imports only `Init`. Run the following from this directory.

```sh
lake build
lake env leanchecker --fresh Sieve461
```

## Scope

Let $B$ be a list of pairwise coprime positive integers, each at least
$L\ge1$. The list $D_j$ contains one product for each choice of $j$
indices from $B$. For any function $s$ taking positive integers to
positive integers, suppose that $p\mid m$ implies $p\mid s(m)$ whenever
$p$ belongs to $B$. The theorem `Sieve461.large_labels` gives

$$
\sum_{d\in D_k}\Big\lfloor\frac td\Big\rfloor
\le
\#\{n<m\le n+t : s(m)\ge L^k\}
+(k+1)\sum_{e\in D_{k+1}}\left(\Big\lfloor\frac te\Big\rfloor+1\right).
$$

For the intended application choose distinct primes below the smoothness
cutoff and take $s$ to be the corresponding smooth component. The
hypotheses then follow directly from its definition.

## Proof structure

* `pointwise` bounds the binomial coefficient of order $k$ by the indicator
  of exactly $k$ hits plus $k+1$ times the next binomial coefficient.
* `factorial_identity` identifies that coefficient at $m$ with the number
  of products in $D_k$ dividing $m$.
* `sum_floors` and `block_bounds` give exact and shift-independent counts of
  divisor incidences in a block of consecutive integers.
* `exact_sieve` combines these facts to bound the number of rows with
  exactly $k$ hits from below.
* `power_le_part` and `part_dvd` show that the product of the hit moduli
  is at least $L^k$ in such a row and divides its label.

The passage to asymptotic prime sums and the application to the
prime-factor definition of smooth components are outside this Lean file.
The finite theorem counts positions. The number of distinct labels may
be smaller.
