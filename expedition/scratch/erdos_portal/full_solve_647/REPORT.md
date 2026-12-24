# Erdos--Selfridge #647: two excluded intervals and a limit of the divisor sieve

**Partial, 2026-12-18.** No second barrier was found. Two independent integer computations exclude every integer in the following intervals, open on the left and closed on the right:

| Interval | Multiples of 360360 | After prime sieve to 503 | Unresolved |
| --- | ---: | ---: | ---: |
| `(10^22, 10^22 + 10^15]` | 2,775,002,775 | 34,648 | 0 |
| `(10^30, 10^30 + 10^15]` | 2,775,002,775 | 34,220 | 0 |

Only the first interval adjoins the published computation. Taking that computation as reported gives the lower bound **n > 10,000,001,000,000,000,000,000** for any witness. The interval at `10^30` is not a lower bound on the first witness. Neither interval has been checked by a proof kernel.

## What the sources actually claim

The [problem](https://www.erdosproblems.com/647) asks whether there exists an integer `n > 24` with `max( m + tau(m) : 1 <= m < n ) <= n + 2`, where `tau` counts positive divisors. Equivalently `tau(n-k) <= k+2` for **every** `1 <= k < n`. Equality is allowed: for `n=24`, `20+tau(20)=26`. The [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/647.lean) also includes `m=0`, which contributes zero there; it marks the main theorem open and proves the separate `n=24` example.

I read the #647 entries in both `../WAVE2_FULL_SOLVE_TARGETS.md` and `../WAVE2_FULL_SOLVE_TARGETS.json`, and checked the live problem, thread, discussion and [proof-claims tab](https://www.erdosproblems.com/forum/thread/647/proof-claims) (18 comments, zero proof claims on the tab). The finite results have different trust bases:

- Idén's direct sieve reached `10^12`; the Hughes and bentrd residue searches reached about `9.17*10^18`. [Thread](https://www.erdosproblems.com/forum/thread/647); [frontier extension](https://github.com/bentrd/erdos647-frontier-extension).
- Mian--Siddique report a kernel-checked exclusion to `10^9` ([paper](https://arxiv.org/abs/2608.17880)). Tolo reports a kernel-checked extension to `10^13`, including the `360360` reduction ([post 9284](https://www.erdosproblems.com/forum/thread/647#post-9284); [sparse certificate](https://github.com/fjordmindlabs/math/tree/main/erdos647-sparse)). I did not rebuild these Lean projects.
- Veljjanoski reports a contiguous GPU exclusion to `10^22`, not a kernel theorem ([post 9012](https://www.erdosproblems.com/forum/thread/647#post-9012); [code and checkpoints](https://github.com/veljjanoski/erdos647)). This was the largest contiguous frontier I located. Apart from controls, neither oracle searches below it.
- [Post 3884](https://www.erdosproblems.com/forum/thread/647#post-3884) claimed a complete classification. [Post 3886](https://www.erdosproblems.com/forum/thread/647#post-3886) identifies the missing proof that successive exclusion intervals overlap: the Lean development assumed the large-n step. That is not a full disproof.
- No full resolution located in the requested public-repository scope. [humanfia/math](https://github.com/humanfia/math): README and complete 680-entry `erdos/` subtree checked separately because the root recursive response was truncated. [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures): complete 12,311-entry public tree, contents index and targeted issue/PR search; PR number 647 is graph colouring, not this problem. [0thernes](https://github.com/0thernes): targeted live repository/issue searches plus the dossier's same-day sweep of 194 repository trees. The cached `open-math-agents` tree contains #647 reduction and subgoal paths, not an exact main proof path; this large fork's recursive response was truncated. The public-index check is not a claim about every blob, private work, or unpublished proofs.

## Why the interval search is exhaustive

If `d | m` and `m > d^2`, every divisor `e` of `d` gives two divisors `e, m/e` of `m`. The first set lies at or below `d`, the second strictly above `d`; hence `tau(m) >= 2*tau(d)`. Strictness matters at a square. Using this observation, both programs rederive rather than assume the known base wheel on their own intervals.

The strided oracle starts with `M=1` and lifts through `2,2,3,2,3,5,7,11,13`. Given `M | n`, for each nonzero `r mod p` it finds a shift `k <= 24` and `d=gcd(M*r-k,M*p)` with `2*tau(d)>k+2` and `n-k>d^2` throughout the interval. This kills `n/M = r mod p`; induction gives `360360 | n`. The packed oracle instead crosses out residues in the entire table modulo 360360 using divisors of 360360 and verifies that exactly residue zero remains.

For `W=360360`, use the divisors `k <= 24` of `W` satisfying `4*tau(k)>k+2`: `1,2,3,4,5,6,8,9,10,12,18,20,24`. For every prime `17 <= p <= 503`, the class `n = k mod p` is impossible on this grid. Indeed `kp | n-k`, `p` does not divide `k`, and `n-k>(kp)^2`, so pairing gives `tau(n-k) >= 4*tau(k)`. This argument does not assume that `k` and `(n-k)/k` are coprime and does not require exactly one factor of `p`.

- `oracle_stride.py` walks CRT lanes modulo `W*17*19*23` and strikes arithmetic progressions in bytearrays. On the remaining integers it first checks for proved composite cofactors using base-2 Fermat failures, only when coprimality and the divisor budget justify this. With a budget of three it does not reject squares by that rule. The fallback explicitly counts small divisors and their disjoint complements, at depths up to 512.
- `oracle_packed.py` walks different lanes, modulo `W*17*19`, intersecting periodic masks in 65,536-bit segments. For survivors it strips prime powers across a window of shifts and multiplies exact valuation factors. An unstripped cofactor contributes at least two if nontrivial; a base-3 Fermat failure certifies compositeness and gives at least four divisors if nonsquare, three if square. Neither oracle interprets a Fermat pass as primality. If either cannot refute an integer it prints it and exits unsuccessfully; passing a prefix never certifies a barrier.

Each row of the normal logs gives the exclusive lower endpoint, inclusive upper endpoint, grid count, post-sieve count, SHA-256 of the **sorted decimal post-sieve integers, one per LF-terminated line**, and the unresolved list. The fingerprints agree before the independent final rejection stages:

- At `10^22`: `9bfe9bf5bc2b85a67d1886040eed1971bcba850b424082f31f3e2c3653c61136`.
- At `10^30`: `e9cba275d6bf4ff53dbfdbea5ae6e45b0bd1a2bcec28d0dec272f4a3a570c083`.

## A family that defeats every fixed paired-divisor cutoff

For a positive integer `j`, write `s(j)` for its factor supported on primes at most 13, with full multiplicities, and `r(j)=j/s(j)` for its factor supported on primes at least 17. The useful split is between `k` and `k+2`, not just between small and large divisors of `k`. For **every** `k >= 1`,

`D(k) = s(k) r(k+2)` satisfies `2*tau(D(k)) <= k+2`.

To see this, put `x=k+2`. The two factors are coprime. For `p >= 17` and `e >= 1`, `(e+1)^4 <= 16^e <= p^e`, so `tau(r(x)) <= x^(1/4)`. Since `tau(s(k)) <= tau(k) <= 2*sqrt(k)`, for `x >= 256` we have `2*tau(D(k)) <= 4*sqrt(k)*x^(1/4) <= x`. Below 256, `r(x)` is either 1 or a single prime. In the first case use `2*tau(k) <= k+2` (every proper divisor is at most `k/2`). In the second case it suffices that `4*tau(k) <= x`, automatic for `x >= 64` by the square-root bound. For `1 <= k < 62` direct divisor counting gives precisely the exceptions `1,2,3,4,5,6,8,9,10,12,16,18,20,24` to `4*tau(k) <= k+2`. In each exception `k+2` has no prime factor above 13, so the second case does not apply.

**Unconditional false positives.** Fix any integer cutoff `B >= 4`, let `L=lcm(1,...,B)`, and take `n = 0 mod s(L)`, `n = -2 mod r(L)`. For any `k<n` with `k>=1`, every `d <= B` dividing `n-k` has `s(d) | k` and `r(d) | k+2`. Thus all these `d` are divisors of the *one* number `D(k)`, and even twice their total count is at most `k+2`. This defeats the pooled test counting all small divisors and their complements, not merely tests using one divisor at a time. Moreover every prime between 17 and `B` divides `n+2`, not `n`.

Choose a prime `q>B` and add `n = 1 mod q`; CRT leaves arbitrarily large representatives. For `n>q+1`, `n-1` is composite, and `4 | n` makes it a nonsquare. Hence `tau(n-1)>=4`: the very first true inequality fails although **all** the bounded tests pass. One can take `B<q<2B` by Bertrand and a representative in `(qL,2qL]`. This is a limitation on a specified sieve, not on all possible arguments using congruences.

**Conditional fixed-window result.** For every fixed depth `K >= 1` and every positive `H` all of whose prime factors are at least 17, Dickson's prime-tuples conjecture implies infinitely many `n = -2 mod H` satisfying all the true inequalities through `k=K`. Here is the extra congruence control beyond the usual fixed-window observation on the problem page. Take all primes `p <= K+2` and all primes dividing `H`, and form a modulus `C` with positive prime powers `p^e > K+2`, also divisible by `H`. Choose `a = 0 mod p^e` for `p <= 13`, `a = -2 mod p^e` otherwise. For `1 <= k <= K`, `gcd(C,a-k)=D(k)`, with no exponent saturated, so `(a+Ct-k)/D(k)` is an integral linear form, constant nonzero modulo each prime dividing `C`. For a prime outside `C`, these `K` forms together exclude at most `K` residues of `t`, fewer than that prime. The forms have positive slopes and distinct roots, hence are an admissible tuple. Dickson gives arbitrarily large `t` making them all primes larger than every `D(k)`. Then `tau(a+Ct-k)=2*tau(D(k))<=k+2` for each required shift. Neither `K` nor the resulting `n` is uniform in the other: this does not handle `K=n-1`. No priority claim is made for the sieve lemma or conditional result.

## Reproduction and limits

Run from this directory. All six searches were separate foreground processes under GNU `timeout`, without worker processes. Each exited zero; no search process remained. The two files use only the Python standard library, import no common project code, and each recomputes the entire exclusion. Modes were byte-identical within each implementation; compare the two result rows across implementations (the control counts differ).

```sh
for mode in '-I -B' '-I -O -B' '-I -B -W error'; do
    timeout -k 5 180 python3 $mode oracle_stride.py || exit 1
    timeout -k 5 200 python3 $mode oracle_packed.py || exit 1
done
```

The stride implementation rejected 38 invalid local objections (including prime squares and equality); the packed one rejected 26 false barrier claims and tested both sides of their first failing shift, including failures at 14 and 18. It also checked the nine small positive examples from 2 through 24 separately. See `stride.normal.log`, `packed.normal.log` and their optimized/werror counterparts. AST inspection found no float literals, true division, float constructors or bare assertions in the oracles; no bytecode caches were present. The numerical work here is an exact, independently replayed **finite exclusion**, not a positive witness or universal nonexistence certificate. No new Lean formalization was attempted.
