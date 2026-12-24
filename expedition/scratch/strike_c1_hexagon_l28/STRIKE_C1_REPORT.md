# Strike C1: audit of "Fermat's Exact Polygonal Multiplicity Problem" (hexagon:2612.04215v1)

**Verdict: all four claims are VERIFIED. No counterexample, missing hypothesis or proof gap was found, and L(28) = 14,189,300,403,201 is confirmed as the least such integer.**

## Section 1. Plain-English overview

**The question.** Put dots into a regular shape and you get triangular numbers (3, 6, 10, ...), square numbers (4, 9, 16, ...), pentagonal numbers, and so on. Some numbers fit several shapes: 15 dots make a triangle, a hexagon and, trivially, a 15-sided figure, so 15 is polygonal in 3 ways. In 1641 Fermat asked for a number that is polygonal in exactly as many ways as you prescribe. Later he also asked for the smallest one.

**What the paper claims, and what we found.**

1. *Powers of two give any count you like.* The number of ways for 2^m is the number of divisors of m, minus one. **True.** The proof is short and correct, and a proof checker (Lean) now confirms it for every m.
2. *Numbers one above a power of two also follow a rule.* For 2^m + 1, count the odd divisors of m. **True** for every m from 1 up, with no exceptional small cases. Also confirmed in Lean.
3. *No count is rare.* For each k, a fixed positive share of all integers is polygonal in exactly k ways. **True.** The remainder conditions behind the argument never conflict. The guaranteed share is very pessimistic: for k = 3 the paper promises at least 1 in 225,792, while about 1 in 6 integers up to 40 million qualify.
4. *The smallest number that works in exactly 28 ways is 14,189,300,403,201.* **True.** It has exactly 28 representations, and we checked every smaller integer: none has 28 or more.

**Why claim 4 needed work.** The paper says a computer count settles it but supplies no code. We wrote our own program and swept the whole range in 64 seconds. It reproduced every entry of the paper's results table, and it also found the known record holders for 26 and 27 ways.

**What remains on trust.** That nothing smaller works rests on our program, not on a formal proof. The program also uses the paper's filtering idea, so it is separate code but not a separate method.

## Section 2. Exact research audit

### 2.1 Conventions
T_r = r(r-1)/2, P_s(r) = r + (s-2)T_r, s >= 3, **r >= 2**, N >= 3. Index r = 2 always occurs (P_N(2) = N), so A(N) >= 1. This agrees with OEIS A177025 on all of n = 3..10000.

Lemma 2.1: r occurs for N iff r(r+1) <= 2N, r | 2N and (r-1) | 2(N-1). Proved in Lean (`occurs_iff`).

### 2.2 Verdict per claim

| Claim | Verdict | Evidence |
|---|---|---|
| Thm 1.1: A(2^m) = tau(m) - 1 | VERIFIED | Lean for all m >= 1; Python for m <= 64 |
| Thm 2.3: A(2^m+1) = tau(u), m = 2^a u, u odd | VERIFIED | Lean for all a >= 0 and odd u; Python for m <= 64 |
| Thm 3.1: density >= 1/(8D^2) | VERIFIED (proof read by hand; k = 3 instance computed) | Lean for the k = 3 congruences only |
| Thm 5.1: L(28) = 14189300403201 | VERIFIED (exhaustive computation) | A(H) = 28 in Lean; minimality by native sieve |
| Cor 4.1 and Thm 4.2: log L(k) = O(k^2) | No gap found (proof read by hand) | Construction run for k = 1..5; Linnik's theorem taken as cited |

**Thm 1.1.** Occurring indices of 2^m are exactly 2^d with d | m, 1 <= d < m. The core is 2^d - 1 | 2^(m-d) - 1 iff d | m, for 1 <= d <= m. The formula also returns the right value at m = 1 (A = 0), but N = 2 is outside the paper's domain, so its hypothesis m >= 2 is correct.

**Thm 2.3.** Occurring indices are r = 2 together with 2^d + 1 where m/d is odd and greater than 1. The core is 2^d + 1 | 2^m + 1 iff m is an odd multiple of d. No hypothesis is missing. At m = 1, A(3) = 1 = tau(1).

**Thm 3.1, k = 3.** M = lcm(1,3,7) = 21 and D = 168.
- N = 4 (mod 8) and N = 1 (mod 21) are equivalent to the single class **N = 148 (mod 168)**. The moduli are coprime, so there is no hidden gcd clash (Lean `crt_class`).
- Every N in that class has indices 2, 4 and 8 (Lean `crt_occurs`; 59,523 members checked in Python).
- The class alone does not force A(N) = 3. The paper handles this correctly by excluding multiples of the other odd primes up to Y = 16D^2 = 451,584 and bounding the tail by 2/Y.
- The final arithmetic is exact: 1/(D*4D) - 2/(16D^2) = 1/(8D^2) = 1/225792.
- Observed up to 4*10^7: 7,108,688 integers with A = 3, and 304,272 with index set exactly {2,4,8}.

### 2.3 The L(28) computation
H = 3^3 * 7^2 * 11^2 * 19 * 23 * 43 * 53 * 89. Divisor enumeration of 2H and a linear scan over r = 2..5,327,156 give the same 28 indices, equal to the paper's list. All (s, r) witnesses:

```
H = P(14189300403201, 2)   |   H = P(4729766801068, 3)
H = P(945953360215, 6)   |   H = P(394147233424, 9)
H = P(257987280060, 11)   |   H = P(155926378059, 14)
H = P(92740525513, 18)   |   H = P(67568097160, 21)
H = P(40425357276, 27)   |   H = P(26873675008, 33)
H = P(10297024968, 53)   |   H = P(6615058465, 66)
H = P(6048295144, 69)   |   H = P(3882161535, 86)
H = P(1718665264, 129)   |   H = P(1101653760, 161)
H = P(976216060, 171)   |   H = P(727544503, 198)
H = P(652801824, 209)   |   H = P(199139693, 378)
H = P(108044748, 513)   |   H = P(53915839, 726)
H = P(44286208, 801)   |   H = P(23951584, 1089)
H = P(21071760, 1161)   |   H = P(270615, 10241)
H = P(13616, 45657)   |   H = P(1440, 140481)
```

**Lemma 5.2.** The compatibility graph on {2..80} (gcd(T_r, T_t) | r - t) has maximum clique 19, with 94 cliques of that size and none of size 20. The paper's recurrence and a separate Bron-Kerbosch search agree.

**Exhaustive sweep (`sieve_l28.c`, integer-only C, 12 threads, 64 s).** It covers all 886,831,275,200 groups of 16 integers in [3, H]. It uses threshold 26 rather than 28, so that smaller records act as positive controls.

| Check | Result |
|---|---|
| Progression terms accumulated | 354,724,730,553, equal to the closed form recomputed in Python |
| Groups with C_g >= 9, by row | 23,817 / 23,712 / 23,760 / 23,048: all four match Table 1 |
| Integers tested, by row | 1 / 0 / 0 / 1: match Table 1 |
| Integers with A >= 28 | one, H itself |
| Least A = 26 and A = 27 found | 1289707733601 and 1559439365121, equal to OEIS a(26) and a(27) |

The other integer the paper tested, which it does not name, is 2468046593376, with A = 27.

**Limits of this evidence.** The checksum detects dropped terms and counter overflow, but not a term credited to the wrong group. The Table 1 match and the positive controls cover that case. The sweep relies on Lemma 5.2 and shares the paper's cutoff and grouping.

### 2.4 OEIS comparison
- A063778: a(1)..a(16) were re-derived as minimal by a Python sieve to 4*10^7. All 27 listed values have the stated multiplicity.
- The entry on disk gives 4*10^12 < a(28) (Donovan Johnson, 2010) and a(28) <= H (Husnain Raza, 2024). The witness H is therefore Raza's. The paper's contribution is closing the gap, and this audit reproduces that.

### 2.5 R4 receipt
`verify_hexagon_fermat.py`: 269 checks, 0 failures, 0 asserts, 0 float literals, about 13 s per mode.

| Mode | Exit | stdout SHA-256 |
|---|---|---|
| `-I -B` | 0 | `277bd30566e5717f4e16474d3fef95f802f897eece305e36e8eaa39623f2413b` |
| `-I -O -B` | 0 | same |
| `-I -B -W error` | 0 | same |

**The Python run does not redo the sweep.** It validates `sieve_l28_run.log` against recomputed values. To redo it: `gcc -O3 -march=native -fopenmp -o sieve_l28 sieve_l28.c && ./sieve_l28 14189300403201`.

**Why the earlier log was 0 bytes.** The old default sieved to 10^9 in pure Python, and a later cross-check needed roughly 4.5*10^8 steps. Its output was block-buffered, so a run killed early would leave nothing in the log. It also printed elapsed-time floats, so receipts could never have been byte-identical. The bounds are now 4*10^7 and 3*10^5, output is flushed, and timing is removed.

### 2.6 Lean 4 receipt
`lean_check/HexagonFermat.lean` (symlinked at top level), Lean 4.37.1, core only, no Mathlib.
- `lake build` succeeds in about 2 s, and `leanchecker --fresh HexagonFermat` exits 0.
- There is no `sorry`, custom axiom or `native_decide`. The printed axioms are only `propext`, `Classical.choice` and `Quot.sound`.
- Proved: `theorem_1_1`, `theorem_2_3`, `paper_core`, `occurs_iff`, `crt_class`, `crt_occurs`, `mult_H` (A(H) = 28 exactly), `HasMult.unique`, `side_unique`.
- **Not formalized:** minimality of H, Lemma 5.2, the density limit in Thm 3.1, and Thm 4.2.

### 2.7 File hashes (SHA-256)
```
caef74d787d42b4d2ade4769a6192d94403be6d1a4d3fc8b47767841ee758623  lean_check/HexagonFermat.lean
e0c4b12ed79c33baa19656422312fad7040b0085bc22c89fbc9b9530bc8fcaa7  verify_hexagon_fermat.py
cd267dfc80e821820e1612c89b6332c40456eed291351d60ad6b2ba1806b26d1  sieve_l28.c
fea11128550dabc4fdb398207fcdfe8b268d53ad39f23b05b91252abf814a2c0  sieve_l28_run.log
```

### 2.8 Novelty and relevance
- **Law 4: N0**, read as "no new mathematics". This is a replication of the paper's results. What it adds is a public-code reproduction of Table 1 and a Lean proof of Thms 1.1 and 2.3. No literature search was done, so no priority is claimed for either.
- **Law 5:** no cross-pillar link was tested, so none is claimed.
- **SOP-27 why-peel:** not triggered. No claim failed, lacked a hypothesis or gave a surprising value.
- **Provenance:** the "primarily AI-generated" flag comes from the task brief. The PDF text itself says only that ChatGPT helped check arguments and prepare the exposition.
