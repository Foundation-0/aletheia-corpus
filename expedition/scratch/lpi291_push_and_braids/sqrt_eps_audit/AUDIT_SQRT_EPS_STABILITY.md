# Audit: square-root edit-distance stability for odd girth at least n (n = 7, 9)

## Verdict: PASS_WITH_EXPLICIT_CONSTANT_FIX

The headline claim `ed(G) = O_n(eps^{1/2} N^2)` is **correct**. Every structural step was
checked: the Chebyshev deletion, the non-bipartiteness of `H`, the forced cycle length `n`,
the two-neighbour lemma (including vertices on `C`), the distance-2 rule for `n = 7` and `n = 9`,
the class structure, the bound on `sum |q_i - 2N/n|`, the inverse of the `C_n` adjacency matrix,
and the integrality fact `sqrt(eps) N >= 1`.

The candidate's final inequality `ed(G) <= [n(n+1) + (n+2)/2] h N^2` is **true**. However, two
bookkeeping lines are not justified as sketched:

* **Catch A (vertex moves).** The obvious per-class rounding gives
  `moves <= |E| + sum_i (a_i - s_i)^+ < n h N + n (n h N + 1) = n(n+1) h N + n`.
  The additive `+ n` does not vanish, so the literal claim `moves <= n(n+1) h N` does not follow
  from that route. It **does** hold, and with room to spare, using the L1 column norm of the
  inverse matrix together with `sum_i (a_i - s_i) = -|E|` (Section 4.3). That gives
  `moves <= n(n+1)/2 * h N + n/4`.
* **Catch B (missing edges).** Counting the missing consecutive-class edges among unmoved vertices
  produces three terms: a degree-deficit term, a class-size term `sum_i |W_i| |q_i - 2N/n|`, and
  an `E`-adjacency term. The honest total is `(n + 2 + 1/(n sqrt 2))/2 * h N^2 + n h N`, not
  exactly `(n+2)/2 * h N^2`. Applying the loose bound `sqrt(M_n eps) N^2 <= h N^2` from the sketch
  instead gives `(n+3)/2 * h N^2`. Either way the overshoot is absorbed by the slack left over
  from Catch A, so the final constant survives. The intermediate `(n+2)/2` cannot be certified
  as written.

**Repaired airtight statement.** For `n in {7, 9}`, every `N`-vertex graph `G` with odd girth `>= n`
and `D_2(G) = (1 - eps) N^2/n^2`, `eps >= 0`, satisfies

    ed(G) <= n^2 h N^2 = n^3 sqrt(2 M_n) * sqrt(eps) * N^2,

so `C_7 = 343 sqrt(1300) < 12368` and `C_9 = 729 sqrt(5884) < 55920`. The candidate's constant
`n sqrt(2 M_n) [n(n+1) + (n+2)/2]` (`< 15270` for `n = 7`, `< 65930` for `n = 9`) is also valid,
just weaker. In the repaired proof, Case 2 gives `ed(G) <= (n^2/2 + n + 1.06) h N^2`, which is
below `n^2 h N^2`, so the trivial Case 1 sets the overall constant.

Notation used throughout: `M = M_n`, `h = n sqrt(2 M eps)`, `C = c_0 c_1 ... c_{n-1}` (indices
mod `n`), `a_i = |A_i|`, `x_i = a_i - N/n`, `r_i = q_i - 2N/n`.

---

## 1. Case 0 (`eps = 0`)

This is the given baseline: `G` is a balanced blow-up of `C_n`, so `ed(G) = 0`. **OK.**

## 2. Case 1 (`h > 1/(2n^2)`)

*Claim:* `ed(G) <= N^2/2` for every graph `G`.

*Check:* For any `N >= 0` there is a balanced blow-up `T` of `C_n` on the same vertex set: give
`N mod n` classes size `ceil(N/n)` and the rest `floor(N/n)`. When `N < n`, some classes are empty,
which the stated definition allows since sizes may differ by at most 1. Then
`ed(G) <= |E(G) xor E(T)| <= C(N,2) = N(N-1)/2 <= N^2/2`, and the inequality is strict for
`N >= 1`. So it holds for **every** `N`, including small `N` and `N` not divisible by `n`.

Then `N^2/2 = n^2 * (1/(2n^2)) * N^2 < n^2 h N^2`. **OK.** The Case 1 constant is `n^2`.

## 3. Case 2 (`eps > 0`, `h <= 1/(2n^2)`): steps 1 to 3

### 3.1 Chebyshev deletion
`B = {v : |deg(v)/N - 2/n| > h}`. By Theorem 3,
`|B| h^2 <= sum_{v in B} (deg(v)/N - 2/n)^2 <= M eps N`, so `|B| <= M eps N/h^2 = N/(2n^2)`
(since `h^2 = 2 n^2 M eps`). **OK.**

### 3.2 `H = G - B` is non-bipartite
Suppose `H` is bipartite. Deleting the edges incident to `B` leaves `H` plus isolated vertices, which
is bipartite, so `D_2(G) <= |B|(N-1) < N^2/(2n^2)`. From `h <= 1/(2n^2)` we get
`2 n^2 M eps <= 1/(4 n^4)`, so `eps <= 1/(8 M n^6) < 1/2` and
`D_2(G) = (1-eps) N^2/n^2 > N^2/(2n^2)`. That is a contradiction. The case where `H` is empty is
covered by the same argument. **OK.**

### 3.3 Two-neighbour lemma (checked carefully, including vertices on `C`)
**Lemma.** Let `C` be a shortest odd cycle of length `l >= 5` in a graph `F`. Then:
(i) `C` has no chord;
(ii) every vertex `v` off `C` has at most 2 neighbours on `C`;
(iii) if `v` has exactly 2 neighbours on `C`, they are at distance exactly 2 along `C`.

*Proof.* (i) A chord between vertices at cyclic distance `d`, with `2 <= d <= (l-1)/2`, splits `C`
into cycles of lengths `d+1` and `l-d+1`. Their sum `l+2` is odd, so one of them is odd, and both are
shorter than `l`. Contradiction. So each vertex **on** `C` has exactly its 2 cycle neighbours on `C`,
and these are at distance 2.
(ii) Suppose `v` has 3 or more neighbours on `C`. Pick three of them; they split `C` into arcs of
lengths `p1 + p2 + p3 = l`. Since `l` is odd, some `p_j` is odd, and `v` plus that arc is an odd cycle
of length `p_j + 2`. If `p_j <= l - 3`, this cycle is shorter than `l`. Otherwise `p_j = l - 2`, so
the other two arcs are both 1 (odd), giving a triangle, which is shorter than `l` since `l >= 5`.
(iii) The two arcs have lengths `p` and `l - p`, one of them odd, say `p'`. Then `v` plus that arc is
an odd cycle of length `p' + 2 >= l`, so `p' >= l - 2`. Because `l - 1` is even, `p' = l - 2` and the
other arc has length 2. ∎

For `C_9`, distance 4 (arcs 4 and 5) gives an odd 7-cycle and distance 3 gives an odd 5-cycle; both
are excluded, as the prompt suspected. For `C_7`, distance 3 (arcs 3 and 4) gives an odd 5-cycle,
also excluded. **Machine check** (exhaustive over all subsets `S` of `V(C_n)` adjacent to one
external vertex, odd girth computed by parity BFS): the allowed `S` are exactly the empty set, the
singletons, and `{i-1, i+1}`, for both `n = 7` and `n = 9`.

### 3.4 Forced length `l = n`
For `v in H`: `deg_H(v) >= deg_G(v) - |B| >= (2/n - h - 1/(2n^2)) N >= (2/n - 1/n^2) N`. Let `C` be a
shortest odd cycle of `H`. Then `l >= n >= 7`, so the lemma applies inside `H`, and
`l (2/n - 1/n^2) N <= sum_{u in C} deg_H(u) = sum_{v in H} |N_H(v) cap C| <= 2|H| <= 2N`.
This gives `l <= 2n^2/(2n-1)`, and `2n^2 < (n+1)(2n-1) = 2n^2 + n - 1` for `n >= 2`. Hence
`n <= l < n+1`, so `l = n`. **OK.**

### 3.5 Counting back in `G`
`C` has length `n` and `G` has odd girth `>= n`, so `C` is a shortest odd cycle of `G` and the lemma
applies in `G` to all `v in V(G)`, both on and off `C`. Each `u in C` lies outside `B`, so
`deg_G(u) >= (2/n - h) N`. Let `E = {v : |N(v) cap C| <= 1}`. Then
`2N - nhN <= sum_{u in C} deg_G(u) = sum_v |N(v) cap C| <= 2(N - |E|) + |E| = 2N - |E|`,
so `|E| <= n h N`. **OK** (the inequality direction and the constant are correct).

### 3.6 Classes
Every `v` outside `E` has neighbour set on `C` equal to `{c_{i-1}, c_{i+1}}` for a unique `i`. Call
this class `A_i`. By (i), `c_i` lies in `A_i`.

* An edge inside `A_i` closes a triangle through `c_{i+1}`.
* Take an edge `xy` with `x in A_i`, `y in A_{i+d}`, and `2 <= d <= (n-1)/2`. If `d` is even, the
  closed walk `x, c_{i+1}, ..., c_{i+d-1}, y, x` is odd with length `d + 1 < n`. If `d` is odd, the
  closed walk `x, y, c_{i+d+1}, ..., c_{i-1}, x` (taking the long way round) is odd with length
  `n - d + 1 <= n - 2`. An odd closed walk contains an odd cycle at most as long, which is a
  contradiction.

Concretely: for `n = 7`, `d = 2, 3` give lengths 3 and 5. For `n = 9`, `d = 2, 3, 4` give lengths
3, 7 and 5. **Machine check:** two external vertices `x in A_0` and `y in A_d` joined by an edge keep
odd girth `>= n` only for `d = +-1`, for both `n`. So `G - E` is a subgraph of the `C_n`-blow-up with
parts `A_i`. **OK.**

## 4. Case 2: step 4 (class sizes, moves, edits)

### 4.1 Bound on `q_i`
By definition, **every** vertex of `A_{i-1}` and of `A_{i+1}` is adjacent to `c_i`. By 3.6, `c_i` has
no other neighbours outside `E`. So `deg(c_i) = q_i + e_i` exactly, where `e_i = |N(c_i) cap E|`.
Each `v in E` has at most one neighbour on `C`, so `sum_i e_i <= |E|`. Hence
`||r||_1 = sum_i |q_i - 2N/n| <= sum_i |deg(c_i) - 2N/n| + sum_i e_i <= n h N + |E| <= 2 n h N`.
**OK.**

### 4.2 Inverting the `C_n` system
`r_i = x_{i-1} + x_{i+1}`. For odd `n`, alternating along the step-2 orbit (which covers all of
`Z_n`) gives `x_i = (1/2) sum_{k=0}^{n-1} (-1)^k r_{i+1+2k}`. So every entry of `A_{C_n}^{-1}` is
`+-1/2`. **Exact rational check** by Gauss-Jordan for `n = 7` and `n = 9`: the entries are exactly
`{-1/2, +1/2}` and the column L1 norm is `n/2`. Consequences:

* `max_i |x_i| <= ||r||_1 / 2 <= n h N`. The candidate's claim is **OK**.
* `sum_i |x_i| <= (n/2) ||r||_1 <= (n/2)(n h N + |E|)`. This is used below.

### 4.3 Integrality and rebalancing (Catch A repaired)
*Integrality:* `eps N^2 = N^2 - n^2 D_2(G)` is an integer, and it is positive because `eps > 0`. So
`eps N^2 >= 1`, i.e. `sqrt(eps) N >= 1`. No divisibility `n | N` is needed. **OK.** In Case 2 this
gives `N >= 1/sqrt(eps) >= n^3 sqrt(8M)` (at least 24734 for `n = 7` and 111839 for `n = 9`) and
`hN >= n sqrt(2M)` (at least 252 and 690 respectively).

Let the target sizes be `s_i in {floor(N/n), ceil(N/n)}` with `sum s_i = N`. Keep
`W_i subset A_i` with `|W_i| = min(a_i, s_i)`, let `W = union W_i`, and let `U = V - W` be the moved
vertices, with `m = |U|`. Then `m = |E| + sum_i (a_i - s_i)^+`. Since
`sum_i (a_i - s_i) = -|E|`, we have `sum_i (a_i - s_i)^+ = (sum_i |a_i - s_i| - |E|)/2`, and
`sum_i |a_i - s_i| <= sum_i |x_i| + sum_i |N/n - s_i| <= (n/2)(n h N + |E|) + n/2`. Therefore

    m <= n^2 hN/4 + (n+2)|E|/4 + n/4 <= n(n+1)/2 * hN + n/4 <= [n(n+1)/2 + 1/(4 sqrt(2M))] hN.

This is less than `n(n+1) h N`, so the candidate's move count is true. The naive per-class route
alone does not reach it (Catch A).

### 4.4 Edit count (Catch B made explicit)
Let `T` be the blow-up with classes `P_i`, where `W_i subset P_i` and `|P_i| = s_i`, in the cyclic
order of `C`.

* **Pairs touching `U`:** there are at most `m(N-1)`, and each is edited at most once.
* **Pairs inside `W`:** by 3.6, no `G`-edge inside `W` needs deletion. For `w in W_i`,
  `N(w) subset A_{i-1} cup A_{i+1} cup E`. Since `W_{i+-1} subset A_{i+-1}`, the number of missing
  `T`-edges at `w` inside `W` is at most `q_i - deg(w) + |N(w) cap E|`. Summing over `w in W` and
  halving:
  `missing_W <= (1/2)[ sum_v |deg(v) - 2N/n| + ceil(N/n) ||r||_1 + sum_{v in E} deg(v) ]`
  `<= (1/2)[ sqrt(M eps) N^2 + (2hN^2 + 2nhN) + n h N^2 ]`.
  This uses Cauchy-Schwarz, `sum_v |deg(v) - 2N/n| <= N sqrt(N * M eps N) = sqrt(M eps) N^2
  = hN^2/(n sqrt 2)`, which is correct.

Total, after absorbing the additive terms with `n/4 <= hN/(4 sqrt(2M))` and `nhN <= hN^2/(n^2 sqrt(8M))`:

    ed(G) <= [ n^2/2 + n + 1 + 1/(2 sqrt2 n) + 1/(4 sqrt(2M)) + 1/(n^2 sqrt(8M)) ] h N^2,

which is at most `32.56 h N^2` for `n = 7` and at most `50.55 h N^2` for `n = 9`. Both are below
`n^2 h N^2` (49 and 81) and below the candidate's `n(n+1) + (n+2)/2` (60.5 and 95.5).

## 5. Final constants

| n | M_n | sqrt(2 M_n) | Case 2 factor | Case 1 factor | certified `C_n = n^3 sqrt(2 M_n)` | candidate `C_n` (also valid) |
|---|-----|-------------|---------------|---------------|-----------------------------------|------------------------------|
| 7 | 650 | 36.0555 | 32.56 | 49 | < 12368 | < 15270 |
| 9 | 2942 | 76.7072 | 50.55 | 81 | < 55920 | < 65930 |

So `ed(G) <= C_n sqrt(eps) N^2` for all `N` and all `eps >= 0`. Exponent `1/2`: **PASS**.
Constant: **PASS** after the explicit repairs in 4.3 and 4.4.

## 6. Line-by-line summary of the prompt's check-flags

| Flag | Result |
|------|--------|
| `ed(G) <= N^2/2` for every `G`, including small `N` | True (`<= C(N,2)`; a balanced blow-up exists for all `N`) |
| At most 2 neighbours on `C`, including vertices on `C` | True (vertices on `C` have exactly 2, since `C` is chordless) |
| `l = n` | True (`2n^2/(2n-1) < n+1`) |
| `|E| <= n h N` | True |
| Distance 2 only; distances 3 and 4 on `C_9` | Distance 2 only, for `n = 7` and `n = 9` (machine-checked) |
| No edges inside a class or between non-consecutive classes | True for both `n` (machine-checked) |
| `sum |q_i - 2N/n| <= 2nhN` | True (`deg(c_i) = q_i + e_i` exactly) |
| `|a_i - N/n| <= nhN` | True (inverse entries are `+-1/2`, exact) |
| `sqrt(eps) N >= 1` | True for any `N`, using integrality of `N^2 - n^2 D_2` |
| Moves `<= n(n+1) hN` | True, but only via the 4.3 argument (Catch A) |
| Missing edges `<= (n+2)/2 hN^2` | Not certified as stated; the honest bound is `(n+2+1/(n sqrt2))/2 hN^2 + nhN` (Catch B) |
| Final `[n(n+1) + (n+2)/2] h N^2` | True; improves to `n^2 h N^2` overall |
