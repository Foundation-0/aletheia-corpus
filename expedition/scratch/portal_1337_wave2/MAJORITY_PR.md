# PR-only result on majority coloring

[PR 2490](https://github.com/1337isnot1337/solved-conjectures/pull/2490) at `6bd2d3e4b0725217198f046975dbc5c631ce8cfb` targets research. Its older tournament claim is separate. Since 2026-12-15T22:22:14Z the PR adds 19 nonmerge commits plus 7 merges after excluding research ancestry. There are 77 distinct paths across those nonmerges and 75 remain in the net PR change for this window. The extra two are the superseded degree-81 argument and checker. The [issue](https://github.com/1337isnot1337/solved-conjectures/issues/2572) and [formalization guide](https://github.com/Clear1nsight/solved-conjectures/blob/6bd2d3e4b0725217198f046975dbc5c631ce8cfb/research/majority-three-coloring/REGULAR-LEAN.md) leave the unrestricted regular question open. All N0 results below are upstream claims. N1 denotes a local derivation relative to this snapshot. No world priority claimed.

## N1. At least 117 negative scores at order 16

The [order-16 calculation](https://github.com/Clear1nsight/solved-conjectures/blob/6bd2d3e4b0725217198f046975dbc5c631ce8cfb/research/majority-three-coloring/REGULAR.md#order-16) concerns simple loopless digraphs with indegree and outdegree five. For a six-set S, let X,T count members with at least three, respectively exactly two, successors in S. Let Y,Z count nonmembers with five, respectively zero, successors **outside** S. Put

    W = 9(X−1) − 3 binom(X,2) + 3 binom(Y,2) + TZ.

For unordered centers u,v let a,b indicate the two possible arcs between them and c count common successors. Their closed outgoing neighborhoods have size six and overlap ℓ = a+b+c. Over the 8008 six-sets let H,P count sets with both centers in X, respectively both in Y, and J those with one in T and one in Z. Put G = 3(H−P)−J. The source's pair table (columns c increasing from zero) gives

| a+b | G | δ = 4G−33(ℓ−1) |
|---|---|---|
| 0 | 0, 0, 22, 48, 57, 33 | 33, 0, 55, 126, 129, 0 |
| 1 | 0, 47, 97, 129, 33 | 0, 155, 322, 417, 0 |
| 2 | 105, 243, 317, 357, 303 | 387, 906, 1169, 1296, 1047 |

So the best coefficient in the **pair table** inequality G ≥ λ(ℓ−1) is 33/4, attained at ℓ=5. There is further mandatory slack. Each site belongs to six closed neighborhoods. Thus for each u the 15 entries sum to 30 in ℓ and to 15 in ℓ−1. Their total δ is 1 modulo 4. The only possible total below 121 is 33, since the only positive summands below 121 are 33 and 55. Such a row has one ℓ=0, four ℓ=5 and ten ℓ=1.

Call such a row good. Form its block of five centers, itself and its four ℓ=5 neighbors. Intersecting good blocks coincide. Indeed, the common member shows that the two good centers' closed neighborhoods overlap in at least four sites. If distinct, their overlap must then be five. Applying the same argument to either center and each member of the other's block proves equality. Three disjoint blocks would leave one center z. In each block, z overlaps the good center in at most one site and its other four members in at most two each. Hence its total ℓ−1 is at most 12, impossible. This limits the number of good rows to ten.

Consequently Σδ over unordered pairs is at least (10·33+6·121)/2 = 528. Using Σℓ=240, ΣX=16(10·45+5·10+1)=8016 and ΣW=9(8016−8008)−ΣG gives

    ΣW ≤ 72 − [33(240−120)+528]/4 = −1050.

Since W ≥ −9, at least 117 six-sets have negative score, improving the 72 implied by −648. For X in 1…6 the first two terms already sum to a nonnegative number, so each negative score supplies a feasible initial class passing the paper's residual profile condition. This does not recheck the separate C++ split enumeration or prove that 117 is optimal. The local change affects `REGULAR.md` lines 55–96 and `check_regular_five.py` lines 31–62.

## N1. The marked five-regular criterion permits three-element lists

The [marked proof](https://github.com/Clear1nsight/solved-conjectures/blob/6bd2d3e4b0725217198f046975dbc5c631ce8cfb/research/majority-three-coloring/REGULAR-DIGONS.md) assumes ordinary colors. Assign each arc xy a permutation p_xy of three symbols and call it matched at c if c(y)=p_xy(c(x)). Require p_yx=p_xy⁻¹ on digons. Let h count digons at a vertex, r and s count marked outgoing and incoming **single** arcs. Then h+s ≥ 1+2r everywhere suffices for at most two outgoing matches per vertex, including the case of a digon at each vertex with no marks.

**Proof.** Minimize lexicographically the number of matched unordered adjacent pairs excluding marked singles, then matched digons, then matched marked arcs. Let g be such a starting labeling. Reciprocity makes the first two counts well defined. Each counted neighbor matches exactly one possible label at the vertex, including when the edge points inward. The three local counts sum to 10−h−r−s ≤ 3(3−r). At a primary minimum a bad vertex has at least three outgoing matches, forcing all three local counts to equal 3−r, equality in the degree inequality, every marked successor matched, and no matching incoming unmarked single arc. Thus any relabeling there preserves the primary minimum.

At a vertex tight in h+s=1+2r, h≤3 follows from h+r≤5. At g it has at most one matched digon. Two would imply r≥1, so both already exhaust the primary minimum 3−r, all three choices tie there, and a change avoids every digon, contradicting the second objective. If one digon matches and this vertex is bad at g, all choices tie on the primary count. The secondary minimum forces h=3 with one digon per label. Then r=1,s=0 or r=2,s=2. In either case an alternative matches at most ⌊s/2⌋ incoming marks, removes all r matched outgoing marks and improves the third objective. Thus this vertex is good at g.

While a bad vertex exists, change its label to a different one avoiding its initial label. In a hypothetical nonempty closed segment each moving vertex alternates between its two noninitial labels. On departures from both labels it needs at least six matches in total from five successors. A successor matching on both must move and the permutation takes the two noninitial labels onto its two noninitial labels. Hence the omitted labels match at g. Among moving vertices keep arcs matched at g. This directed subgraph has minimum outdegree at least one. Its single arcs have no directed cycle. The first vertex of such a cycle to change in the entire run would have a matched single predecessor, necessarily marked. That predecessor can never leave its initial label because the changed endpoint never returns to the matching label.

A sink x among the kept singles therefore has exactly one kept successor, a digon partner y. It matches y at every departure by pairing that departure with one from the other label. After each departure y must change before x can move again. Hence y has departures from both of its noninitial labels mismatching x, using reciprocity. Among its other four successors at least two must match on both departures, so each supplies an additional matched arc at g. This makes y bad at g despite its matched digon, contradicting the preceding paragraph. Finiteness forces termination.

For actual lists, on each unordered adjacent pair extend the partial matching of common colors to a bijection of the local labels and use its inverse in the opposite direction. Every true color match is counted. No conclusion here for unrelated permutations on opposite arcs. The finite permutation checks test the local implication and its boundary. The proof supplies the all-order argument. This combines the existing omitted-label argument in `Incident.lean` with `Marked.lean`, which fixes the identity scheme. No claim that the extension has been formalized.

The bounded prior-art check covered the PR's regular notes, revision history of the relevant terms and [issue 2572](https://github.com/1337isnot1337/solved-conjectures/issues/2572), and a targeted search on regular digraphs, list majority and digons. [Anastos et al.](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v28i2p31) discuss the regular obstruction. [Majority choosability of digraphs](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v24i3p57) concerns general list bounds. No matching statement of either refinement was found in this limited search.

## N1. A tighter paired estimate for threshold 39

In the [paired argument](https://github.com/Clear1nsight/solved-conjectures/blob/6bd2d3e4b0725217198f046975dbc5c631ce8cfb/research/majority-three-coloring/REGULAR-PAIRED.md), write V for the average of the two conditional survival probabilities given respectively 38 hits of each target among the same 76 trials, divided by unconditioned survival. Use the very same integer multipliers. These bounds require the [degree-77 induction's](https://github.com/Clear1nsight/solved-conjectures/blob/6bd2d3e4b0725217198f046975dbc5c631ce8cfb/research/majority-three-coloring/REGULAR-77.md) hypotheses on costs after previous suppressions, with threshold 39. Terminating decimals here are rational numbers.

| One-label price R | Source bound | Revised upper bound, rounded up |
|---|---|---|
| 1.0263 | 2.295 | 2.294283941812 |
| 1.0264 | 2.297 | 2.296174966058 |
| 1.0268 | 2.304 | 2.303743113843 |

Let g_d be the normalized survival after suppressing label 2 (the local third color) at a uniform d-set. Thus g₀=1, g_d≥1 and g_{d+1}≤R g_d. For any failed draw let t count positions whose suppression alone restores survival. Fix one initially violated constraint. Any such position must be its center or, when exactly 39 active trials match, one of those 39 trials. Thus t≤40. A uniform triple containing any one of these positions suffices by monotonicity. For 1≤t≤40 the probability of this divided by t/76 has minimum

    h = min (76/t) [1−binom(76−t,3)/binom(76,3)] = 1579/925.

Average over draws, with zero contribution required at t=0. This gives g₃≥1+h(g₁−1). It uses the actual threshold. Separately, at any fresh site, sum the three survival probabilities after suppressing a pair of labels. Two pairs contain the drawn label, giving full suppression, while the third leaves that draw's status unchanged. Hence the cost of full suppression is bounded by K=(3L−1)/2=43/40 for L=1.05. This last step also appears in `PairedSites.lean`.

Write α=2.303470247368676, δ=1.0268−R, and let M₀,M₃,M₄,M₁₁ be the four singleton mark multipliers in units of 10⁻¹². The first three use label 2, the fourth label 0. Before charging the coefficient deficit, the singleton terms added to α are bounded above by

    M₀(g₁−R−δ) + M₃(g₄−R g₃−δ g₃) − δ M₄ g₄ − δ M₁₁.

The coefficient of g₄ is nonnegative, so substitute R g₃. With B=M₃+R M₄, the new coefficient of g₃ is −δB. Substitute the triple lower bound. The coefficient of g₁ is now M₀−δhB≥0, so substitute R. This proves

    V ≤ α − δ [M₀+M₁₁+B(1+h(R−1))] + ε K^76.

The residual ε is the total normalized negative coefficient after eliminating interior profiles. Every profile value is between zero and K^76. Each difference in distinct labels is nonnegative by factoring the three decreasing tests after fixing exterior draws and positions. The replay finds no negative interior coefficients. The two prices for singletons and pairs are required throughout the suppressions. No degree range changes. This refinement was absent from the paired note, checker and history inspected. A limited literature search also found no matching estimate for these multipliers.

## N0. Source inventory and boundaries

In `research/majority-three-coloring/` the full static read covered the updated README and 11 current REGULAR notes, all 10 current Python checkers and the C++ checker listed below, plus both superseded degree-81 files at `bb244f30b^`. The 46 new Lean files in `lean/Conjectures/MajorityRegular.lean` and its companion directory were read statically, including the profile data. The remaining five paths are changes to `docs/formalization.md`, `docs/lean-status.md`, `lean/Conjectures.lean`, `lean/ProofAudit.lean` and `scripts/verify_lean.sh`, inspected at the delta level. No upstream code was executed. The author describes partial replay in REGULAR-LEAN. No kernel validation here. Upstream Python programs require debug checks enabled. The lists checker seeds a root via a floating computation then brackets it with integer inequalities. Its output formatting and that of other checkers are outside this pass's proof evidence.

* **REGULAR, REGULAR-LEAN, REGULAR-DIGONS.** Finite loopless simple digraphs allow both orientations on a pair. Majority means ≤⌊outdegree/2⌋ matches. For a local threshold t with d⁺<2t and d⁺+d⁻≤3t one can avoid t outgoing matches even for independent arc permutations. Minimize matched arcs, then forbid initial labels on bad moves. This covers regular k=0…4 and 6. The upstream degree-five marked theorem concerns ordinary labels. Hall's perfect matching permits lifting odd degree to the next even degree while preserving class sizes and lists. The reduction to 36 odd degrees 5,7,…,75 is conditional. No solution to the general regular question follows. For odd k≥77 the high-degree window uses d⁺∈{k,k+1}, d⁻≤k+1 and arbitrary three-lists. At k≥83 arbitrary arc permutations work too.
* **`check_regular_five.py`, `check_regular_seventeen.py`, `check_regular_split.cpp`.** Equitable ordinary coloring at degrees 5,6 through order 17. Use density 5>7n/17 through 12. At 13–15, first-class expectations are 32/33, 134/143 and 165/182. The order-13 split expectation is ≤32/35. At 16 use W above. At 17 the quadratic in (X,V₄,Y₃,Y₄,Y₅) counts internal ≥3 and ≥4, plus external exact counts 3,4,5. Over 16 pair types the maximum adjusted sum is −2529056 with correction coefficients 4623 and 2450. There are 38572 balanced profiles. Residual sets of 10 and 11 sites admit 126 and 462 balanced splits. Rows of lengths 3,4,5 exclude respectively 6,21,45 or 28,91,181. The search uses 8 and 10 dominating strings plus twin and union pruning. The 15h strongly connected family has h bad vertices at every minimum cost 7h, versus majority minimum cost 8h. The 12-site first-class obstruction excludes all 4096 subsets under the stronger two-sided rule, while admitting a coloring.
* **REGULAR-WALKS, `check_regular_walks.py`.** Distinct directed walks with the same endpoints, allowing length zero, must have combined length ≥g. For odd k and the next even, sufficient g are 3→11, 5→13, 7–11→14, 13–15→15, 17–19→16, 21→17, 23→19, 25→20, 27→22, 29→25, 31–33→29, 35→21, 37→19, 39→17, 41→15, 43–45→13, 47–53→11, 55–63→9, 65–85→7 and 87–147→5. Degrees 0–2 are automatic. The independent endpoint uses 6·150²·binom(149,75)·2⁷⁴<3¹⁴⁹. Two random palette constructions switch at 33. The support test uses (b+1)zF′(z)<1 at z=1+1/b with outward rounding to 10⁻¹²⁰. These are sufficient bounds.
* **REGULAR-LISTS, `check_regular_lists.py`.** For minimum outdegree r odd ≥123 and maximum indegree B use e·pᵣ((r+2)B+3)≤3 with pᵣ the Bin(r,1/3) upper tail starting at (r+1)/2. This includes (123,129). Windows 113,115,…,121 use 101/100, overlap cost 8/25, widths 2,3, factors 16/25 and 24/25 and scale 2⁴⁸. **REGULAR-WEIGHTED, `check_regular_weighted.py`** gives alternative list bounds at 79,81,83,85 with budgets (10⁷X,10⁷Y,1000L) respectively (12400,2686,1046), (9800,2295,1040), (9200,2200,1040), (8200,2160,1040).
* **REGULAR-PIVOTAL.** For k=2s+1 the pivot fixes two labels and requests s hits among m active positions with probability b(m,s)/9 for binomial mass b at parameter 1/3. Cumulative and maximal weights X,Y price deletion and trimming at P=1/(1−X), Q=1+YP. With d marks, n=m−d and r=s−d use g₀=0, (n−j)g_{j+1}=1+2jg_j for j<r, zero above r. For H=max g and binomial CDF F the price is bounded using b(m,s)L^(2+d)(1+nH(L−1))/(9F(m,s)). For s≥42 use L=259/250, X=7500/10⁷, Y=(1634/10⁵)/(k+1). Base d=19, r=23 with denominator 65!, sum and peak 7397 and 1889 units. Old rows grow by at most 2L/3 and the last by 8L/9.
* **REGULAR-83, `check_regular_83.py`.** At s=41, d=18, nine-site averaging gives ρ=791/1000, K=529/500, L=519/500. Long rows m=75…82 use ≤53/5 exceptional occurrences on average and slope 0.0309. Sum 8349 of 8350 units and peak 2118 versus 2227 before averaging. **REGULAR-79, `check_regular_79.py`.** At s=39,40 a list disagreement persists across the intersection, allowing exact-count erasure. Independent permutations need not satisfy that implication. Sixteen plans with d=0,5,14 cover m=77…80 with caps 35,31,38,35. Short rows use d=19. With X=12500/10⁷, Y=2770/10⁷ or 2700/10⁷, L=131/125, ρ=173/200 the sums are 12479 and 11615 units. This replaces REGULAR-81 and `check_regular_81.py`, four plans with d=0,5,15, cap 33.2 and sum 10133 of 10160 units.
* **REGULAR-77, REGULAR-PAIRED, `check_regular_77.py`, `check_regular_paired.py`, `check_regular_77_lean.py`, `regular-paired.txt`.** Direct suppression at s=38 uses X=0.00126, T=0.000319, T′=0.000245, L=1.05, R=1.0263. Equation (10) gives a min-plus recurrence on increasing subsets of 0…37 ending at m for m=68…76 and width below 24. Wider rows use a direct estimate. This is a finite Bellman operator, with no reset or resolvent consequence established. The Lean variant uses 25 plans at m=71…76, ρ=17/20, R=1.0264, K=1.075, K₀=1.076, sum 13003 of 13100 units and paired price ≤306512419/10¹². In the paired dual, 2659 input lines give 1 base, 7 mark, 820 first and 1831 second differences. The profile comparison uses 37415 triples at totals 62…76, including 28636 interior ones. Radix 2²⁵⁶ encodes Lean's planes. The independent replay below works with individual triples.

<details>
<summary>Independent paired replay in exact integers and fractions</summary>

Use the repository root at the pinned PR commit above, or a directory containing just the two named files under the same relative paths. Both raw hashes are checked. Run this block via standard input to each of `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error` with `PYTHONDONTWRITEBYTECODE=1`. All three passed here with the two reads supplied by the pinned Git blobs. The replay covers the dual data, decimal packing, residual and revised bounds. It does not check the 25 transfer plans, invoke Lean or execute upstream code.

```python
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import comb
from pathlib import Path
import re

def need(ok):
    if not ok:
        raise ValueError("inconsistent paired certificate")

def read(path, digest):
    raw = Path(path).read_bytes()
    need(sha256(raw).hexdigest() == digest)
    return raw.decode()

rows = read("research/majority-three-coloring/regular-paired.txt",
            "92f735f3f154d3d1722d771a9d3662359893b011bc6874408ac3de31e2feeda7")
data = read("lean/Conjectures/MajorityRegular/ProfileData.lean",
            "0342fb481e47171d6d98f68cc0361e49443ae81692b13eaa3e2861fc6d404dfc")
basis = [(0,), (1,), (2,), (0, 1), (0, 2), (1, 2)]
sparse, mark, coeff = {}, {}, {}
unit = 2**38 * 3**76 * 10**18

def distribution(count, hidden):
    # Multiply 76 linear factors, setting hidden variables to 1.
    poly = {(0, 0, 0): 1}
    for r in range(76):
        nxt = {}
        for (i, j, k), mass in poly.items():
            children = ((i+1, j, k), (i, j+1, k), (i, j, k+1))
            for label, child in enumerate(children):
                p = (i, j, k) if r >= 76-count and label in hidden else child
                nxt[p] = nxt.get(p, 0) + mass
        poly = nxt
    need(sum(poly.values()) == 3**76)
    return poly

def add(p, amount):
    coeff[p] = coeff.get(p, 0) + amount

def difference(p, axes, amount):
    for bits in product(*(range(2 if i in axes else 1) for i in range(3))):
        q = tuple(x+y for x, y in zip(bits, p))
        add(q, amount if sum(bits) % 2 else -amount)

base = 0
for line in rows.splitlines():
    tag, *fields, value = line.split()
    v = int(value)
    need(v > 0)
    if tag == "base":
        base += v * 10**6
    elif tag == "mark":
        mode, index = fields
        d = int(index)
        hidden = {"one2": (2,), "one0": (0,), "both0": (1, 2)}[mode]
        cost = 50000 if len(hidden) == 2 else 26800
        if len(hidden) == 1:
            mark[d] = F(v, 10**12)
        base += v * cost
        for count, price in [(d+1, 10**6), (d, -(10**6+cost))]:
            for p, c in distribution(count, hidden).items():
                add(p, v * price * c * 2**38)
    else:
        i, j, k, *indices = map(int, fields)
        axes = tuple(sorted(indices))
        need(i+j+k+len(axes) == 76 and len(axes) == {"first": 1, "second": 2}[tag])
        sparse.setdefault(77*basis.index(axes)+i, []).append((j, v))
        difference((i, j, k), axes, v * (unit//10**12))

encoded = {}
for key, items in sparse.items():
    digits = "".join(f"{v:012d}{j:02d}" for j, v in sorted(items, reverse=True))
    encoded[key] = int(digits + f"{len(items):02d}")
packed = {int(k): int(v) for k, v in re.findall(r"\| (\d+) => (\d+)", data)}
need(encoded == packed and len(packed) == 204 and len(rows.splitlines()) == 2659)
for p, c in distribution(0, ()).items():
    add(p, base * c * 2**38)
for j in range(39):
    add((38, j, 38-j), -comb(38, j) * (unit//2**38))
for (i, j, k), c in tuple(coeff.items()):
    add((j, i, k), c)

loss = 0
need(all(62 <= sum(p) <= 76 for p in coeff))
for n in range(62, 77):
    deficit = 0
    for i in range(n+1):
        for j in range(n+1-i):
            p = i, j, n-i-j
            v = coeff.get(p, 0)
            if n < 74:
                need(v >= 0)
                difference(p, (0, 1, 2), v)
                need(coeff[p] == 0)
            else:
                deficit += max(0, -v)
    need(10**6 * deficit <= {74: 1, 75: 2, 76: 1}.get(n, 0) * unit)
    loss += deficit
epsilon = F(loss, 2*unit)
need(epsilon < F(1120, 10**9))
alpha = F(base, 10**18)
print(alpha, epsilon)
h = min(F(76, t) * (1-F(comb(76-t, 3), comb(76, 3))) for t in range(1, 41))
need(h == F(1579, 925))
for raw, limit, new in [(10263, 2295, 2294283941812), (10264, 2297, 2296174966058),
                        (10268, 2304, 2303743113843)]:
    r, gap = F(raw, 10000), F(10268-raw, 10000)
    growth = F(43, 40) if raw == 10264 else F(21, 20) * F(10268, 10000)
    need(alpha - gap * sum(mark.values()) + epsilon * growth**76 < F(limit, 1000))
    b = mark[3] + r * mark[4]
    need(mark[3] >= gap * mark[4] and mark[0] >= gap * h * b)
    cost = mark[0] + mark[11] + b * (1 + h*(r-1))
    cap = alpha - gap * cost + epsilon * F(43, 40)**76
    need(F(new-1, 10**12) < cap <= F(new, 10**12))
    print(raw, new)
```

</details>

