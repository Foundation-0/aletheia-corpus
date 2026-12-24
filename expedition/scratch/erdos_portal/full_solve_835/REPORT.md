# Erdos #835 (LPI-129): PARTIAL_UNSOLVED

**Result.** At the first open parameter \(k=16\), a full colouring could
have a ground-set symmetry group of order at most 21, and no nonidentity
point permutation could fix every colour. A cyclic construction here
colours a compatible domain of 5,474 of the 601,080,390 required 16-sets.
Neither result decides the existential question.

## The statement, verbatim

> Does there exist a $k>2$ such that the $k$-sized subsets of $\{1,\ldots,2k\}$ can be coloured with $k+1$ colours such that for every $A\subset \{1,\ldots,2k\}$ with $\lvert A\rvert=k+1$ all $k+1$ colours appear among the $k$-sized subsets of $A$?

The ranked JSON record, ranked Markdown section, and extracted live record
agree. `source_record.json` preserves the last of these, with all nine
comments, zero proof claims and zero expositions, dated 2026-12-18.
The source is [Erdos and Rosenfeld, as indexed in Er74d, p. 283](https://www.erdosproblems.com/835).
Two distinct blocks are forbidden to share a colour if their intersection
has size \(k-1\), since their union then has size \(k+1\). Conversely this
pair condition forces every required set to be rainbow. Disjointness is
not the conflict condition; in the surviving even cases complementary
blocks must have the **same** colour.

The \(k+1\) extensions of any fixed \((k-1)\)-set also form a clique.
Consequently the colours partition the blocks into \(k+1\) Steiner systems
\(S(k-1,k,2k)\), and conversely such a partition works. No isomorphism
or symmetry of these systems is assumed. At \(k=16\) each would have
35,357,670 blocks. Derivation at a fixed 11-set would already partition
all five-sets on 21 points into 17 systems \(S(4,5,21)\). Derivation is
a **necessary** condition, not an arbitrary lifting theorem.

## Evidence and traps

- Posts 2641 and 3782: Ma--Tang exclude composite \(k+1\); the exact
  recursive Johnson bound likewise stalls in the prime cases. Post 2627
  explicitly retracts the apparent extension to almost all \(k\le500\)
  because it used inexact arithmetic. Post 2644 proposes monotonicity,
  not a proof for prime \(k+1\).
- The source records \(3\le k\le8\) as excluded, including the prime
  cases \(k=4,6\); \(k=2\) is outside the question. Post 6580 explains
  why \(k=10,12\) would imply the known nonexistent \(S(4,5,15)\) and
  \(S(4,5,17)\). Together these dispose of every \(3\le k\le15\).
  Posts 4769 and 6746 discuss, then prove, complement closure.
- Post 9122 reports no **single system** invariant under AGL(5,2) or
  PGL(2,31). The reported (16-set, 15-set) orbit counts are (38,30)
  and (20,636,19,234), respectively. Its undecided single-system cases
  PSL(2,31), A-Gamma-L(1,32) and AGL(1,32) have 21,213, 60,714 and
  304,174 variables after complement identification. These are reported
  frontiers, not computations reproduced here. Post 9219 rules out
  orders 19,23,29,31 for symmetry of a **partition**, even up to
  permuting its colours. It does not dispose of the undecided
  single-system instances.
- The group proof in `SYMMETRY.md` includes the separately published
  involution obstruction, derives an all-\(k\) necessary condition on
  prime-order colour-fixing symmetries, and gives the full \(k=16\)
  order bound. `symmetry_sieve.py` reproduces the small cycle-type table.
  No claim of priority is needed. At \(k=16\), looking for a partition
  into 17 unions of orbits of the **same nontrivial point group**, with
  each colour fixed, cannot succeed. If all colours are translates of
  one class under a ground group, only the cyclic order-17 case survives.

## Construction attempted

Write the points as \(M=\mathbb Z/17\) and \(F=\{17,\dots,31\}\).
Let translation on \(M\) fix \(F\) pointwise and translate the colours.
Every 16-set has a free translation orbit. Picking one representative
from each orbit for colour zero and covering every 15-set exactly once
would be a **full solution**. Without further reductions this exact-cover
instance has 601,080,390 candidate rows, 35,357,670 orbit constraints
and 565,722,720 incidence constraints. It was **not** run.

Instead fix \(16-b\) sites of \(F\) inside a block and contract them. For
\(b=2,3,4,5\) the remaining points are \(M\) plus \(b-1\) fixed sites.
On these points a valid cyclic colour-zero family must select exactly one
\(b\)-set per translation orbit and cover each \((b-1)\)-set exactly once.
The two constraints suffice at that derived level: translating the family
produces the other 16 disjoint Steiner systems. This cyclic derived
five-set approach also appears in the
[Bertram working report](https://github.com/dennisonbertram/erdos-835-conjectural-resolution).

`orbit_search.cpp` uses integer-only Algorithm X with dancing links.
For additional local symmetry, let multiplication by \(3^{16/s}\bmod17\)
act on \(M\), for \(s=2,4,8,16\), with a specified permutation on the
\(b-1\) fixed sites. Colour zero is invariant under this multiplier. A
candidate row is then a whole multiplier orbit of blocks. It is discarded
if an original constraint repeats; otherwise it covers whole orbits of
constraints. This gives an ordinary zero-one exact-cover system. These
extra even-order symmetries are imposed **only on derived designs**. A
local design need not retain them in a full extension.

| Search | Exact frontier on this run |
|---|---|
| Plain cyclic, \(b=2\) | Found the nine representatives in 9 nodes; the checker expands all 153 edges on 18 points and verifies all 18 rainbow stars. |
| Plain cyclic, \(b=3,4,5\) | Respectively 1,000,000 / 300,000 / 300,000 nodes; maximum depths 50/57, 137/285, 205/1197; budget reached in all three runs. |
| Multiplier sweep plus one alternate row order | 32 runs: 1 found, 27 exhausted with no cover under their specified action, 4 budget-limited. Every file `a{b}_{s}_{cycles}.txt` gives matrix dimensions, budget, nodes and depth. Cycle digits are lengths on the fixed sites. |
| \(b=3,\ s=2\), two fixed sites interchanged | **Found** 57 representative triples, in 33 multiplier bundles and 1,350 nodes. Independent expansion verifies all 969 triples on 19 points and every one of their 171 rainbow two-point stars (`a3_2_2.txt`). |
| Budget-limited multiplier/alternate cases | \(b=3:(1,11)\), 3,000,000 nodes; \(b=4:(2,21)\), \(b=5:(2,22),(4,4)\), 300,000 nodes each. |
| Lift of that specific triple system to \(b=4\) | `ext3_cyclic.txt`: 3,933 candidate rows, 1,425 columns, 4,000,000 nodes, max depth 162. `ext3_reflect.txt`: 1,645 bundle rows, 744 columns, 4,000,000 nodes, max depth 110. Neither run decided existence of the lift. |

## Joining the triple certificate to the 32-point domain

Normalize \(c(F\cup\{x\})=x\). For each \(i\in F\), the blocks with
exactly two moving points and missing \(i\) must be coloured. The pairs
of moving points of colour zero form a perfect matching on \(M\setminus\{0\}\):
at the star obtained by adjoining \(x\) to \(F\setminus\{i\}\), the
single-moving-point block already has colour \(x\). Each matching must
contain one representative of each undirected difference \(1,\dots,8\),
so that its translates partition the edges on \(M\). Over all 15 missing
sites these matchings must be disjoint: blocks with the same edge and
different missing sites are adjacent. This is exact cover of 120 edges
by 15 matchings; the enumerator produces 3,857 candidate matchings.

The unseeded cover `outer.txt` took 1,591 nodes. More usefully, the two
matchings prescribed by the verified triple system **also extend** to
such a cover (`join.txt`, 166 nodes). Assign the other 13 fixed sites
arbitrarily to its remaining matchings. The triple system can now be
used on all blocks containing those 13 fixed sites; add complements of
all assigned blocks. The two constructions agree on their overlap.
`check_local.py` reconstructs this join, checks colours on the overlap,
and tests **every incident pair** within the resulting domain via its
common 15-set.

The joined domain has \(2(17+15\binom{17}{2}+\binom{17}{3})=5,474\)
blocks. Exactly 528 of its nonempty 15-set stars already have all 17
colours. Every other tested star has distinct colours, but missing blocks
were **not** treated as satisfying the full problem. The 30 negative
controls in `local_checks.log` delete or duplicate edges in each of the
15 unseeded matchings; all were rejected. They test the local certificate
reader only. A global permutation of colour names is not a negative control.

## Replay and limits

From this directory, `python -B check_local.py` checks the saved positive
certificates, and `python -B symmetry_sieve.py` prints the arithmetic
part of the symmetry proof. To reproduce the key searches without
overwriting evidence:

```sh
g++ -std=c++20 -O3 -Wall -Wextra -pedantic orbit_search.cpp -o search
./search affine 3 2 2 2000000
./search join a3_2_2.txt 500000
./search extend3 1 a3_2_2.txt 4000000
./search extend3 2 a3_2_2.txt 4000000
```

For the remaining runs use `./search outer BUDGET`, `./search b BUDGET`
or `./search affine b s CYCLES BUDGET` with the parameters in the saved
headers. A node budget is not an UNSAT certificate. No SAT instance for
the unrestricted 32-point question was decided, no construction for a
larger \(k\) was found, and no proof excludes all prime-minus-one
parameters. No Lean closure, full-witness oracle or R4 parity is claimed.
