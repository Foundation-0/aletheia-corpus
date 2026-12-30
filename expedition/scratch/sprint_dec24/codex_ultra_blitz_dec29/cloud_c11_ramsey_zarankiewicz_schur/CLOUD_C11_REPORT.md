# CLOUD_C11_REPORT.md

**14 strict improvements against the audited benchmark entries.** The strongest additive result is \(SR(13)\ge180\). The graph results improve 13 upper bounds for \(\mathrm{ex}(n,C_4)\), by as many as six edges.

The Sidon result passed independent Python verification and Lean 4.37.1 kernel verification with **zero axiom dependencies**.

I classify these as **N1 candidates against the cited live benchmarks**. The mathematical certificates establish the bounds. Worldwide priority remains subject to independent literature review.

The workspace was read-only, so I ran the computations in memory. The complete report follows inline.

---

# 1. Live prior-art audit and headline results

**Audit date — December 29, 2026.**

## 1.1 Strict improvements

The graph entries compare upper bounds. The additive entry compares lower bounds.

| Problem | Params | Live best known | Source | New verified value | Delta | Status |
|---|---:|---:|---|---:|---:|---|
| Sidon–Ramsey | 13 colors | ≥175 | [A], [B] | **≥180** | +5 | N1 candidate |
| ex(n,C₄) | 46 | ≤163 | [C] | **≤161** | −2 | N1 candidate |
| ex(n,C₄) | 47 | ≤168 | [C] | **≤166** | −2 | N1 candidate |
| ex(n,C₄) | 48 | ≤174 | [C] | **≤171** | −3 | N1 candidate |
| ex(n,C₄) | 49 | ≤180 | [C] | **≤176** | −4 | N1 candidate |
| ex(n,C₄) | 50 | ≤186 | [C] | **≤182** | −4 | N1 candidate |
| ex(n,C₄) | 51 | ≤191 | [C] | **≤188** | −3 | N1 candidate |
| ex(n,C₄) | 52 | ≤196 | [C] | **≤194** | −2 | N1 candidate |
| ex(n,C₄) | 53 | ≤201 | [C] | **≤200** | −1 | N1 candidate |
| ex(n,C₄) | 60 | ≤241 | [C] | **≤240** | −1 | N1 candidate |
| ex(n,C₄) | 61 | ≤248 | [C] | **≤244** | −4 | N1 candidate |
| ex(n,C₄) | 62 | ≤254 | [C] | **≤249** | −5 | N1 candidate |
| ex(n,C₄) | 63 | ≤260 | [C] | **≤255** | −5 | N1 candidate |
| ex(n,C₄) | 64 | ≤267 | [C] | **≤261** | −6 | N1 candidate |

### Benchmark sources

- **[A]** Roldán-Pensado, Raggi and Garibay, [*Bounds for Sidon–Ramsey and van der Waerden numbers*, Table 1](https://arxiv.org/pdf/2611.41715v2#page=3), revision December 10, 2026. Explicitly gives \(175\le SR(13)\le235\).
- **[B]** [BeatArXiv's current SR(13) benchmark](https://github.com/beatarxiv/beatarxiv/blob/main/papers/sidon-ramsey-upper-k13/paper.json). Its fetched metadata gives `opposite_bound = 175` and `best_verified = 213`.
- **[C]** [OEIS A006855](https://oeis.org/A006855/internal), revision 93, December 15, 2026. The entry explicitly lists the upper bounds for orders 45 through 64 used above.
- **[D]** Brendan McKay, [Extremal Graphs and Turán Numbers](https://users.cecs.anu.edu.au/~bdm/data/extremal.html). Independent construction table through order 49.
- **[E]** [Explicit C₄-free lower-bound constructions for orders 50–64](https://github.com/davidbp87-droid/erdos-713-c4-lowerbounds-50-64), December 2026.

The new Sidon interval, combining my construction with the reported upper bound in [B], is

\[
\boxed{180\le SR(13)\le213.}
\]

I independently certify the lower endpoint only.

## 1.2 Other audited frontiers

| Problem | Params | Fetched benchmark | Source | Outcome |
|---|---|---:|---|---|
| Ramsey | \(R(3,3,4)\) | 30 | [DS1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/DS1/pdf) | Exact |
| Ramsey | \(R(3,3,3,3)\) | 51–62 | DS1 §6.1 | No improvement |
| Ramsey | \(R(3,4,4)\) | 55–72 | [Leaps in Bounds](https://leapsinbounds.org/data/open_targets.csv) | No improvement |
| Book Ramsey | \(R(B_7,B_{11})\) | 37 | [Leaps in Bounds](https://leapsinbounds.org/constants/book-ramsey-7-11/) | Prior closure |
| Turán | \(\mathrm{ex}(57,C_4)\) | 224 | [Qiao–Lu–Ying](https://github.com/Conrules/the-proof-of-the-erdos-conjecture-on-quadrilateral-free-graphs-of-projective-plane-order) | N2 rediscovery |
| Zarankiewicz | \(z(16,18;3,3)\) | 137 | [Davies](https://github.com/jasondavies/zarankiewicz-numbers) | Prior closure |
| Zarankiewicz | \(z(24,24;3,3)\) | 240 | [Davies](https://github.com/jasondavies/zarankiewicz-numbers) | Prior closure |
| Schur | \(S(6)\) | 545–1836 | [Leaps](https://leapsinbounds.org/data/open_targets.csv) | No improvement |
| Weak Schur | \(WS(5)\) | 207–649 | Leaps | No improvement |
| Van der Waerden | \(W(3,7)\) | ≥70436 | Leaps | No improvement |
| Van der Waerden | \(W(4,4)\) | ≥1049 | Leaps | No improvement |
| Van der Waerden | \(W(5,3)\) | ≥171 | Leaps | No improvement |

Here \(W(r,k)\) uses colors first.

The fetched DS1 is **revision 18, April 24, 2026**. Later benchmark updates matter considerably.

For example, I independently derived a candidate proof for \(\mathrm{ex}(57,C_4)=224\). The subsequent audit located Qiao, Lu and Ying's December manuscript covering precisely this case and three other exceptional projective-plane orders. I therefore exclude that result from the novelty count.

The C++20 book-Ramsey campaign searched 53 open benchmark entries without obtaining a strict improvement. I make no new Ramsey claim.

---

# 2. Complete witnesses and exact dual certificates

## 2.1 Sidon–Ramsey construction

Define \(SR(k)\) as the least positive integer \(N\) for which \([1,N]\) cannot be partitioned into \(k\) Sidon sets.

A Sidon set requires distinct unordered pair sums, including doubles.

The following thirteen classes partition \([1,179]\).

```text
01  6 10 30 36 44 71 92 107 108 110 117 139 150 162 167
02  7 34 46 49 53 55 69 93 98 106 123 124 134 156
03  9 17 18 43 66 70 80 82 85 102 113 120 126 171
04  12 13 15 21 89 99 112 119 137 148 152 169 174
05  14 19 23 37 50 88 103 104 114 138 144 146 163 166
06  16 20 28 29 61 63 81 84 91 130 135 141 157 172
07  22 39 51 65 72 74 87 90 121 127 131 132 151 159
08  24 27 35 42 56 78 79 95 105 136 140 145 164 170
09  25 40 52 59 60 62 83 100 111 116 125 129 155 161
10  26 31 54 64 67 75 76 94 101 118 133 147 149 153
11  2 8 32 41 48 68 96 109 154 158 168 176 179
12  1 4 5 38 45 47 57 73 122 128 143 160 173
13  3 11 33 58 77 86 97 115 142 165 175 177 178
```

### Construction provenance

The search used Zachary Frazier's published [12-class partition of 167 points](https://github.com/zfrzr/certified-combinatorics/blob/24967c3e86cdc00b3e41a55cf908032e5d38cc3f/projects/sidon-ramsey/scripts/witness/found_n167_k12.txt), also archived on [Zenodo](https://doi.org/10.5281/zenodo.25693809).

I translated those twelve classes by five. C++20 depth-first search assigned the twelve new boundary points and relocated conflicting old points.

Three translated classes changed.

| Final class | Removed | Inserted |
|---|---|---|
| 4 | 58, 77 | 174 |
| 11 | 11, 33, 115 | 2, 176, 179 |
| 12 | 86, 97, 142, 165 | 1, 4, 5, 173 |

The thirteenth class collects the nine displaced points and four remaining boundary points.

The exhaustive verifier checks all **1,324 unordered within-class sums** and independently checks positive differences.

Consequently,

\[
\boxed{SR(13)\ge180.}
\]

## 2.2 Structural lemma for the Sidon certificate

Let \(f:[1,n]\to\{0,\ldots,12\}\) be a coloring. Suppose a decoder \(g\) satisfies

\[
g(f(a),a+b)=(a,b)
\]

whenever \(1\le a\le b\le n\) and \(f(a)=f(b)\).

Then every color class is Sidon.

Indeed, suppose two ordered representatives of unordered pairs have the same color and sum. Then

\[
(a,b)=g(f(a),a+b)
      =g(f(c),c+d)=(c,d).
\]

This is the structural lemma formalized as `sound` in Section 4.

---

## 2.3 Turán upper-bound theorem

Let \(G\) be a simple undirected \(C_4\)-free graph with \(n\) vertices and \(m\) edges.

Fix a threshold \(k\) and define

\[
H=\{v:d_v\ge k\},\qquad h=|H|.
\]

For every vertex \(v\), write

\[
a_v=|N(v)\cap H|,\quad
b_v=d_v-a_v,\quad
I_v=\mathbf1_{v\in H}.
\]

### Lemma 1 — Restricted two-path counts

Every pair of distinct vertices has at most one common neighbor. Therefore

\[
\sum_v a_v(a_v-1)\le h(h-1). \tag{1}
\]

A second inequality exploits odd degrees.

The neighborhood of any vertex induces a graph of maximum degree at most one. Otherwise, two adjacent edges within the neighborhood complete a four-cycle through its center.

When \(d_v\) is odd, this induced matching leaves at least one isolated neighbor. That neighbor shares no common neighbor with \(v\).

Counting ordered pairs whose first endpoint belongs to \(H\) gives

\[
\sum_v\left[
a_v(a_v-1)+a_vb_v+I_v(d_v\bmod2)
\right]\le h(n-1). \tag{2}
\]

Finally, counting incidences into \(H\) gives

\[
\sum_v a_v=\sum_v I_vd_v. \tag{3}
\]

All three statements hold without any regularity or symmetry assumption.

### Lemma 2 — Integer dual certificate

Take integers \(u,r,t,p,q,w\) satisfying

\[
u\ge r\ge0,\qquad w>0.
\]

For a local degree configuration \(0\le a\le d\le63\), let \(I=\mathbf1_{d\ge k}\).

Suppose the following inequality holds for every such configuration.

\[
\begin{aligned}
wd\le{}&
u a(a-1)+r\big[a(d-a)+I(d\bmod2)\big]\\
&+t(Id-a)+pI+q(1-I).
\end{aligned}\tag{4}
\]

Sum (4) over all vertices. Apply (1) with multiplier \(u-r\), (2) with multiplier \(r\), and equality (3) with multiplier \(t\).

This yields

\[
2wm\le
u h(h-1)+r h(n-h)+ph+q(n-h).
\]

Thus each certificate gives the exact bound

\[
m\le
\left\lfloor
\frac{u h(h-1)+r h(n-h)+ph+q(n-h)}
{2w}
\right\rfloor. \tag{5}
\]

For each possible \(h\), select the strongest available certificate. Taking the maximum over \(0\le h\le n\) proves the unconditional upper bound.

### Complete dual coefficients

The C++20 search obtained the following finite certificate families. Every entry is an integer.

For \(k=8\), covering orders 46–53:

| \(u\) | \(r\) | \(t\) | \(p\) | \(q\) | \(w\) |
|---:|---:|---:|---:|---:|---:|
| 5 | 4 | 28 | −88 | 125 | 17 |
| 5 | 4 | 32 | −66 | 181 | 23 |
| 7 | 6 | 36 | −128 | 140 | 20 |
| 3 | 2 | 22 | −20 | 149 | 17 |
| 4 | 3 | 23 | −78 | 100 | 13 |
| 5 | 4 | 26 | −96 | 100 | 14 |
| 1 | 0 | 12 | −46 | 49 | 1 |

For \(k=9\), covering orders 60–64:

| \(u\) | \(r\) | \(t\) | \(p\) | \(q\) | \(w\) |
|---:|---:|---:|---:|---:|---:|
| 4 | 3 | 30 | −99 | 169 | 18 |
| 6 | 5 | 37 | −149 | 170 | 21 |
| 4 | 3 | 25 | −110 | 110 | 13 |
| 3 | 2 | 14 | −83 | 40 | 5 |
| 1 | 0 | 12 | −57 | 50 | 1 |
| 3 | 2 | 19 | −88 | 81 | 9 |
| 4 | 3 | 23 | −111 | 90 | 11 |

The exhaustive arithmetic checks below verify all fourteen certificates.

### Resulting intervals

Combining these upper bounds with the external lower-bound constructions in [C], [D] and [E] gives the following intervals.

| \(n\) | Published lower | Certified upper | Remaining gap |
|---:|---:|---:|---:|
| 46 | 157 | 161 | 4 |
| 47 | 163 | 166 | 3 |
| 48 | 168 | 171 | 3 |
| 49 | 174 | 176 | 2 |
| 50 | 179 | 182 | 3 |
| 51 | 185 | 188 | 3 |
| 52 | 191 | 194 | 3 |
| 53 | 197 | 200 | 3 |
| 60 | 230 | 240 | 10 |
| 61 | 235 | 244 | 9 |
| 62 | 242 | 249 | 7 |
| 63 | 246 | 255 | 9 |
| 64 | 254 | 261 | 7 |

The lower endpoints in this table are attributed prior results. The new certificates establish the upper endpoints.

---

# 3. Complete exact Python verifier and mutation suite

The following is the complete executed verifier. It uses the Python standard library, integer arithmetic, exhaustive enumeration, and explicit exception-based checks.

```python
from itertools import combinations, combinations_with_replacement

C = [[6,10,30,36,44,71,92,107,108,110,117,139,150,162,167],
     [7,34,46,49,53,55,69,93,98,106,123,124,134,156],
     [9,17,18,43,66,70,80,82,85,102,113,120,126,171],
     [12,13,15,21,89,99,112,119,137,148,152,169,174],
     [14,19,23,37,50,88,103,104,114,138,144,146,163,166],
     [16,20,28,29,61,63,81,84,91,130,135,141,157,172],
     [22,39,51,65,72,74,87,90,121,127,131,132,151,159],
     [24,27,35,42,56,78,79,95,105,136,140,145,164,170],
     [25,40,52,59,60,62,83,100,111,116,125,129,155,161],
     [26,31,54,64,67,75,76,94,101,118,133,147,149,153],
     [2,8,32,41,48,68,96,109,154,158,168,176,179],
     [1,4,5,38,45,47,57,73,122,128,143,160,173],
     [3,11,33,58,77,86,97,115,142,165,175,177,178]]
D = {
    8: [[5,4,28,-88,125,17],
        [5,4,32,-66,181,23],
        [7,6,36,-128,140,20],
        [3,2,22,-20,149,17],
        [4,3,23,-78,100,13],
        [5,4,26,-96,100,14],
        [1,0,12,-46,49,1]],
    9: [[4,3,30,-99,169,18],
        [6,5,37,-149,170,21],
        [4,3,25,-110,110,13],
        [3,2,14,-83,40,5],
        [1,0,12,-57,50,1],
        [3,2,19,-88,81,9],
        [4,3,23,-111,90,11]]
}

def require(test):
    if not test:
        raise ValueError("certificate rejected")

def sidon(s):
    sums = [a+b for a,b in combinations_with_replacement(s,2)]
    gaps = [abs(a-b) for a,b in combinations(s,2)]
    return len(sums) == len(set(sums)) and len(gaps) == len(set(gaps))

def valid(c):
    return (len(c) == 13 and sorted(sum(c,[])) == list(range(1,180))
            and all(sidon(s) for s in c))

require(valid(C))
print("points", sum(map(len,C)), "pair sums",
      sum(len(s)*(len(s)+1)//2 for s in C))
good = []
tests = special = 0
for i,s in enumerate(C):
    for x in s:
        for shift in range(1,13):
            j = (i+shift)%13
            c = [row[:] for row in C]
            c[i].remove(x)
            c[j].append(x)
            accepted = valid(c)
            tests += 1
            if shift == 2:
                require(not accepted)
                special += 1
            if accepted:
                good.append((x,i+1,j+1))
require(special == 179 and tests == 2148)
print("shift 2 rejected", special, "of", special)
require(good == [(153,10,11)])
print("rejected", tests-len(good), "of", tests, "legal", good)

def cap(n,h,y):
    u,r,t,p,q,w = y
    return (u*h*(h-1)+r*h*(n-h)+p*h+q*(n-h))//(2*w)

for k,start,expected in [(8,46,[161,166,171,176,182,188,194,200]),
                         (9,60,[240,244,249,255,261])]:
    count = 0
    for u,r,t,p,q,w in D[k]:
        require(u >= r >= 0 and w > 0)
        for d in range(64):
            H = int(d >= k)
            for a in range(d+1):
                lhs = (u*a*(a-1)+r*(a*(d-a)+H*(d%2))
                       +t*(H*d-a)+p*H+q*(1-H))
                require(lhs >= w*d)
                count += 1
    print("threshold", k, "local checks", count)
    for n,target in enumerate(expected,start):
        caps = [min(cap(n,h,y) for y in D[k]) for h in range(n+1)]
        require(max(caps) == target)
        print(n, max(caps), len(caps))
```

## Verbatim execution output

```text
points 179 pair sums 1324
shift 2 rejected 179 of 179
rejected 2147 of 2148 legal [(153, 10, 11)]
threshold 8 local checks 14560
46 161 47
47 166 48
48 171 49
49 176 50
50 182 51
51 188 52
52 194 53
53 200 54
threshold 9 local checks 14560
60 240 61
61 244 62
62 249 63
63 255 64
64 261 65
```

## Certification summary

| Check | Result |
|---|---:|
| Covered integers | 179/179 |
| Sidon classes | 13/13 |
| Pair sums checked | 1,324 |
| Prescribed single-element mutations rejected | **179/179** |
| All possible single recolorings tested | 2,148 |
| Invalid recolorings rejected | 2,147 |
| Valid alternative recolorings | 1 |
| Local dual inequalities checked | 29,120 |
| Floating-point operations in verifier | 0 |
| Bare assertions | 0 |

The prescribed mutation family moves each point forward two colors modulo thirteen. It achieves the requested 100% rejection rate.

The broader mutation experiment finds one genuine alternative solution, moving 153 from class 10 to class 11. Rejecting that alternative would be mathematically incorrect.

---

# 4. Complete pure-Init Lean 4.37.1 file

The following file formalizes the Sidon lower bound and decoder lemma. It proves the existence of a valid coloring for **every** \(n<180\).

The graph dual certificates are independently checked in Python. I did not formalize the graph-counting argument in Lean.

## `CLOUD_C11.lean`

```lean
import Init
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

noncomputable section

def C : List (List Nat) :=
  [[6,10,30,36,44,71,92,107,108,110,117,139,150,162,167],
   [7,34,46,49,53,55,69,93,98,106,123,124,134,156],
   [9,17,18,43,66,70,80,82,85,102,113,120,126,171],
   [12,13,15,21,89,99,112,119,137,148,152,169,174],
   [14,19,23,37,50,88,103,104,114,138,144,146,163,166],
   [16,20,28,29,61,63,81,84,91,130,135,141,157,172],
   [22,39,51,65,72,74,87,90,121,127,131,132,151,159],
   [24,27,35,42,56,78,79,95,105,136,140,145,164,170],
   [25,40,52,59,60,62,83,100,111,116,125,129,155,161],
   [26,31,54,64,67,75,76,94,101,118,133,147,149,153],
   [2,8,32,41,48,68,96,109,154,158,168,176,179],
   [1,4,5,38,45,47,57,73,122,128,143,160,173],
   [3,11,33,58,77,86,97,115,142,165,175,177,178]]

def col (x : Nat) := C.findIdx (fun s => s.contains x)

def pick : List (List Nat) → Nat → List Nat
  | [], _ => []
  | s::_, 0 => s
  | _::ss, i+1 => pick ss i

def decode (i z : Nat) : Nat × Nat :=
  let s := pick C i
  let pairs := s.flatMap (fun a => s.map (fun b => (a,b)))
  (pairs.find? (fun p => p.1 + p.2 == z)).getD (0,0)

def upto (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | i+1 => p (i+1) && upto p i

theorem both {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | contradiction

theorem readCheck {p : Nat → Bool} {n x : Nat} (e : upto p n = true)
    (l : 1 ≤ x) (u : x ≤ n) : p x = true := by
  induction n with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans l u))
  | succ n ih =>
    change (p (n+1) && upto p n) = true at e
    cases Nat.lt_or_eq_of_le u with
    | inl h => exact ih (both e).2 (Nat.le_of_lt_succ h)
    | inr h => exact h.symm ▸ (both e).1

def Recovers (f : Nat → Nat) (g : Nat → Nat → Nat × Nat) (n : Nat) :=
  ∀ a b, 1 ≤ a → a ≤ b → b ≤ n → f a = f b → g (f a) (a+b) = (a,b)

def SidonColor (f : Nat → Nat) (n : Nat) :=
  ∀ a b c d, 1 ≤ a → a ≤ b → b ≤ n → 1 ≤ c → c ≤ d → d ≤ n →
    f a = f b → f c = f d → f a = f c → a+b = c+d → a = c ∧ b = d

theorem sound {f g n} (r : Recovers f g n) : SidonColor f n := by
  intro a b c d ha hab hb hc hcd hd e1 e2 e3 es
  have eq : (a,b) = (c,d) := calc
    (a,b) = g (f a) (a+b) := (r a b ha hab hb e1).symm
    _ = g (f c) (c+d) := congr (congrArg g e3) es
    _ = (c,d) := r c d hc hcd hd e2
  exact Prod.mk.inj eq

def test (a b : Nat) := decide (col a = col b →
    decode (col a) (a+b) = (a,b))

theorem SR13_lower (n : Nat) (h : n < 180) :
    ∃ f : Nat → Nat, (∀ x, 1 ≤ x → x ≤ n → f x < 13) ∧ SidonColor f n := by
  have hc : upto (fun x => decide (col x < 13)) 179 = true := by decide +kernel
  have hr : upto (fun b => upto (fun a => test a b) b) 179 = true := by decide +kernel
  have m := Nat.le_of_lt_succ h
  refine ⟨col, ?_, sound (g := decode) ?_⟩
  · intro x l u
    exact of_decide_eq_true (readCheck hc l (Nat.le_trans u m))
  · intro a b l ab u same
    have ub := Nat.le_trans u m
    have row := readCheck (p := fun j => upto (fun i => test i j) j)
      hr (Nat.le_trans l ab) ub
    have e := readCheck (p := fun i => test i b) row l ab
    exact (of_decide_eq_true e) same
```

## Verbatim Lean verification results

The official release was loaded in memory because of the workspace restriction.

```text
Lean (version 4.37.1, x86_64-unknown-linux-gnu, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release)
```

The separate dependency audit executed:

```lean
#print axioms SR13_lower
#print axioms sound
```

Its output was:

```text
'SR13_lower' does not depend on any axioms
'sound' does not depend on any axioms
```

**Exit code 0.**

| Formalization requirement | Result |
|---|---|
| Lean 4.37.1 | PASS |
| Only `Init` imported | PASS |
| Zero proof holes | PASS |
| Zero added axioms | PASS |
| Zero axiom dependencies | PASS |
| Zero native decision procedures | PASS |
| Zero unsafe declarations | PASS |
| Generic decoder lemma | PASS |
| Full lower-bound theorem | PASS |

---

# 5. Four-layer recursive why-peel

## Layer 1 — Why does periodic repetition encounter a barrier?

Suppose a coloring of \([1,179]\) repeats with period \(v\).

For each \(x\le179-v\), the two integers \(x\) and \(x+v\) have the same color.

Each such pair realizes difference \(v\). A Sidon class can realize any given positive difference at most once.

Consequently, thirteen colors imply

\[
179-v\le13.
\]

In particular, period \(156=13\cdot12\) creates 23 equal-difference pairs and exceeds the available thirteen classes.

This rules out that periodic construction immediately.

## Layer 2 — Why does cyclic algebra impose an additional obstruction?

A modular Sidon set of size \(r\) in \(\mathbb Z_{179}\) requires all \(r(r-1)\) nonzero directed differences to be distinct.

Hence

\[
r(r-1)\le178.
\]

Since \(14\cdot13=182\), every modular Sidon class has size at most thirteen.

Thirteen classes therefore cover at most

\[
13\cdot13=169
\]

residues.

**A modular Sidon partition of \(\mathbb Z_{179}\) into thirteen classes is impossible.**

The certified interval construction covers all 179 integers.

## Layer 3 — Why can the interval construction escape this obstruction?

Integer sums retain information that reduction modulo 179 discards.

The first certified class contains

\[
6,\ 36,\ 71,\ 150.
\]

Their sums satisfy

\[
71+150=221,\qquad 6+36=42.
\]

These are distinct integer sums, yet

\[
221\equiv42\pmod{179}.
\]

The class is valid over the integers and violates modular Sidon uniqueness.

This is a concrete arithmetic explanation for the extra capacity. The construction uses the boundary of the interval to accommodate pairs that would collide under cyclic identification.

## Layer 4 — Why does controlled symmetry breaking help both searches?

In the additive construction, translation preserves the old Sidon constraints. The remaining conflicts arise when assigning boundary points.

Moving nine selected interior points creates enough freedom to absorb twelve new boundary points while introducing one extra class.

The graph upper-bound argument exposes a related limitation of uniform averaging. A global two-path count merges low- and high-degree vertices. Separating them preserves information about where common-neighbor capacity is consumed.

The odd-degree matching obstruction supplies an additional integral restriction that uniform real-valued averaging can lose.

Both results exploit information retained by a finer description of the finite structure.

---

# Final assessment

| Deliverable | Status |
|---|---|
| Strict benchmark improvements | **14 candidates** |
| New explicit additive witness | **179 points, 13 colors** |
| Improved graph upper bounds | **13 orders** |
| Exact integer dual certificates | **14 coefficient tuples** |
| Exhaustive Python verification | **PASS** |
| Prescribed mutation suite | **179/179 rejected** |
| Pure-Init Lean certification | **PASS** |
| Zero Lean axiom dependencies | **PASS** |
| New classical Ramsey record | None established |
| Independent confirmation of global priority | Outstanding |

The strongest constructive result is

\[
\boxed{\displaystyle SR(13)\ge180.}
\]

The largest numerical graph improvement is

\[
\boxed{\displaystyle \mathrm{ex}(64,C_4)\le261,}
\]

six edges below the explicitly fetched OEIS upper bound of 267.

These are independently reproducible mathematical results. Their N1 classification remains provisional pending external priority review.