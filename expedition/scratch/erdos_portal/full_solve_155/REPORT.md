# Erdős Problem #155: bounded-window growth of the optimal Sidon size

**Status: OPEN.** There is no full resolution here. This report gives an exact reformulation, the
cases k ≤ 2 (checked in Lean), the endpoint-window ("local") method taken as far as it can go (a
table that strictly improves the forum's g(k) bound), the exact structure of every k = 3
violation, and a proof that the local method cannot reach k ≥ 3.

Date: 2026-12-18. Solver: claude-opus-5-5 (high).

## 0. Statement and prior-art check

Live statement ([erdosproblems.com/155](https://www.erdosproblems.com/155), fetched 2026-12-18 and
saved in `evidence/155.html`):

> Let F(N) be the size of the largest Sidon subset of {1,…,N}. Is it true that for every k ≥ 1 we
> have F(N+k) ≤ F(N)+1 for all sufficiently large N? *(This may even hold with k ≈ ε N^{1/2}.)*

- **Site:** 1 comment, 0 proof claims, 0 expositions. The only comment is DesmondWeisenberg's
  (29 Aug 2025). It proves F(N+k) ≤ F(N) + g(k) for N+1 ≥ k. Here g(k) is the largest common size
  of two Sidon sets in {1..k} whose difference sets meet only in 0. Saved as
  `evidence/forum_thread_155*.html`.
- **teorth/erdosproblems** `data/problems.yaml` (live): `state: "open"` (last_update 2025-08-31),
  `formalized: yes`. Saved as `evidence/problems_live.yaml`.
- **formal-conjectures** `ErdosProblems/155.lean` (commit 9097e2f): `erdos_155` is still `sorry`,
  tagged `research open`.
- **humanfia/math:** the full recursive tree (37,427 paths) has no #155, Sidon or Golomb entry.
- **1337isnot1337/solved-conjectures:** the full tree (12,311 paths) has no erdos-155 path. Its only
  Sidon items are the unrelated Byrne–Tait and Nathanson missions. PR search for "155" turns up
  only the unrelated "wild number" PRs.
- **0thernes:** 194 repositories, no Sidon, Golomb or 155 match (this agrees with the earlier
  132,564-entry sweep in the wave-2 dossier).

Prior art: **none found; the problem is open.**

## 1. Notation

- A set of integers is Sidon iff all its positive differences are distinct (equivalently, it is a
  Golomb ruler; the convention a+a is allowed).
- L_t is the least length (max − min) of a t-element Sidon set. L_1 = 0, L_2 = 1, L_3 = 3, …;
  L_t = OEIS A003022(t).
- Translation invariance gives **F(N) = max{t : L_t ≤ N − 1}**.
- G_t := L_{t+1} − L_t is the record gap.

## 2. Results

### Theorem 1 (exact reformulation)
For N ≥ 1 and k ≥ 1, put s = F(N). Then

  F(N+k) ≥ F(N) + 2  ⟺  L_{s+1} ≥ N and L_{s+2} ≤ N + k − 1.

Consequently, for each fixed k:

  "F(N+k) ≤ F(N)+1 for all large N"  ⟺  G_t ≥ k for all large t.

So the whole problem is equivalent to **G_t = L_{t+1} − L_t → ∞**. The ε√N strengthening amounts
to liminf G_t / t > 0, because F(N) ~ √N.

*Proof.* We have F(N+k) ≥ s+2 ⟺ L_{s+2} ≤ N+k−1, and L_{s+1} ≥ N holds by the definition of s.
In the other direction, if G_t ≤ k−1 then N = L_t gives F(N) = t−1 and F(N+k) ≥ t+1. As t → ∞,
N → ∞ and vice versa. ∎

### Theorem 2 (k = 1, 2; Lean-verified)
- F(N+1) ≤ F(N)+1 for all N.
- F(N+2) ≤ F(N)+1 for all N ≥ 1.
- The k = 2 bound fails at N = 0 (F(2) = 2).

So #155 holds for k ≤ 2. In Lean: `Erdos155Partial.erdos_155_k_le_two`, stated in the same shape as
`Erdos155.erdos_155` but restricted to k ≤ 2.

### Lemma (window deletion; Lean-verified)
For any Sidon A and any i:

  |A| ≤ F(N) + |A ∩ ([1,i] ∪ (N+i, ∞))|.

Hence, if every Sidon A ⊆ [1, N+k] has a split i ≤ k with at most m elements in its two end
windows, then F(N+k) ≤ F(N)+m. In Lean: `card_le_F_add_window` and `F_add_le_of_windows`.

### Theorem 3 (sharp endpoint-local bounds; new)

**Definition.** Local(m,h) means: there are P, Q ⊆ [0,h] such that
- 0 ∈ P and 0 ∈ Q,
- P and Q are Sidon with disjoint positive-difference sets, and
- for every i ∈ [0, h+1]: |P ∩ [0,i−1]| + |Q ∩ [0,h−i]| ≥ m+1.

Let c_m be the least h for which Local(m,h) holds.

**Claim.** For all m ≥ 1, k ≤ c_m and N ≥ k:

  F(N+k) ≤ F(N) + m.

Equivalently, L_{t+m} − L_t ≥ c_m whenever L_t ≥ c_m.

*Proof.* Suppose F(N+k) ≥ F(N)+m+1, and let s = F(N), t = s+1, h = L_{t+m} − L_t.
- Theorem 1's argument gives h ≤ k−1 < c_m and L_t ≥ N ≥ k > h.
- Take an optimal (t+m)-ruler R ⊆ [0, L], where L = L_{t+m} > 2h.
- Set P = R ∩ [0,h] and Q = L − (R ∩ [L−h, L]). These two end pieces are disjoint because L > 2h.
- P and Q are Sidon. A common difference would give two distinct pairs of R with the same
  difference, so their difference sets are disjoint.
- Fix i and let j = h+1−i. The marks of R inside [i, L−j] form a ruler of length ≤ L_t − 1, so
  there are at most t−1 of them. Hence at least m+1 marks lie in [0,i−1] ∪ [L−j+1, L], which is
  exactly the split inequality.
- So Local(m,h) holds with h < c_m, which contradicts the minimality of c_m. ∎

Two facts used by the search:
- **Monotonicity.** Local(m,h) implies Local(m,h+1). This justifies starting the m = 5, 6 searches
  at a higher h.
- **Truncation.** If a witness exists, one exists with |P| = |Q| = m+1 (keep the m+1 smallest
  elements).

**Computed table.** w_m is the forum-type width: the same search without the split constraints,
which gives g(k) ≤ m exactly for k ≤ w_m.

| m | c_m (this work) | w_m (forum g-bound) | Witness at h = c_m (P ; Q) |
|---|---|---|---|
| 1 | 2 | 2 | {0,1} ; {0,2} |
| 2 | 7 | 7 | {0,1,4} ; {0,2,7} |
| 3 | 13 | 13 | {0,2,7,13} ; {0,3,4,12} |
| 4 | **23** | 22 | {0,1,13,20,22} ; {0,3,8,14,18} |
| 5 | **36** | 34 | {0,1,9,19,32,35} ; {0,4,6,21,28,33} |
| 6 | **52** | 51 | {0,1,14,19,30,40,52} ; {0,3,7,27,35,44,50} |

Provenance of the table:
- m ≤ 4: computed by both independent oracles.
- m = 5, 6: computed by the C search `explore/local_gap.c` only. Oracle B re-checked the witnesses
  and the failure of the m = 5 witness at h = 35 (`explore/witness_check_b.txt`).

New consequences for N ≥ k:
- F(N+23) ≤ F(N)+4. The forum bound gives only +5, since g(23) = 5.
- F(N+k) ≤ F(N)+5 for k = 35, 36.
- F(N+52) ≤ F(N)+6.

**Sharpness.** For each m the witness itself shows that no endpoint-only argument can prove
L_{t+m} − L_t > c_m. In particular c_1 = 2 (see the barrier below).

### Theorem 4 (structure of k = 3 violations; new)
For N ≥ 3:

  F(N+3) ≥ F(N)+2  ⟺  N = L_t for some t with L_{t+1} = L_t + 2.

In that case every optimal (t+1)-ruler R on [0, L] has end pattern

  R ∩ ([0,2] ∪ [L−2, L]) = {0, 1, L−2, L}  or its mirror {0, 2, L−1, L}.

Both oracles enumerate exactly two Local(1,2) patterns. Therefore:

  **#155 for k = 3 ⟺ L_{t+1} − L_t = 2 for only finitely many t.**

Per OEIS A003022, G_t ≥ 3 for 3 ≤ t ≤ 27, so in the known range the only k = 3 violation is N = 1.

### Theorem 5 (exceptional set is thin; elementary)
Let E_k(X) = #{N ≤ X : F(N+k) ≥ F(N)+2}. Then for k ≥ 2:

  E_k(X) ≤ (k−2)(F(X)+1) = O(k√X).

*Proof.* Each bad N with s = F(N) lies in [L_{s+2}−k+1, L_{s+1}]. That interval has
k − G_{s+1} ≤ k − 2 points, using G ≥ 2 from Theorem 2. ∎

### Barrier: why k ≥ 3 is out of reach of local methods
Local(1,h) holds for every h ≥ 2: P = {0,1} and Q = {0,2} work. So no argument that only looks at
O(1) marks near the two ends of an optimal ruler can exclude G_t = 2. Proving k = 3 needs global
information about optimal rulers at infinitely many t, and only L_t ≤ 28 (t ≤ 28) is known.
The best unconditional asymptotics are:
- L_t ≥ t² − O(t^{3/2}) (Erdős–Turán / Lindström);
- L_t ≤ t² + O(t^{1.525}) (Singer together with prime gaps).

The gap G_t is a second-order difference of these, and both error terms are far larger than G_t
itself. A disproof faces the same obstacle: it needs infinitely many exact optimal-ruler lengths.

**Conditional statement.** If L_t = t² + o(t), then G_t = 2t + 1 + o(t). That would give #155,
and even the ε√N form for every ε < 2. Proving that hypothesis is far beyond current knowledge.

**Data point.** OEIS A003022 (distributed.net OGR-25/26) gives L_25 = 480 and L_26 = 492, so
G_25 = 12. Hence F(493) = F(480) + 2: this is a k = 13 violation at N = 480 (13/√480 ≈ 0.59).
Such violations at moderately large N are real; the conjecture concerns only the eventual
behaviour.

## 3. Verification

`verify/` holds two zero-shared-code exact oracles:

- **oracle_a.c (C):**
  - L_t by iterative-deepening Golomb search;
  - F(N) taken from L;
  - Local(m,h) by difference-table DFS.
- **oracle_b.py (Python):**
  - F(N) computed directly and incrementally by an end-anchored Sidon search;
  - L_t read off from F;
  - Local(m,h) checked on an explicit two-ended configuration P ∪ (BIG − Q), testing the Sidon
    property of the union and the split counts directly.

Both oracles check:
- L_1..L_11 = 0,1,3,6,11,17,25,34,44,55,72 (matching A003022);
- F(1..73);
- Theorem 1 for every N and every k ≤ 23 in range;
- c_m and w_m for m ≤ 4;
- the two k = 3 patterns;
- the Theorem 3 bound for every k ≤ 23 and N ≥ k;
- Theorem 5;
- 40 claims from `claims_155.txt`: 10 positive, plus **30 negative controls**, all rejected as
  expected.

The negative controls include:
- non-Sidon sets;
- wrong L and F values;
- Local feasibility at h = c_m − 1, including the forum-width witness at h = 22 for m = 4;
- witnesses with shared differences;
- false increment claims such as F(N+3) ≤ F(N)+1 from N = 1, and F(57) − F(44) = 2 against the
  k = 13 claim.

R4 parity: `run_parity.sh` runs each oracle 3 times. **All 6 outputs are byte-identical
(R4_PARITY=3/3)**; see `verify/parity.log`.

The core code has no floating-point arithmetic and no `assert` statements. No `__pycache__` is
created (`-B -I`, PYTHONDONTWRITEBYTECODE=1). Every binary runs under `timeout -k 5`.

**Lean 4** (`lean/Erdos155Partial.lean`; Lean 4.33.1, Mathlib v4.33.1):
- 0 `sorry`;
- axioms used: propext, Classical.choice, Quot.sound;
- `lake build` exits 0;
- `lake env leanchecker --fresh Erdos155Partial` exits 0 (`lean/leanchecker.log`).

`IsSidon`, `maxSidonSubsetCard` and `F` are copied verbatim from formal-conjectures. The
formal-conjectures library itself is not built locally, so the file does not import
`Erdos155.F` directly.

Lean scope:
- **Formalized:** Theorem 2, the window lemma and its transfer corollary, and the N = 0 failure of
  k = 2.
- **Not formalized:** Theorems 1, 3, 4, 5 (paper proofs plus two-oracle computation).

## 4. Honest assessment

- The full problem (all k) is **not resolved**. The k = 3 case is shown to be equivalent to the
  finiteness of {t : L_{t+1} = L_t + 2}. That question is itself open, and the local method
  provably cannot settle it.
- New content:
  - the sharp endpoint-local table c_m, which strictly beats the forum's g-bound for m ≥ 4;
  - the k = 3 structure theorem;
  - the Lean k ≤ 2 proof against the formal-conjectures definitions.
- Everything else (the reformulation and the exceptional-set bound) is elementary.
