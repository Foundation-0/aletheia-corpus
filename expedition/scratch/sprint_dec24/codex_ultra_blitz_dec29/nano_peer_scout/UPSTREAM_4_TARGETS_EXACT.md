# Upstream 4 Targets — Exact Statements (Read-Only Fetch)

**Fetched:** 2026-12-30 via GitHub API (issue/PR bodies, comments, diffs). ZERO writes to GitHub.
**Source report:** `PEER_CONVERGENCE_SCOUT_REPORT.md` (Task 2, items 1–5).

---

## Target 1 — Vector-space / matroidal Kővári–Sós–Turán lower bounds

- **URL:** https://github.com/1337isnot1337/solved-conjectures/issues/3204
- **Status:** `open` (issue, label `research`). No PR, no proof package. "Lane 01" claim **released** by owner 2026-12-27.
- **Sources:** Frederickson–Yepremyan, arXiv:2610.02177, Question 8.4 / Thm 1.18; Wayne Ge, arXiv:2607.15226, Thm 1.7.

**Exact mathematical statement (Question 8.4, open case):**
For which `s,t` is `ex_q(n, Vec_q[K_{s,t}]) = O(N^{1-1/s})` (N = q^n) tight? Simplest open case:
**q = 2, s = 3, t large: do there exist F_2-linear A ⊆ F_2^n, |A| = Ω(2^{2n/3}), with no
linear copy of Vec_2[K_{3,t}]?** Ge Thm 1.7 proves the matching upper bound
`ex_q(M(K_{s,t}); n) = O_{q,s,t}(q^{(1-1/s)n})`; lower bounds for s ≥ 3 open in general.

**Owner's correction (comments, 2026-12-27) — critical status update:**
- Peng–Tesoro–Timmons (arXiv:1311.2985, Thm 3) already give, via Kollár–Rónyai–Szabó norm graphs,
  for every prime power Q and h ≥ 2: norm-one set in F_{Q^h}, size (Q^h−1)/(Q−1), containing no
  X+K with |X|=h, |K|=h!+1.
  - Q=2^m, h=3 → sets of size Ω(2^{2n/3}) in F_2^n with no linear Vec_2[K_{3,t}], **t ≥ 7**
    (the named Q8.4 case is NOT new for t ≥ 7).
  - Q=q^m, h=s → tightness for every prime power q, all **t ≥ s!+1**.
  - Their Thm 2 covers K_{3,3} in F_p^3, odd p.
- Still potentially new/open: explicit binary **K_{3,5}** bound; matroidal large-t statement;
  **small-t boundary (K_{3,3}, K_{3,4}, t < t_0(s)) — full Q8.4 classification remains open.**

**Attack angle (exact-operator):** The released claim's own scope item 1 — an explicit,
deterministic binary construction `A_m = {(x, y, x³+xy²+y³) : x,y ∈ F_{2^m}} ⊆ F_2^{3m}`,
gcd(m,6)=1, proving `ex_2(n, Vec_2[K_{3,5}]) ≥ 2^{-8}·2^{2n/3}` — is a finite, exact-arithmetic
witness task: verify no F_2-linear K_{3,5} copy via polynomial identity checking over F_{2^m}
(exact, no randomness, no SDP). Small-t cases (K_{3,3}, K_{3,4}) need fresh combinatorial
constructions; a pure-`Init` Lean proof is plausible only for fixed small m (decidable
finite checks), not for the general statement.

---

## Target 2 — Nice error bases monomiality (OpenQuantumProblems/6) + MUBs dim 6

### 2a. PR #11887 — https://github.com/google-deepmind/formal-conjectures/pull/11887
- **Status:** `open` (label `open-quantum-problems`; closes #3412). File
  `FormalConjectures/OpenQuantumProblems/6.lean`. Builds clean, but **both main theorems are `sorry`**.
- **Verbatim Lean signatures:**

```lean
def IsUnitaryErrorBasis {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : ι → Matrix.unitaryGroup (Fin d) ℂ) : Prop :=
  Fintype.card ι = d ^ 2 ∧
  ∀ i j : ι, ((U i : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U j : Matrix (Fin d) (Fin d) ℂ)).trace =
    if i = j then (d : ℂ) else 0

def IsNiceErrorBasis {d : ℕ} {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (U : G → Matrix.unitaryGroup (Fin d) ℂ) : Prop :=
  IsUnitaryErrorBasis U ∧ (U 1 : Matrix (Fin d) (Fin d) ℂ) = 1 ∧
  ∀ g h : G, ∃ ω : ℂ, ‖ω‖ = 1 ∧ (U g) * (U h) = ω • (U (g * h))

@[category research solved, question, AMS 20 81 94]
theorem is_every_nice_error_basis_shift_and_multiply :
    ¬ ∀ (d : ℕ), 0 < d → ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G]
      (U : G → Matrix.unitaryGroup (Fin d) ℂ),
      IsNiceErrorBasis U → IsShiftAndMultiplyBasis U := by sorry

@[category research solved, AMS 20 81 94]
theorem exists_non_monomial_nice_error_basis :
    ∃ (d : ℕ) (_ : 0 < d) (G : Type) (_ : Group G) (_ : Fintype G) (_ : DecidableEq G)
      (U : G → Matrix.unitaryGroup (Fin d) ℂ),
      IsNiceErrorBasis U ∧ ¬ IsMonomialBasis U := by sorry
```
(`IsMonomialBasis U := ∃ V : unitaryGroup, ∀ i, IsMonomialMatrix (V * U i * Vᴴ)`;
shift-and-multiply bases built from Latin squares; API/test lemmas for d=1,2 are proved.)

**Status nuance:** category says `research solved` (Klappenecker–Rötteler 2005) but **no Lean
proof exists** — both theorems are `sorry`. The math is settled (negative answer); the
formalization gap is the entire remaining work.

**Attack angle:** Formalize the KR03 counterexample: a nice error basis over a finite group
G of order d² whose projective representation has no monomial model. Exact-arithmetic route:
work over cyclotomic fields ℚ(ζ) with exact phase arithmetic (ω on unit circle → roots of
unity after normalization), reducing non-monomiality to a finite check on the group's
2-cocycle / commutator pairing — pure-`Init`-friendly if the witness group is small (KR03
use small d). The proved lemma `isMonomialBasis_of_isNiceErrorBasis_of_isShiftAndMultiplyBasis`
means it suffices to exhibit a nice error basis that is NOT shift-and-multiply.

### 2b. PR #11725 + #7723 + issue #6918 — MUBs in dimension 6
- **PR #11725:** https://github.com/google-deepmind/formal-conjectures/pull/11725 — `open`.
  Sets `mutuallyUnbiasedBases_dim6.answer : ℕ := 3` in `OpenQuantumProblems/13.lean`,
  recategorizes `research open` → `research solved`. **No `formal_proof` attribute**: the
  μ(6)=3 argument (OAI26b preprint) is computer-assisted and NOT Lean-formalised;
  only μ(6) ≤ 5 is proved in Lean (`variants.upper_five`).
- **PR #7723:** https://github.com/google-deepmind/formal-conjectures/pull/7723 — **merged**
  2026-12-28. Proves the transport: columns of a unitary ↔ `OrthonormalBasis` of
  `EuclideanSpace ℂ (Fin 6)`; `mutuallyUnbiasedBases_dim6_upper_five_of_orthonormalBasis`
  derives `upper_five` from the OpenAI statement. Axioms: `[propext, Classical.choice, Quot.sound]`.
  First part (Fourier vanishing for Hadamards) NOT transported.
- **Issue #6918** records evidence: two independent re-implementations of the finite search
  (Jaswal, Zenodo 23533384/23533383; maximusrufus `mub6-certified-rerun`), cross-review,
  independent re-run by Masao Gate Labs.

**Attack angle:** The genuine open formalization gap is the **finite computer search**
excluding a 4th MUB in dim 6. Exact-arithmetic witness: re-verify the search certificate
inside Lean with `decide`/`native_decide` over exact algebraic numbers (entries in a fixed
cyclotomic extension), turning the Zenodo certificates into a kernel-checked proof —
this would convert `answer := 3` from an asserted constant into a proved theorem.

---

## Target 3 — Laver tables, first-row periods (OEIS A098820)

- **PR #11612:** https://github.com/google-deepmind/formal-conjectures/pull/11612 — **MERGED**
  2026-12-29T23:56:18Z (closes #11607). File `FormalConjectures/Wikipedia/LaverTable.lean`.
- **Issue #11607:** https://github.com/google-deepmind/formal-conjectures/issues/11607 — `closed`.

**Verbatim Lean signatures:**

```lean
def IsLaverTable (n : ℕ) (op : ZMod (2 ^ n) → ZMod (2 ^ n) → ZMod (2 ^ n)) : Prop :=
  (∀ p, op p 0 = p + 1) ∧ ∀ p q r, op p (op q r) = op (op p q) (op p r)

noncomputable def firstRowPeriod (n : ℕ) (op : ZMod (2 ^ n) → ZMod (2 ^ n) → ZMod (2 ^ n)) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ ∀ q : ZMod (2 ^ n), op 0 (q + m) = op 0 q}

@[category research open, question, AMS 3 8]
theorem laver_first_row_unbounded :
    ∀ M : ℕ, ∃ n, ∀ op, IsLaverTable n op → M ≤ firstRowPeriod n op := by sorry
```

**Status:** Statement formalized and merged; the theorem itself is **`sorry` — fully open**.
Periods: 1, 1, 2, 4, 4, 8, … (A098820). Laver proved unboundedness assuming a rank-into-rank
cardinal; whether ZFC alone proves it is the Wikipedia open question. Note the formalization
quantifies over *every* `op` satisfying the two identities (the table is determined by them).

**Attack angle:** Pure-`Init` Lean is well-suited here — everything is finite computation on
`ZMod (2^n)`. Concrete route: compute `firstRowPeriod` for concrete n by `decide`/
`native_decide` (the table is uniquely determined, so one can define the canonical `op` and
check `IsLaverTable` + period by finite enumeration), establishing lower bounds on the period
sequence and verifying A098820 values for small n in-kernel. A ZFC proof of unboundedness
would need new mathematics (the known proof needs large cardinals); the realistic near-term
win is machine-checked period computations and structural lemmas about `op 0`.

---

## Target 4 — Insertion/deletion covering-code leading constants

### 4a. PR #12811 + issue #12810 — binary single-deletion leading constant
- **PR #12811:** https://github.com/google-deepmind/formal-conjectures/pull/12811 — `open`.
  File `FormalConjectures/Arxiv/2612.22538/DeletionCover.lean`. Fixes issue #12810
  (https://github.com/google-deepmind/formal-conjectures/issues/12810, `open`).
- **Source:** Pham, Ta, Vu, arXiv:2612.22538 §6 — bounds **1 ≤ B_D ≤ 8** for q=2, R=1.

**Verbatim Lean signatures:**

```lean
def CoversByDeletion (k : ℕ) {p : ℕ} (w : Fin p → Bool) : Prop :=
  ∀ y : Fin k → Bool, ∃ (a : Fin p) (d : Fin (k + 1)), ∀ i : Fin k,
    w ⟨(a.val + (d.succAbove i).val) % p, ...⟩ = y i

def binary_deletion_constant.answer : ℝ := sorry

@[category research open, question value, AMS 5 94]
theorem binary_deletion_constant :
    ∃ M : ℕ → ℕ,
      (∀ k : ℕ, 0 < k →
        IsLeast {p : ℕ | ∃ w : Fin p → Bool, CoversByDeletion k w} (M (k + 1))) ∧
      Filter.limsup (fun n : ℕ => (n : ℝ) * M n / 2 ^ n) Filter.atTop =
        binary_deletion_constant.answer := by sorry
```

**Comments (status delta, 2026-12-29):** `staccDOTsol` posted a standalone Lean 4 proof
(zero Mathlib, 3 standard axioms) at https://github.com/staccDOTsol/deletion-covering-bd4
(`GroupedTransfer.lean`, commit 87fc744) tightening the constant to **1 ≤ B_D ≤ 4** for all
q ≥ 2, R ≥ 1 (insertion, deletion, Hamming) via a Base-q Shifted-Permutation Lemma; also a
product-barrier `Q·C ≥ 1/(α(1−α)) ≥ 4` showing any improvement below 4 needs a non-product
cover. PR author confirmed it compiles under repo Lean 4.36.0. **Exact B_D still open.**
Shortest periods for window lengths 2–5 found by search: 2, 2, 6, 10.

**Attack angle:** Exact finite search + exact rational arithmetic. The gap 4 → 1 (or the true
value) is attackable by (a) kernel-checked exhaustive search for small window lengths k
(periods 2,2,6,10 suggest rapid growth — push to k=6,7 with `native_decide`),
(b) importing `GroupedTransfer.lean`'s Shifted-Permutation Lemma into the repo file to
formalize the upper bound 4, and (c) the product-barrier result as an exact-arithmetic
obstruction lemma ruling out product covers below 4.

### 4b. PR #12843 + issue #12842 — large-alphabet insertion covering density
- **PR #12843:** https://github.com/google-deepmind/formal-conjectures/pull/12843 — `open`.
  File `FormalConjectures/Arxiv/2606.15379/InsertionCover.lean`. Fixes issue #12842
  (https://github.com/google-deepmind/formal-conjectures/issues/12842, `open`).
- **Source:** Xie, Sun, Ge, arXiv:2606.15379 §VII (second open problem); Thm IV.1 gives
  positive lower bound, trivial upper bound = all words.

**Verbatim Lean signatures:**

```lean
def IsInsertionCover {q n : ℕ} (R : ℕ) (C : Finset (Fin n → Fin q)) : Prop := ...
noncomputable def insertionCoveringNumber (q n R : ℕ) : ℕ := ...
def insertion_density.answer : ℕ → ℕ → ℝ := sorry

@[category research open, question value, AMS 5 94]
theorem insertion_density (n R : ℕ) (hn : 0 < n) (hR : 0 < R) :
    Tendsto (fun q : ℕ => (insertionCoveringNumber q n R : ℝ) / (q : ℝ) ^ n)
      atTop (nhds (insertion_density.answer n R)) := by sorry
```

**Status:** Fully open — no bounds formalized beyond feasibility tests (full code feasible;
every cover contains all constant words).

**Attack angle:** For FIXED small n, R, the limit in q is an exact rational-function
asymptotic: `insertionCoveringNumber(q,n,R)` is eventually a polynomial/quasi-polynomial in q
(counting position maps = order-preserving injections), so the leading constant is exact
rational arithmetic computable by finite combinatorial enumeration for small (n,R) — a
pure-`Init`/`decide` proof for concrete parameters, with the general `Tendsto` as the
mathlib wrapper.

---

## Cross-target summary

| # | Target | URL | State | Lean proof status |
|---|--------|-----|-------|-------------------|
| 1 | Vec/matroidal KST lower bounds | solved-conjectures#3204 | open | no Lean; large-t (t≥7) already known via PTT'13; small-t open |
| 2a | Nice error bases (OQP/6) | formal-conjectures#11887 | open PR | both main thms `sorry`; math settled (KR03) |
| 2b | MUBs dim 6 (OQP/13) | formal-conjectures#11725 (+#7723 merged) | open PR | μ(6)≤5 proved; μ(6)=3 asserted, computer-assisted only |
| 3 | Laver first-row periods | formal-conjectures#11612 (merged) + #11607 | open thm | statement merged; `laver_first_row_unbounded` is `sorry` |
| 4a | Binary deletion constant B_D | formal-conjectures#12811 + #12810 | open | `sorry`; external Lean bound 1≤B_D≤4 |
| 4b | Insertion density (large q) | formal-conjectures#12843 + #12842 | open | `sorry`; no bounds formalized |
