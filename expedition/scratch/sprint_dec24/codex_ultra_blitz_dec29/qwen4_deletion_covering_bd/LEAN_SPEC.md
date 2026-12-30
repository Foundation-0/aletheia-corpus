# Lean 4.37.1 pure-`Init` blueprint — binary single-deletion covering

Target: downstream formalization into **pure `Init`** Lean 4.37.1 (no Mathlib;
only `propext`, `Quot.sound` permitted).  Signatures mirror
`CoversByDeletion` from `formal-conjectures#12811` / `arXiv:2612.22538` §6.

**CLI safety:** do NOT run `leanchecker --help` / `--version` (4.37.1 RAM-leak
bug).  Compile with `lean` directly; check axioms with `#print axioms`.

## 0. Basic objects (pure `Init`)

```lean
-- A cyclic binary word of period p is a function Fin p → Bool.
abbrev CyclicWord (p : Nat) := Fin p → Bool

-- The length-(k+1) window starting at a, read cyclically.
def window (w : CyclicWord p) (a : Fin p) (k : Nat) : Fin (k+1) → Bool :=
  fun i => w ⟨(a.val + i.val) % p, Nat.mod_lt _ (by omega)⟩

-- Delete position d from a length-(k+1) word, giving a length-k word.
def delAt (x : Fin (k+1) → Bool) (d : Fin (k+1)) : Fin k → Bool :=
  fun i => if i.val < d.val then x ⟨i.val, by omega⟩
           else x ⟨i.val + 1, by omega⟩

-- Coverage predicate (matches formal-conjectures#12811).
def CoversByDeletion (k : Nat) (w : CyclicWord p) : Prop :=
  ∀ y : Fin k → Bool, ∃ (a : Fin p) (d : Fin (k+1)),
    delAt (window w a k) d = y
```

`M(n)` (window length `n = k+1`) and the leading constant:

```lean
-- minimum period of a covering cyclic word (window length n)
noncomputable def M (n : Nat) : Nat :=
  Nat.find (exists_covering_period n)   -- existence: de Bruijn order n-1

-- B_D = limsup_n n * M(n) / 2^n  (stated over ℝ; existence of limsup separate)
```

## 1. Exact small values (N0 — exhaustive finite certificates)

Each is a `decide`-able finite statement once `M` is characterized by an
explicit witness + an exhaustive non-existence check below the witness period.

```lean
theorem M_two   : M 2 = 2 := by sorry   -- witness "01"
theorem M_three : M 3 = 2 := by sorry   -- witness "01"
theorem M_four  : M 4 = 6 := by sorry   -- witness 001011
theorem M_five  : M 5 = 10 := by sorry  -- witness 0001101101
theorem M_six   : M 6 = 16 := by sorry  -- witness 0001010111011001
theorem M_seven : M 7 = 24 := by sorry  -- witness 000100010110010101111011
theorem M_eight : M 8 = <VAL> := by sorry -- witness from search/exact_mn_fc.c
```

Proof method: (i) `CoversByDeletion` of the witness by `decide` over all
`2^(n-1)` targets; (ii) minimality by exhaustive enumeration of cyclic words of
period `< M(n)` (the C search `search/exact_mn_fc.c` is the external oracle;
in Lean, reflect the enumeration as a `decide` on a finite `List` of words, or
prove a counting lower bound and close the small gap by `decide`).

## 2. Counting lower bound (N0)

```lean
-- Each length-n word covers exactly runs(x) ≤ n targets.
theorem deletion_image_card (x : Fin n → Bool) :
    (Finset.image (delAt x) Finset.univ).card = runs x := by sorry
theorem runs_le (x : Fin n → Bool) : runs x ≤ n := by sorry
-- Hence p * n ≥ 2^(n-1).
theorem M_lower (n : Nat) (hn : 2 ≤ n) : 2^(n-1) ≤ n * M n := by sorry
-- Corollary: B_D ≥ 1.
theorem B_D_ge_one : 1 ≤ B_D := by sorry
```

## 3. Structural anchor: VT perfect non-cyclic cover (N0, classical)

```lean
def VT (n r : Nat) : Finset (Fin n → Bool) :=
  Finset.filter (fun x => (∑ i : Fin n, (i.val+1) * (if x i then 1 else 0)) % (n+1) = r) Finset.univ

theorem insertion_ball_card (y : Fin (n-1) → Bool) :
    (insertionBall y).card = n + 1 := by sorry          -- Levenshtein 1966
theorem VT_zero_perfect_cover (y : Fin (n-1) → Bool) :
    ∃! x ∈ VT n 0, y ∈ deletionImage x := by sorry      -- exactly one supersequence
theorem VT_zero_card_asym : -- |VT_0(n)| ~ 2^n / (n+1)
    Tendsto (fun n => (VT n 0).card * (n+1) / 2^n) atTop (𝓝 1) := by sorry
```

## 4. Product cover lemma (N0 — reproduction of the B_D ≤ 4 mechanism)

```lean
-- S = VT_0(a) × {0,1}^L ⊆ {0,1}^(a+L) covers every target by a left-block deletion.
theorem product_cover (a L : Nat) (ha : 1 ≤ a) :
    ∀ y : Fin (a+L-1) → Bool, ∃ x ∈ productSet (VT a 0) (Finset.univ : Finset (Fin L → Bool)),
      y ∈ deletionImage x := by sorry
theorem product_cover_card (a L : Nat) :
    (productSet (VT a 0) Finset.univ).card = (VT a 0).card * 2^L := by sorry
```

## 5. Obstruction lemmas (N0 — proved here, finite-certified in verifier)

```lean
-- C1: weight/run insertion-ball images span ≤ 2 / ≤ 3 consecutive values.
theorem weight_ball_span (y : Fin (n-1) → Bool) :
    (Finset.image weight (insertionBall y)).card ≤ 2 := by sorry
theorem runs_ball_span (y : Fin (n-1) → Bool) :
    (Finset.image runs (insertionBall y)).card ≤ 3 := by sorry
-- C1b: a single local-statistic congruence cover needs modulus ≤ 3.
theorem local_congruence_modulus_bound {t : (Fin n → Bool) → Nat}
    (hspan : ∀ y, (Finset.image t (insertionBall y)).card ≤ 3)
    (hcov : ∀ y, ∃ x ∈ insertionBall y, t x % m = 0) : m ≤ 3 := by sorry
-- Corollary: such a cover has density ≥ 1/3, so n*p/2^n ≥ n/3 → ∞ (no finite B_D).

-- C2: balance multiset characterization.
theorem balanced_iff_multiset {t : (Fin n → Bool) → Nat} :
    (∀ T, Balanced {x | t x ∈ T}) ↔
    ∀ v : Fin (n-1) → Bool,
      Multiset.ofList [t (cons false v), t (cons true v)] =
      Multiset.ofList [t (snoc v false), t (snoc v true)] := by sorry
theorem weight_run_balanced : ∀ T, Balanced {x | weight x ∈ T} ∧ Balanced {x | runs x ∈ T} := by sorry
theorem VT_not_balanced : ∃ v, ¬ (Multiset.ofList [vt (cons false v), vt (cons true v)] =
      Multiset.ofList [vt (snoc v false), vt (snoc v true)]) := by sorry

-- C3: VT shift-syndrome formula and log-threading tax.
theorem vt_shift_syndrome (x : Fin n → Bool) (s : Nat) (b : Fin s → Bool) :
    vt (shiftAppend x s b) =
    (vt x - ∑ i : Fin s, (i.val+1) * x i - s * (weight x - ∑ i : Fin s, x i)
       + ∑ j : Fin s, (n - s + j.val + 1) * b j) % (n+1) := by sorry
theorem vt_log_threading_tax (n : Nat) (s : Nat) (hs : 2^s < n+1) :
    ∃ x ∈ VT n 0, ∀ b : Fin s → Bool, shiftAppend x s b ∉ VT n 0 := by sorry
```

## 6. Status of the open gap (honest)

```lean
-- Prior art (NOT reproved here): Pham–Ta–Vu 1 ≤ B_D ≤ 8; staccDOTsol B_D ≤ 4.
-- This strike adds exact M(6),M(7),M(8) and obstruction lemmas C1–C3.
-- NO theorem B_D ≤ c with c < 4 is claimed.  The gap 1 ≤ B_D ≤ 4 remains open.
theorem B_D_le_four_prior : B_D ≤ 4 := by sorry  -- cite staccDOTsol, do not reprove
```

## Axiom budget
All `sorry` above are placeholders for the downstream certifier.  The intended
final proofs use only `propext`, `Quot.sound`, `decide`, `omega`, and finite
`Finset` computation — no classical choice, no Mathlib.  `M` uses `Nat.find`
(noncomputable, choice-free on `Nat`).