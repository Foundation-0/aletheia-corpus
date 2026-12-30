import Door29.Arithmetic

/-!
## A finite reflection-closure criterion

The table is a list of *positive* roots. The completeness test works in
both directions. A lower parent provides a path to a simple root, and
closure checks that no root on any reflection path can be missing.
-/
namespace Door21.Roots
abbrev V := List Int
abbrev Rows := List V

def simple (r i : Nat) : V :=
  (List.range r).map fun j => if i = j then 1 else 0

def neg (x : V) : V := x.map Int.neg

def refl (A : Rows) (i : Nat) (x : V) : V :=
  let p := (List.zipWith Int.mul (A[i]?.getD []) x).sum
  x.set i (x[i]?.getD 0 - p)

/-- Reachability under the simple reflections, starting with positive
simple roots. A negative unit is one reflection away. -/
inductive Generated (A : Rows) : V → Prop where
  | base (i : Nat) (hi : i < A.length) : Generated A (simple A.length i)
  | step {x : V} (i : Nat) (hi : i < A.length) :
      Generated A x → Generated A (refl A i x)

def ht (x : V) : Nat := x.sum.natAbs

abbrev Certified (A R : Rows) : Prop :=
  (∀ i ∈ List.range A.length, simple A.length i ∈ R ∧
    refl A i (simple A.length i) = neg (simple A.length i)) ∧
  (∀ x ∈ R, x.length = A.length ∧ 0 < x.sum ∧ (∀ a ∈ x, 0 ≤ a)) ∧
  (∀ x ∈ R, ∀ i ∈ List.range A.length,
    (refl A i x ∈ R ∨ neg (refl A i x) ∈ R) ∧
    refl A i (neg x) = neg (refl A i x)) ∧
  (∀ x ∈ R, ∃ i ∈ List.range A.length,
    x = simple A.length i ∨
    (ht (refl A i x) < ht x ∧ refl A i x ∈ R ∧ refl A i (refl A i x) = x))

theorem signed_generated {A R : Rows} (hc : Certified A R) {x : V} (hx : x ∈ R) :
    Generated A x ∧ Generated A (neg x) := by
  obtain ⟨i, hi, h⟩ := hc.2.2.2 x hx
  have hi' := List.mem_range.mp hi
  cases h with
  | inl he =>
    rw [he, ← (hc.1 i hi).2]
    exact ⟨.base i hi', .step i hi' (.base i hi')⟩
  | inr h =>
    obtain ⟨hl, hy, he⟩ := h
    obtain ⟨p, n⟩ := signed_generated hc hy
    have a := Generated.step i hi' p
    have b := Generated.step i hi' n
    rw [(hc.2.2.1 _ hy i hi).2, he] at b
    rw [he] at a
    exact ⟨a,b⟩
termination_by ht x

theorem neg_neg (x : V) : neg (neg x) = x := by
  induction x with
  | nil => rfl
  | cons a xs ih =>
    change (- -a) :: neg (neg xs) = _
    rw [Int.neg_neg, ih]

theorem generated_iff {A R : Rows} (hc : Certified A R) (x : V) :
    Generated A x ↔ x ∈ R ∨ neg x ∈ R := by
  constructor
  · intro hx
    induction hx with
    | base i hi => exact .inl (hc.1 i (List.mem_range.mpr hi)).1
    | @step y i hi _ ih =>
      have hi' := List.mem_range.mpr hi
      cases ih with
      | inl h => exact (hc.2.2.1 _ h i hi').1
      | inr h =>
        obtain ⟨p, q⟩ := hc.2.2.1 _ h i hi'
        rw [neg_neg] at q
        rw [q, neg_neg]
        exact p.symm
  · intro hx
    cases hx with
    | inl h => exact (signed_generated hc h).1
    | inr h =>
      have := (signed_generated hc h).2
      rw [neg_neg] at this
      exact this

/-- Marks of the highest root dominate all positive roots coordinatewise.
Multiplying the dual marks by the root-length ratios gives these marks. -/
abbrev HeightCheck (g : TypeId) (A R : Rows) (theta ratios coroot : V) : Prop :=
  A.length = g.n ∧ (∀ a ∈ A, a.length = g.n) ∧
  R.Nodup ∧ R.length * 2 = degree g ∧
  theta ∈ R ∧
  (∀ x ∈ R, (List.zipWith (fun a b : Int => decide (a ≤ b)) x theta).all id = true) ∧
  ht theta + 1 = h g ∧ ht coroot + 1 = hv g ∧
  ratios.length = g.n ∧ coroot.length = g.n ∧
  (∀ a ∈ ratios, 0 < a) ∧ List.zipWith Int.mul ratios coroot = theta ∧
  (R.map ht).prod = heightProd g

end Door21.Roots
