import UniversalDet.DefOperations

/-! Construct tables for the formula operations by Separation.
The arity and every assignment belong to the actual transitive model. -/
namespace UniversalDet.OrdinalDefinition
noncomputable section
open ZFSet
variable {W X B C p q x : Z} {n : ℕ}

theorem nat (m : ModelsZF W) (i : ℕ) : Generated W (natZ i) :=
  term_ord m (natZ_mem m i) (isOrdinal_toZFSet _)

theorem table (m : ModelsZF W) (hx : Generated W X) (hb : Generated W B)
    (hc : Generated W C) (n : ℕ) (R : Z → Z → Z → Z → Prop)
    (code : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      R (v (some 0)) (v (some 1)) (v (some 2)) (v none)))
    (rule : ∀ A ∈ W, (∀ y ∈ W, Table W (natZ n) X y (R X B C) ↔ y = A) →
      rules W (natZ n) X B C A) :
    ∃ A, Generated W A ∧ Table W (natZ n) X A (R X B C) := by
  have hi := natZ_mem m n
  let P := ((prod (natZ n) X).powerset ∩ W).sep (IsFunc (natZ n) X)
  have hP : P ∈ W := by
    have e := Expressible.mapping (α := Option (Fin 2)) (some 0) (some 1) none
    exact e.sep m (m.power _ (m.product hi (hx.mem m))) ![natZ n,X]
      (by intro i; fin_cases i; exact hi; exact hx.mem m)
  let A := P.sep (R X B C)
  have hA : A ∈ W := code.sep m hP ![X,B,C]
    (by intro i; fin_cases i; exact hx.mem m; exact hb.mem m; exact hc.mem m)
  have t : Table W (natZ n) X A (R X B C) := by
    intro a ha
    rw [show A = P.sep _ from rfl,mem_sep]
    exact and_congr ⟨fun h => (mem_sep.mp h).2,fun k => mem_sep.mpr
      ⟨mem_inter.mpr ⟨mem_powerset.mpr k.1,ha⟩,k⟩⟩ Iff.rfl
  refine ⟨A,combine m (nat m n) hx hb hc hA (rule _ hA ?_),t⟩
  intro y hy
  constructor
  · intro k
    ext a
    exact ⟨fun h => (t _ (m.trans _ hy h)).mpr ((k _ (m.trans _ hy h)).mp h),
      fun h => (k _ (m.trans _ hA h)).mpr ((t _ (m.trans _ hA h)).mp h)⟩
  exact fun e => e.symm ▸ t

theorem atom (m : ModelsZF W) (hx : Generated W X) (n i j : ℕ)
    (R : Z → Z → Prop) (rel : R = Eq ∨ R = (· ∈ ·)) :
    ∃ A, Generated W A ∧ Table W (natZ n) X A (fun p => Match X (natZ i) (natZ j) p R) := by
  apply table m hx (nat m i) (nat m j) n (fun Y a b p => Match Y a b p R)
  · rcases rel with rfl|rfl <;> unfold Match <;> firstOrder
  intro A h t
  rcases rel with rfl|rfl
  · exact .inl (.inr (.inl ⟨(t _ h).mpr rfl,fun _ k u => (t _ k).mp u⟩))
  exact .inl (.inr (.inr ⟨(t _ h).mpr rfl,fun _ k u => (t _ k).mp u⟩))

theorem negative (m : ModelsZF W) (hx : Generated W X) (hb : Generated W B) (n : ℕ) :
    ∃ A, Generated W A ∧ Table W (natZ n) X A (fun p => p ∉ B) := by
  apply table m hx hb hb n (fun _ b _ p => p ∉ b)
  · firstOrder
  intro A h t
  exact .inr (.inl (.inl ⟨(t _ h).mpr rfl,fun _ k u => (t _ k).mp u⟩))

theorem both (m : ModelsZF W) (hx : Generated W X) (hb : Generated W B)
    (hc : Generated W C) (n : ℕ) :
    ∃ A, Generated W A ∧ Table W (natZ n) X A (fun p => p ∈ B ∧ p ∈ C) := by
  apply table m hx hb hc n (fun _ b c p => p ∈ b ∧ p ∈ c)
  · firstOrder
  intro A h t
  exact .inr (.inl (.inr ⟨(t _ h).mpr rfl,fun _ k u => (t _ k).mp u⟩))

theorem project (m : ModelsZF W) (hx : Generated W X) (hb : Generated W B) (n : ℕ) :
    ∃ A, Generated W A ∧ Table W (natZ n) X A (fun p => ∃ q ∈ B, ∀ z ∈ p, z ∈ q) := by
  apply table m hx hb hb n (fun _ b _ p => ∃ q ∈ b, ∀ z ∈ p, z ∈ q)
  · firstOrder
  intro A h t
  exact .inr (.inr (.inl ⟨(t _ h).mpr rfl,fun _ k u => (t _ k).mp u⟩))

end
end UniversalDet.OrdinalDefinition
