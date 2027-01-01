import UniversalDet.LimitBound

/-!
# Simultaneous elementary rank cuts in the ambient universe

Starting above any prescribed ordinal below Ω, iterate the witness bound
ω times. Taking the supremum gives a common elementary rank even for a
structure known only to be a subset of V_Ω.
-/

namespace UniversalDet.Limit
noncomputable section
open ZFSet Cardinal Comparison.Hull

variable {Ω : Cardinal.{0}} {D : Ord → Z} {a ρ : Ord}

theorem finite_bounded {n : ℕ} {v : Fin n → Z} {f : ℕ → Ord} (hf : Monotone f)
    (hv : InModel (vonNeumann (⨆ i, f i)) v) :
    ∃ k : ℕ, InModel (vonNeumann (f k)) v := by
  have h (i : Fin n) : ∃ j, (v i).rank < f j := Ordinal.lt_iSup_iff.mp (mem_vonNeumann.mp (hv i))
  let j (i : Fin n) := (h i).choose
  refine ⟨Finset.univ.sup j, fun i => mem_vonNeumann.mpr ?_⟩
  exact (h i).choose_spec.trans_le (hf (Finset.le_sup (f := j) (Finset.mem_univ i)))

/-- All indicated first-order structures, each with its own unary predicate. -/
theorem reflect (hΩ : Ω.IsInaccessible) (ha : a < Ω.ord)
    (small : ∀ t ≤ a, D t ⊆ vonNeumann Ω.ord) (S : Ord → Z → Prop) (hρ : ρ < Ω.ord) :
    ∃ η < Ω.ord, ρ < η ∧ ∀ t ≤ a, Elementary (S t) (rankIn (D t) η) (D t) id := by
  have lim := isSuccLimit_ord hΩ.aleph0_lt.le
  have aux (b : Set.Iio Ω.ord) := simultaneous_bound hΩ ha small S b.property
  let step (b : Set.Iio Ω.ord) : Set.Iio Ω.ord :=
    ⟨max (b.val + 1) (aux b).choose, max_lt (lim.succ_lt b.property) (aux b).choose_spec.1⟩
  let g : ℕ → Set.Iio Ω.ord := Nat.rec ⟨ρ+1, lim.succ_lt hρ⟩ (fun _ b => step b)
  let f (k : ℕ) := (g k).val
  have mono : Monotone f := by
    apply monotone_nat_of_le_succ
    intro i
    exact (Order.le_succ (f i)).trans (le_max_left _ _)
  let η := ⨆ i, f i
  have lt : η < Ω.ord := Ordinal.iSup_lt_of_lt_cof
    (mk_le_aleph0.trans_lt (hΩ.aleph0_lt.trans_le hΩ.le_cof_ord)) (fun i => (g i).property)
  refine ⟨η, lt, (Order.lt_succ ρ).trans_le (Ordinal.le_iSup f 0), ?_⟩
  intro t ht
  apply tv_elementary (fun _ h => (rankIn_iff.mp h).1)
  intro n p v hv he
  obtain ⟨k,hk⟩ := finite_bounded (v := v) mono
    (fun i => mem_vonNeumann.mpr (rankIn_iff.mp (hv i)).2)
  have bound := (aux (g k)).choose_spec.2 t ht n p v hk
  have next : (aux (g k)).choose ≤ f (k+1) := le_max_right _ _
  have spec := pick_spec he
  exact ⟨_, rankIn_iff.mpr ⟨spec.1, bound.trans_le (next.trans (Ordinal.le_iSup f (k+1)))⟩,
    spec.2⟩

/-- The input tuple of parameters can be included as well. -/
theorem reflect_with (hΩ : Ω.IsInaccessible) (ha : a < Ω.ord)
    (small : ∀ t ≤ a, D t ⊆ vonNeumann Ω.ord) (S : Ord → Z → Prop)
    {n : ℕ} {v : Fin n → Z} (hv : InModel (D a) v) :
    ∃ η < Ω.ord, InModel (rankIn (D a) η) v ∧
      ∀ t ≤ a, Elementary (S t) (rankIn (D t) η) (D t) id := by
  let f (i : Fin n) := (v i).rank
  have h := countable_sup_small hΩ (f := f) (fun i => mem_vonNeumann.mp (small a le_rfl (hv i)))
  obtain ⟨η,lt,high,cuts⟩ := reflect hΩ ha small S h
  exact ⟨η, lt, (fun i => rankIn_iff.mpr ⟨hv i, (Ordinal.lt_iSup_add_one f i).trans high⟩), cuts⟩

end
end UniversalDet.Limit
