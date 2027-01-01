import UniversalDet.LimitRecursion

/-!
# Computing the limit ranks inside the earlier models

A sequence is given by one fixed membership formula at each successor,
and pointwise intersections at limits. There is no hypothesis that an
earlier model contains any of its successors as a set. Elementary cuts
for the earlier models suffice to reconstruct the restricted sequence.
-/

namespace UniversalDet.Limit
noncomputable section
open ZFSet Order

/-- The recursion equations through stage a. -/
structure Build (D : Ord → Z) (φ : Rule) (a : Ord) : Prop where
  step : ∀ i < a, ∀ x : Z,
    x ∈ D (i+1) ↔ x ∈ D i ∧ Holds (D i) φ (fun _ => x)
  limit : ∀ t ≤ a, IsSuccLimit t → ∀ x : Z, x ∈ D t ↔ ∀ i < t, x ∈ D i

namespace Build
variable {D : Ord → Z} {φ : Rule} {a b t η : Ord}
    (s : Build D φ a)
include s

theorem descend (hb : b ≤ t) (ht : t ≤ a) : D t ⊆ D b := by
  induction t using Ordinal.limitRecOn with
  | zero =>
    have e : b = 0 := le_bot_iff.mp hb
    subst b
    exact fun _ h => h
  | add_one t ih =>
    rcases hb.eq_or_lt with rfl | lt
    · exact fun _ h => h
    have hta := (Order.lt_succ t).trans_le ht
    exact fun x hx => ih (lt_succ_iff.mp lt) hta.le ((s.step _ hta x).mp hx).1
  | limit t lim _ =>
    rcases hb.eq_or_lt with rfl | lt
    · exact fun _ h => h
    exact fun x hx => (s.limit t ht lim x).mp hx _ lt

/-- Interval form of the recurrence. At a limit the indices below the
initial time b already contain every element of the starting model. -/
theorem mem_iff_all_next (hb : b ≤ t) (ht : t ≤ a) {x : Z} (hx : x ∈ D b) :
    x ∈ D t ↔ ∀ i < t, b ≤ i → x ∈ D i ∧ Holds (D i) φ (fun _ => x) := by
  constructor
  · intro h i hi _
    exact (s.step i (hi.trans_le ht) x).mp (s.descend (succ_le_iff.mpr hi) ht h)
  · intro h
    rcases hb.eq_or_lt with rfl | lt
    · exact hx
    induction t using Ordinal.limitRecOn with
    | zero => exact False.elim (not_lt_of_ge bot_le lt)
    | add_one i _ =>
      have l := Order.lt_succ i
      exact (s.step i (l.trans_le ht) x).mpr (h _ l (lt_succ_iff.mp lt))
    | limit t lim _ =>
      apply (s.limit t ht lim x).mpr
      intro i hi
      rcases le_total b i with bi | ib
      · exact (h i hi bi).1
      · exact s.descend ib (lt.le.trans ht) hx

theorem recursion (hb : b < a) (m : ModelsZF (D b)) (hr : rankIn (D b) η ∈ D b)
    (ha : a.toZFSet ∈ D b)
    (cuts : ∀ i < a, Elementary (fun _ => False) (rankIn (D i) η) (D i) id) :
    Recursion (D b) (rankIn (D b) η) φ (fun t => rankIn (D t) η) b a where
  model := m
  bound := hr
  start := m.trans _ ha (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb)
  finish := ha
  small := by
    intro t hbt hta x hx
    obtain ⟨h, r⟩ := rankIn_iff.mp hx
    exact rankIn_iff.mpr ⟨s.descend hbt hta h, r⟩
  rule := by
    intro t hbt hta x hx
    obtain ⟨h, r⟩ := rankIn_iff.mp hx
    rw [rankIn_iff, and_iff_left r, s.mem_iff_all_next hbt hta h]
    constructor
    · intro H i hi hbi
      obtain ⟨hi', hp⟩ := H i hi hbi
      have hr' := rankIn_iff.mpr ⟨hi', r⟩
      exact ⟨hr', (cut_holds (cuts i (hi.trans_le hta)) φ _ (fun _ => hr')).mpr hp⟩
    · intro H i hi hbi
      obtain ⟨hi', hp⟩ := H i hi hbi
      exact ⟨(rankIn_iff.mp hi').1,
        (cut_holds (cuts i (hi.trans_le hta)) φ _ (fun _ => hi')).mp hp⟩

/-- One fixed restricted final rank is a set in every earlier model. -/
theorem final_rank (hb : b < a) (m : ModelsZF (D b)) (hr : rankIn (D b) η ∈ D b)
    (ha : a.toZFSet ∈ D b)
    (cuts : ∀ i < a, Elementary (fun _ => False) (rankIn (D i) η) (D i) id) :
    rankIn (D a) η ∈ D b :=
  (s.recursion hb m hr ha cuts).value_mem le_rfl hb.le

/-- Smaller ranks need not be elementary. -/
theorem smaller_rank (hb : b < a) (m : ModelsZF (D b)) (hr : rankIn (D b) η ∈ D b)
    (ha : a.toZFSet ∈ D b)
    (cuts : ∀ i < a, Elementary (fun _ => False) (rankIn (D i) η) (D i) id)
    {ρ : Ord} (lt : ρ ≤ η) (hρ : rankIn (D b) ρ ∈ D b) :
    rankIn (D a) ρ ∈ D b := by
  have eq : rankIn (D a) ρ = rankIn (D a) η ∩ rankIn (D b) ρ := by
    ext x
    simp only [mem_inter, rankIn_iff]
    exact ⟨fun h => ⟨⟨h.1, h.2.trans_le lt⟩, s.descend hb.le le_rfl h.1, h.2⟩,
      fun h => ⟨h.1.1, h.2.2⟩⟩
  rw [eq]
  exact m.intersection (s.final_rank hb m hr ha cuts) hρ

end Build
end
end UniversalDet.Limit
