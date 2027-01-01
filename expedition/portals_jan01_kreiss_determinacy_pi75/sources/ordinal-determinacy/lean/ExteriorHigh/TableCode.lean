import ExteriorHigh.Countable
import ExteriorHigh.ReflectPair
namespace UniversalDet.ExteriorHigh
noncomputable section
open ZFSet Search.Code Search.Code.Small Foundations Limit
variable {M W X A Y U V T H P R g : Z} {π : Z → Z}

open Descriptive Foundations.Tower Companion
variable {K L B I C F D O Q S Z' a b p q r i j k n o y z f x : Z} {χ μ : Ord} {ι : Type}

variable {μ' : List (Letter X) → Z}

theorem label_at (l : List (Letter X)) :
    pair (posZ l) U ∈ labels μ' ↔ μ' l = U := by
  constructor
  · intro h
    obtain ⟨r,e⟩ := mem_range.mp h
    obtain ⟨a,b⟩ := pair_inj.mp e
    obtain rfl := posZ_injective a
    exact b
  rintro rfl
  exact mem_range.mpr ⟨l,rfl⟩

theorem label_mem (m : ModelsZF M) (h : labels μ' ∈ M)
    (l : List (Letter X)) : μ' l ∈ M :=
  snd_in m.trans (m.trans _ h ((label_at l).mpr rfl))

def Table (M O X L : Z) :=
  (∀ z ∈ L, ∃ i ∈ O, ∃ p ∈ M, ∃ u ∈ M, z = pair p u ∧ IsFunc i X p) ∧
  (∀ i ∈ O, ∀ p ∈ M, IsFunc i X p → ∃ u ∈ M, pair p u ∈ L ∧
    ∀ v ∈ M, pair p v ∈ L → u = v) ∧
  ∀ p ∈ M, ∀ q ∈ M, ∀ u ∈ M, pair p u ∈ L → pair q u ∈ L → p = q

theorem table_code : Expressible (fun M (v : Fin 3 → Z) => Table M (v 0) (v 1) (v 2)) := by
  unfold Table
  firstOrder

theorem table_iff (m : ModelsZF M) (hx : X ∈ M) (hl : L ∈ M) :
    Table M omegaZ X L ↔
      ∃ μ : List (Letter X) → Z, labels μ = L ∧ Function.Injective μ := by
  constructor
  · rintro ⟨h,j,k⟩
    have pick (l : List (Letter X)) := j _ (natZ_in_omega _) _ (posZ_internal m hx l) (posZ_isFunc l)
    choose μ i a b using pick
    refine ⟨μ,?_,?_⟩
    · ext z
      constructor
      · intro s
        obtain ⟨l,rfl⟩ := mem_range.mp s
        exact a l
      intro s
      obtain ⟨_,u,_,_,_,v,rfl,t⟩ := h z s
      obtain ⟨n,rfl⟩ := omegaZ_cases u
      obtain ⟨l,_,rfl⟩ := posZ_onto t
      exact (label_at _).mpr (b l _ v s)
    intro l r e
    exact posZ_injective (k _ (posZ_internal m hx l) _ (posZ_internal m hx r) _
      (i r) (e ▸ a l) (a r))
  rintro ⟨μ,rfl,j⟩
  refine ⟨?_,?_,?_⟩
  · intro z a
    obtain ⟨l,rfl⟩ := mem_range.mp a
    exact ⟨_,natZ_in_omega _,_,posZ_internal m hx _,_,label_mem m hl l,rfl,posZ_isFunc _⟩
  · intro i hi p _ f
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    obtain ⟨l,_,rfl⟩ := posZ_onto f
    exact ⟨_,label_mem m hl l,(label_at _).mpr rfl,fun _ _ a => (label_at _).mp a⟩
  intro p _ q _ u _ a b
  obtain ⟨l,e⟩ := mem_range.mp a
  obtain ⟨r,t⟩ := mem_range.mp b
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  obtain ⟨rfl,c⟩ := pair_inj.mp t
  exact congrArg posZ (j c.symm)

theorem take_spec (l : List (Letter X)) {k : ℕ} (h : k ≤ l.length) :
    IsFunc (natZ k) X (posZ (l.take k)) ∧ posZ (l.take k) ⊆ posZ l := by
  constructor
  · simpa only [List.length_take,min_eq_left h] using posZ_isFunc (l.take k)
  intro z hz
  obtain ⟨i,hi,rfl⟩ := (posZ_mem_iff _ _).mp hz
  exact (posZ_iff _ _ _).mpr ⟨by simp at hi;omega,by rw [List.getElem_take]⟩

end
end UniversalDet.ExteriorHigh
