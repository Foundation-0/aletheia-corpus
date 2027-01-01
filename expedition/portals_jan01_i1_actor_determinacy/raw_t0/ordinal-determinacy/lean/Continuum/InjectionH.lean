import Continuum.SmallClosure

namespace CanonicalContinuum.Star
noncomputable section
open UniversalDet ZFSet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Referee CanonicalContinuum.Matrix
local notation "Ord" => UniversalDet.Ord
variable {M N K V B W U T H X Y P Q R G F I J D A x y z p i j : Z}
variable {ρ α β γ δ κ : Ord} {ι : Type}
local notation "Ω₀" => Ordinal.omega0
local notation "Λ" => α.toZFSet
local notation "Κ" => ρ.toZFSet

theorem inject (m : ModelsZF M) (h : I ∈ M) (o : I.IsOrdinal) (k : X ∈ M) :
    Lists M I X ↔ ∃ F ∈ M, IsFunc X I F ∧ Collapse.One X F := by
  refine ⟨?_,fun ⟨_,u,f,a⟩ => Collapse.reverse_list m k h u f a⟩
  rintro ⟨F,b,u,c⟩
  let P := fun x i => pair i x ∈ F ∧ ∀ j ∈ I, pair j x ∈ F → Limit.Packing.Le i j
  let H := filterPairs (prod X I) P
  have e : Expressible (fun _ (v : Option (Option (Option (Fin 2))) → Z) =>
      pair (v none) (v (some none)) ∈ v (some (some (some 0))) ∧
        ∀ j ∈ v (some (some (some 1))), pair j (v (some none)) ∈ v (some (some (some 0))) →
          Limit.Packing.Le (v none) j) := by firstOrder
  have t : H ∈ M := Long.filter_in m (m.product k h) e (i := ![F,I])
    (by intro i; fin_cases i; exact b; exact h) (fun _ _ _ => Iff.rfl)
  refine ⟨H,t,⟨sep_subset,?_⟩,?_⟩
  · intro x v
    obtain ⟨i,l,d,a⟩ := minimal o (fun i => pair i x ∈ F) (c x v)
    refine ⟨i,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨v,l⟩,d,a⟩,?_⟩
    intro j s
    obtain ⟨r,g,z⟩ := pair_filterPairs.mp s
    exact Limit.Packing.Le.anti (z i l d) (a j (pair_mem_prod.mp r).2 g)
  intro x _ y _ i p q
  exact u (pair_filterPairs.mp p).2.1 (pair_filterPairs.mp q).2.1

theorem closure_iff (m : ModelsZF M) :
    x ∈ hereditary M I ↔ x ∈ M ∧ Lists M I (closure M x) := by
  rw [member m]
  constructor
  · rintro ⟨T,v,t,a,l⟩
    have u := m.trans _ v a
    exact ⟨u,l.adjust (fun _ i => i) (least m u t a)⟩
  rintro ⟨a,l⟩
  exact ⟨_,closure_mem m a,trans m,root a,l⟩

theorem injection_iff (m : ModelsZF M) (k : Κ ∈ M) :
    x ∈ hereditary M Κ ↔ x ∈ M ∧
      ∃ F ∈ M, IsFunc (closure M x) Κ F ∧ Collapse.One (closure M x) F := by
  rw [closure_iff m]
  exact and_congr_right fun h => inject m k (isOrdinal_toZFSet ρ) (closure_mem m h)

end
end CanonicalContinuum.Star
