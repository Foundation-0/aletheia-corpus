import Continuum.InsideCollapse
namespace CanonicalContinuum.Invariance
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Small UniversalDet.Search.Code.Collapse UniversalDet.Limit.Packing
open UniversalDet.Foundations
noncomputable section
variable {M N V W D B P R G H A X Y F J K T L U I p q x y z r i j f g : Z}
variable {κ δ α β γ ε : UniversalDet.Ord} {ι : Type}
local notation "Λ" => κ.toZFSet
local notation "V₁" => extension M G

theorem zero_band : band 0 κ = levy κ := by
  ext p
  change p ∈ (levy κ).sep (fun q => ∀ z ∈ q, z ∉ ambient (0 : UniversalDet.Ord).toZFSet) ↔ _
  rw [mem_sep]
  refine and_iff_left_of_imp (fun _ _ _ h => ?_)
  obtain ⟨_,_,y,v,_⟩ := mem_prod.mp h
  exact notMem_empty y (Ordinal.toZFSet_zero ▸ v)

theorem small_ground (m : ModelsZFC M) (d : ExtendibleIn M κ)
    (h : FullCollapse M κ V) (x : X ∈ M) (l : X.rank < κ) :
    ModelsZFC V ∧ Lists V omegaZ X := by
  obtain ⟨_,G,k,_,ev⟩ := h
  have a := reverse_generic (P := levy κ) (fun _ => levy_mem) k
  have r : RevGen M (band 0 κ) G := by rw [zero_band]; exact a
  rw [Small.extension_eq (raw_valuation ev m.1.trans).universe_eq]
  exact ⟨(revBase m.1 (levy_in m.1 d.2.1.1)).zfc a m.2,
    count_old m (.inl d) (Ordinal.omega0_pos.trans d.1) m.1 (fun _ i => i) r x l⟩

theorem bridge (m : ModelsZFC M) (c : (M : Set Z).Countable)
    (b : Base M P R) (d : ExtendibleIn M κ) (u : P.rank < κ)
    (h : FullCollapse M κ V) (k : p ∈ P) :
    ∃ H ∈ V, Forcing.Generic M P R H ∧ p ∈ H ∧ FullCollapse (extension M H) κ V := by
  have z := (d.2.1.limit m.1 d.1.le).succ_lt u
  have e : (P.powerset ∩ M).rank < κ :=
    (rank_mono (show P.powerset ∩ M ⊆ P.powerset from fun _ i => (mem_inter.mp i).1)).trans_lt
      ((rank_powerset P).trans_lt z)
  obtain ⟨v,t⟩ := small_ground m d h (m.1.power _ b.order.conditions) e
  obtain ⟨H,j,g,o⟩ := reaches b v h.1 t k
  exact ⟨H,j,g,o,solovay_at m c d V h H j (generic_small m d b.order u g h.1) _ _ b.order g⟩

end
end CanonicalContinuum.Invariance
