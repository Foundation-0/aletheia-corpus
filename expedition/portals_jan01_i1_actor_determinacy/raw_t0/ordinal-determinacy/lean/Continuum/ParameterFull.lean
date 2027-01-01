import Continuum.ParameterGround
namespace CanonicalContinuum.Parameters
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.OrdinalDefinition UniversalDet.Search.Code.Small
open CanonicalContinuum.Definition CanonicalContinuum.Matrix CanonicalContinuum.Long
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Ω₀" => Ordinal.omega0

theorem hereditary_iff (m : ModelsZF M) : x ∈ hereditary M T ↔
    ∃ B ∈ M, B.IsTransitive ∧ x ∈ B ∧ ∀ y ∈ B, Def M (Params T) y := by
  rw [member m]
  constructor
  · rintro ⟨B,b,k,h⟩
    exact ⟨_,b,fun _ i _ => (h _ i).1 _,k,fun _ i => sound m (m.trans _ b i) (h _ i).2⟩
  rintro ⟨B,b,h,k,w⟩
  exact ⟨_,b,k,fun _ i => ⟨fun _ j => h _ i j,complete m (w _ i)⟩⟩

theorem full_iff (m : ModelsZF M) :
    hereditary M T = M ↔ ∀ x ∈ M, Def M (Params T) x := by
  constructor
  · intro e x h
    exact definable m (show x ∈ hereditary M T by rw [e]; exact h)
  intro a
  ext x
  refine ⟨fun h => sub h,fun i => ?_⟩
  have l := m.rankOrdinal (m.adjoin i m.empty)
  exact (hereditary_iff m).mpr ⟨_,m.rank_mem l,rankIn_trans m.trans _,
    rankIn_iff.mpr ⟨i,rank_lt_of_mem (mem_insert _ _)⟩,fun _ h => a _ (rankIn_iff.mp h).1⟩

end
end CanonicalContinuum.Parameters
