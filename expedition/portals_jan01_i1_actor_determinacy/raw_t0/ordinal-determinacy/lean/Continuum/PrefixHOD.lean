import Continuum.RestorationTest
namespace CanonicalContinuum.Referee
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f g h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
variable {s₀ : Forcing.Presentation} {π τ : Z → Prop}
local notation "V₂" => extension K G

theorem inner_hod (sub : J ⊆ B) (h : Class B ZFSet.IsOrdinal J) : HOD J ⊆ HOD B := by
  intro y k
  obtain ⟨a,H,b,i,u,r⟩ := mem_sep.mp k
  exact mem_sep.mpr ⟨sub a,H,sub b,i,u,fun _ k => od_iff.mpr (ascend sub h (od_iff.mp (r _ k)))⟩

theorem Prefixes.hod_down (p₀ : Prefixes K B) : HOD B ⊆ HOD K := by
  have old (x) (h : x ∈ HOD B) : OD K x := by
    induction x using ZFSet.inductionOn with
    | _ x ih =>
      exact od_iff.mpr (p₀.bounded (fun _ j => j) (fun _ i j => parameter (p₀.old_ord i j) j)
        (od_iff.mp (HOD.od h)) fun _ i => (ih _ i (HOD.trans B _ h i)).1)
  intro z hz
  have a := (old _ hz).1
  obtain ⟨H,b,i,u,r⟩ := hull p₀.ground a (HOD.trans B) hz
  exact mem_sep.mpr ⟨a,H,b,i,u,fun _ k => old _ (r k)⟩

theorem Prefixes.same_hod (p₀ : Prefixes K B) (h : Class B ZFSet.IsOrdinal K) : HOD B = HOD K :=
  le_antisymm p₀.hod_down (inner_hod p₀.sub h)

theorem Prefixes.ordsets (p₀ : Prefixes K B) (h : Class B ZFSet.IsOrdinal K)
    (s : ∀ x ∈ A, x.IsOrdinal) : OD B A ↔ OD K A := by
  rw [od_iff,od_iff]
  exact ⟨fun a => p₀.bounded (fun _ j => j) (fun _ i j => parameter (p₀.old_ord i j) j)
    a (fun _ i => p₀.old_ord (p₀.model.1.trans _ a.1 i) (s _ i)),ascend p₀.sub h⟩

theorem inclusion93 (p₀ : Prefixes K B) (h : Class B ZFSet.IsOrdinal K) (j : J ⊆ K)
    (e : Class B ZFSet.IsOrdinal J) :
    (HOD J ⊆ HOD B ∧ HOD B = HOD K) ∧
    (∀ A, (∀ x ∈ A, x.IsOrdinal) → (OD J A → OD B A) ∧ (OD B A ↔ OD K A)) ∧
    (∀ X ∈ J, ∀ A, (IsPayoff J X A ∧ OD J A → IsPayoff B X A ∧ OD B A) ∧
      ((IsPayoff B X A ∧ OD B A) ↔ (IsPayoff K X A ∧ OD K A))) := by
  have sub : J ⊆ B := fun _ k => p₀.sub (j k)
  have up : ∀ A, OD J A → OD B A := fun _ a => od_iff.mpr (ascend sub e (od_iff.mp a))
  exact ⟨⟨inner_hod sub e,p₀.same_hod h⟩,fun _ s => ⟨up _,p₀.ordsets h s⟩,
    fun _ k _ => ⟨fun a => ⟨⟨sub a.1.1,a.1.2⟩,up _ a.2⟩,p₀.equal_od h (j k)⟩⟩

end
end CanonicalContinuum.Referee
