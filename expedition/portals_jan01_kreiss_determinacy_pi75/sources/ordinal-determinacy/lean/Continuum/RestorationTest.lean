import Continuum.Prefixes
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

namespace Prefixes
variable (p₀ : Prefixes K B)
include p₀

theorem sufficient (h : Psi K) : UniversalOD B := by
  intro α a l A v d
  have y := p₀.ordinal a
  obtain ⟨q,r⟩ := p₀.down (τ := ZFSet.IsOrdinal) (fun _ z => z)
    (fun _ i j => parameter (p₀.old_ord i j) j) y v (od_iff.mp d)
  exact (p₀.winner y q.1).mpr (h _ y l A q (rank_definition p₀.ground (od_iff.mpr r)))

theorem exact_test (h : Class B ZFSet.IsOrdinal K) : UniversalOD B ↔ Psi K := by
  refine ⟨?_,p₀.sufficient⟩
  intro u α k l A a z
  obtain ⟨v,d⟩ := (p₀.equal_od h k).mpr ⟨a,(rank_iff p₀.ground).mp z⟩
  exact (p₀.winner k a.1).mp (u α (p₀.sub k) l A v d)

theorem sentence_test (h : Class B ZFSet.IsOrdinal K) :
    UniversalOD B ↔ Holds K psiFormula Empty.elim :=
  (p₀.exact_test h).trans (psi_iff p₀.ground).symm

theorem scheme_test (h : Class B ZFSet.IsOrdinal K) : UniversalOD B ↔ Scheme K :=
  (p₀.exact_test h).trans (scheme_iff p₀.ground).symm

theorem below (h : Class B ZFSet.IsOrdinal K) (δ : UniversalDet.Ord) :
    (∀ α < δ, α.toZFSet ∈ B → 0 < α →
      ∀ A, IsPayoff B α.toZFSet A → OD B A → WinnerIn B α.toZFSet A) ↔
    (∀ (φ : Form (Fin 2)) (α : UniversalDet.Ord), α < δ → 0 < α →
      ∀ A, Defines K φ α.toZFSet A → IsPayoff K α.toZFSet A → Weak.Determined K α.toZFSet A) := by
  rw [scheme_below p₀.ground]
  constructor
  · intro f α u k l A a d
    obtain ⟨v,e⟩ := (p₀.equal_od h k).mpr ⟨a,d⟩
    exact (p₀.winner k a.1).mp (f α u (p₀.sub k) l A v e)
  intro f α u k l A a d
  have y := p₀.ordinal k
  obtain ⟨v,e⟩ := (p₀.equal_od h y).mp ⟨a,d⟩
  exact (p₀.winner y v.1).mpr (f α u y l A v e)

end Prefixes

theorem ordinary_failure : ∃ φ : Form (Fin 2), ∀ K, ModelsZF K → ¬ Psi K →
    ∃ α : UniversalDet.Ord, 0 < α ∧ ∃ A, Defines K φ α.toZFSet A ∧ IsPayoff K α.toZFSet A ∧
      OD K A ∧ ¬ Weak.Determined K α.toZFSet A ∧ ∀ B, Prefixes K B →
      ¬ WinnerIn B α.toZFSet A ∧ (Class B ZFSet.IsOrdinal K →
        IsPayoff B α.toZFSet A ∧ OD B A ∧ ∀ β < α, 0 < β →
          ∀ Y, IsPayoff B β.toZFSet Y → OD B Y → WinnerIn B β.toZFSet Y) := by
  obtain ⟨φ,c⟩ := failure_formula
  refine ⟨φ,?_⟩
  intro K m f
  obtain ⟨α,l,A,k,a,o,z,r⟩ := c K m f
  refine ⟨_,l,A,k,a,o,z,?_⟩
  intro B e
  refine ⟨fun w => z ((e.winner k.1 a.1).mp w),?_⟩
  intro h
  obtain ⟨v,d⟩ := (e.equal_od h k.1).mpr ⟨a,o⟩
  refine ⟨v,d,?_⟩
  intro β u g Y y q
  have b := m.trans _ k.1 (Ordinal.toZFSet_mem_toZFSet_iff.mpr u)
  obtain ⟨i,j⟩ := (e.equal_od h b).mp ⟨y,q⟩
  exact (e.winner b i.1).mpr (r β u Y i j g)

end
end CanonicalContinuum.Referee
