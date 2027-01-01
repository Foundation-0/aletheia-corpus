import Continuum.LowReflect
namespace CanonicalContinuum.Low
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
variable {C Q Z₁ Z₂ H₁ H₂ c d f h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Referee
variable {v q l m₁ b₁ p₁ : Z}

open UniversalDet.Columns UniversalDet.Search.Code.Collapse CanonicalContinuum.Matrix
variable {g ε₀ a b c p : Z} {ε τ : UniversalDet.Ord}
local notation "E₀" => ε.toZFSet
local notation "P₀" => conditions M Γ E₀
local notation "R₀" => reverse P₀
variable (w : Ready M γ ε)

open CanonicalContinuum.Coding (Short PowerBound small_ordinal)
open UniversalDet.Search.Code.Small
local notation "HH" => Star.hereditary V₁ Γ
local notation "KD" => rankIn K ε
open UniversalDet.Foundations UniversalDet.Comparison.Hull
include w

theorem cut_inside (m : ModelsZFC M) (gen : Forcing.Generic M P₀ R₀ G)
    (d : ExtendibleIn M ε) (sub : K ⊆ M) : KD ⊆ HH := by
  intro x h
  obtain ⟨y,k⟩ := rankIn_iff.mp h
  have t : Stage M ε (rankIn M x.rank) :=
    ⟨m.1.rank_mem (low m.1 w.height k),rankIn_trans m.1.trans _,Bounds.small_rank m d k⟩
  exact t.contains w gen ((base w).ground gen (sub y))
    (fun _ i => rankIn_iff.mpr ⟨m.1.trans _ (sub y) i,rank_lt_of_mem i⟩)

theorem classes (cnt : (M : Set Z).Countable) (gen : Forcing.Generic M P₀ R₀ G)
    (d : ExtendibleIn M ε) (p : Prefixes K M) (k : Class M ZFSet.IsOrdinal K)
    (r : Reuse.Reflects K ε) (c : Class HH ZFSet.IsOrdinal KD) (l : α < ε) :
    (Defined HH A₀ A ↔ IsPayoff V₁ A₀ A ∧ OD V₁ A) ∧
    (IsPayoff V₁ A₀ A ∧ OD V₁ A ↔ IsPayoff M A₀ A ∧ OD M A) ∧
    (IsPayoff M A₀ A ∧ OD M A ↔ IsPayoff K A₀ A ∧ OD K A) ∧
    (IsPayoff K A₀ A ∧ OD K A ↔ IsPayoff KD A₀ A ∧ OD KD A) := by
  have m := p.model
  have o := High.big m.1 d
  have b := High.strong m d
  have v := transfer w m cnt gen
  have n := (successor w m cnt gen o b).1
  have t := view w gen b l
  have a := low p.ground r.1 l
  have i := v.shared.ground w.row
  have q := p.equal_od (A := A) k a
  have u := cut_payoff (A := A) t.model i n t (fun _ z => v.shared.ground (p.sub z)) p.ground r
  have f : IsPayoff V₁ A₀ A ∧ OD V₁ A → IsPayoff M A₀ A ∧ OD M A := by
    rintro ⟨j,x⟩
    obtain ⟨e,g⟩ := pay_down m.1 v.shared v.down (p.sub a) j (od_iff.mp x)
    exact ⟨e,od_iff.mpr g⟩
  have h : IsPayoff M A₀ A ∧ OD M A → Defined HH A₀ A := by
    intro j
    obtain ⟨e,g⟩ := u.mpr (q.mp j)
    have s := cut_inside w m gen d p.sub
    exact t.of_od ⟨s e.1,e.2⟩ (od_iff.mpr (ascend s c (od_iff.mp g)))
  have j := t.up (A := A) (hclass t.model i)
  exact ⟨⟨j,h ∘ f⟩,⟨f,j ∘ h⟩,q,u.symm⟩

end
end CanonicalContinuum.Low
