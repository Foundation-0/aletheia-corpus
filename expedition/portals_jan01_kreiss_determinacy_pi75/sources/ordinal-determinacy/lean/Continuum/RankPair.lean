import Continuum.ElementarityMM
namespace CanonicalContinuum.Reflection
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Search.Code UniversalDet.Search.Code.Small UniversalDet.Successor
variable {M D V W B F T U P R Q A C I S X Y x f g h i j t : Z}
variable {η α β δ ρ : UniversalDet.Ord}
variable {ι : Type} {κ : Type*}
local notation "E" => η.toZFSet
open CanonicalContinuum.Algebras CanonicalContinuum.Referee
open UniversalDet.Limit.Packing UniversalDet.Foundations
variable {d : Bool} {K y L : Z}
local notation "Λ" => α.toZFSet
open CanonicalContinuum.Positions
open UniversalDet.Foundations.Tower
open CanonicalContinuum.Seeds
variable {s : OrdinaryTower M δ} {e G H p q r u v z a b c L₁ J : Z}
local notation "Θ" => β.toZFSet
local notation "V₁" => extension M G
open UniversalDet.Foundations.OrderTest
variable {φ : Form (Fin 4)} {σ : Z → Z}

open UniversalDet.Limit UniversalDet.Companion
variable {Ω : Cardinal.{0}}
local notation "V₀" => vonNeumann Ω.ord

theorem rank_pair (v : Vopenka Ω) (mm : RankMM V₀) :
    ∃ χ : Form (Fin 2), ∀ high : Bool, ∀ s : Set Z, s.Countable →
    ∃ (V U : Z) (σ : Z → Z) (α β γ : UniversalDet.Ord) (φ ψ : Form (Fin 1))
      (D G P R H Q T : Z), Limit.Map V V₀ σ ∧ (∀ x ∈ s, Limit.Named U σ x) ∧
        Long.Pair91 high V U α β γ φ ψ D G P R H Q T ∧ MMPlusPlus V α ∧
        Long.Comparison91 V D (extension D G) (extension D H) ∧
        (high = true → CanonicalContinuum.Canonical.ContinuumTwo V₀ →
          CanonicalContinuum.Canonical.ContinuumTwo (extension D H) ∧ ¬ Collapse.CH (extension D H)) ∧
        Recognizes V D χ ∧ Recognizes V (extension D H) χ ∧
        (Weak.Universal (Berkeley.N V).carrier →
          Recovered V D (extension D H) ∧
          (UniversalOD (extension D G) ∧ UniversalOD (extension D H) ↔ Psi D)) := by
  obtain ⟨χ,w⟩ := note92
  refine ⟨χ,?_⟩
  intro high s a
  obtain ⟨V,U,σ,α,β,γ,φ,ψ,D,G,P,R,H,Q,T,e,y,p⟩ := Long.actual_pair v high a
  have m := (down e p.outer.1 p.count p.first).mpr mm
  exact ⟨V,U,σ,α,β,γ,φ,ψ,D,G,P,R,H,Q,T,e,y,p,m,p.comparison,
    fun d k => p.split d ((Long.two_iff e p.outer.1 (base_zf v.1)).mpr k),
    w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p m⟩

end
end CanonicalContinuum.Reflection
