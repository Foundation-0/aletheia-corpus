import Continuum.LabelPath
namespace CanonicalContinuum.Labels
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open CanonicalContinuum.Obstruction CanonicalContinuum.OwnMoves UniversalDet.ClubGame
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type}
variable {n l h : ℕ} {x₁ x₂ : Play (Letter K)} {f g : ℕ → Z}
variable {w : Weak.Program M K}
local notation "Λ" => κ.toZFSet
local notation "Δ" => δ.toZFSet
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "H₀" => Positions M K
local notation "V₀" => Positions M B
local notation "b₀" => w.state
local notation "r₀" => w.rule
local notation "I₀" => Parameters.hereditary M T
local notation "π" => Params T
local notation "ℜ" => space M omegaZ
local notation "Γ" => Parameters.realSets M
local notation "o₁" => natZ 1

theorem inner_dc (m : ModelsZF M) (d : Forcing.DC M) (i : x ∈ M)
    (o : ∀ y ∈ x, y.IsOrdinal) : Forcing.DC (Inner M x) := by
  intro B b E e h a
  obtain ⟨v,u,f,g,r,t⟩ := labelled_chain m d i b (Parameters.sub e) h a
  have n := inner_model m i o
  have l := real_lists m i o g (play_isFunc u)
  have k := parameters_in m i o
  refine ⟨v,?_,r,fun j => (accepted m (t j)).2⟩
  apply Parameters.introduce m (Parameters.sub k)
  · let z := fun j : Fin 8 => some j
    refine Def.by_unique m f
      (follows_code (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) none)
      ![x,B,E,Γ,w₀,o₀,(v 0).val,playZ u] ?_ (fun _ _ => follows_iff m t)
    intro j; fin_cases j
    · exact parameter i (.inr (mem_insert _ _))
    · exact Parameters.definable m b
    · exact Parameters.definable m e
    · exact (od_iff.mp (Parameters.real_sets_od m)).enlarge (fun _ j => .inl j)
    · exact parameter m.omega_mem (.inl (isOrdinal_toZFSet _))
    · exact Parameters.number m 0
    · exact Parameters.definable m (n.trans _ b (v 0).property)
    exact Parameters.definable m l
  intro z u
  exact n.trans _ (n.product n.omega_mem b) ((play_isFunc v).1 u)

end
end CanonicalContinuum.Labels
