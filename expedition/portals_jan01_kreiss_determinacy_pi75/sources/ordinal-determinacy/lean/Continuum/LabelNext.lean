import Continuum.LabelWalk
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
open CanonicalContinuum.RefereePlay
variable {xs : Play (Letter K)} {rs : Play (Letter w.state)}
local notation "S₀" => Positions M w.state

theorem appended (m : ModelsZF M) (k : K ∈ M) (f : IsFunc (natZ n) K X) (i : x ∈ K)
    (h : AddAt (natZ n) x X Y) : IsFunc (natZ (n+1)) K Y := by
  obtain ⟨_,_,g,t⟩ := RefereePlay.append m k f i
  rw [add_iff.mp h,← add_iff.mp t]
  exact g

theorem next (m : ModelsZF M) (k : K ∈ M) (h : Line M K b₀ n p)
    (t : pair p q ∈ walks w) : LineStep w n p q ∧ Line M K b₀ (n+1) q := by
  obtain ⟨_,_,a,_,_,s,e⟩ := pair_filterPairs.mp t
  obtain ⟨l,rfl⟩ := omegaZ_cases a
  obtain rfl := (succ_iff _ _).mp s
  have w' := e
  obtain ⟨_,x,_,y,d,f,g,_,u,_,v,c,_,i,_,_,_,j,_,b,z,_⟩ := e
  have l₁ : Line M K b₀ l p := ⟨_,x,_,y,d,f,g⟩
  obtain rfl := l₁.index h
  exact ⟨w',_,u,_,v,c,appended m k f i b,appended m w.states g j z⟩

theorem LineStep.subs (h : LineStep w n (pair X Y) (pair U T)) : X ⊆ U ∧ Y ⊆ T := by
  obtain ⟨_,_,_,_,e,_,_,_,_,_,_,d,_,_,_,_,_,_,_,b,z,_⟩ := h
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  obtain ⟨rfl,rfl⟩ := pair_inj.mp d
  exact ⟨fun _ i => b.2.1 _ i,fun _ i => z.2.1 _ i⟩

end
end CanonicalContinuum.Labels
