import Continuum.RefereeExtract
namespace CanonicalContinuum.RefereePlay
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open CanonicalContinuum.Obstruction CanonicalContinuum.OwnMoves UniversalDet.ClubGame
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
local notation "Z₀" => Positions M w.state
variable {σ₀ : Letter w.state} {y₀ : Letter K}


theorem NextRow.read {r : Play (Letter w.state)}
    (e : NextRow w n (recordAt x₁ r n) (recordAt x₁ r (n+1)) a b) :
    (x₁ (2*n+1)).val = a ∧ (x₁ (2*n+2)).val = b ∧ Good x₁ (2*n+1) ∧
    r (2*n+2) = r (2*n+1) ∧
    pair (r (2*n+3)).val (x₁ (2*n+2)).val ∈ w.ask (prefixAt x₁ (2*n+2)) (r (2*n+2)) := by
  obtain ⟨_,_,_,_,i,_,_,h,_,_,_,_,j,Z₁,_,c,d,u,_,t,v,_,_,_,y,z,s⟩ := e
  obtain ⟨rfl,rfl⟩ := pair_inj.mp i
  obtain ⟨rfl,rfl⟩ := pair_inj.mp j
  have aa : (x₁ (2*n+1)).val = a := read_prefix (d.2.1 _ c.1)
  have bb : (x₁ (2*n+2)).val = b := read_prefix d.1
  have uu : (r (2*n+2)).val = u := read_prefix (z.2.1 _ y.1)
  have vv : (r (2*n+3)).val = v := read_prefix z.1
  refine ⟨aa,bb,?_,Subtype.ext (uu.trans (read_prefix t).symm),?_⟩
  · intro k l
    rw [aa]
    exact h _ (natZ_lt.mpr l) _ (x₁ k).property ((Match.history_mem _ _ _).mpr ⟨_,l,rfl⟩)
  unfold Weak.Program.ask Weak.request
  refine mem_sep.mpr ⟨pair_mem_prod.mpr ⟨(r _).property,(x₁ _).property⟩,?_⟩
  rw [uu,vv,bb,extend_history x₁ (2*n+1),aa,← add_iff.mp c]
  exact s

theorem Initial.read {r : Play (Letter w.state)} (h : Initial w (recordAt x₁ r 0)) :
    r 0 = w.start ∧ pair (r 1).val (x₁ 0).val ∈ w.ask (prefixAt x₁ 0) (r 0) := by
  obtain ⟨y,u,i,h⟩ := h
  obtain ⟨a,b⟩ := pair_inj.mp i
  have c : x₁ 0 = y := Subtype.ext (read_prefix (l := 1) (a.symm ▸ posZ_at [y] 0 (by simp)))
  have d : r 0 = w.start := Subtype.ext (read_prefix (l := 2)
    (b.symm ▸ posZ_at [w.start,u] 0 (by simp)))
  have e : r 1 = u := Subtype.ext (read_prefix (l := 2)
    (b.symm ▸ posZ_at [w.start,u] 1 (by simp)))
  rw [c,d,e]
  exact ⟨rfl,h⟩

end
end CanonicalContinuum.RefereePlay
