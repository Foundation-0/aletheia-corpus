import Continuum.RefereeStates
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

def Writes (R H V B i j l X Y U T a b : Z) :=
  ∃ Z₁ ∈ H, AddAt i a X Z₁ ∧ AddAt j b Z₁ U ∧
    ∃ u ∈ B, pair i u ∈ Y ∧ ∃ v ∈ B, ∃ Z₂ ∈ V,
      AddAt j u Y Z₂ ∧ AddAt l v Z₂ T ∧ pair (pair Z₁ u) (pair v b) ∈ R

def Advance (K B H V R i j l p q a b : Z) :=
  ∃ X ∈ H, ∃ Y ∈ V, p = pair X Y ∧ IsFunc i K X ∧ IsFunc j B Y ∧
    (∀ t ∈ i, ∀ x ∈ K, pair t x ∈ X → x ∈ a) ∧
    ∃ U ∈ H, ∃ T ∈ V, q = pair U T ∧ Writes R H V B i j l X Y U T a b

theorem instructions_code (i j x y r : ι) :
    Expressible (fun _ v => pair (pair (v i) (v j)) (pair (v x) (v y)) ∈ v r) := by
  have e : Expressible (fun M v => ∃ a ∈ M, ∃ b ∈ M,
      a = pair (v i) (v j) ∧ b = pair (v x) (v y) ∧ pair a b ∈ v r) := by firstOrder
  obtain ⟨φ,h⟩ := e
  refine ⟨φ,fun W m S v u => (h W m S v u).trans ?_⟩
  constructor
  · rintro ⟨_,_,_,_,rfl,rfl,t⟩; exact t
  intro t
  have p := m _ (u r) t
  exact ⟨_,fst_in m p,_,snd_in m p,rfl,rfl,t⟩

theorem writes_code (r h v b i j l x y u t a z : ι) :
    Expressible (fun _ w => Writes (w r) (w h) (w v) (w b) (w i) (w j) (w l)
      (w x) (w y) (w u) (w t) (w a) (w z)) := by
  unfold Writes AddAt
  apply Expressible.bounded
  iterate 2 apply Expressible.conj (by firstOrder)
  apply Expressible.bounded
  apply Expressible.conj (by firstOrder)
  iterate 2 apply Expressible.bounded
  iterate 2 apply Expressible.conj (by firstOrder)
  apply instructions_code

theorem advance_code (k b h v r i j l p q a z : ι) :
    Expressible (fun _ w => Advance (w k) (w b) (w h) (w v) (w r) (w i) (w j) (w l)
      (w p) (w q) (w a) (w z)) := by
  unfold Advance
  iterate 2 apply Expressible.bounded
  iterate 4 apply Expressible.conj (by firstOrder)
  iterate 2 apply Expressible.bounded
  apply Expressible.conj (by firstOrder)
  apply writes_code

end
end CanonicalContinuum.RefereePlay
