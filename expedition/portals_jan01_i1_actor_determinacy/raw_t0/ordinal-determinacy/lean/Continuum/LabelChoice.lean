import Continuum.LabelModels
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

def Chooser (M q F : Z) :=
  ∃ x ∈ M, ∃ Y ∈ M, q = pair x Y ∧ ∃ y ∈ Y, pair x y ∈ F ∧ ∀ z ∈ Y, pair x z ∈ F → z = y

def Pick (M x Y y : Z) := y ∈ Y ∧ ∃ q ∈ M, q = pair x Y ∧
  ∃ F ∈ M, Referee.Chosen Chooser M q F ∧ pair x y ∈ F

theorem chooser_code (q f : ι) : Expressible (fun M v => Chooser M (v q) (v f)) := by
  unfold Chooser; firstOrder

theorem pick_code (x y z : ι) : Expressible (fun M v => Pick M (v x) (v y) (v z)) := by
  unfold Pick
  apply Expressible.conj (by firstOrder)
  apply Expressible.bound
  apply Expressible.conj (by firstOrder)
  apply Expressible.bound
  exact (Referee.chosen_code Chooser (@chooser_code) _ _).conj (by firstOrder)

theorem pick_unique (m : ModelsZF M) (a : Pick M x Y y) (b : Pick M x Y z) : y = z := by
  obtain ⟨i,_,_,rfl,_,u,g,j⟩ := a
  obtain ⟨l,_,_,rfl,_,v,h,k⟩ := b
  obtain rfl := Referee.chosen_unique Chooser m u v g h
  obtain ⟨_,_,_,_,e,_,_,_,r⟩ := g.1
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  exact (r y i j).trans (r z l k).symm

theorem pick_exists (m : ModelsZF M) (i : x ∈ M) (j : Y ∈ Fixed M x) (h : Y.Nonempty) :
    ∃ y, Pick M x Y y := by
  obtain ⟨y,v⟩ := h
  have u := Parameters.trans m _ j v
  obtain ⟨D,d,r⟩ := single_rule m (Parameters.definable m u)
  have k := m.pair _ i _ (Parameters.sub u)
  have a := rank_def m (m.rankOrdinal k)
  have f := Parameters.pairs m a a d
  have g : x ∈ rankIn M ({x,y} : Z).rank := rankIn_iff.mpr
    ⟨i,rank_lt_of_mem (show x ∈ ({x,y} : Z) by simp)⟩
  have w : y ∈ rankIn M ({x,y} : Z).rank := rankIn_iff.mpr
    ⟨Parameters.sub u,rank_lt_of_mem (show y ∈ ({x,y} : Z) by simp)⟩
  have l := Parameters.sub j
  have e : ∃ F, OD M F ∧ Chooser M (pair x Y) F :=
    ⟨_,od_iff.mpr f,_,i,_,l,rfl,_,v,
      pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨g,w⟩,(r y (Parameters.sub u)).mpr rfl⟩,
      fun _ z p => (r _ (m.trans _ l z)).mp (pair_filterPairs.mp p).2⟩
  obtain ⟨F,b,t⟩ := Referee.chosen_exists Chooser m e
  obtain ⟨_,_,_,_,q,_,p,c,_⟩ := t.1
  obtain ⟨rfl,rfl⟩ := pair_inj.mp q
  exact ⟨_,p,_,m.ordered i l,rfl,_,b,t,c⟩

end
end CanonicalContinuum.Labels
