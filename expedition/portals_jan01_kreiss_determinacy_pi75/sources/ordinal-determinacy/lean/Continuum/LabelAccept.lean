import Continuum.LabelLists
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

theorem pick_def (m : ModelsZF M) (i : x ∈ M) (l : Y ∈ M) (v : y ∈ Y)
    (d₀ : Def M (Params {x}) y) : ∃ z, Pick M x Y z := by
  obtain ⟨D,d,r⟩ := single_rule m d₀
  have k := m.pair _ i _ d₀.1
  have a := rank_def m (m.rankOrdinal k)
  have f := Parameters.pairs m a a d
  have g : x ∈ rankIn M ({x,y} : Z).rank := rankIn_iff.mpr
    ⟨i,rank_lt_of_mem (show x ∈ ({x,y} : Z) by simp)⟩
  have w : y ∈ rankIn M ({x,y} : Z).rank := rankIn_iff.mpr
    ⟨d₀.1,rank_lt_of_mem (show y ∈ ({x,y} : Z) by simp)⟩
  have e : ∃ F, OD M F ∧ Chooser M (pair x Y) F :=
    ⟨_,od_iff.mpr f,_,i,_,l,rfl,_,v,
      pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨g,w⟩,(r y d₀.1).mpr rfl⟩,
      fun _ z p => (r _ (m.trans _ l z)).mp (pair_filterPairs.mp p).2⟩
  obtain ⟨F,b,t⟩ := Referee.chosen_exists Chooser m e
  obtain ⟨_,_,_,_,q,_,p,c,_⟩ := t.1
  obtain ⟨rfl,rfl⟩ := pair_inj.mp q
  exact ⟨_,p,_,m.ordered i l,rfl,_,b,t,c⟩

def Accepts (M x B E b A y : Z) :=
  ∃ t ∈ M, t = pair x A ∧ ∃ Y ∈ M, (∀ z ∈ M, z ∈ Y ↔ z ∈ B ∧ pair b z ∈ E) ∧ Pick M t Y y

theorem accepts_expr (x b e u a y : ι) :
    Expressible (fun M v => Accepts M (v x) (v b) (v e) (v u) (v a) (v y)) := by
  unfold Accepts
  apply Expressible.bound
  apply Expressible.conj (by firstOrder)
  apply Expressible.bound
  apply Expressible.conj (by firstOrder)
  apply pick_code

theorem accepted (m : ModelsZF M) (h : Accepts M x B E b A y) : y ∈ B ∧ pair b y ∈ E := by
  obtain ⟨_,_,_,_,i,v,u⟩ := h
  exact (v _ (m.trans _ i u.1)).mp u.1

theorem deterministic (m : ModelsZF M) (h : Accepts M x B E b A y)
    (k : Accepts M x B E b A z) : y = z := by
  obtain ⟨_,_,rfl,Y,i,v,u⟩ := h
  obtain ⟨_,_,rfl,Z,j,w,l⟩ := k
  have eq : Y = Z := ZFSet.ext fun _ => ⟨fun a =>
    (w _ (m.trans _ i a)).mpr ((v _ (m.trans _ i a)).mp a),fun a =>
    (v _ (m.trans _ j a)).mpr ((w _ (m.trans _ j a)).mp a)⟩
  obtain rfl := eq
  exact pick_unique m u l

end
end CanonicalContinuum.Labels
