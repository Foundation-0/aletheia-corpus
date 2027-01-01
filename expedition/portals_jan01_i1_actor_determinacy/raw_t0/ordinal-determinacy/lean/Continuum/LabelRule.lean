import Continuum.LabelBook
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

def Wire (K B H X L R z t : Z) :=
  ∃ h ∈ H, ∃ i ∈ B, z = pair h i ∧ ∃ j ∈ B, ∃ x ∈ K, t = pair j x ∧
    ∃ u ∈ X, ∃ v ∈ X, pair i u ∈ L ∧ pair j v ∈ L ∧ pair (pair h u) (pair v x) ∈ R

def Accept (K B H X L R Y z t : Z) :=
  Wire K B H X L R z t ∨ ¬ ∃ q ∈ Y, Wire K B H X L R z q

def instructions (K B H X L R : Z) :=
  filterPairs (prod (prod H B) (prod B K)) (Accept K B H X L R (prod B K))

theorem wire_code (k b h x l r z t : ι) :
    Expressible (fun _ v => Wire (v k) (v b) (v h) (v x) (v l) (v r) (v z) (v t)) := by
  unfold Wire
  iterate 2
    iterate 2 apply Expressible.bounded
    apply Expressible.conj (by firstOrder)
  iterate 2 apply Expressible.bounded
  iterate 2 apply Expressible.conj (by firstOrder)
  apply RefereePlay.instructions_code

theorem accepts_code (k b h x l r y z t : ι) :
    Expressible (fun _ v => Accept (v k) (v b) (v h) (v x) (v l) (v r) (v y) (v z) (v t)) := by
  unfold Accept
  apply Expressible.disj (wire_code _ _ _ _ _ _ _ _)
  apply Expressible.neg
  apply Expressible.bounded
  apply wire_code

theorem install (m : ModelsZF M) (t : T ∈ I₀) (k : K ∈ I₀) (b : B ∈ I₀) (h : H ∈ I₀)
    (x : Def M π X) (l : Def M π L) (r : Def M π R) :
    instructions K B H X L R ∈ I₀ := by
  have v := Parameters.model m (Parameters.definable m t)
  have s := v.product h b
  have a := v.product b k
  let c := fun n : Fin 8 => some n
  have e : Expressible (fun _ (w : Option (Fin 8) → Z) =>
      ∃ z ∈ w (c 7), ∃ t ∈ w (c 6), w none = pair z t ∧
        Accept (w (c 0)) (w (c 1)) (w (c 2)) (w (c 3)) (w (c 4)) (w (c 5)) (w (c 6)) z t) := by
    iterate 2 apply Expressible.bounded
    apply Expressible.conj (by firstOrder)
    apply accepts_code
  have u : instructions K B H X L R ⊆ prod (prod H B) (prod B K) := by unfold instructions filterPairs; exact sep_subset
  apply Parameters.introduce m (Parameters.sub t) _ (fun _ j => v.trans _ (v.product s a) (u j))
  apply Def.subsets m (Parameters.definable m (v.product s a)) u e
    ![K,B,H,X,L,R,prod B K,prod H B]
  · intro i; fin_cases i
    · exact Parameters.definable m k
    · exact Parameters.definable m b
    · exact Parameters.definable m h
    · exact x
    · exact l
    · exact r
    · exact Parameters.definable m a
    exact Parameters.definable m s
  intro p _
  constructor
  · rintro ⟨_,i,_,j,rfl,d⟩
    exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨i,j⟩,d⟩
  intro j
  obtain ⟨_,d,_,g,rfl⟩ := mem_prod.mp (u j)
  exact ⟨_,d,_,g,rfl,(pair_filterPairs.mp j).2⟩

end
end CanonicalContinuum.Labels
