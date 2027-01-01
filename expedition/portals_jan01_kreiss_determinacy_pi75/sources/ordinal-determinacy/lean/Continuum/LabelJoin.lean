import Continuum.LabelReal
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

def bundle (M F G : Z) := (space M omegaZ).sep fun Y =>
  ∃ i ∈ omegaZ, ∃ X ∈ Parameters.realSets M, pair i X ∈ G ∧
  ∃ A ∈ X, Tagged omegaZ F (natZ 0) (natZ 1) i A Y

def Slice (W F o p R S i X : Z) :=
  X ⊆ R ∧ ∀ A ∈ R, A ∈ X ↔ ∃ Y ∈ S, Tagged W F o p i A Y

theorem slice_code (w f o p r s i x : ι) : Expressible (fun _ v =>
    Slice (v w) (v f) (v o) (v p) (v r) (v s) (v i) (v x)) := by
  unfold Slice
  apply Expressible.conj (by firstOrder)
  apply Expressible.boundedAll
  apply Expressible.iff (by firstOrder)
  apply Expressible.bounded
  apply tagged_code

theorem bundle_mem (m : ModelsZF M) (f : F ∈ M) (g : G ∈ M) : bundle M F G ∈ Γ := by
  let c := fun i : Fin 6 => some i
  have e : Expressible (fun _ (v : Option (Fin 6) → Z) =>
      ∃ i ∈ v (c 0), ∃ X ∈ v (c 1), pair i X ∈ v (c 2) ∧
        ∃ A ∈ X, Tagged (v (c 0)) (v (c 3)) (v (c 4)) (v (c 5)) i A (v none)) := by
    apply Expressible.bounded
    apply Expressible.bounded
    apply Expressible.conj (by firstOrder)
    apply Expressible.bounded
    apply tagged_code
  exact in_space.mpr ⟨sep_subset,e.sep m (Collapse.reals_mem m) ![w₀,Γ,G,F,o₀,o₁] (by
    intro j; fin_cases j; exact m.omega_mem; exact (Parameters.real_sets_od m).1; exact g
    · exact f
    · exact natZ_mem m 0
    exact natZ_mem m 1)⟩

theorem unbundle (m : ModelsZF M) (f : F ∈ M) (c : Referee.Chart M w₀ F)
    (g : UniqueValues G) (a : i ∈ w₀) (b : X ∈ Γ) (d : pair i X ∈ G) :
    Slice w₀ F o₀ o₁ ℜ (bundle M F G) i Y ↔ Y = X := by
  have v := (in_space.mp b).1
  have r (A : Z) (h : A ∈ ℜ) : A ∈ X ↔ ∃ Y ∈ bundle M F G, Tagged w₀ F o₀ o₁ i A Y := by
    constructor
    · intro p
      obtain ⟨Y,l,t⟩ := tag_real m f a h
      exact ⟨_,mem_sep.mpr ⟨l,_,a,_,b,d,_,p,t⟩,t⟩
    rintro ⟨Y,y,t⟩
    obtain ⟨_,j,k,Z,u,e,B,q,s⟩ := mem_sep.mp y
    obtain ⟨l,z⟩ := Referee.chart_full m m.omega_mem c
    obtain ⟨rfl,p⟩ := tag_read l z t s a (in_space.mp h).1
    obtain rfl := g d e
    rwa [show A = B from ZFSet.ext fun _ => ⟨fun i => p i,
      fun i => (tag_read l z s t a (in_space.mp (v q)).1).2 i⟩]
  refine ⟨fun h => ?_,fun e => e.symm ▸ ⟨v,r⟩⟩
  exact ZFSet.ext fun _ => ⟨fun i => (r _ (h.1 i)).mpr ((h.2 _ (h.1 i)).mp i),
    fun i => (h.2 _ (v i)).mpr ((r _ (v i)).mp i)⟩

end
end CanonicalContinuum.Labels
