import Continuum.ImageOrdinal
namespace CanonicalContinuum.Images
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
open UniversalDet.Approx
local notation "Θ" => γ.toZFSet

theorem lift_list (m : ModelsZF M) (dc : Forcing.DC M) (a : A ∈ M) (b : B ∈ M)
    (f : F ∈ M) (v : Surjects A B F) (g : G ∈ M) (u : IsFunc w₀ B G) :
    ∃ H ∈ M, IsFunc w₀ A H ∧ Iteration.compose w₀ A B H F = G := by
  let E := filterPairs (prod w₀ A) fun i r => ∃ y ∈ B, pair i y ∈ G ∧ pair r y ∈ F
  let w := fun j : Fin 3 => some (some (some j))
  have q : Expressible (fun _ (r : Three (Fin 3) → Z) =>
      ∃ y ∈ r (w 0), pair (r (some none)) y ∈ r (w 1) ∧ pair (r none) y ∈ r (w 2)) := by
    firstOrder
  have e : E ∈ M := Long.filter_in m (m.product m.omega_mem a) q
    (i := ![B,G,F]) (by intro z; fin_cases z; exact b; exact g; exact f) (fun _ _ _ => Iff.rfl)
  have j (i) (h : i ∈ w₀) : ∃ r ∈ A, pair i r ∈ E := by
    obtain ⟨_,p,l⟩ := (isFunc_iff.mp u).2.2 i h
    obtain ⟨_,s,r⟩ := v.2 _ p
    exact ⟨_,s,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨h,s⟩,_,p,l,r⟩⟩
  obtain ⟨H,h,k,y⟩ := count_choice m dc a e j
  refine ⟨_,h,k,?_⟩
  ext z
  constructor
  · intro l
    obtain ⟨_,_,_,_,rfl⟩ := mem_prod.mp ((compose_function k v.1).1 l)
    obtain ⟨_,_,_,_,s,t⟩ := pair_mem_compose.mp l
    obtain ⟨_,_,_,p,r⟩ := pair_filterPairs.mp (y s)
    exact isFunc_unique v.1 r t ▸ p
  intro l
  obtain ⟨_,o,_,p,rfl⟩ := mem_prod.mp (u.1 l)
  obtain ⟨_,s,t⟩ := (isFunc_iff.mp k).2.2 _ o
  obtain ⟨_,_,_,j,r⟩ := pair_filterPairs.mp (y t)
  exact pair_mem_compose.mpr ⟨o,p,_,s,t,isFunc_unique u j l ▸ r⟩

theorem real_mem (m : ModelsZF M) (i : x ∈ M) (a : ∀ y ∈ x, y.IsOrdinal) :
    ℜ ∈ Labels.Inner M x := by
  have t := Labels.parameters_in m i a
  have h : ℜ ∈ Γ := in_space.mpr ⟨fun _ k => k,Collapse.reals_mem m⟩
  exact Parameters.trans m _ t (mem_insert_of_mem _ h)

end
end CanonicalContinuum.Images
