import Continuum.ImagePieces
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

def Duo (W F o p R Y z : Z) :=
  ∃ A ∈ R, ∃ B ∈ R, z = pair A B ∧ Piece W F o Y A ∧ Piece W F p Y B

theorem duo_code (w f o p r y z : ι) :
    Expressible (fun _ v => Duo (v w) (v f) (v o) (v p) (v r) (v y) (v z)) := by
  unfold Duo
  apply Expressible.bounded
  apply Expressible.bounded
  apply Expressible.conj (by firstOrder)
  exact (piece_code _ _ _ _ _).conj (piece_code _ _ _ _ _)

theorem real_square (m : ModelsZF M) :
    ∃ G, Def M IsOrdinal G ∧ UniqueValues G ∧ Iteration.Covers ℜ (prod ℜ ℜ) G := by
  obtain ⟨F,f,c⟩ := Referee.chart_exists m (Branches.omega_card m) le_rfl
  let G := filterPairs (prod ℜ (prod ℜ ℜ)) (Duo w₀ F o₀ o₁ ℜ)
  have a : Def M IsOrdinal w₀ := parameter m.omega_mem (isOrdinal_toZFSet _)
  have r := a.power m
  have v : ∀ l, Def M IsOrdinal (![w₀,F,o₀,o₁,ℜ] l) := by
    intro l; fin_cases l
    · exact a
    · exact Diagram.chart_def m m.omega_mem f c
    · exact parameter (natZ_mem m 0) ((isOrdinal_toZFSet _).mem (natZ_in_omega 0))
    · exact parameter (natZ_mem m 1) ((isOrdinal_toZFSet _).mem (natZ_in_omega 1))
    exact r
  let w := fun j : Fin 5 => Sum.inr (α := Option Unit) j
  have q : Def M IsOrdinal G :=
    Parameters.pairs m r (r.product r m) ((Pred.of_code m
      (duo_code (w 0) (w 1) (w 2) (w 3) (w 4) (.inl none) (.inl (some ())))).fixMany v)
  refine ⟨_,q,?_,?_⟩
  · intro _ _ _ i j
    obtain ⟨_,_,s,_,t,rfl,u,p⟩ := pair_filterPairs.mp i
    obtain ⟨_,_,l,_,k,rfl,d,e⟩ := pair_filterPairs.mp j
    exact pair_inj.mpr ⟨piece_unique s l u d,piece_unique t k p e⟩
  intro z k
  obtain ⟨_,l,_,j,rfl⟩ := mem_prod.mp k
  obtain ⟨_,b,d,e⟩ := two_pieces m f c l j
  exact ⟨_,b,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨b,k⟩,_,l,_,j,rfl,d,e⟩⟩

theorem omega_sub (m : ModelsZF M) : w₀ ⊆ ℜ :=
  fun _ i => in_space.mpr ⟨(isOrdinal_toZFSet _).isTransitive _ i,m.trans _ m.omega_mem i⟩

theorem reals_label (m : ModelsZF M) : LabelSet M ℜ := by
  obtain ⟨_,d,u,p⟩ := real_square m
  exact ⟨m,Collapse.reals_mem m,⟨_,d.1,u,p⟩,_,omega_sub m (natZ_in_omega 0),
    _,omega_sub m (natZ_in_omega 1),fun e => Nat.one_ne_zero (natZ_inj.mp e.symm)⟩

end
end CanonicalContinuum.Images
