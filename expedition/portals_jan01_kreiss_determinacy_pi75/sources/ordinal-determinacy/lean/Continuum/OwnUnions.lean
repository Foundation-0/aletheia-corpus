import Continuum.OwnInaccessible
namespace CanonicalContinuum.OwnMoves
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.OrdinalDefinition UniversalDet.Search.Code.Small
open CanonicalContinuum.Definition CanonicalContinuum.Matrix CanonicalContinuum.Long
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Ω₀" => Ordinal.omega0
open CanonicalContinuum.Obstruction UniversalDet.ClubGame
variable {seat : Seat} {n l h : ℕ} {x₁ x₂ : Play (Letter K)} {σ₁ σ₂ : Strategy (Letter K)}
variable {s₁ : Strategy (Letter κ.toZFSet)} {p₁ p₂ : Play (Letter κ.toZFSet)}
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "H₀" => Positions M K
local notation "U₀" => sequences M K
variable {b₀ : List (Letter K)} {d₀ : List (Letter κ.toZFSet)}
variable {i₀ : Seat} {w : Z}

theorem SmallAt.sub (s : SmallAt M K I) (a : T ⊆ I) : SmallAt M K T := by
  intro F h u
  obtain ⟨z,i,r⟩ := s F h u
  exact ⟨_,i,fun _ p => r _ (a p)⟩

/-- For each index choose the least eligible ordinal, then bound all choices. -/
theorem SmallAt.select (s : SmallAt M K I) (m : ModelsZF M) (k : K ∈ M)
    (o : K.IsOrdinal) (a : I ∈ M) (f : F ∈ M)
    (g : ∀ i ∈ I, ∃ y ∈ K, pair i y ∈ F) :
    ∃ z ∈ K, ∀ i ∈ I, ∃ y ∈ z, pair i y ∈ F := by
  let L := filterPairs (prod I K) fun i y => pair i y ∈ F ∧ ∀ x ∈ y, pair i x ∉ F
  have e : Expressible (fun _ (v : Three (Fin 1) → Z) =>
      pair (v (some none)) (v none) ∈ v (some (some (some 0))) ∧
      ∀ x ∈ v none, pair (v (some none)) x ∉ v (some (some (some 0)))) := by firstOrder
  have h : L ∈ M := Long.filter_in m (m.product a k) e (i := fun _ => F)
    (fun _ => f) (fun _ _ _ => Iff.rfl)
  have u : UniqueValues L := by
    intro x y z j p
    obtain ⟨b,r,t⟩ := pair_filterPairs.mp j
    obtain ⟨c,q,v⟩ := pair_filterPairs.mp p
    rcases (o.mem (pair_mem_prod.mp b).2).mem_trichotomous (o.mem (pair_mem_prod.mp c).2)
      with l|l|l
    · exact (v _ l r).elim
    · exact l
    exact (t _ l q).elim
  obtain ⟨z,b,p⟩ := s _ h u
  refine ⟨z,b,?_⟩
  intro i j
  obtain ⟨x,l,v⟩ := g _ j
  obtain ⟨y,⟨c,r⟩,q⟩ := mem_wf.has_min {y | y ∈ K ∧ pair i y ∈ F} ⟨x,l,v⟩
  exact ⟨_,p _ j _ c (pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨j,c⟩,r,
    fun _ t d => q _ ⟨o.isTransitive _ c t,d⟩ t⟩),r⟩

theorem SmallAt.union (s : SmallAt M K I) (m : ModelsZF M) (k : K ∈ M)
    (o : K.IsOrdinal) (a : I ∈ M) (t : T ∈ M) (r : R ∈ M)
    (cover : ∀ x ∈ T, ∃ i ∈ I, pair i x ∈ R)
    (fiber : ∀ i ∈ I, SmallAt M K (Gap.slot T R i)) : SmallAt M K T := by
  intro F f u
  let G := filterPairs (prod I K) fun i z =>
    ∀ x ∈ T, pair i x ∈ R → ∀ y ∈ K, pair x y ∈ F → y ∈ z
  let c := fun i : Fin 4 => some (some (some i))
  have e : Expressible (fun _ (v : Three (Fin 4) → Z) =>
      ∀ x ∈ v (c 0), pair (v (some none)) x ∈ v (c 1) →
        ∀ y ∈ v (c 2), pair x y ∈ v (c 3) → y ∈ v none) := by firstOrder
  have g : G ∈ M := Long.filter_in m (m.product a k) e (i := ![T,R,K,F])
    (by intro i; fin_cases i; exact t; exact r; exact k; exact f) (fun _ _ _ => Iff.rfl)
  have h (i) (j : i ∈ I) : ∃ z ∈ K, pair i z ∈ G := by
    obtain ⟨z,b,l⟩ := fiber i j _ f u
    exact ⟨_,b,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨j,b⟩,
      fun _ x p => l _ (mem_sep.mpr ⟨x,p⟩)⟩⟩
  obtain ⟨_,b,p⟩ := s.select m k o a g h
  refine ⟨_,b,?_⟩
  intro x j y l v
  obtain ⟨_,d,q⟩ := cover _ j
  obtain ⟨_,i,w⟩ := p _ d
  exact (o.mem b).isTransitive _ i ((pair_filterPairs.mp w).2 _ j q _ l v)

end
end CanonicalContinuum.OwnMoves
