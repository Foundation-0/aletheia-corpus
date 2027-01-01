import Continuum.OwnInitial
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

theorem thin_club (m : ModelsZF M) (k : Λ ∈ M) (l : Order.IsSuccLimit κ) :
    ∃ C, Omega.Club M κ C ∧ ∀ z ∈ Λ, SmallAt M Λ (C ∩ z) := by
  obtain ⟨I,d⟩ := index_exists m k (isOrdinal_toZFSet _) ((Limit.noLast_iff _).mpr l)
  obtain ⟨_,f⟩ := d.cofinal
  refine ⟨_,⟨d.points_in f,sep_subset,Omega.unbounded_iff.mp ?_,?_⟩,fun _ a => d.initial f a⟩
  · intro z a
    obtain ⟨_,b,_,i,p,h⟩ := d.unbounded f a
    exact ⟨_,i,h,mem_sep.mpr ⟨i,_,b,p⟩⟩
  intro α a _ c
  exact d.closed f (Ordinal.toZFSet_mem_toZFSet_iff.mpr a) (Omega.unbounded_iff.mpr c)

theorem uncountable_iff (m : ModelsZF M) (k : Λ ∈ M) (l : Order.IsSuccLimit κ) :
    SmallAt M Λ omegaZ ↔ ¬ Omega.CofOmega M κ := by
  have o := isOrdinal_toZFSet κ
  have h := (Limit.noLast_iff _).mpr l
  constructor
  · rintro s ⟨_,F,r,u,p⟩
    obtain ⟨z,a,g⟩ := s _ r (isFunc_unique u)
    obtain ⟨_,i,y,b,t,e⟩ := p _ a
    exact mem_irrefl _ ((o.mem a).isTransitive _ (g _ i y b t) e)
  intro q F r u
  let A := (Λ).sep fun y => ∃ i ∈ omegaZ, pair i y ∈ F
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ i ∈ v (some 0), pair i (v none) ∈ v (some 1)) := by firstOrder
  have a : A ∈ M := e.sep m k ![omegaZ,F] (by intro i; fin_cases i; exact m.omega_mem; exact r)
  have b : A ⊆ Λ := by unfold A; exact sep_subset
  have c : ∃ z ∈ Λ, A ⊆ z := by
    by_contra n
    have g (x) (t : x ∈ Λ) : ∃ y ∈ A, x ∈ y := by
      obtain ⟨y,v,j⟩ := h.2 _ t
      by_contra d
      apply n
      refine ⟨_,v,?_⟩
      intro w p
      rcases (o.mem (b p)).mem_trichotomous (o.mem t) with f|f|f
      · exact (o.mem v).mem_trans f j
      · rwa [f]
      exact (d ⟨_,p,f⟩).elim
    obtain ⟨_,t,_⟩ := h.1
    obtain ⟨_,p,_⟩ := g _ t
    obtain ⟨_,v,f,j⟩ := Columns.total m m.omega_mem a ⟨_,p⟩ r u (fun _ w => (mem_sep.mp w).2)
    apply q
    refine ⟨l,_,v,Companion.widen b f,?_⟩
    intro x i
    obtain ⟨_,w,s⟩ := g _ i
    obtain ⟨_,d,y⟩ := j _ w
    exact ⟨_,d,_,b w,y,s⟩
  obtain ⟨z,j,p⟩ := c
  exact ⟨_,j,fun _ i _ t d => p (mem_sep.mpr ⟨t,_,i,d⟩)⟩

end
end CanonicalContinuum.OwnMoves
