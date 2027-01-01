import Continuum.OwnPositions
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

theorem SmallAt.adjoin (s : SmallAt M K I) (o : K.IsOrdinal) (l : Limit.NoLast K)
    (i : Z) : SmallAt M K (insert i I) := by
  intro F r u
  obtain ⟨x,h,p⟩ := s _ r u
  obtain ⟨y,j,q⟩ := small_singleton (M := M) l i _ r u
  obtain ⟨_,v,t⟩ := finite_top o l (f := ![x,y])
    (by intro b; fin_cases b; exact h; exact j)
  refine ⟨_,v,?_⟩
  intro a b z c w
  rcases mem_insert_iff.mp b with rfl|d
  · exact (o.mem v).mem_trans (q _ (mem_singleton.mpr rfl) _ c w) (t 1)
  exact (o.mem v).mem_trans (p _ d _ c w) (t 0)

theorem large_self (m : ModelsZF M) (k : K ∈ M) : ¬ SmallAt M K K := by
  let F := filterPairs (prod K K) Eq
  have e : Expressible (fun _ (v : Three (Fin 1) → Z) => v (some none) = v none) := by
    firstOrder
  have f : F ∈ M := Long.filter_in m (m.product k k) e (i := fun _ => K)
    (fun _ => k) (fun _ _ _ => Iff.rfl)
  intro s
  obtain ⟨z,a,p⟩ := s F f (by
    intro x y z i j
    exact (pair_filterPairs.mp i).2.symm.trans (pair_filterPairs.mp j).2)
  exact mem_irrefl _ (p _ a _ a (pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨a,a⟩,rfl⟩))

/-- Minimum ordinal supporting a cofinal partial map. All comparisons are
on graphs in the model, including the negative condition on smaller domains. -/
structure CofIndex (M K I : Z) : Prop where
  model : ModelsZF M
  alpha : K ∈ M
  ord : K.IsOrdinal
  limit : Limit.NoLast K
  inside : I ∈ M
  ordinal : I.IsOrdinal
  noLast : Limit.NoLast I
  large : ¬ SmallAt M K I
  below : ∀ i ∈ I, SmallAt M K i

theorem index_exists (m : ModelsZF M) (k : K ∈ M) (o : K.IsOrdinal)
    (l : Limit.NoLast K) : ∃ I, CofIndex M K I := by
  obtain ⟨I,⟨i,a,h⟩,q⟩ := mem_wf.has_min {I : Z | I ∈ M ∧ I.IsOrdinal ∧ ¬ SmallAt M K I}
    ⟨K,k,o,large_self m k⟩
  have b (x) (j : x ∈ I) : SmallAt M K x :=
    Classical.byContradiction fun e => q _ ⟨m.trans _ i j,a.mem j,e⟩ j
  refine ⟨I,m,k,o,l,i,a,⟨?_,?_⟩,h,b⟩
  · by_contra g
    apply h
    intro F _ _
    obtain ⟨_,c,_⟩ := l.1
    exact ⟨_,c,fun x v => (g ⟨x,v,rfl⟩).elim⟩
  intro j p
  by_contra g
  apply h
  apply ((b j p).adjoin o l j).sub
  intro x v
  rcases (a.mem v).mem_trichotomous (a.mem p) with c|c|c
  · exact mem_insert_iff.mpr (.inr c)
  · exact mem_insert_iff.mpr (.inl c)
  exact (g ⟨_,v,c⟩).elim

end
end CanonicalContinuum.OwnMoves
