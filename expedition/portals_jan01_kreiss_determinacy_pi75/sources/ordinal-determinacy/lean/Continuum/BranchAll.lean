import Continuum.BranchIntervals
namespace CanonicalContinuum.Branches
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Small UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Matrix CanonicalContinuum.Long CanonicalContinuum.Definition
open CanonicalContinuum.Obstruction CanonicalContinuum.OwnMoves UniversalDet.ClubGame
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type}
variable {n l h : ℕ} {x₁ x₂ c : Play (Letter K)} {σ : Strategy (Letter K)}
variable {f g : ℕ → ℕ} {d : Bool}
local notation "Λ" => κ.toZFSet
local notation "Δ" => δ.toZFSet
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "o₁" => natZ 1
local notation "re" => space M omegaZ
variable {f₀ : Z → Play (Letter K)}
local notation "ww" => space M omegaZ
local notation "s₁" => natZ 1


theorem all_sequences_in_club (m : ModelsZFC M) (k : Λ ∈ M) (l : Order.IsSuccLimit κ)
    (r : ¬ Omega.CofOmega M κ) (x : X ∈ M) (a : MeetsClubs M X κ)
    (w : WinnerIn M Λ (OwnMoves.payoff M Λ X)) :
    ∃ C, Omega.Club M κ C ∧ ∃ E, Omega.Club M κ E ∧ ∃ u : Letter Λ,
      ∀ δ : UniversalDet.Ord, δ < κ → δ.toZFSet ∈ E → Omega.CofOmega M δ →
        (∃ c : Play (Letter Λ), playZ c ∈ M ∧ Approaches δ.toZFSet c ∧ ∀ i, (c i).val ∈ C) ∧
        ∀ c : Play (Letter Λ), playZ c ∈ M → Approaches δ.toZFSet c → (∀ i, (c i).val ∈ C) →
          ∀ R ∈ M, R ⊆ omegaZ → ∃ G Y f, Copy M Λ G Y f ∧ AtLevel Λ δ.toZFSet X R Y ∧
            Compact M Λ Y ∧ Perfect M Λ Y ∧ Sparse c Y u := by
  have q : Wins M Λ (OwnMoves.payoff M Λ X) .first := w.resolve_right (no_second m k l r a)
  obtain ⟨σ,h,v⟩ := q
  have b := (uncountable_iff m.1 k l).mpr r
  obtain ⟨C,c,t⟩ := (single m k l h).shelters b .first
  obtain ⟨E,e,g⟩ := limit_points m k b c
  refine ⟨C,c,E,e,σ [],?_⟩
  intro δ j i d
  obtain ⟨p,u⟩ := g _ i
  obtain ⟨_,F,f,s,z⟩ := d
  refine ⟨read_run m.1 k (m.1.trans _ k (e.sub i)) c.mem (isOrdinal_toZFSet δ)
    (Limit.Packing.sub j.le) p u f s z (dc_zfc m),?_⟩
  intro y o d b R n r
  have h₀ := t.bounds d.1 b
  have w₁ : WinsWith M Λ X .first σ := ⟨h,v⟩
  obtain ⟨_,_,q,a⟩ := realize m.1 k (isOrdinal_toZFSet _) x n r o w₁ h₀ (isOrdinal_toZFSet _) d
  exact ⟨_,_,_,q,a,q.compact m,q.perfect m,sparse m.1 k (isOrdinal_toZFSet _) n o w₁ h₀ q⟩

/-- The level cardinal bound also applies to an internal superset of the
level. Applied to the actual level it is the cardinality test in 132. -/
theorem small_levels (m : ModelsZFC M) (k : Λ ∈ M) (l : Order.IsSuccLimit κ)
    (r : ¬ Omega.CofOmega M κ) (x : X ∈ M) (a : MeetsClubs M X κ)
    (s : ∀ E, Omega.Club M κ E → ∃ δ < κ, δ.toZFSet ∈ E ∧ Omega.CofOmega M δ ∧
      ∃ I, BelowContinuum M I ∧ ∀ y : Play (Letter Λ), playZ y ∈ X →
        Approaches δ.toZFSet y → playZ y ∈ I) : ¬ WinnerIn M Λ (OwnMoves.payoff M Λ X) := by
  intro w
  obtain ⟨E,e,h⟩ := every_level m k l r x a w
  obtain ⟨δ,d,j,v,I,p,q⟩ := s E e
  obtain ⟨G,Y,f,b,g⟩ := h δ d j v _ m.1.empty (fun _ u => (notMem_empty _ u).elim)
  have sub : Y ⊆ I := by
    intro z l
    obtain ⟨y,rfl,t⟩ := g.level _ l
    exact q y (g.sub l) t
  apply p.2
  refine ⟨_,b.graph,Companion.widen sub b.function,?_⟩
  intro A i B z y p q
  exact b.injective i z (playZ_injective ((b.unique i p).trans (b.unique z q).symm))

end
end CanonicalContinuum.Branches
