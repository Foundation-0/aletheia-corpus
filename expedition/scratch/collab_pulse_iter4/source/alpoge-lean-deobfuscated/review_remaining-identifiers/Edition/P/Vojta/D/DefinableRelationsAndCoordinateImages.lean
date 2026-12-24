/- Reading edition
Shows that definable relations are preserved by reindexing and substitution and
establishes definability of graphs and images for suitable coordinate functions.
-/

import P.Vojta.H.HeightBoundStatementsAndImplications

noncomputable section

namespace ArithmeticCore.Vojta.DefinableRelations

open scoped Classical

variable {P P' : Type} [HasSize P] [HasSize P'] {V : P → Type} {V' : P' → Type}

def reindex2 {ρ : P' → P} (h : ShiftChainCondition ρ) (e : ∀ π, V (ρ π) → V' π) : Hom ((GaussianRayAgreement.base_proof P').adjoinCoordinates V') ((GaussianRayAgreement.base_proof P).adjoinCoordinates V) :=
  ⟨ρ, h, fun {π} x => (x.1, x.2 ∘ e π), fun π => Sum.map id (e π), fun π x y r => ⟨trivial, by
    have := r.2
    show x.2 ∘ e π = _
    rw [this]
    rfl⟩⟩

theorem definable_relation_reindex {R} (d : IsDefinableRelation V R) {ρ : P' → P} (h : ShiftChainCondition ρ) (e : ∀ π, V (ρ π) → V' π) :
    IsDefinableRelation V' fun π y => R (ρ π) (y ∘ e π) := UniformlyDefinable.pull d (reindex2 h e)

theorem definable_coordinate_graph (D : DefinableLogic) (T : DefinableComplexFunctions) {V' : P → Type} {φ} (h : IsRegularFamily2 V φ) (e : ∀ π, V π → V' π)
    (c : ∀ π, V' π) : IsDefinableRelation V' fun π y => y (c π) = φ π ⟨ℂ, y ∘ e π, .trivial⟩ :=
  T.eq ((D.var (Γ := GaussianRayAgreement.base_proof P) V').pullback4 (.identity4 _) c) (h.liftData5.pull (reindex2 .id' e))

theorem definable_relation_substitution (D : DefinableLogic) {R} (d : IsDefinableRelation V R) {Γ : GaussianRayAgreement} {ρ : Γ.P → P} (h : ShiftChainCondition ρ) {a}
    (ha : IsDefinableFamily Γ (fun π => V (ρ π)) a) : UniformlyDefinable Γ fun π x => R (ρ π) (a π x) :=
  D.subst (R := fun π _ y => R (ρ π) y) (UniformlyDefinable.pull d (Hom.adjoinCoordinates (Γ := GaussianRayAgreement.base_proof P)
    ⟨ρ, h, fun _ => PUnit.unit, fun _ e => e.elim, fun _ _ _ _ => trivial⟩ V)) ha

theorem definable_coordinate_image (D : DefinableLogic) (T : DefinableComplexFunctions) {R} (d : IsDefinableRelation V R) {I S} (h : IsAlgebraicFamily V I S) :
    IsDefinableRelation I fun π s => ∃ x, R π x ∧ ∀ i, s i = S π ⟨ℂ, x, .trivial⟩ i := by
  have g : IsDefinableRelation (fun p : Σ π, I π => V p.1 ⊕ I p.1) fun p y =>
      y (.inr p.2) = S p.1 ⟨ℂ, y ∘ .inl, .trivial⟩ p.2 :=
    definable_coordinate_graph D T (V' := fun p : Σ π, I π => V p.1 ⊕ I p.1) h.2 (fun _ => Sum.inl) fun p => Sum.inr p.2
  have g' : IsDefinableRelation (fun π => V π ⊕ I π) fun π y => ∀ i, y (.inr i) = S π ⟨ℂ, y ∘ .inl, .trivial⟩ i :=
    D.forallIndex (Γ := (GaussianRayAgreement.base_proof P).adjoinCoordinates fun π => V π ⊕ I π) h.1 fun Γ' ρ j =>
      UniformlyDefinable.pull (Γ := ((GaussianRayAgreement.base_proof P).adjoinCoordinates fun π => V π ⊕ I π).parameterExtension I) g (ρ.toSigma2 j)
  refine D.forallFunction (Γ := (GaussianRayAgreement.base_proof P).adjoinCoordinates I) fun Γ' ρ a ha => D.and (definable_relation_substitution D d ρ.components2 ha) ?_
  exact definable_relation_substitution D g' ρ.components2 (T.elim ha ((D.var (Γ := GaussianRayAgreement.base_proof P) I).pull ρ))

theorem map {I S} (h : IsAlgebraicFamily V I S) (π : P) {k k' : Type} [Field k] [Field k'] (σ : k →+* k') (y : V π → k) (v v')
    (i : I π) : S π ⟨k', σ ∘ y, v'⟩ i = σ (S π ⟨k, y, v⟩ i) := h.2.map ⟨π, i⟩ ⟨k, y, v⟩ ⟨k', σ ∘ y, v'⟩ σ rfl

theorem eval_independent_of_valuation {I S} (h : IsAlgebraicFamily V I S) (π : P) {k : Type} [Field k] (y : V π → k) (v v') (i : I π) :
    (show k from S π ⟨k, y, v'⟩ i) = S π ⟨k, y, v⟩ i := map h π (RingHom.id k) y v v' i

end ArithmeticCore.Vojta.DefinableRelations
