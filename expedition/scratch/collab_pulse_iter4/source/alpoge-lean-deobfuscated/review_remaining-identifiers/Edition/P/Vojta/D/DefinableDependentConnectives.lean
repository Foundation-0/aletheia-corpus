/- Reading edition
Proves that definable relations are stable under substitution of definable tuples,
transfer along comparable tuples, and dependent existential and conjunctive constructions
checked after pulling back along morphisms.
-/

import P.Vojta.D.DefinableRelationLogicalConnectives
noncomputable section
namespace ArithmeticCore.Vojta.DefinableDependentConnectives
open ArithmeticCore.Vojta MvPolynomial SearchHeights2 Encodable
open scoped Classical

variable {G : ℕ → ℕ}

theorem definable_subst (hG : ShiftChainCondition G) (L : DefinabilityClosure G) (SL : CodeSizeBounds) {Γ : GaussianRayAgreement} {W : Γ.P → Type}
    {R : ∀ π, Γ.X π → (W π → ℂ) → Prop} {a : ∀ π, Γ.X π → W π → ℂ}
    (h : UniformlyDefinable (Γ.adjoinCoordinates W) fun π x => R π x.1 x.2) (ha : IsDefinableFamily Γ W a) : UniformlyDefinable Γ fun π x => R π x (a π x) := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨d, hd, ha⟩ := ha
  obtain ⟨d', hd', le⟩ := hd.exists_uniform_sigma_size_bound
  have hb : ShiftChainCondition fun π => max (max (G 0) (d' π)) (c π) := ((ShiftChainCondition.const _).max hd').max hc
  refine ⟨fun π => G (G (max (G (max (max (G 0) (d' π)) (c π))) (c π) + 2)),
    hG.comp (hG.comp (((hG.comp hb).max hc).add (.const 2))), fun π => ?_⟩
  obtain ⟨witnessA, ⟨E, v, hE, hR1⟩, e1⟩ := h π
  choose T hTMem18 eT using fun j : W π => ha ⟨π, j⟩
  have hQ : IsBoundedDiophantine (G (max (max (G 0) (d' π)) (c π))) fun y : Γ.V π ⊕ Fin (c π) → ℂ => ∀ i, slotConstraint v T i y :=
    L.all _ _ _ _ (by simp) fun i => boundedDiophantine_slotConstraint L (fun j => bounded_definability_mono (hTMem18 j)
      (le_max_of_le_left (le_max_of_le_right (le π j)))) (le_max_of_le_left (le_max_left _ _)) i
  have hS : IsBoundedDiophantine (c π) fun y : Γ.V π ⊕ Fin (c π) → ℂ => HasAuxiliarySolution E fun i => (truncateAndIndexAuxiliaries (c π) v i).elim 0 y :=
    ⟨E, truncateAndIndexAuxiliaries (c π) v, hE, fun _ => Iff.rfl⟩
  refine ⟨fun y => ∃ u : Fin (c π) → ℂ, (∀ i, slotConstraint v T i (Sum.elim y u)) ∧
      HasAuxiliarySolution E fun i => (truncateAndIndexAuxiliaries (c π) v i).elim 0 (Sum.elim y u),
    L.ex _ _ _ _ (boundedDiophantine_and L (bounded_definability_mono hQ (le_max_left _ _)) (bounded_definability_mono hS (le_max_right _ _))), fun x y hr => ?_⟩
  have key : ∀ (j : W π) (t : ℂ), T j (Sum.elim y fun _ => t) ↔ t = a π x j := fun j t =>
    (eT j (x, fun _ => t) (Sum.elim y fun _ => t) ⟨hr, rfl⟩).symm
  refine (e1 (x, a π x) (Sum.elim y (a π x)) ⟨hr, rfl⟩).trans ((hR1 _).trans ?_)
  constructor
  · intro hs
    refine ⟨fun i => (v i).elim 0 (Sum.elim (fun _ => 0) (a π x)), fun i => slotConstraint_of_forall fun j hWitness =>
      (key j _).2 (by simp [hWitness]), SL.controlled_approx_of_same_point E _ _ (fun i hi =>
        (cutOut_eval_eq (lt_of_lt_of_le hi hE) fun j hWitness => by simp [hWitness]).symm) hs⟩
  · rintro ⟨u, hw, hs⟩
    refine SL.controlled_approx_of_same_point E _ _ (fun i hi => cutOut_eval_eq (lt_of_lt_of_le hi hE) fun j hWitness => ?_) hs
    exact (key j _).1 ((slotConstraint_iff (i := ⟨i, lt_of_lt_of_le hi hE⟩) hWitness).1 (hw _))

theorem relation_transfer_of_comparable (hShadow : ComplexEmbeddingFacts) {P : Type} [HasSize P] {V : P → Type} {R : ∀ π, (V π → ℂ) → Prop} (h : IsDefinableRelation V R)
    (π : P) (y y' : V π → ℂ) (hs : MutuallyComparable y y') (hy : R π y) : R π y' := by
  obtain ⟨c, -, h⟩ := h
  obtain ⟨R', ⟨E, v, -, hR'⟩, e⟩ := h π
  have key : ∀ z : V π → ℂ, R π z ↔ HasAuxiliarySolution E fun i => (v i).elim 0 (Sum.elim Empty.elim z) := fun z =>
    (e (PUnit.unit, z) (Sum.elim Empty.elim z) ⟨trivial, rfl⟩).trans (hR' _)
  have hf : ∀ z : V π → ℂ, (fun i => (v i).elim 0 (Sum.elim Empty.elim z)) =
      fun i => aeval z ((v i).elim 0 (Sum.elim Empty.elim X : Empty ⊕ V π → MvPolynomial (V π) ℤ)) := by
    intro z
    funext i
    cases v i with
    | none => simp
    | some s =>
      cases s with
      | inl k => exact k.elim
      | inr k => simp
  refine (key y').2 (hShadow.shadow E _ _ (fun p => ?_) ((key y).1 hy))
  rw [hf y, hf y', ← aeval_bind₁, ← aeval_bind₁]
  exact hs _

abbrev restrictContext {Γ : GaussianRayAgreement} (R : ∀ π, Γ.X π → Prop) : GaussianRayAgreement :=
  Γ.ext (fun π x => ULift.{1} (PLift (R π x))) (fun _ => Empty) (fun _ _ _ _ => True)
    fun _ _ _ => ⟨fun e => e.elim, trivial⟩

theorem definable_dependent_exists (hG : ShiftChainCondition G) (L : DefinabilityClosure G) {Γ : GaussianRayAgreement} {R : ∀ π, Γ.X π → Prop} (hR : UniformlyDefinable Γ R)
    {S : ∀ π x, R π x → Prop} (h : UniformlyDefinable (restrictContext R) fun π x => S π x.1 x.2.down.down) :
    UniformlyDefinable Γ fun π x => ∃ h, S π x h :=
  (definable_exists_ext_type hG L (R := fun π x a => S π x a.down.down) ((hR.pull (.adjoinProj Γ _)).congr fun _ _ =>
      ⟨fun ⟨a, _⟩ => a.down.down, fun h => ⟨⟨⟨h⟩⟩, trivial⟩⟩) h).congr fun _ _ =>
    ⟨fun ⟨h, hs⟩ => ⟨⟨⟨h⟩⟩, hs⟩, fun ⟨a, hs⟩ => ⟨a.down.down, hs⟩⟩

theorem definable_dependent_exists_of_pullback (hG : ShiftChainCondition G) (L : DefinabilityClosure G) {Γ : GaussianRayAgreement} {R : ∀ π, Γ.X π → Prop} {S : ∀ π x, R π x → Prop}
    (hR : UniformlyDefinable Γ R) (h : ∀ (Γ' : GaussianRayAgreement) (ρ : Hom Γ' Γ) (h : ∀ π (x : Γ'.X π), R (ρ.par π) (ρ.pt x)),
      UniformlyDefinable Γ' fun π x => S (ρ.par π) (ρ.pt x) (h π x)) : UniformlyDefinable Γ fun π x => ∃ h, S π x h :=
  definable_dependent_exists hG L hR (h _ (.extProj _ _ _ _ _) fun _ x => x.2.down.down)

theorem definable_and_of_pullback (hG : ShiftChainCondition G) (L : DefinabilityClosure G) {Γ : GaussianRayAgreement} {R S : ∀ π, Γ.X π → Prop} (hR : UniformlyDefinable Γ R)
    (h : ∀ (Γ' : GaussianRayAgreement) (ρ : Hom Γ' Γ), (∀ π (x : Γ'.X π), R (ρ.par π) (ρ.pt x)) →
      UniformlyDefinable Γ' fun π x => S (ρ.par π) (ρ.pt x)) : UniformlyDefinable Γ fun π x => R π x ∧ S π x :=
  (definable_dependent_exists hG L (S := fun π x _ => S π x) hR (h _ (.extProj _ _ _ _ _) fun _ x => x.2.down.down)).congr
    fun _ _ => ⟨fun ⟨h, hs⟩ => ⟨h, hs⟩, fun ⟨h, hs⟩ => ⟨h, hs⟩⟩

end ArithmeticCore.Vojta.DefinableDependentConnectives
