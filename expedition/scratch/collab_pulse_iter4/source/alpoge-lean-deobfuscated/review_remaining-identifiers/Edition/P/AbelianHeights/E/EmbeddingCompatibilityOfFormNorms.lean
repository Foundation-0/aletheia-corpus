/- Reading edition
Track top-degree differential forms, transcendence
frames and archimedean norms under embeddings. Compare
the norms after scaling a form by a nonzero integer.
-/

module
public import P.AbelianHeights.L.LocalFormNormInvariance

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
open scoped NNReal ENNReal
open Module IntermediateField

attribute [local irreducible] archimedeanFormNorm localFormNorm

variable {E F : Type} [Field E] [Field F] [Algebra AlgebraicNumbers3 E] [Algebra AlgebraicNumbers3 F] {g : ℕ}

private theorem top_form_eq_of_map_eq (h : TopFormBaseChange) (j : E →ₐ[AlgebraicNumbers3] F) {φ ψ : E} {x T : Fin g → E} (b : IsFiniteTranscendenceBasis2 AlgebraicNumbers3 T)
    (e : tripleForm AlgebraicNumbers3 (j φ) (j ∘ x) = tripleForm AlgebraicNumbers3 (j ψ) (j ∘ T)) : tripleForm AlgebraicNumbers3 φ x = tripleForm AlgebraicNumbers3 ψ T := by
  have := (h AlgebraicNumbers3 E AlgebraicNumbers3 F (RingHom.id _) j g 2 ![φ, -ψ] ![x, T] (RingHom.ext j.commutes)).2
    (Algebra.IsAlgebraic.of_finite AlgebraicNumbers3 AlgebraicNumbers3) ⟨T, b⟩ (by simpa [tripleForm, add_neg_eq_zero] using e)
  simpa [tripleForm, add_neg_eq_zero] using this

private theorem finite_dimensional_of_frame_map [Algebra E F] [IsScalarTower AlgebraicNumbers3 E F] {x : Fin g → E}
    (h : IsFiniteTranscendenceBasis2 AlgebraicNumbers3 (algebraMap E F ∘ x)) : FiniteDimensional E F := by
  let j := IsScalarTower.toAlgHom AlgebraicNumbers3 E F
  have le : adjoin AlgebraicNumbers3 (Set.range (algebraMap E F ∘ x)) ≤ j.fieldRange :=
    adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact ⟨x i, rfl⟩)
  have := h.2
  let _ := (inclusion le).toRingHom.toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := adjoin AlgebraicNumbers3 (Set.range (algebraMap E F ∘ x))) (S := j.fieldRange)
    (A := F) fun _ => rfl
  have : FiniteDimensional j.fieldRange F := .right (adjoin AlgebraicNumbers3 (Set.range (algebraMap E F ∘ x))) _ _
  exact Module.Finite.of_equiv_equiv (A₁ := j.fieldRange) (B₁ := F) (AlgEquiv.ofInjectiveField j).symm.toRingEquiv
    (RingEquiv.refl F) (RingHom.ext fun y => congrArg Subtype.val ((AlgEquiv.ofInjectiveField j).apply_symm_apply y))

private theorem exists_degree_scaling_of_embedding (hA : ModelNormBaseChange) (j : E →ₐ[AlgebraicNumbers3] F) {y : Fin g → E} (hy : IsFiniteTranscendenceBasis2 AlgebraicNumbers3 (j ∘ y)) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ φ (x : Fin g → E), IsFiniteTranscendenceBasis2 AlgebraicNumbers3 x → φ ≠ 0 → IsFiniteTranscendenceBasis2 AlgebraicNumbers3 (j ∘ x) ∧
      ∀ σ : AlgebraicNumbers3 →+* ℂ, archimedeanFormNorm σ (j φ) (j ∘ x) = n * archimedeanFormNorm σ φ x := by
  let _ := (j : E →+* F).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := AlgebraicNumbers3) (S := E) (A := F) fun c => (j.commutes c).symm
  have := finite_dimensional_of_frame_map (E := E) (F := F) hy
  exact ⟨finrank E F, finrank_pos.ne', fun φ x => hA E F g φ x this⟩

private theorem frame_of_comp_frame (j : E →ₐ[AlgebraicNumbers3] F) {y : Fin g → E} (h : IsFiniteTranscendenceBasis2 AlgebraicNumbers3 (j ∘ y)) : IsFiniteTranscendenceBasis2 AlgebraicNumbers3 y := by
  refine ⟨.of_comp j h.1, ?_⟩
  have := h.2
  have e : (adjoin AlgebraicNumbers3 (Set.range y)).map j = adjoin AlgebraicNumbers3 (Set.range (j ∘ y)) := by
    rw [adjoin_map, Set.range_comp]
  let k := ((adjoin AlgebraicNumbers3 (Set.range y)).equivMap j).trans (equivOfEq e)
  let _ := ((j : E →+* F).comp (algebraMap (adjoin AlgebraicNumbers3 (Set.range y)) E)).toAlgebra
  have : FiniteDimensional (adjoin AlgebraicNumbers3 (Set.range y)) F := Module.Finite.of_equiv_equiv k.symm.toRingEquiv
    (RingEquiv.refl F) (RingHom.ext fun z => congrArg Subtype.val (k.apply_symm_apply z))
  exact .of_injective (⟨(j : E →+* F), fun _ => rfl⟩ : E →ₐ[adjoin AlgebraicNumbers3 (Set.range y)] F).toLinearMap j.injective

public theorem embedding_form_norm_compatibility : archRegularStep := by
  intro hB hM _ hA hC E F _ _ _ _ a j g φ₀ x₀ ⟨⟨b₀, z₀, r₀⟩, c₀, h⟩
  have b₂ : IsFiniteTranscendenceBasis2 AlgebraicNumbers3 (j ∘ a ∘ x₀) := ((hB AlgebraicNumbers3 E g x₀).2.2 b₀).2.1 _
    ((b₀.1.map' a.injective).map' j.injective)
  have b₁ := frame_of_comp_frame j b₂
  obtain ⟨n, n₀, hn⟩ := exists_degree_scaling_of_embedding hA j b₂
  obtain ⟨k, k₀, hk⟩ := exists_degree_scaling_of_embedding hA a b₁
  have up : ∀ {m : ℕ} {t : ℝ≥0∞}, m ≠ 0 → 0 < t ∧ t < ⊤ → 0 < m * t ∧ m * t < ⊤ := fun m₀ ht =>
    ⟨ENNReal.mul_pos (Nat.cast_ne_zero.2 m₀) ht.1.ne', ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ht.2⟩
  have reg : ∀ {φ} {x : Fin g → F}, HasPositiveFiniteArchNorms φ x → HasPositiveFiniteArchNorms (j φ) (j ∘ x) := fun ⟨b, z, r⟩ =>
    ⟨(hn _ _ b z).1, by simpa using z, fun σ => by rw [(hn _ _ b z).2]; exact up n₀ (r σ)⟩
  have r₁ : HasPositiveFiniteArchNorms (a φ₀) (a ∘ x₀) :=
    ⟨b₁, by simpa using z₀, fun σ => by rw [(hk _ _ b₀ z₀).2]; exact up k₀ (r₀ σ)⟩
  obtain ⟨d, hd⟩ := (h _ _).1 (reg r₁)
  have scale (c : AlgebraicNumbers3) : tripleForm AlgebraicNumbers3 (j (algebraMap AlgebraicNumbers3 F c * a φ₀)) (j ∘ a ∘ x₀) =
      tripleForm AlgebraicNumbers3 (algebraMap AlgebraicNumbers3 E (c * d) * φ₀) x₀ := by
    simp only [tripleForm, map_mul, mul_smul, j.commutes] at hd ⊢
    rw [hd]
  refine ⟨r₁, hC.1 E F a g φ₀ x₀ _ _ 1 c₀ (by rw [map_one, one_mul]), fun φ x => ⟨fun r => ?_, fun c b z e σ => ?_⟩⟩
  · obtain ⟨c, hc⟩ := (h _ _).1 (reg r)
    have d₀ : d ≠ 0 := fun q => (reg r₁).2.1 ((((hB AlgebraicNumbers3 E g _).2.2 b₂).1 _).unique rfl (by rw [hd, q]; simp [tripleForm]))
    exact ⟨c / d, top_form_eq_of_map_eq hM j b₁ (by rw [scale, div_mul_cancel₀ _ d₀, hc])⟩
  · have e₁ := (h _ _).2 _ (hn _ _ b z).1 (by simpa using z) ((hM.eq j e).trans (scale c)) σ
    have e₂ := (h _ _).2 _ b₂ (reg r₁).2.1 hd σ
    rw [(hn _ _ b₁ r₁.2.1).2] at e₂
    rw [(hn _ _ b z).2, map_mul, nnnorm_mul, ENNReal.coe_mul, mul_pow, mul_assoc, ← e₂, mul_left_comm] at e₁
    exact (ENNReal.mul_right_inj (Nat.cast_ne_zero.2 n₀) (ENNReal.natCast_ne_top n)).1 e₁

end ArithmeticCore.AbelianHeights2.Dual
