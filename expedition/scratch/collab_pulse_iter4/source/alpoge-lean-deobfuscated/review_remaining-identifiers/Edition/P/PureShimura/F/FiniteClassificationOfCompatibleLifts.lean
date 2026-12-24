/- Reading edition
Shows that compatible lifts of a representation admit a finite colouring so that equally
coloured lifts are conjugate by an intertwining unit, then derives the linear descent
statement.
-/

import P.PureShimura.I.IntertwinerConjugacyOfIntegralData

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion
open Matrix BinaryPolynomial2 Polynomial
open Siegel2 (MatrixFamily CoordinateFamily SymplecticIndex hcLe2 extendModuli siegelProof)
variable {D : Datum2} {g : ℕ} {y : Vec2 D.n ℝ} {U : RationalSubspace D.n} {ρ : Vec2 D.n ℚ →ₗ[ℚ] MatrixFamily g ℚ} {τ : CoordinateFamily g} {i : MatrixFamily g ℚ}
  {c c₁ c₂ c₃ : HasBoundedDuplicationModel y U ρ i}

theorem isAut_unipotent_real (statement_of_coefficientNorm : uniformAlgebraTransportStatement) (h : UniformResiduesBelowDepth y U ρ τ i) (z : SemisimpleAdjointConditions U ρ τ i) (c : HasBoundedDuplicationModel y U ρ i) : ∃ α : adjoinGenerators U ρ i ≃ₐ[ℚ] adjoinGenerators U ρ i,
    ∀ x (m : x ∈ U), c.γ.1 * (α ⟨ρ x, Algebra.subset_adjoin (.inr ⟨x, m, rfl⟩)⟩).1 * c.γ⁻¹.1 = c.ρ' x := by
  obtain ⟨α, a1, a2, a3, hAlphaSpec⟩ := (statement_of_coefficientNorm D g).choose_spec y U ρ τ i h c.ρ' c.τ _ c.re (by
    simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [← mul_assoc i, h.im.1, neg_mul, one_mul, mul_neg, Units.mul_inv]) (c.stabilizer_proj_eq_of_cond_indep (UniformResiduesBelowDepth.hBIndepPair h))
  obtain ⟨_, _, d⟩ := z.dA
  let a := (conjAlgHom2 _ _ c.γ.mul_inv c.γ.inv_mul).comp (AlgHom.ofLinearMap (α ∘ₗ (adjoinGenerators U ρ i).val.toLinearMap) a1
    fun a b => hAlphaSpec _ a.2 _ b.2)
  have e : ∀ x, a x = c.γ⁻¹.1 * α x * c.γ.1 := fun _ => rfl
  have e1 : a ⟨i, Algebra.subset_adjoin (.inl rfl)⟩ = i := by
    simp only [e, a2, mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
  have m : ∀ x, a x ∈ adjoinGenerators U ρ i := fun x => ((Algebra.adjoin_adjoin_coe_preimage (R := ℚ)).ge.trans (Algebra.adjoin_le
    (S := (adjoinGenerators U ρ i).comap a) (by
      rintro ⟨j, p⟩ (q | ⟨x, m, rfl⟩)
      · cases show j = i from q
        exact (congrArg (· ∈ adjoinGenerators U ρ i) e1).mpr p
      change c.γ⁻¹.1 * α (ρ x) * c.γ.1 ∈ adjoinGenerators U ρ i
      refine d.mem_of_commutes_with_centralizer fun b q => (conj_semiconj_iff c.γ c.γ b _ _).1 ?_ |>.symm
      simpa only [a3 x m, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one] using
        c.stabilizer_proj_eq_of_cond_indep (fun _ p => q _ (Algebra.subset_adjoin p)) x m))) trivial
  have s : Function.Surjective (a.codRestrict _ m) := fun x => by
    let W := Units.map (auxWidth (ι := SymplecticIndex g) ℚ_[2]).toMonoidHom c.γ⁻¹ * c.V 2
    have := Algebra.adjoin_le (S := (scalarExtension ℚ_[2] a.range).comap (conjAlgHom2 _ _ W.inv_mul W.mul_inv)) (Set.image_subset_iff.2 fun _ =>
      ratCast_mem_of_mem_adjoin (by
        refine Set.forall_mem_insert.2 ⟨?_, Set.forall_mem_image.2 fun x m => ?_⟩
        · exact Algebra.subset_adjoin ⟨_, ⟨_, e1⟩, (Units.eq_mul_inv_iff_mul_eq W).2 (z.mem_hom_iff_intertwines.1 (c.conj_mem_scalarExtension z).1 _ (UniformResiduesBelowDepth.hBIndepPair h)).symm⟩
        have p := c.exists_valuation_lt_one 2 _ (Submodule.subset_span ⟨x, m, rfl⟩)
        have := map_mem_of_generators_mem (ρ := c.ρ') (K := ℚ_[2]) (S := (scalarExtension ℚ_[2] a.range).toSubmodule.comap (LinearMap.mulLeftRight ℚ_[2]
          (auxWidth ℚ_[2] c.γ⁻¹.1, auxWidth ℚ_[2] c.γ.1))) (fun x m => Algebra.subset_adjoin ⟨_, ⟨⟨_, Algebra.subset_adjoin (.inr ⟨x, m, rfl⟩)⟩,
            rfl⟩, show auxWidth ℚ_[2] (c.γ⁻¹.1 * α (ρ x) * c.γ.1) = auxWidth _ c.γ⁻¹.1 * auxWidth ℚ_[2] (c.ρ' x) * auxWidth _ c.γ.1 by
              rw [a3 x m, map_mul, map_mul]⟩) _ p.1.1
        rw [(Units.eq_mul_inv_iff_mul_eq _).2 p.2.symm, linearExtension_ratCast] at this
        exact (congrArg (· ∈ scalarExtension ℚ_[2] a.range) (show _ * (_ * _ * _) * _ = _ * _ * _ * (_ * _) by
          simp only [mul_assoc]; rfl)).mp this))
      (mul_mem (mul_mem (c.conj_mem_scalarExtension z).2 (Algebra.subset_adjoin ⟨_, x.2, rfl⟩)) (c.conj_mem_scalarExtension z).1)
    replace this : W.1 * (W⁻¹.1 * auxWidth _ x.1 * W.1) * W⁻¹.1 ∈ scalarExtension ℚ_[2] a.range := this
    simp only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one] at this
    obtain ⟨f, k⟩ := (Algebra.linearMap ℚ ℚ_[2]).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
    exact (mem_span_cast_iff.1 ((baseChange_toSubmodule_eq_span _).le this) f).imp fun _ p => Subtype.ext (p.trans (Matrix.ext fun _ _ => LinearMap.congr_fun k _))
  exact ⟨.ofBijective _ ⟨(LinearMap.injective_iff_surjective (f := (a.codRestrict _ m).toLinearMap)).2 s, s⟩, fun x p =>
    show _ * (_ * α (ρ x) * _) * _ = _ by
      simp only [a3 x p, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]⟩

theorem exists_finite_coloring_of_lifts (statement_of_coefficientNorm : uniformAlgebraTransportStatement) : UniformlyBounded4 fun {_ g} y U ρ τ i c => UniformResiduesBelowDepth y U ρ τ i → SemisimpleAdjointConditions U ρ τ i → ∃ f : HasBoundedDuplicationModel y U ρ i → Fin c,
    ∀ c₁ c₂, f c₁ = f c₂ → ∃ φ : (MatrixFamily g ℚ)ˣ, IsIntertwiner2 c₁ c₂ φ.1 := fun D g => ⟨_, fun y U ρ τ i h z => by
  choose α hα using isAut_unipotent_real statement_of_coefficientNorm h z
  obtain ⟨_, _, d⟩ := z.dA
  obtain ⟨π, k⟩ := ((adjoinGenerators U ρ i).val.toLinearMap ∘ₗ (Subalgebra.center ℚ (adjoinGenerators U ρ i)).val.toLinearMap
    ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp Subtype.val_injective))
  have ce : ∀ {x : adjoinGenerators U ρ i}, x ∈ Subalgebra.center ℚ (adjoinGenerators U ρ i) ↔ ∀ a ∈ adjoinGenerators U ρ i, a * x.1 = x.1 * a := by
    simp [Subalgebra.mem_center_iff, Subtype.ext_iff]
  obtain ⟨f, hf⟩ := exists_fin_injection_of_bounded (boundedSupport_pi fun p : SymplecticIndex g × SymplecticIndex g => approximableFamily_of_injective (T := fun x : adjoinGenerators U ρ i => x ∈ Subalgebra.center ℚ _ ∧
    aeval x (π (single p.1 p.2 1)).1.1.charpoly = 0) (exists_fourth_root_of_vanishing (S := (fun x => auxWidth ℂ x.1) '' {x | _})
      (p := (π (single p.1 p.2 1)).1.1.charpoly.map (algebraMap ℚ ℂ)) (d := Fintype.card (SymplecticIndex g)) (by
        rintro _ ⟨x, -, rfl⟩ _ ⟨y, q, rfl⟩
        exact SemiconjBy.map (ce.1 q.1 _ x.2) (auxWidth ℂ)) (by
        rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩ n
        rw [← map_sub, IsNilpotent.map_iff ratVecEmbed_injective] at n
        exact congrArg _ (sub_eq_zero.1 (d.auxNode (x - y).2 fun a m => (isNilpotent_trace_of_isNilpotent
          (Commute.isNilpotent_mul_right (ce.1 (sub_mem p.1 q.1) a m).symm n)).eq_zero)))
      ((charpoly_monic _).map _).ne_zero (natDegree_map_le.trans (charpoly_natDegree_eq_dim _).le) (by
        rintro _ ⟨x, p, rfl⟩
        exact (aeval_map_algebraMap ℂ _ _).trans ((aeval_algHom_apply ((auxWidth ℂ).toRatAlgHom.comp (adjoinGenerators U ρ i).val) x _).trans
          (by rw [p.2, map_zero])))) (fun x => auxWidth ℂ x.1) (fun x p => ⟨x, p, rfl⟩) fun x y _ _ e => Subtype.ext (ratVecEmbed_injective e))
  have mem := fun c (p : SymplecticIndex g × SymplecticIndex g) => And.intro ((MulEquivClass.apply_mem_center_iff (α c)).2 (π (single p.1 p.2 1)).2)
    ((aeval_algHom_apply (α c) _ _).trans ((congrArg _ (Subtype.ext ((aeval_algHom_apply (adjoinGenerators U ρ i).val _ _).symm.trans
      (π (single p.1 p.2 1)).1.1.aeval_self_charpoly))).trans (map_zero _)))
  refine ⟨fun c => f fun p => α c (π (single p.1 p.2 1)), fun c₁ c₂ e => ?_⟩
  have e : (α c₁).toLinearMap ∘ₗ (Subalgebra.val _).toLinearMap ∘ₗ π = (α c₂).toLinearMap ∘ₗ (Subalgebra.val _).toLinearMap ∘ₗ π :=
    Matrix.ext_linearMap ℚ fun a b => LinearMap.ext_ring (congrFun (hf _ _ (mem c₁) (mem c₂) e) (a, b))
  obtain ⟨F, hF⟩ := LinearMap.exists_extend (p := (adjoinGenerators U ρ i).toSubmodule)
    ((adjoinGenerators U ρ i).val.toLinearMap ∘ₗ ((α c₁).symm.trans (α c₂)).toLinearMap)
  replace hF : ∀ x : adjoinGenerators U ρ i, F x.1 = (α c₂ ((α c₁).symm x)).1 := LinearMap.congr_fun hF
  obtain ⟨_, n1, ⟨n, rfl⟩, hNSpec⟩ := d.exists_unit_intertwining_of_center_fixed F (fun a m => hF ⟨a, m⟩ ▸ Subtype.property _) (fun a p b q =>
    (hF (⟨a, p⟩ * ⟨b, q⟩)).trans (by rw [map_mul, map_mul, hF ⟨a, p⟩, hF ⟨b, q⟩]; rfl)) fun r p q => by
      have s := LinearMap.congr_fun k ⟨_, (MulEquivClass.apply_mem_center_iff (α c₁).symm).2 ((ce (x := ⟨r, p⟩)).2 q)⟩
      have := LinearMap.congr_fun e ((α c₁).symm ⟨r, p⟩).1
      simp only [LinearMap.comp_apply, show π ((α c₁).symm ⟨r, p⟩).1 = _ from s] at this
      exact (hF ⟨r, p⟩).trans (congrArg Subtype.val (this.symm.trans ((α c₁).apply_symm_apply _)))
  refine ⟨c₂.γ * n * c₁.γ⁻¹, fun x m => ?_, fun b m => (conj_semiconj_iff _ _ _ _ _).2 (adjoin_mem_comm_centralizer_mem n1 m)⟩
  rw [← hα c₁ x m, ← hα c₂ x m]
  exact (conj_semiconj_iff _ _ _ _ _).2 ((hNSpec _ (Subtype.property _)).symm.trans (by rw [hF, AlgEquiv.symm_apply_apply]))⟩

theorem projection_mul_closed (l1 : Siegel2.coefficientNorm2) (hrZeroCond : hodgeCompatibilityStatement) (r1 : uniformImpliesSemisimpleData) (statement_of_coefficientNorm : uniformAlgebraTransportStatement) : LinearDescentOfTrivialTorsionFiber := fun D g => by
  classical
  obtain ⟨a, h1⟩ := exists_finite_coloring_of_lifts statement_of_coefficientNorm D g
  refine ⟨a * ((2 + 1) ^ Fintype.card (SymplecticIndex g) ^ 2 + 1), fun y U ρ τ i h => ?_⟩
  have z := (r1 D g).choose_spec y U ρ τ i h
  obtain ⟨f, hf⟩ := h1 y U ρ τ i h z
  obtain ⟨f', hf'⟩ := rep (C := Fin ((2 + 1) ^ Fintype.card (SymplecticIndex g) ^ 2 + 1)) (R := fun c₁ c₂ : HasBoundedDuplicationModel y U ρ i => ∀ φ, IsIntertwiner2 c₁ c₂ φ →
      auxWidth ℝ φ * hcLe2 c₁.τ = hcLe2 c₂.τ * auxWidth ℝ φ) isEquivalence_unit_intertwining fun o => by
    let T := fun j : MatrixFamily g ℝ => j * j = -1 ∧ IsIntertwiner2 o o (j - hcLe2 o.τ) ∧
      ∀ b ∈ centralizerAlgebra U ρ i, auxWidth ℝ (o.γ.1 * b * o.γ⁻¹.1) * j = j * auxWidth ℝ (o.γ.1 * b * o.γ⁻¹.1)
    have cm : ∀ j j', T j → T j' → j * j' = j' * j := fun j j' p q => by
      simpa [sub_mul, mul_sub] using IsIntertwiner2.commute_of_center_conditions z (UniformResiduesBelowDepth.hBIndepPair h) ((intertwinerSubmodule o o ℝ).sub_mem p.2.1 q.2.1 :) q.2.2
    obtain ⟨f, hf⟩ := exists_fin_injection_of_bounded (approximableFamily_of_injective (T := T) (exists_fourth_root_of_vanishing (S := complexifyMatrixHom '' {j | T j}) (p := X ^ 2 + 1) (d := 2) (by
      rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩
      exact SemiconjBy.map (cm x y p q) complexifyMatrixHom) (by
      rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩ n
      rw [← map_sub, IsNilpotent.map_iff complexifyMatrix_injective] at n
      refine congrArg _ (sub_eq_zero.1 (((n.pow_succ 1).smul (4 : ℝ)⁻¹).isUnit_add_one.mul_right_eq_zero.1 ?_))
      rw [add_mul, smul_mul_assoc, show (x - y) ^ (1 + 1) * (x - y) = -(4 : ℝ) • (x - y) by
        simp only [pow_succ, pow_zero, one_mul, sub_mul, mul_sub, p.1, q.1, cm y x q p, mul_assoc x y]
        simp only [← mul_assoc x x, p.1, neg_mul, mul_neg, one_mul, mul_one]
        module, one_mul]
      module) (X_pow_add_C_ne_zero two_pos 1) (natDegree_X_pow_add_C (r := 1)).le (by
      rintro _ ⟨x, p, rfl⟩
      simp only [map_add, map_pow, aeval_X, map_one]
      rw [pow_two, ← map_mul, p.1, map_neg, map_one, neg_add_cancel])) complexifyMatrixHom (fun x p => ⟨x, p, rfl⟩) fun _ _ _ _ e => complexifyMatrix_injective e)
    choose! u hu using fun c (p : ∃ φ : (MatrixFamily g ℚ)ˣ, IsIntertwiner2 o c φ.1) => show ∃ u : (MatrixFamily g ℝ)ˣ, IsIntertwiner2 o c u.1 from
      p.elim fun φ p => ⟨Units.map (auxWidth (ι := SymplecticIndex g) ℝ).toMonoidHom φ, p.auxWidth ℝ⟩
    have t : ∀ c, (∃ φ : (MatrixFamily g ℚ)ˣ, IsIntertwiner2 o c φ.1) → T ((u c)⁻¹.1 * hcLe2 c.τ * (u c).1) := fun c p => by
      have k := fun b m => (SemiconjBy.mul_left (SemiconjBy.mul_left ((hu c p).inv2.2 b m) (c.en b m).1.symm)
        ((hu c p).2 b m)).eq
      refine ⟨?_, ⟨intertwines_iff_on_span.2 fun x m => ?_, fun b m => SemiconjBy.sub_left (k b m) (o.en b m).1.symm⟩, fun b m => (k b m).symm⟩
      · simp only [mul_assoc, Units.mul_inv_cancel_left]
        rw [← mul_assoc (hcLe2 _), ((l1 g).1 _ c.re.2.1).1, neg_mul, one_mul, mul_neg, Units.inv_mul]
      have k := intertwines_iff_on_span.1 (hu c p).1
      rw [sub_mul, mul_sub, sub_eq_sub_iff_sub_eq_sub, (hrZeroCond _ _ _ _ _ _ o.re x m).2, ← (u c).mul_right_inj, mul_sub,
        mul_smul_comm, k _ (L.ad_mulVec_mem_of_generators c.re.1.1.2.2 x m), ← smul_mul_assoc, ← (hrZeroCond _ _ _ _ _ _ c.re x m).2, ← mul_assoc (u c).1 (guardedPhi _ _ x),
        k x m]
      simp only [mul_assoc, Units.mul_inv_cancel_left, k x m, sub_mul]
    refine ⟨fun c => f ((u c)⁻¹.1 * hcLe2 c.τ * (u c).1), fun c₁ c₂ p q e φ s => ?_⟩
    have := IsIntertwiner2.commute_of_center_conditions z (UniformResiduesBelowDepth.hBIndepPair h) (((hu _ q).inv2.mul (s.auxWidth ℝ)).mul (hu _ p)) (t _ p).2.2
    nth_rw 2 [hf _ _ (t _ p) (t _ q) e] at this
    exact (conj_semiconj_iff (u c₁)⁻¹ (u c₂)⁻¹ _ _ _).1 this
  exact ⟨fun c => finProdFinEquiv (f c, f' c), fun c₁ c₂ e => have := Prod.ext_iff.1 (finProdFinEquiv.injective e)
    ⟨hf _ _ this.1, hf' _ _ this.2 (hf _ _ this.1)⟩⟩

end PureShimura2.HasPermutationExpansion
