/- Reading edition
Combines hypotheses on lattices, representations, generator families and theta bounds to
show several statement-specific constants lie below an explicit ceiling depending only on
a size parameter.
-/

import P.SpecialPoints.U.UniformConstantSchedule

set_option autoImplicit false
open PureShimuraBounds2.UniformConstantBounds (ExistsAckBounded hPos13 add_le_pow_add_succ2 mul_le_pow_add9 pow_le_pow_mul7 le_add_two_pow_one le_add_two_pow_self)
variable {R₀ : ℕ} (B₀ : PureShimuraBounds2.ScaleAtLeast65536 R₀)
include B₀

section

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion.DominatesLogIterates
open Matrix BinaryPolynomial2
open Siegel2 (MatrixFamily SymplecticIndex IsInfinitesimallySymplectic)
variable {g l : ℕ} [Fact l.Prime]
theorem bounded_constant_of_lattice_inputs (l1 : Siegel2.coefficientNorm2) (minLie : F.MinimalLieDomainProperties) (hrZeroCond : hodgeCompatibilityStatement) (r1 : uniformImpliesSemisimpleData) (D : Datum2) {g : ℕ} (io : Fintype.card (SymplecticIndex g) ≤ R₀) :
    ExistsAckBounded 9 R₀ (PureShimuraBounds2.UniformConstantBounds.expansionBoundConst D g) := ⟨(Fintype.card (SymplecticIndex g)).factorial, (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | with_reducible (first | apply PureShimuraBounds2.Setup6.ad B₀ | apply PureShimuraBounds2.Setup6.segmentProfile B₀ | apply PureShimuraBounds2.Setup6.scale2 B₀ | apply PureShimuraBounds2.Setup6.toPoint2 B₀ | apply PureShimuraBounds2.UniformConstantBounds.orbitPoint) | exact PureShimuraBounds2.Setup6.constantLift B₀ (by decide)), fun y U ρ τ i u M M0 => by
  clear io
  obtain ⟨_, z⟩ := r1 D g
  replace z := z y U ρ τ i u
  have b := u.re.2.2.2.1
  obtain ⟨N, hPos13, o⟩ := pow_bound_le_counting_bound u.re.1.1.2.1 ((minLie D U y).2 u.re.1).2.1 (fun x h => (b x h).2) u.im.1 u.im.2.2
  have m0 := (Fintype.card (SymplecticIndex g)).factorial_pos
  generalize (Fintype.card (SymplecticIndex g)).factorial = m at m0 o
  replace o : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ Submonoid.closure (integralGeneratorsAt U ρ i m l), (N : ℚ_[l]) • x ∈ padicIntMatrices l :=
    fun l _ => o _ (PadicInt.subring l)
  have L : ∀ l : ℕ, ∃ s : ℕ, ∀ [Fact l.Prime], ∀ x ∈ Submonoid.closure (integralGeneratorsAt U ρ i m l ∪ PrimeFieldClosure (integralGeneratorsAt U ρ i m l)), xs2 s x := fun l => by
    by_cases p : l.Prime
    swap
    · exact ⟨0, @fun h => (p h.1).elim⟩
    haveI := Fact.mk p
    obtain ⟨Λ, _, ε, e⟩ := exists_central_idempotent_decomposition (Algebra.adjoin ℚ_[l] (integralGeneratorsAt U ρ i m l))
    obtain ⟨_, _, d⟩ := z.dA
    obtain ⟨s, c, c1, c2⟩ := Nat.exists_eq_pow_mul_and_not_dvd hPos13.ne' l p.ne_one
    have c0 : c ≠ 0 := fun e => c1 (e ▸ dvd_zero l)
    obtain ⟨s, h⟩ := SameWeightHeightLe.degree_le_of_bounded_shear ⟨e, by rw [z.conj_mem_integralGenerators m l m0]; exact ⟨_, _, d.quarterMin⟩, s, fun x h => by
      have := smul_mem_integral (inv_natCast_mem_padicInt c1) (o l x h)
      rwa [c2, mul_comm, Nat.cast_mul, mul_smul, inv_smul_smul₀ (Nat.cast_ne_zero.2 c0), Nat.cast_pow,
        ← _root_.zpow_natCast] at this⟩
    exact ⟨s, @fun _ => h⟩
  choose s hs using L
  obtain ⟨B, B', hBounds, hSubmonoid, hClosure⟩ := exists_rational_conj_integral (fun l _ => Submonoid.closure (integralGeneratorsAt U ρ i m l ∪ {x ∈ PrimeFieldClosure (integralGeneratorsAt U ρ i m l) | l ∣ M}))
    (N := (∏ l ∈ M.divisors, l ^ s l) * N)
    (Nat.mul_pos (Finset.prod_pos fun l h => pow_pos (Nat.pos_of_mem_divisors h) _) hPos13) fun l _ x h => by
      by_cases d : l ∣ M
      · obtain ⟨c, e⟩ := (Finset.dvd_prod_of_mem (fun l => l ^ s l) (Nat.mem_divisors.2 ⟨d, M0.ne'⟩)).mul_right N
        rw [e, mul_comm, Nat.cast_mul, mul_smul, Nat.cast_pow, ← _root_.zpow_natCast]
        exact smul_mem_integral (natCast_mem _ c) (hs l x (Submonoid.closure_mono (Set.union_subset_union_right _ fun _ => And.left) h))
      rw [Nat.cast_mul, mul_smul]
      exact smul_mem_integral (natCast_mem _ _) (o l x (Submonoid.closure_mono (Set.union_subset subset_rfl fun _ a => (d a.2).elim) h))
  obtain ⟨E, e⟩ := exists_symplectic_embedding_integral hBounds hSubmonoid
  have c := (l1 g).1 τ u.re.2.1
  have p : pairConsistencyIndicator y U ρ i (J (Fin g) ℚ) (Siegel2.hcLe2 τ) := ⟨u.re.1, u.re.2.2.1, fun x h => ⟨(b x h).1, u.im.2.2 x h, (b x h).2⟩,
    ⟨u.im.1, u.im.2.1⟩, ⟨c.1, by rw [castMatrix_J]; exact c.2.2.1, fun x h => (hrZeroCond D g U ρ y τ u.re x h).2⟩, u.un, u.hcLe2⟩
  obtain ⟨τ', -, u'⟩ := p.exists_period E
  have q : ∀ (l : ℕ) [Fact l.Prime], integralGeneratorsAt U ((E.Ψ ℚ).toLinearMap ∘ₗ ρ) (E.Ψ ℚ i) m l = E.Ψ ℚ_[l] '' integralGeneratorsAt U ρ i m l :=
    fun l _ => generatorSet_map_algHom (E.Ψ ℚ) (E.Ψ ℚ_[l]) (E.map _) m (PadicInt.subring l)
  have sp : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ integralGeneratorsAt U ρ i m l, degree4 x = -x := fun l _ x h =>
    isInfSymplectic_iff_adjoint_eq_neg.1 (generatorSet_isInfinitesimallySymplectic u.im.2.1 (fun x h => (b x h).1) m (PadicInt.subring l) x h)
  refine ⟨_, τ', _, ⟨u', m0, fun l _ x h => ?_, fun l _ d x h => ?_⟩, fun r c => ⟨c.1, fun A h k t n => ?_⟩⟩
  · rw [q] at h
    obtain ⟨x, h, rfl⟩ := h
    have := hClosure l x (Submonoid.subset_closure (.inl h))
    exact e _ _ x this (by rw [← degree4, sp l x h, mul_neg, neg_mul]; exact neg_mem this)
  · rw [q] at h
    obtain ⟨x, a, rfl⟩ := exists_preimage_mem_closure _ (E.inj _) h
    exact e _ _ x (hClosure l x (Submonoid.subset_closure (.inr ⟨a, d⟩)))
      (hClosure l _ (Submonoid.subset_closure (.inr ⟨involution_mem_residue_closure (sp l) a, d⟩)))
  obtain ⟨A, a, rfl⟩ : ∃ a ∈ Algebra.adjoin ℚ (ρ '' U), E.Ψ ℚ a = A := by
    rw [← Subalgebra.mem_map, AlgHom.map_adjoin, Set.image_image]; exact h
  exact c.2 A a (fun x a => E.inj ℚ (by rw [map_mul, map_mul]; exact k x a)) t
    (AlgHom.spectrum_apply_subset (E.Ψ ℂ) (castRatMatrix ℂ A) (by rw [← E.map]; exact n))⟩
end PureShimura2.HasPermutationExpansion.DominatesLogIterates
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion
open Matrix BinaryPolynomial2 Polynomial
open Siegel2 (MatrixFamily CoordinateFamily SymplecticIndex hcLe2 extendModuli siegelProof)
variable {D : Datum2} {g : ℕ} {y : Vec2 D.n ℝ} {U : RationalSubspace D.n} {ρ : Vec2 D.n ℚ →ₗ[ℚ] MatrixFamily g ℚ} {τ : CoordinateFamily g} {i : MatrixFamily g ℚ}
  {c c₁ c₂ c₃ : HasBoundedDuplicationModel y U ρ i}
theorem bounded_constant_of_generator_family (statement_of_coefficientNorm : uniformAlgebraTransportStatement) (D : Datum2) {g : ℕ} (io : Fintype.card (SymplecticIndex g) ≤ R₀) : ExistsAckBounded 8 R₀ (PureShimuraBounds2.UniformConstantBounds.expansionTransferConst D g) :=
  ⟨((Fintype.card (SymplecticIndex g) + 1) ^ Fintype.card (SymplecticIndex g) ^ 2) ^ Fintype.card (SymplecticIndex g × SymplecticIndex g) + 1, by
    rw [Fintype.card_prod]; exact (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | with_reducible (first | apply PureShimuraBounds2.Setup6.ad B₀ | apply PureShimuraBounds2.Setup6.segmentProfile B₀ | apply PureShimuraBounds2.Setup6.scale2 B₀ | apply PureShimuraBounds2.Setup6.toPoint2 B₀ | apply PureShimuraBounds2.UniformConstantBounds.orbitPoint) | exact PureShimuraBounds2.Setup6.constantLift B₀ (by decide)), fun y U ρ τ i h z => by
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
end PureShimura2.HasPermutationExpansion
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion
open Matrix BinaryPolynomial2 Polynomial
open Siegel2 (MatrixFamily CoordinateFamily SymplecticIndex hcLe2 extendModuli siegelProof)
variable {D : Datum2} {g : ℕ} {y : Vec2 D.n ℝ} {U : RationalSubspace D.n} {ρ : Vec2 D.n ℚ →ₗ[ℚ] MatrixFamily g ℚ} {τ : CoordinateFamily g} {i : MatrixFamily g ℚ}
  {c c₁ c₂ c₃ : HasBoundedDuplicationModel y U ρ i}
theorem linear_descent_of_trivial_torsion_fiber3 (l1 : Siegel2.coefficientNorm2) (hrZeroCond : hodgeCompatibilityStatement) (r1 : uniformImpliesSemisimpleData) (statement_of_coefficientNorm : uniformAlgebraTransportStatement) (D : Datum2) {g : ℕ} (io : Fintype.card (SymplecticIndex g) ≤ R₀) :
    ExistsAckBounded 9 R₀ (PureShimuraBounds2.UniformConstantBounds.trivialTorsionFiberDescentBound D g) := by
  classical
  obtain ⟨a, a₀, h1⟩ := bounded_constant_of_generator_family B₀ statement_of_coefficientNorm D io
  refine ⟨a * ((2 + 1) ^ Fintype.card (SymplecticIndex g) ^ 2 + 1), (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | with_reducible (first | apply PureShimuraBounds2.Setup6.ad B₀ | apply PureShimuraBounds2.Setup6.segmentProfile B₀ | apply PureShimuraBounds2.Setup6.scale2 B₀ | apply PureShimuraBounds2.Setup6.toPoint2 B₀ | apply PureShimuraBounds2.UniformConstantBounds.orbitPoint) | exact PureShimuraBounds2.Setup6.constantLift B₀ (by decide)), fun y U ρ τ i h => ?_⟩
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
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion.Intertwiners
open Matrix BinaryPolynomial2 Topology
open Siegel2 (MatrixFamily CoordinateFamily SymplecticIndex)
variable {D : Datum2} {g : ℕ} {y : Vec2 D.n ℝ} {U : RationalSubspace D.n} {ρ : Vec2 D.n ℚ →ₗ[ℚ] MatrixFamily g ℚ} {τ : CoordinateFamily g} {i : MatrixFamily g ℚ} {c₁ c₂ c₃ : HasBoundedDuplicationModel y U ρ i}
variable {l m : ℕ} [Fact l.Prime] {n n' χ : MatrixFamily g ℚ_[l]}
variable (u : UniformResiduesBelowDepth y U ρ τ i) (z : SemisimpleAdjointConditions U ρ τ i) (m0 : 0 < m)
include u
include z m0
omit u z m0 in
theorem bounded_constant_of_reduction_inputs (hControl5 : uniformImpliesSemisimpleData) (exists_poly_derivation_extends : FrobeniusLiftStatement2) (sum_product_of_injective_placement : CoordinateDenominatorBound) (D : Datum2) {g : ℕ} (io : Fintype.card (SymplecticIndex g) ≤ R₀) : ExistsAckBounded 9 R₀ (PureShimuraBounds2.UniformConstantBounds.expansionRouteConst D g) :=
  ⟨Fintype.card (Fin (Fintype.card (SymplecticIndex g)) → Fin (Fintype.card (SymplecticIndex g) + 1)) + Fintype.card (SymplecticIndex g), by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; exact (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | with_reducible (first | apply PureShimuraBounds2.Setup6.ad B₀ | apply PureShimuraBounds2.Setup6.segmentProfile B₀ | apply PureShimuraBounds2.Setup6.scale2 B₀ | apply PureShimuraBounds2.Setup6.toPoint2 B₀ | apply PureShimuraBounds2.UniformConstantBounds.orbitPoint) | exact PureShimuraBounds2.Setup6.constantLift B₀ (by decide)), fun y U ρ τ i m M G l _ hLProp => by
  have u := G.un
  have z := (hControl5 D g).choose_spec y U ρ τ i u
  have e := z.conj_mem_integralGenerators m l G.pos
  obtain ⟨Λ, _, ε, I⟩ := exists_central_idempotent_decomposition (Algebra.adjoin ℚ_[l] (integralGeneratorsAt U ρ i m l))
  have L : SameWeightHeightLe (integralGeneratorsAt U ρ i m l) ε := ⟨I, let ⟨_, _, d⟩ := z.dA; e ▸ ⟨_, _, d.quarterMin⟩, 0, fun o k =>
    scaledIntegral_zero_iff.2 ((Submonoid.closure_le (S := (padicIntMatrices l).toSubmonoid)).2 (G.int l) k)⟩
  refine ⟨?_, fun r height_bound_of_offdiag c₁ c₂ T φ ⟨χ, a, b, b'⟩ hChar pr => ?_⟩
  · obtain ⟨f, hf⟩ := L.weightLevelSet
    let S : Setoid (HasBoundedDuplicationModel y U ρ i) := ⟨fun c c' => ∃ χ : (MatrixFamily g ℚ_[l])ˣ, IsIntertwiner2 c c' χ.1, fun _ => ⟨1, intertwines_one⟩, fun ⟨_, h⟩ => ⟨_, intertwines_inv h⟩,
      fun ⟨a, h⟩ ⟨b, k⟩ => ⟨b * a, intertwines_comp h k⟩⟩
    choose χ hχ using fun c => Quotient.mk_out (s := S) c
    refine ⟨fun c => (Fintype.equivFin _ (f ((c.V l)⁻¹ * (χ c * (Quotient.mk S c).out.V l)).1)).castAdd _, fun c₁ c₂ h ⟨φ, k⟩ => ?_⟩
    have h₁ := hχ c₁
    replace h := (Fintype.equivFin _).injective (Fin.castAdd_injective _ _ h)
    rw [Quotient.sound (s := S) ⟨Units.map (auxWidth ℚ_[l]).toMonoidHom φ, intertwines_cast k⟩] at h₁ h
    obtain ⟨a, haProp, k', e₁, k₁, k₂⟩ := hf _ _ _ _ (digitIndex u z G.pos (hχ c₂)) (digitIndex u z G.pos h₁) h.symm
    refine ⟨c₂.V l * (⟨_, k', e₁, mul_eq_one_comm.1 e₁⟩ * (c₁.V l)⁻¹), ?_, mul_mem (c₂.int l).1.1 (mul_mem (G.isGood l hLProp k₁) (c₁.int l).1.2),
      mul_mem (mul_mem (c₁.int l).1.1 (G.isGood l hLProp k₂)) (c₂.int l).1.2⟩
    convert intertwines_comp (intertwines_comp (intertwines_inv h₁) (hχ c₂)) (up ((mem_center_adjoin_iff (c₁ := c₂) u z G.pos).1 haProp)) using 1
    simp only [Units.val_mul, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
  have hMemIff := (mem_center_adjoin_iff u z G.pos).2 (down2 (intertwines_comp (intertwines_cast pr.1) (intertwines_inv a)))
  obtain ⟨s, t, e₂, h⟩ : ∃ s t : ℕ, r = l ^ s * t ∧ (s = 1 ∨ ¬ l ∣ r) := (em (l ∣ r)).elim (fun ⟨t, e⟩ => ⟨1, t, by rw [e, pow_one], .inl rfl⟩)
    fun h => ⟨0, r, by rw [pow_zero, one_mul], .inr h⟩
  have := L.dualValuation (G.isGood l hLProp) hMemIff (fun v mv hvProp => by
    have := consequence_of_common_and_shared pr (intertwines_comp (intertwines_inv a) (up ((mem_center_adjoin_iff (c₁ := c₁) u z G.pos).1 mv)))
    rw [← mul_assoc, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, this]
    exact sum_mem fun j _ => mul_mem (mul_mem (mul_mem (c₁.int l).1.1 (mul_mem hvProp (c₁.int l).1.2)) b') (hChar.mem_hom_iff_intertwines _) j j) s (h.imp_right fun h j n => by
    generalize (c₁.V l)⁻¹.1 * _ = x at hMemIff n ⊢
    obtain ⟨P⟩ := (sum_product_of_injective_placement l).1
    have c : Continuous fun x : MatrixFamily g ℚ_[l] => (x * ε j + (1 - ε j)).det := Continuous.matrix_det (by fun_prop)
    obtain ⟨f, k⟩ := exists_rational_approx (Padic.denseRange_ratCast l) x ((IsUltrametricDist.isOpen_sphere (0 : ℚ_[l]) (norm_ne_zero_iff.2 n)).preimage c
      |>.mem_nhds (mem_sphere_zero_iff_norm.2 rfl))
    replace k := mem_sphere_zero_iff_norm.1 k
    have m₀ := map_mem_center_of_adjoin (e ▸ hMemIff) f
    have m₁ := e ▸ cast_mem_center_adjoin (K := ℚ_[l]) m₀
    have n₀ := norm_ne_zero_iff.1 (k.trans_ne (norm_ne_zero_iff.2 n))
    obtain ⟨t, w⟩ := L.exists_poly_derivation_extends (G.isGood l hLProp) P j m₁ n₀ fun a k a0 => by
      rw [show (auxWidth ℚ_[l] (x.map f)).map P.j = auxWidth ℂ (x.map f) from Matrix.ext fun _ _ => map_ratCast P.j _] at k
      refine exists_poly_derivation_extends r l a P.O ⟨_, (x.map f).charpoly_monic.ne_zero, ?_⟩ a0 (height_bound_of_offdiag _ m₀ a k) Fact.out h ?_
      · rw [← Polynomial.eval_map_algebraMap, ← charpoly_map]
        exact mem_spectrum_iff_isRoot_charpoly.1 k
      rw [← inv_inv (l : ℂ), map_inv₀, inv_lt_one₀ (by simpa [pos_iff_ne_zero] using (Fact.out : l.Prime).ne_zero), ← not_le,
        P.O.valuation_le_one_iff, ← map_natCast P.j, ← map_inv₀, P.int, norm_inv, Padic.norm_p, inv_inv, not_le]
      exact_mod_cast (Fact.out : l.Prime).one_lt
    obtain ⟨d, -, -, -, q⟩ := cornerDegree_smul_zpow (I.pm j)
    refine ⟨t, (q t _ hMemIff.1 n).2.trans (Eq.trans (congrArg _ ?_) ((q t _ m₁.1 n₀).2.symm.trans w))⟩
    rw [Padic.norm_eq_zpow_neg_valuation n, Padic.norm_eq_zpow_neg_valuation n₀] at k
    exact (neg_injective (zpow_right_injective₀ (Nat.cast_pos.2 (Fact.out : l.Prime).pos)
      (Nat.cast_ne_one.2 (Fact.out : l.Prime).ne_one) k)).symm)
  obtain ⟨q, e₃⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left (Fintype.card (SymplecticIndex g))
    (Fintype.card (Fin (Fintype.card (SymplecticIndex g)) → Fin (Fintype.card (SymplecticIndex g) + 1))))
  convert smul_mem_integral (natCast_mem _ (q * t)) (mul_mem b (mul_mem (c₁.int l).1.1 (mul_mem this (c₁.int l).1.2))) using 1
  simp only [cast_smul5, mul_smul_comm, smul_mul_assoc, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one, smul_smul, e₃, e₂]
  congr 1
  push_cast; ring⟩
end PureShimura2.HasPermutationExpansion.Intertwiners
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion.FactorNormBound
open Matrix PureShimura2.L BinaryPolynomial2
open Siegel2 (MatrixFamily CoordinateFamily SymplecticIndex hcLe2 extendModuli siegelProof)
variable {D : Datum2} {g : ℕ} {y : Vec2 D.n ℝ} {U : RationalSubspace D.n} {ρ : Vec2 D.n ℚ →ₗ[ℚ] MatrixFamily g ℚ} {τ : CoordinateFamily g} {i : MatrixFamily g ℚ}
  {l : ℕ} [Fact l.Prime] {m M : ℕ}
theorem gram_reduction (a2 : Siegel2.F.GaloisTransitivity) (l1 : Siegel2.coefficientNorm2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (minLie : F.MinimalLieDomainProperties) (hrZeroCond : hodgeCompatibilityStatement) (r1 : uniformImpliesSemisimpleData) (D : Datum2) {g : ℕ}
    (io : Fintype.card (SymplecticIndex g) ≤ R₀) (n₀ : D.n ≤ R₀) (k₀ : (killingMatrix2 D.L ℤ).det.natAbs ≤ R₀) : ExistsAckBounded 20 R₀ (PureShimuraBounds2.UniformConstantBounds.quadraticExtensionBound D g) := by
  obtain ⟨_, r1⟩ := r1 D g
  refine ⟨combinedFactorialBound D.n (Fintype.card (SymplecticIndex g × SymplecticIndex g)) + Fintype.card (SymplecticIndex g) ^ 2 * (Fintype.card (SymplecticIndex g)).factorial + 2 +
    (killingMatrix2 D.L ℤ).det.natAbs, by
      rw [combinedFactorialBound, quinticFactorialBound, quinticFactorialBound, Fintype.card_prod]; exact (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | with_reducible (first | apply PureShimuraBounds2.Setup6.ad B₀ | apply PureShimuraBounds2.Setup6.segmentProfile B₀ | apply PureShimuraBounds2.Setup6.scale2 B₀ | apply PureShimuraBounds2.Setup6.toPoint2 B₀ | apply PureShimuraBounds2.UniformConstantBounds.orbitPoint) | exact PureShimuraBounds2.Setup6.constantLift B₀ (by decide)), fun y U ρ τ i m M N h down2 c₁ c₂ l _ n T hT => ?_⟩
  have u := fun (a : ℕ) e => show (a : ℚ)⁻¹ ∈ localIntegers l from a.eq_zero_or_pos.elim (fun o => by simp [o]) fun o =>
    inv_natCast_mem_padicSubring fun d => n (((d.trans (Nat.dvd_factorial o e)).mul_right _).mul_right _)
  have nm : ¬l ∣ m := fun d => n ((d.mul_left _).mul_right _)
  have hf := @cellsFromWires (SymplecticIndex g) _ _ D y U (localIntegers l) (fun c => scaleFactor5.SpecialPointStructure.rational_of_galois_fixed a2) overflow_le_bucket_capacity minLie h.un.re.1 N down2 (inv_natCast_mem_padicSubring fun d => n (d.mul_left _))
    (PureShimuraBounds2.UniformConstantBounds.killingMatrix_inv_via_adjugate (u _ (le_add_left le_rfl))) fun a e => u a (le_add_right (le_add_right (le_add_right e)))
  obtain ⟨π₀, p⟩ := hf (hNonneg34 l1 hrZeroCond h nm) (hNonneg34 l1 hrZeroCond h nm)
  obtain ⟨π, q⟩ := hf (local_rules l1 hrZeroCond h nm c₁) (local_rules l1 hrZeroCond h nm c₂)
  obtain ⟨b, b', d, bi⟩ := exists_traceDualBasisPair_mem (Γ := localIntegers l) h.un.im.1 h.un.im.2.2 (h.int l _ (.inl rfl))
    (u 2 (le_add_right (le_add_left le_rfl))) rfl (r1 y U ρ τ i h.un).hNondeg36 p
  obtain ⟨w, hWidthBound, hGeodesic, hTernary, hScaleLe⟩ := exists_central_inverse_in_subring d bi fun a e => u a (le_add_right (le_add_right (le_add_left e)))
  obtain ⟨cartanForm_map_one, complement_mul_add, hTProp⟩ := q T
  obtain ⟨f1, f2, hFactor⟩ := mean2 d hGeodesic hTernary hScaleLe c₁.γ c₂.γ (π T) _ rfl
  refine ⟨_, ⟨⟨fun x e => hFactor _ _ (complement_mul_add x e) (fun a o => stabilizer_proj_eq_of_cond_indep c₁ o e) fun a o => stabilizer_proj_eq_of_cond_indep c₂ o e, f1⟩,
    fun ψ k => (f2 ψ k.2).trans (hTProp ψ k.1)⟩, ?_⟩
  have t : T ∈ (localIntegers l).matrix := fun s t => by
    obtain ⟨a, e⟩ := hT s t
    exact e ▸ intCast_mem (localIntegers l) a
  have k : ∀ j, c₂.γ.1 * b j * c₂.γ⁻¹.1 * π T * (c₁.γ.1 * (b' j * w) * c₁.γ⁻¹.1) ∈ (localIntegers l).matrix := fun j =>
    Subring.mul_mem _ (Subring.mul_mem _ (conj_mem_localIntegers c₂ (d.m' j).1 (bi j).1) (cartanForm_map_one t))
      (conj_mem_localIntegers c₁ (Subalgebra.mul_mem _ (d.m' j).2 hGeodesic) (Subring.mul_mem _ (bi j).2 hWidthBound))
  have := Subring.sum_mem _ fun j (_ : j ∈ Finset.univ) => k j
  exact this
end PureShimura2.HasPermutationExpansion.FactorNormBound
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion
open Matrix BinaryPolynomial2 Polynomial
open Siegel2 (MatrixFamily CoordinateFamily SymplecticIndex hcLe2 extendModuli siegelProof)
variable {D : Datum2} {g : ℕ} {y : Vec2 D.n ℝ} {U : RationalSubspace D.n} {ρ : Vec2 D.n ℚ →ₗ[ℚ] MatrixFamily g ℚ} {τ : CoordinateFamily g} {i : MatrixFamily g ℚ}
  {c c₁ c₂ c₃ : HasBoundedDuplicationModel y U ρ i}
theorem bounded_constant_of_component_bounds (l1 : Siegel2.coefficientNorm2) (localReg : CongruenceOfGaloisCompatibility) (r1 : uniformImpliesSemisimpleData) (hLeMul3 : centerSpectrumBoundStatement) {S : Scheme2} {D : Datum2} {g G : ℕ} (hG : 4 * Fintype.card (SymplecticIndex g) = G) (g₀ : G ≤ R₀)
    (shiftedCoordEval : hPos13 R₀ (PureShimuraBounds2.UniformConstantBounds.expansionBoundConst D g)) (gp : hPos13 R₀ (PureShimuraBounds2.UniformConstantBounds.quadraticExtensionBound D G)) (is : hPos13 R₀ (PureShimuraBounds2.UniformConstantBounds.trivialTorsionFiberDescentBound D G)) (bp : hPos13 R₀ (PureShimuraBounds2.UniformConstantBounds.expansionRouteConst D G))
    (powAct : hPos13 R₀ (PureShimuraBounds2.UniformConstantBounds.expansionStatementConst S D G)) (height_bound_of_offdiag : hPos13 R₀ (PureShimuraBounds2.UniformConstantBounds.PermutationStatement G)) (fl : hPos13 R₀ (PureShimuraBounds2.UniformConstantBounds.expansionAuxConst G)) : ExistsAckBounded 20 R₀ (PureShimuraBounds2.UniformConstantBounds.binaryStatementConst S D g) := by
  classical
  obtain ⟨m, m₀, shiftedCoordEval⟩ := shiftedCoordEval
  dsimp only [PureShimuraBounds2.UniformConstantBounds.expansionBoundConst, PureShimuraBounds2.Setup6.rowSchedule] at shiftedCoordEval
  rw [hG] at shiftedCoordEval
  clear hG
  obtain ⟨a, a₀, gp⟩ := gp
  obtain ⟨b, b₀, is⟩ := is
  obtain ⟨c, c₀, bp⟩ := bp
  obtain ⟨d, d₀, powAct⟩ := powAct
  obtain ⟨e, e₀, height_bound_of_offdiag⟩ := height_bound_of_offdiag
  obtain ⟨f, f₀, fl⟩ := fl
  obtain ⟨C, hC⟩ : ∃ C, C = f * d * b * (c + 1) ^ (a.factorial * m).primeFactors.card * (2 * c.factorial) ^ e := ⟨_, rfl⟩
  refine ⟨G + m + (c + 1) + (e + C), by rw [hC]; exact (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | with_reducible (first | apply PureShimuraBounds2.Setup6.ad B₀ | apply PureShimuraBounds2.Setup6.segmentProfile B₀ | apply PureShimuraBounds2.Setup6.scale2 B₀ | apply PureShimuraBounds2.Setup6.toPoint2 B₀ | apply PureShimuraBounds2.UniformConstantBounds.orbitPoint) | exact PureShimuraBounds2.Setup6.constantLift B₀ (by decide)), fun y k U N ρ τ i r hk un cr down2 => ?_⟩
  have m0 : 0 < m := let ⟨_, _, _, h, _⟩ := shiftedCoordEval y U ρ τ i un 1 one_pos; h.pos
  have M0 := mul_pos (mul_pos a.factorial_pos m0) down2.1
  obtain ⟨ρ, τ, i, h, hConj⟩ := shiftedCoordEval y U ρ τ i un _ M0
  have z := (r1 D G).choose_spec y U ρ τ i h.un
  obtain ⟨k₁, hKBound, hKAddTwo, hLower, powAct⟩ := powAct y U ρ τ i h.un k hk
  obtain ⟨F, hF⟩ := is y U ρ τ i h.un
  choose F' hF' using fun l : (a.factorial * m * N).primeFactors =>
    (@bp y U ρ τ i m _ h l ⟨Nat.prime_of_mem_primeFactors l.2⟩ (Nat.dvd_of_mem_primeFactors l.2)).1
  obtain ⟨q, cartanForm_map_one, complement_mul_add⟩ := Nat.exists_infinite_primes (a.factorial * m * N + 1)
  have := Fact.mk complement_mul_add
  obtain ⟨T, t1, t2⟩ := exists_finset_card_le_mul_of_approximableFamily (fun _ => True) (fun x v => (F x, fun l => F' l x) = v) (fun x t => ∃ γ : Siegel2.SubFamily G, Siegel2.act2 γ.1 x.τ = t)
    (P := fun _ => True) ⟨.univ, le_rfl, fun v _ => Finset.mem_univ v⟩ (fun x _ => ⟨_, trivial, rfl⟩) fun c₁ _ _ p =>
      (height_bound_of_offdiag _ (mul_pos c.factorial_pos (mul_pos two_pos cr.1)) _ c₁.re.2.1).imp fun T t => ⟨t.1, fun c₂ s => by
        obtain ⟨s, s'⟩ := Prod.ext_iff.1 (p.trans s.2.symm)
        obtain ⟨⟨u, u1⟩, hFU⟩ := hF _ _ s
        obtain ⟨γ, w⟩ := t.2 _ c₂.re.2.1 ⟨intertwinerSubmodule c₁ c₂ ℚ, ⟨u, u1, u.isUnit⟩, hFU, fun T hTMem => by
          obtain ⟨φ, p, -⟩ := gp y U ρ τ i m _ N h down2 c₁ c₂ q (Nat.not_dvd_of_pos_of_lt M0 cartanForm_map_one) T hTMem
          refine ⟨φ, p.1, isIntegral_of_padic_integral_all fun l hl => (em (l ∣ a.factorial * m * N)).elim (fun v => (bp y U ρ τ i m _ h l v).2 _
            ((hLeMul3 D G).choose_spec y U ρ τ i h.un r (hConj r cr)) c₁ c₂ T φ (hF' ⟨l, Nat.mem_primeFactors.2 ⟨hl.1, v, M0.ne'⟩⟩ _ _
              (congrFun s' _) ⟨u, u1⟩) hTMem p) fun v => ?_, fun ψ v => p.2 _ (IsIntertwiner2.degree4 z v)⟩
          obtain ⟨φ', p', w⟩ := gp y U ρ τ i m _ N h down2 c₁ c₂ l v T hTMem
          have o : IsIntertwiner2 c₁ c₂ (φ - φ') := (intertwinerSubmodule c₁ c₂ ℚ).sub_mem p.1 p'.1
          rw [sub_eq_zero.1 (ratVecEmbed_injective ((eq_zero_of_trace_adjoint_zero ((l1 G).1 _ c₁.re.2.1).2.2.1 ((l1 G).1 _ c₂.re.2.1).2.2.1
            (transpose_mul_hodgeMetric l1 c₁.re.2.1 c₂.re.2.1 (hFU _ o)) (by
              rw [← cast_adjoint, ← map_mul, trace_ratCast2, mul_sub, trace_sub, p.2 _ (o.degree4 z), p'.2 _ (o.degree4 z), sub_self,
                Rat.cast_zero])).trans (map_zero _).symm)), cast_smul5, Rat.cast_natCast]
          exact smul_mem_integral (natCast_mem _ _) w⟩
        exact ⟨_, w, γ, rfl⟩⟩
  obtain ⟨k', hKPrimeBound, hKPrimeStep, hKPrimeRel, hKPrimeEq⟩ := fl k₁ τ T hKAddTwo fun σ s => by
    obtain ⟨x, v, w⟩ := powAct σ s
    obtain ⟨_, p, γ, rfl⟩ := t2 x trivial
    exact ⟨_, v, γ, w, p⟩
  refine ⟨G, by omega, ρ, τ, i, k', h.un, hKBound.trans hKPrimeBound, hKPrimeStep, hKPrimeRel.trans ?_, fun x p => ?_,
    fun σ u s w => (hKPrimeEq σ s).imp fun v p => ⟨p.1, p.2, localReg S D G U ρ σ y u τ v h.un.1 w p.1 p.2⟩⟩
  swap
  · obtain ⟨n, hn⟩ := Nat.dvd_factorial m0 (show m ≤ G + m + (c + 1) + (e + C) by omega)
    refine (isIntegral_of_padic_integral_all fun l _ => ?_).ex
    rw [cast_smul5, Rat.cast_natCast, hn, mul_comm m, Nat.cast_mul, mul_smul]
    exact smul_mem_integral (natCast_mem _ n) (h.int l _ (.inr ⟨_, ⟨Submodule.subset_span ⟨_, p, rfl⟩, fun j => by
      simp only [matrixCentralizer, Rat.cast_intCast]; exact intCast_mem _ _⟩, congrArg _ (linearExtension_ratCast ρ _ _)⟩))
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Fintype.card_coe,
    Nat.primeFactors_mul (mul_pos a.factorial_pos m0).ne' down2.1.ne'] at t1
  have : C ≤ (r + 2) ^ C := (Nat.lt_pow_self (by omega)).le
  calc _ ≤ f * (d * Module.finrank ℚ k) * (b * (c + 1) ^ ((a.factorial * m).primeFactors.card + N.primeFactors.card) *
        (2 * c.factorial * (r + 2)) ^ e) := by
        gcongr
        refine t1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left c.le_succ _).trans
          (Nat.pow_le_pow_right c.succ_pos (Finset.card_union_le _ _)))) (Nat.pow_le_pow_left ?_ _))
        nlinarith [c.factorial_pos]
    _ = Module.finrank ℚ k * (c + 1) ^ N.primeFactors.card * ((r + 2) ^ e * C) := by rw [hC, mul_pow _ (r + 2)]; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) ((Nat.mul_le_mul_left _ this).trans
        ((pow_add (r + 2) e C).ge.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left _ _))))
end PureShimura2.HasPermutationExpansion
end
end
