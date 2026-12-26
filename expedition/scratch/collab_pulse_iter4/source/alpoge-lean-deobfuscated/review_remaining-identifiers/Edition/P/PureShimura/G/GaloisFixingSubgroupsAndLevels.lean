/- Reading edition
Studies fixing subgroups of number fields inside complex automorphisms, monotonicity of
support and height conditions, and chooses levels divisible by cubes to bound Galois
actions modulo congruence subgroups.
-/

import P.PureShimura.M.MinimalIdealProjectorsOfKillingForm
import P.PureShimura.C.CellProjectionsAndSlTwoFrames
import P.PureShimura.P.PartnerSubalgebraMembership
import P.PureShimura.P.ProfiniteLimitsOfIntegerSequences
import P.PureShimura.B.BoundedAlgebraicCoefficientArithmetic

set_option autoImplicit false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.R
open Matrix Module NumberField PureShimura2.L PureShimura2.LinearGroup PureShimura2.E Siegel2.FrobeniusProjectiveFiltration
open Transfer4 (RulePiece logT ForwardStep)
open scoped IntermediateField

abbrev hgLe2 (k : ComplexSubfield) : Subgroup (ℂ ≃+* ℂ) := fixingSubgroup (ℂ ≃+* ℂ) (k : Set ℂ)
theorem mem_fixing_subgroup_iff2 {k : ComplexSubfield} {σ : ℂ ≃+* ℂ} : σ ∈ hgLe2 k ↔ ∀ a ∈ k, σ a = a := mem_fixingSubgroup_iff _
open Polynomial in
theorem stabilizer_fixed_of_congruence_lift (f1 : ThetaMatrixArithmetic.pairedRowProduct) {k k₂ : ComplexSubfield} [FiniteDimensional ℚ k] [FiniteDimensional ℚ k₂] {H : Subgroup (hgLe2 k)} (i : H.index ≠ 0)
    (h : ∀ g : hgLe2 k, g.1 ∈ hgLe2 k₂ → g ∈ H) : ∃ k' : ComplexSubfield, FiniteDimensional ℚ k' ∧ k ≤ k' ∧
      finrank ℚ k' ≤ finrank ℚ k * H.index ∧ ∀ g : hgLe2 k, g.1 ∈ hgLe2 k' → g ∈ H := by
  classical
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ℚ k₂
  have h1 : ∀ g : hgLe2 k, g.1 θ = θ → g ∈ H := fun g e => h g (mem_fixing_subgroup_iff2.2 fun a u => DFunLike.congr_fun
    ((Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ (fun _ => IsAlgClosed.splits _) θ).1 hθ
      (a₁ := g.1.toRingHom.toRatAlgHom.comp k₂.val) (a₂ := k₂.val) e) ⟨a, u⟩)
  obtain ⟨O, hO⟩ : ∃ O : Finset ℂ, ∀ z, z ∈ O ↔ ∃ g ∈ H, g.1 θ = z := Set.Finite.exists_finset
    ((Set.finite_range fun φ : k₂ →ₐ[ℚ] ℂ => φ θ).subset fun _ ⟨g, _, e⟩ => ⟨g.1.toRingHom.toRatAlgHom.comp k₂.val, e⟩)
  have h2 : ∀ σ : ℂ ≃+* ℂ, (∏ z ∈ O, (X - C z)).map σ.toRingHom = ∏ z ∈ O, (X - C (σ z)) := fun σ => by simp [Polynomial.map_prod]
  have h3 : ∀ g ∈ H, ∀ j, g.1 ((∏ z ∈ O, (X - C z)).coeff j) = (∏ z ∈ O, (X - C z)).coeff j := fun g u j =>
    (coeff_map g.1.toRingHom j).symm.trans (congrArg (coeff · j) ((h2 g.1).trans (Finset.prod_nbij' g.1 g⁻¹.1
      (fun z v => ((hO z).1 v).elim fun g' w => (hO _).2 ⟨g * g', H.mul_mem u w.1, congrArg g.1 w.2⟩)
      (fun z v => ((hO z).1 v).elim fun g' w => (hO _).2 ⟨g⁻¹ * g', H.mul_mem (H.inv_mem u) w.1, congrArg g⁻¹.1 w.2⟩)
      (fun z _ => g.1.symm_apply_apply z) (fun z _ => g.1.apply_symm_apply z) fun _ _ => rfl)))
  haveI := H.fintypeOfIndexNeZero i
  obtain ⟨k', a1, a2, a3, hMulLeftLe⟩ := f1 k (∏ z ∈ O, (X - C z)).support (fun j => (∏ z ∈ O, (X - C z)).coeff j)
    (Finset.univ.image fun (q : hgLe2 k ⧸ H) j => q.out.1 ((∏ z ∈ O, (X - C z)).coeff j)) fun σ u => by
      obtain ⟨g, e⟩ := QuotientGroup.mk_out_eq_mul H ⟨σ, mem_fixing_subgroup_iff2.2 u⟩
      exact Finset.mem_image.2 ⟨_, Finset.mem_univ _, funext fun j => by rw [e]; exact congrArg σ (h3 g.1 g.2 j)⟩
  refine ⟨k', a1, a2, a3.trans (Nat.mul_le_mul_left _ (Finset.card_image_le.trans_eq Nat.card_eq_fintype_card.symm)), fun g u => ?_⟩
  have h4 : (∏ z ∈ O, (X - C z)).map g.1.toRingHom = ∏ z ∈ O, (X - C z) := Polynomial.ext fun j => (coeff_map _ j).trans
    (mem_fixing_subgroup_iff2.1 u _ ((em _).elim (fun v => hMulLeftLe ⟨j, v⟩) fun v => notMem_support_iff.1 v ▸ zero_mem k'))
  have h5 := congrArg (eval (g.1 θ)) ((h2 g.1).symm.trans h4)
  rw [eval_prod, eval_prod, Finset.prod_eq_zero ((hO θ).2 ⟨1, H.one_mem, rfl⟩) (by simp), eq_comm, Finset.prod_eq_zero_iff] at h5
  obtain ⟨_, v, e⟩ := h5
  obtain ⟨g', w, rfl⟩ := (hO _).1 v
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at e
  exact (H.mul_mem_cancel_left (H.inv_mem w)).1 (h1 _ ((congrArg g'⁻¹.1 e).trans (g'.1.symm_apply_apply _)))

variable {D : Datum2} {C : D.ThetaFamilyData} {y : Vec2 D.n ℝ} {k : ComplexSubfield}
theorem linear_combination_not_torsion (c2 : F.hTwoLeC) (h : y ∈ D.X) {β : IntGL D.n} (b : β ∈ D.level2 3) (e : act2 β y = y) : β = 1 := by
  have w : D.subspaceSlice ⊥ y = {y} := Set.eq_singleton_iff_unique_mem.2 ⟨PrimeFiltrationFamily.mem_own_lie_domain h, fun x u => sub_eq_zero.1
    ((realSpan_le_iff (W := ⊥)).2 (fun a v => (Submodule.mem_bot ℚ).1 v ▸ funext fun _ => Rat.cast_zero) u.2)⟩
  have := (c2 D ⊥ y β b ⟨PrimeFiltrationFamily.bot_compatible h, fun _ _ _ => bot_le⟩ (by rw [w, Set.image_singleton, e])).2
  exact Units.ext (ext_iff_mulVec.2 fun a => intCastVec_injective ((int_cast_mulVec_rat _ a).trans ((this _ (mem_centralizer_iff2.2 fun x u => by
    rw [(Submodule.mem_bot ℚ).1 u, ad_zero, zero_mulVec])).trans (congrArg matrixCentralizer (one_mulVec a).symm))))
theorem sigma_equivariant (m0 : FrobeniusNorm) {σ y' u u'} (a : C.GaloisCompatibleData σ y y u) (b : C.GaloisCompatibleData σ y y' u') :
    ∃ β ∈ D.level2 3, y' = act2 β y ∧ ∀ N, 0 < N → sameValueAt N (u' N) (β.1 * u N) := by
  simpa using (m0 D (correspondenceOfDatum C) σ y y u a).2.1 1 (one_mem _) y' u' ((PrimeFiltrationFamily.arithmeticAction_one_apply y).symm ▸ b)
theorem sameValueAt_of_pair (c2 : F.hTwoLeC) (m0 : FrobeniusNorm) {σ u u'} (a : C.GaloisCompatibleData σ y y u) (b : C.GaloisCompatibleData σ y y u') (N : ℕ) (p : 0 < N) : sameValueAt N (u' N) (u N) := by
  obtain ⟨β, b1, b2, first_index_card_le_two_pow_T⟩ := sigma_equivariant m0 a b
  simpa [linear_combination_not_torsion c2 (C.wf _ _ _ _ a).1 b1 b2.symm] using first_index_card_le_two_pow_T N p
theorem principalCongruenceSubgroup_antitone {M M' : ℕ} (d : M ∣ M') : D.level2 M' ≤ D.level2 M := Subgroup.closure_mono fun _ h => ⟨h.1, sameValueAt_of_dvd d h.2⟩
theorem exists_finite_valuation_conditions (lv : F.CanonicalHeights2) (c2 : F.hTwoLeC) (m0 : FrobeniusNorm) (zilber_pink_of_orthogonal_to_both : ValuationMatrixBounds) (h : C.Support2 k y) {M : ℕ} (p : 0 < M) (d : 3 ∣ M) : ∃ k₂ : ComplexSubfield,
    FiniteDimensional ℚ k₂ ∧ ∀ σ ∈ hgLe2 k₂, ∀ u, C.GaloisCompatibleData σ y y u → sameValueAt M (u M) 1 := by
  obtain ⟨B, z⟩ := C.base M p d
  haveI := h.2.1
  haveI := IntermediateField.adjoin.finiteDimensional z.isIntegral
  have a1 : ∀ σ : ℂ ≃+* ℂ, σ (C.ζ M) = C.ζ M → ∀ u, C.GaloisCompatibleData σ y y u → ∃ β ∈ D.level2 3, act2 β y ∈ D.X ∧ sameValueAt M (β.1 * u M) 1 ∧
      Siegel2.NonzeroScalarProportional (fun i => σ (C.θ M y i)) (C.θ M (act2 β y)) := fun σ e u m => by
    obtain ⟨y', u', m', c⟩ := (C.ex M σ p d e).1 y h.1
    obtain ⟨β, b1, rfl, first_index_card_le_two_pow_T⟩ := sigma_equivariant m0 m m'
    exact ⟨β, b1, (C.wf _ _ _ _ m').2.1, sameValueAt_trans (sameValueAt_symm (first_index_card_le_two_pow_T M p)) c, ((C.ex M σ p d e).2 _ _ _ m' c).2.2⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (B.model.ne y h.1)
  have a2 : ∀ i, IsIntegral ℚ (C.θ M y i / C.θ M y j) := fun i => by
    haveI : Countable (IntGL D.n) := (Units.val_injective (α := SquareMatrix D.n ℤ)).countable (β := Fin D.n → Fin D.n → ℤ)
    refine isIntegral_trans (A := ↥(k ⊔ ℚ⟮C.ζ M⟯)) _ (IsAlgebraic.isIntegral ((Siegel2.F.complex_automorphism_toolkit Siegel2.F.complex_extensions_and_independence (k ⊔ ℚ⟮C.ζ M⟯).toSubfield
      N.PowerSeriesHeightBounds.left_independent_input_proof).2.1 _ ((Set.countable_range fun β => C.θ M (act2 β y) i / C.θ M (act2 β y) j).mono ?_)))
    rintro _ ⟨σ, s, rfl⟩
    obtain ⟨u, m⟩ := (zilber_pink_of_orthogonal_to_both D C k y h).2.1 σ fun a v => s a (le_sup_left (α := ComplexSubfield) v)
    obtain ⟨β, -, -, -, b⟩ := a1 σ (s _ (le_sup_right (α := ComplexSubfield) (IntermediateField.mem_adjoin_simple_self ℚ _))) u m
    exact ⟨β, (CoordinateAgreement.ratio_eq_of_proportional2 b i j).trans (map_div₀ σ _ _).symm⟩
  refine ⟨.adjoin ℚ (insert (C.ζ M) (Set.range fun i => C.θ M y i / C.θ M y j)), IntermediateField.finiteDimensional_adjoin
    (Set.forall_mem_insert.2 ⟨z.isIntegral, Set.forall_mem_range.2 a2⟩), fun σ s u m => ?_⟩
  replace s := fun a v => mem_fixing_subgroup_iff2.1 s a (IntermediateField.subset_adjoin ℚ _ v)
  obtain ⟨β, b1, b2, first_index_card_le_two_pow_T, t, t0, hNormPowBound2⟩ := a1 σ (s _ (.inl rfl)) u m
  obtain ⟨γ, c1, hGammaRelation⟩ := (B.sep y h.1 _ b2).1 ⟨t * σ (C.θ M y j) / C.θ M y j, div_ne_zero (mul_ne_zero t0 (σ.map_ne_zero_iff.2 hj)) hj,
    hNormPowBound2.trans (funext fun i => by
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, div_mul_comm, ← s (C.θ M y i / C.θ M y j) (.inr ⟨i, rfl⟩),
        mul_left_comm, ← map_mul, div_mul_cancel₀ _ hj])⟩
  obtain rfl : γ = β := inv_mul_eq_one.1 (linear_combination_not_torsion c2 h.1 (mul_mem (inv_mem (principalCongruenceSubgroup_antitone d c1)) b1) (by
    rw [PrimeFiltrationFamily.arithmeticAction_mul_apply, hGammaRelation, ← PrimeFiltrationFamily.arithmeticAction_mul_apply, inv_mul_cancel, PrimeFiltrationFamily.arithmeticAction_one_apply]))
  exact sameValueAt_trans (one_mul (u M) ▸ sameValueAt_symm (sameValueAt_mul2 (((lv D M).1 γ).1 c1).2 congr_refl2) :) first_index_card_le_two_pow_T
theorem rep (c2 : F.hTwoLeC) (m0 : FrobeniusNorm) (zilber_pink_of_orthogonal_to_both : ValuationMatrixBounds) (eq_zero_of_posDef_conj : CorrespondenceCommutesWithCentralizer) (h : C.Support2 k y) :
    ∃ ρ : hgLe2 k → ℕ → SquareMatrix D.n ℤ, (∀ g, C.GaloisCompatibleData g.1 y y (ρ g)) ∧ DegreeCompatible D ρ := by
  choose ρ m using fun g : hgLe2 k => (zilber_pink_of_orthogonal_to_both D C k y h).2.1 g.1 (mem_fixing_subgroup_iff2.1 g.2)
  exact ⟨ρ, m, fun g => have w := C.wf _ _ _ _ (m g); ⟨w.2.2.1, fun N p => ⟨sameValueAt_of_pair c2 m0 (u := fun _ => 1) ((C.one y h.1 _ _).2
    ⟨1, one_mem _, (PrimeFiltrationFamily.arithmeticAction_one_apply y).symm, fun _ _ => congr_refl2⟩) (m 1) N p, fun N' d => w.2.2.2.1 N' N p d,
    fun g' => sameValueAt_of_pair c2 m0 (C.mul _ _ _ _ _ _ _ (m g') (m g)) (m (g * g')) N p, fun a => (w.2.2.2.2 N p a).1,
    fun z c => eq_zero_of_posDef_conj D C _ _ _ _ (m g) z (fun x => ext_iff_mulVec.2 fun b => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, (c x trivial).2 b trivial]) N p⟩⟩⟩
theorem supported_on_mono {k' : ComplexSubfield} (h : C.Support2 k y) (l : k ≤ k') (f : FiniteDimensional ℚ k') : C.Support2 k' y :=
  ⟨h.1, f, l h.2.2.1, fun i j => l (h.2.2.2 i j)⟩
theorem integralSize_mono2 {k' : ComplexSubfield} {η η' : ℝ} (h : C.HasIntegralHeightBound k y η) (l : k ≤ k') (e : η ≤ η') : C.HasIntegralHeightBound k' y η' :=
  ⟨h.1.trans e, h.2.imp fun _ h => ⟨h.1, fun i => ⟨l (h.2 i).1, (h.2 i).2.1, fun σ => ((h.2 i).2.2 σ).trans (Real.exp_le_exp.2 e)⟩⟩⟩
theorem forwardStep_mono {p E E' M M' : ℕ} {v : RulePiece p} {x : Vec2 D.n ℝ} (h : ForwardStep C v E M' x y) (l : E ≤ E') (d : M ∣ M') :
    ForwardStep C v E' M x y := fun κ m f a b => by
  obtain ⟨α, j, a1, a2, a3, ⟨i, A, hMulLeftLe⟩, ack_iterate_bound⟩ := h κ m f ⟨a.1, a.2.1, fun γ u => a.2.2 γ (principalCongruenceSubgroup_antitone d u)⟩ b
  obtain ⟨c, rfl⟩ := d
  have : (0 : ℝ) < E := Nat.cast_pos.2 ((pow_pos v.hp.1.pos j).trans_le a2)
  refine ⟨α, j, a1, a2.trans l, a3, ⟨i, (c : ℤ) • A, hMulLeftLe.trans (Matrix.ext fun _ _ => by
    simp only [Transfer4.queryKey, Matrix.smul_apply, map_apply, smul_eq_mul]; push_cast; ring)⟩, ack_iterate_bound.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 v.hp.1.pos) (by gcongr))
      (pow_nonneg (Real.iSup_nonneg fun _ => v.ν.nonneg _) κ))⟩
variable (S : Scheme2)
theorem exists_field_extension_good (f1 : ThetaMatrixArithmetic.pairedRowProduct) (lv : F.CanonicalHeights2) (c2 : F.hTwoLeC) (m0 : FrobeniusNorm) (zilber_pink_of_orthogonal_to_both : ValuationMatrixBounds) (eq_zero_of_posDef_conj : CorrespondenceCommutesWithCentralizer) {M Y : ℕ} {𝒢 : ControlAssignment D M} {η : ℝ}
    (h : (S.C D).Support2 k y) (h' : (S.C D).HasIntegralHeightBound k y η) (p : 0 < M) (d : 3 ∣ M) (g : ∀ ρ : hgLe2 k → _, (∀ g, (S.C D).GaloisCompatibleData g.1 y y (ρ g)) →
      DegreeCompatible D ρ → ∃ G₁ : Subgroup (hgLe2 k), G₁.index ≠ 0 ∧ G₁.index ≤ Y ∧ ∀ g ∈ G₁, (ρ g (M ^ 3)).map (Int.cast : ℤ → ZMod (M ^ 3)) ∈ 𝒢) :
    ∃ k' : ComplexSubfield, FiniteDimensional ℚ k' ∧ finrank ℚ k' ≤ finrank ℚ k * Y ∧ ∀ (k'' : ComplexSubfield) (X : ℝ), FiniteDimensional ℚ k'' → k' ≤ k'' →
      η ≤ X → finrank ℚ k'' ≤ X → IsAdmissibleField S M 𝒢 k'' X y := by
  obtain ⟨ρ, m, r⟩ := rep c2 m0 zilber_pink_of_orthogonal_to_both eq_zero_of_posDef_conj h
  obtain ⟨G₁, g1, g2, hComp10⟩ := g ρ m r
  have hStep16 := pow_pos p 3
  obtain ⟨k₂, _, o⟩ := exists_finite_valuation_conditions lv c2 m0 zilber_pink_of_orthogonal_to_both h hStep16 (d.trans (dvd_pow_self M three_ne_zero))
  let φ : hgLe2 k →* SquareMatrix D.n (ZMod (M ^ 3)) := ⟨⟨fun g => (ρ g (M ^ 3)).map (Int.castRingHom _), (congr_iff_reduce_eq2.1 ((r 1).2 _ hStep16).1).trans
    (Matrix.map_one _ (map_zero _) (map_one _))⟩, fun g g' => (congr_iff_reduce_eq2.1 (((r g).2 _ hStep16).2.2.1 g')).trans Matrix.map_mul⟩
  have i := Subgroup.index_dvd_of_le (le_sup_left : G₁ ≤ G₁ ⊔ φ.ker)
  haveI := h.2.1
  obtain ⟨k', a1, a2, a3, hMulLeftLe⟩ := stabilizer_fixed_of_congruence_lift f1 (k₂ := k₂) (ne_zero_of_dvd_ne_zero g1 i) fun g u => Subgroup.mem_sup_right
    ((congr_iff_reduce_eq2.1 (o _ u _ (m g))).trans (Matrix.map_one _ (map_zero _) (map_one _)))
  refine ⟨k', a1, a3.trans (Nat.mul_le_mul_left _ ((Nat.le_of_dvd g1.bot_lt i).trans g2)), fun k'' X f l e e' =>
    ⟨supported_on_mono h (a2.trans l) f, integralSize_mono2 h' (a2.trans l) e, e', fun u ⟨σ, s, w⟩ => ?_⟩⟩
  obtain ⟨a, u1, b, hBMem, hMulEq⟩ := Subgroup.mem_sup_of_normal_right.1 (hMulLeftLe ⟨σ, mem_fixing_subgroup_iff2.2 fun a v => s a (l (a2 v))⟩
    (mem_fixing_subgroup_iff2.2 fun a v => s a (l v)))
  have := congrArg φ hMulEq
  rw [map_mul, hBMem, mul_one] at this
  exact Set.mem_of_eq_of_mem ((congr_iff_reduce_eq2.1 (sameValueAt_of_pair c2 m0 (m ⟨σ, _⟩) w _ hStep16)).trans this.symm) (hComp10 a u1)
variable {S} {U 𝔱 : RationalSubspace D.n} {t x δ} {E E' : ℕ}
theorem _root_.PureShimura2.GeometricPointStabilizers.DiagonalTorsion.le (h : DiagonalTorsion D y U t E x 𝔱 δ) (l : E ≤ E') : DiagonalTorsion D y U t E' x 𝔱 δ :=
  ⟨h.tor, ⟨h.reg.1, h.reg.2.1.imp fun _ u => ⟨u.1.trans l, u.2⟩, h.reg.2.2⟩, h.sub⟩
theorem operatorModel_of_mem_centralizer (c : D.lieCenter 𝔱 = 𝔱) {z} (u : z ∈ project2 𝔱) : ∀ a ∈ 𝔱, IsKilledByAd D z a := fun a v =>
  mem_realSpan_centralizer_iff.1 (c.symm ▸ cast_mem_realSpan v : countable_algebraicClosure_rat a ∈ project2 (D.lieCenter 𝔱)) z u
theorem _root_.PureShimura2.GeometricPointStabilizers.DiagonalTorsion.first_joint_of_inputs (energyBounds : F.SubvarietyBasicProperties) (h : DiagonalTorsion D y U t E x 𝔱 δ) : ∀ z ∈ D.X, W.reindexRat δ z = z ↔ z = x := by
  have a : ∀ z, W.reindexRat δ z = z ↔ z ∈ project2 𝔱 := fun z => ⟨fun e => mem_real_span_iff_rho_add_central.2 fun φ => (h.tor.2.2 _).2 ((functional_comp_realMatrix_mulVec φ δ z).symm.trans
    (congrArg _ e)), fun u => (realSpan_le_iff (W := LinearMap.eqLocus (realMatrix δ).mulVecLin LinearMap.id)).2 (fun b v =>
      (realMatrix_mulVec_cast δ b).trans (congrArg countable_algebraicClosure_rat ((h.tor.2.2 b).1 v))) u⟩
  have b : ∀ z ∈ project2 𝔱, LinearGroup.RationalSlTwoFrame D 𝔱 0 z := fun z u => ⟨cast_zero4 ▸ zero_mem _, fun c v _ => operatorModel_of_mem_centralizer h.tor.2.1 u c v⟩
  exact fun z u => (a z).trans ⟨fun v => EffectiveHeightBounds4.frame_point_unique energyBounds (compatible_of_admissible h.tor.1) ⟨u, sub_mem v h.tor.1.2.2⟩ (b z v) (b x h.tor.1.2.2),
    fun e => e ▸ h.tor.1.2.2⟩
theorem nondegeneratePairBound {q : ℕ} (h : q.Coprime 3) (B : ℕ) : ∃ M₀, 0 < M₀ ∧ 3 ∣ M₀ ∧ M₀.Coprime q ∧ ∀ M ≤ B, 0 < M → M.Coprime q → M ^ 3 ∣ M₀ :=
  ⟨3 * ∏ M ∈ (Finset.Icc 1 B).filter (·.Coprime q), M ^ 3, Nat.mul_pos three_pos (Finset.prod_pos fun _ u =>
    pow_pos (Finset.mem_Icc.1 (Finset.mem_filter.1 u).1).1 3), dvd_mul_right _ _, h.symm.mul_left (Nat.Coprime.prod_left fun _ u =>
      (Finset.mem_filter.1 u).2.pow_left 3), fun _ a b c => (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2
        ⟨Finset.mem_Icc.2 ⟨b, a⟩, c⟩)).mul_left 3⟩

theorem galois_level_bound_of_inputs (f1 : ThetaMatrixArithmetic.pairedRowProduct) (lv : F.CanonicalHeights2) (energyBounds : F.SubvarietyBasicProperties) (minLie : F.MinimalLieDomainProperties) (c2 : F.hTwoLeC) (m0 : FrobeniusNorm) (zilber_pink_of_orthogonal_to_both : ValuationMatrixBounds) (t1 : StabilizerFixesCentralizerModLevel) (truncWittVars_of_not_dvd : SelfCorrespondencePreservesLeafSpace)
    (eq_zero_of_posDef_conj : CorrespondenceCommutesWithCentralizer) (S : Scheme2) : StabilizerBoundImplication S := by
  intro iso rank_and_reduction_of_inputs core derive_indexed_scheme_bound D U₀ D' auxData s1 cr s2
  obtain ⟨n, core⟩ := core D D' cr
  obtain ⟨schemeBound, derive_indexed_scheme_bound⟩ := derive_indexed_scheme_bound D cr n
  obtain ⟨isoBound, iso⟩ := iso D cr
  obtain ⟨c, core⟩ := core ((2 * isoBound + 4) * schemeBound)
  obtain ⟨auxBound, rank_and_reduction_of_inputs⟩ := rank_and_reduction_of_inputs (n + 1) D U₀ D' auxData s1 cr s2
  haveI : NumberField (⊥ : ComplexSubfield) := ⟨⟩
  obtain ⟨c₁, b1⟩ : encodedChartWitness fun W => (3 * (W + (NumberField.discr (⊥ : ComplexSubfield)).natAbs)) ^ auxBound := by pb
  obtain ⟨c₂, b2⟩ : encodedChartWitness fun W => (3 * ((W + W ^ c₁ + 2) ^ c + W * W ^ c₁ + W)) ^ auxBound := by pb
  obtain ⟨c₃, first_index_card_le_two_pow_T⟩ : encodedChartWitness fun W => (W + W ^ c₁ + W ^ c₂ + 2) ^ c + W ^ c₁ * W ^ c₂ := by pb
  obtain ⟨c₄, hNormPowBound2⟩ : encodedChartWitness fun W => W ^ c₃ * (3 * W ^ c₃ + W) ^ c₃ := by pb
  refine ⟨2 * c₄, fun y hy y' hy' k η U U' t B β e e' ψ hOneLeITwo h1 hAlphaAddThreeLePow h2 gp ex down slotDegree hIgnore => ?_⟩
  specialize rank_and_reduction_of_inputs y hy y' hy' k η U U' t B β e e' ψ hOneLeITwo h1 hAlphaAddThreeLePow h2 gp ex down slotDegree hIgnore
  have x0 : ∀ W : ℕ, finrank ℚ k + η + B + 2 ≤ W → finrank ℚ k ≤ W ∧ B ≤ W ∧ 2 ≤ W ∧ η ≤ W := fun W w => by
    have := h1.1
    have : (0 : ℝ) ≤ B := B.cast_nonneg
    have : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
    exact ⟨Nat.cast_le.1 (show (_ : ℝ) ≤ _ by linarith), Nat.cast_le.1 (show (_ : ℝ) ≤ _ by linarith),
      Nat.cast_le.1 (show ((2 : ℕ) : ℝ) ≤ _ by push_cast; linarith), by linarith⟩
  have hTwoLeSum : (2 : ℝ) ≤ finrank ℚ k + η + B + 2 := le_add_of_nonneg_left (by have := h1.1; positivity)
  beta_reduce at rank_and_reduction_of_inputs ⊢
  generalize (finrank ℚ k + η + B + 2 : ℝ) = X at rank_and_reduction_of_inputs x0 hTwoLeSum
  have hUniformBound : ∀ (d : ℤ) (r W W' a : ℕ), X ≤ W → W ≤ W' → d.natAbs ≤ W' → r ≤ W' →
      (a : ℝ) ≤ (X + Real.log |(d : ℝ)| + Real.log r) ^ auxBound → a ≤ (3 * W') ^ auxBound := fun d r W W' a hWidthBound periodVector3 cube_apply_eq_zero hScaleLe4 h => by
    rw [← Int.cast_abs, ← Nat.cast_natAbs] at h
    rw [← Nat.cast_le (α := ℝ)] at periodVector3 cube_apply_eq_zero hScaleLe4 ⊢
    have := Real.log_le_self (Nat.cast_nonneg d.natAbs)
    have := Real.log_le_self (Nat.cast_nonneg r)
    exact h.trans ((pow_le_pow_left₀ (by positivity) (by push_cast; linarith) auxBound).trans_eq (Nat.cast_pow _ _).symm)
  have fx : ∀ {z} {V : RationalSubspace D.n} {σ u}, (∀ a ∈ V, IsKilledByAd D z a) → (S.C D).GaloisCompatibleData σ z z u → IsTrivialModOnSubspace V u := fun h m N p a v i =>
    t1 D _ _ _ _ m a (h _ v) N i p
  have pair : ∀ W r : ℕ, X ≤ W → r ≤ W → 0 < r → 3 ∣ r → ∃ q N, q.Coprime r ∧ N + q ≤ W ^ c₃ ∧ HasIntegralScaling ψ q N := fun W r hWidthBound periodVector3 hRPos hThreeDvdR => by
    obtain ⟨cube_apply_eq_zero, hScaleLe4, hScaleSpec, hInitialBound⟩ := x0 W hWidthBound
    obtain ⟨p, v, E₁, P, p1, p2, hStep16⟩ := rank_and_reduction_of_inputs ⊥ r (by simp) hRPos
    replace p2 := (hUniformBound _ r W _ (p + E₁) hWidthBound le_self_add le_add_self (periodVector3.trans le_self_add) (by exact_mod_cast p2)).trans (b1 W hScaleSpec)
    obtain ⟨K, _, hDegreeLe, hCoreBound⟩ := core y y' U U' t W β e e' ψ P ⟨⟨gp.map9.1, gp.map9.2.imp fun _ u => ⟨u.1.trans hScaleLe4, u.2⟩⟩, gp.fix_advice.1,
      fun i => (gp.fix_advice.2.1 i).trans (Int.ofNat_le.2 hScaleLe4), gp.fix_advice.2.2⟩ ex (down.imp fun _ u => ⟨u.1.trans hScaleLe4, u.2⟩) slotDegree
    have c1 := v.hp.1.coprime_iff_not_dvd.2 p1
    obtain ⟨x, 𝔱, δ, cartanForm_map_one, complement_mul_add, theta_structure_properties, -⟩ := hStep16 3 ⟨three_pos, dvd_rfl, (c1.coprime_dvd_right hThreeDvdR).symm⟩
    have hCorePowBound := (hCoreBound p E₁ x 𝔱 δ v.hp.1 cartanForm_map_one complement_mul_add theta_structure_properties).1.trans (Nat.pow_le_pow_left (show _ ≤ W + W ^ c₁ + 2 by omega) c)
    obtain ⟨p', v', E₂, P', hPrimeNotDvd, hPrimeBound, hPointLift⟩ := rank_and_reduction_of_inputs K (r * p) (hDegreeLe.trans n.le_succ) (Nat.mul_pos hRPos v.hp.1.pos)
    replace hPrimeBound := (hUniformBound _ _ W _ (p' + E₂) hWidthBound le_add_self (hCorePowBound.trans (le_self_add.trans le_self_add)) ((Nat.mul_le_mul periodVector3
      (le_self_add.trans p2)).trans (le_add_self.trans le_self_add)) (by exact_mod_cast hPrimeBound)).trans (b2 W hScaleSpec)
    have hProductCoprime := c1.mul_left (v'.hp.1.coprime_iff_not_dvd.2 hPrimeNotDvd).coprime_mul_right_right
    have ne : p ≠ p' := fun e => hPrimeNotDvd (e ▸ dvd_mul_left p r)
    have hInfLeast := isLeast_csInf (s := {N | HasIntegralScaling ψ (p * p') N}) (exists_transfer_level minLie gp.map9.1.1 ex.1 slotDegree _)
    generalize sInf {N | HasIntegralScaling ψ (p * p') N} = N at hInfLeast
    obtain ⟨M₀, m1, hModulusBound, hModulusCoprime, hMul⟩ := nondegeneratePairBound (hProductCoprime.coprime_dvd_right hThreeDvdR) (N ^ c)
    obtain ⟨x, 𝔱, δ, cartanForm_map_one, complement_mul_add, theta_structure_properties, -, hFinalSpec2, -⟩ := hStep16 M₀ ⟨m1, hModulusBound, hModulusCoprime.coprime_mul_right_right⟩
    obtain ⟨x', liftedIdeal, δ', -, hFirstBound17, hSecondBound17, hMulBound2, -, hTailSpec3⟩ := hPointLift M₀ ⟨m1, hModulusBound, hModulusCoprime.coprime_mul_left_right⟩
    replace complement_mul_add := complement_mul_add.le (E' := E₁ + E₂) le_self_add
    replace hFirstBound17 := hFirstBound17.le (E' := E₁ + E₂) le_add_self
    refine ⟨p * p', N, hProductCoprime, le_trans (Nat.add_le_add ?_ (Nat.mul_le_mul (le_self_add.trans p2) (le_self_add.trans hPrimeBound))) (first_index_card_le_two_pow_T W hScaleSpec), hInfLeast.1⟩
    obtain h | ⟨D₁, Γ, M, A, 𝒢, Y, d, R, g1, g2, hComp10, hComp11, hSizeBound9, hGLe4, hDoubleG, hDoubleBound, dyadic_theta_dependence2⟩ := (hCoreBound p _ x 𝔱 δ v.hp.1 cartanForm_map_one complement_mul_add
      (theta_structure_properties.imp fun _ u => ⟨u.1.trans le_self_add, u.2⟩)).2 p' x' liftedIdeal δ' N v'.hp.1 ne (hProductCoprime.coprime_dvd_right hThreeDvdR) hFirstBound17
        (hSecondBound17.imp fun _ u => ⟨u.1.trans le_add_self, u.2⟩) hMulBound2 hInfLeast
    · exact h.trans (Nat.pow_le_pow_left (by omega) c)
    have hCastPowLe : ∀ a i, a ≤ Y ^ i → i ≤ 2 * isoBound + 4 → (a : ℝ) ≤ Y ^ (2 * isoBound + 4) := fun a i u w => by
      exact_mod_cast u.trans (Nat.pow_le_pow_right (by omega) w)
    have sp : ∀ {x tVal δ}, DiagonalTorsion D y U t (E₁ + E₂) x tVal δ → tVal = 𝔱 ∨ tVal = liftedIdeal → ∃ k' : ComplexSubfield, FiniteDimensional ℚ k' ∧
        finrank ℚ k' ≤ Y ^ (isoBound + 1) ∧ ∀ k'' : ComplexSubfield, FiniteDimensional ℚ k'' → k' ≤ k'' → (finrank ℚ k'' : ℝ) ≤ Y ^ (2 * isoBound + 4) →
          IsAdmissibleField S M 𝒢 k'' (Y ^ (2 * isoBound + 4)) x := fun T o => by
      obtain ⟨N', n1, hRegSpec⟩ := T.reg.2.1
      obtain ⟨k₁, a1, a2, a3⟩ := iso _ _ N' T.reg.1 hRegSpec T.tor.1.1 (T.first_joint_of_inputs energyBounds)
      have hMulLeftLe := Nat.pow_le_pow_left (show N' + 2 ≤ Y by omega) isoBound
      obtain ⟨k', ack_iterate_bound, hGenSpec8, a7⟩ := exists_field_extension_good S f1 lv c2 m0 zilber_pink_of_orthogonal_to_both eq_zero_of_posDef_conj a1 a3 g1.2.2.1.1 g1.2.2.1.2.1 fun ρ m r => dyadic_theta_dependence2 _ ρ (fun _ _ => 0) r
        (o.elim (fun e => .inl fun g => e ▸ fx (operatorModel_of_mem_centralizer T.tor.2.1 T.tor.1.2.2) (m g))
          fun e => .inr (.inl fun g => e ▸ fx (operatorModel_of_mem_centralizer T.tor.2.1 T.tor.1.2.2) (m g)))
      exact ⟨k', ack_iterate_bound, hGenSpec8.trans (Nat.mul_le_mul_right Y (a2.trans hMulLeftLe)), fun k'' f l =>
        a7 k'' _ f l (by exact_mod_cast hCastPowLe _ _ hMulLeftLe (by omega))⟩
    obtain ⟨k₁, _, a1, a2⟩ := sp complement_mul_add (.inl rfl)
    obtain ⟨k₂, _, a3, hMulLeftLe⟩ := sp hFirstBound17 (.inr rfl)
    obtain ⟨ρ', m', r'⟩ := rep c2 m0 zilber_pink_of_orthogonal_to_both eq_zero_of_posDef_conj hAlphaAddThreeLePow
    obtain ⟨k₃, _, ack_iterate_bound, hGenSpec8⟩ := exists_field_extension_good S f1 lv c2 m0 zilber_pink_of_orthogonal_to_both eq_zero_of_posDef_conj hOneLeITwo h1 g1.2.2.1.1 g1.2.2.1.2.1 fun ρ m r => dyadic_theta_dependence2 _ ρ ρ' r (.inr (.inr ⟨r', fun g =>
      ⟨truncWittVars_of_not_dvd D _ _ _ _ U (m g) gp.map9.1.1, fx (fun a u => gp.fix_advice.1.2 a u.1 ((ad_mul_vec_antisymm _ _).trans (neg_eq_zero.2 u.2))) (m g),
        hIgnore _ _ _ (mem_fixing_subgroup_iff2.1 g.2) (m g) (m' g)⟩⟩))
    have a7 := hCastPowLe _ _ ((IntermediateField.finrank_sup_le (k₁ ⊔ k₂) k₃).trans ((Nat.mul_le_mul ((IntermediateField.finrank_sup_le
      k₁ k₂).trans (Nat.mul_le_mul a1 a3)) (ack_iterate_bound.trans (Nat.mul_le_mul_right Y (show _ ≤ Y by omega)))).trans_eq (by ring))) le_rfl
    have hYLePow := hCastPowLe Y 1 (pow_one Y).ge (by omega)
    have hMulBound := hMul M hComp11 g1.2.2.1.1 hComp10
    obtain ⟨f1, f2, hFactorialBound, hConstraint, hSpec, hWeight, ι, Y', hPowLe, hImageBound, hImageSpec⟩ := g1
    have := derive_indexed_scheme_bound D₁ _ Γ M A 𝒢 (k₁ ⊔ k₂ ⊔ k₃) x y x' p p' v v' _ Y d R ⟨f1, f2, hFactorialBound, hConstraint.trans hYLePow, hSpec.trans hYLePow, hWeight.trans hYLePow, ι, Y', hPowLe,
      hImageBound.trans hYLePow, hImageSpec⟩ g2 (a2 _ inferInstance (le_sup_left.trans le_sup_left) a7) (hGenSpec8 _ _ inferInstance le_sup_right
        (hInitialBound.trans (hCastPowLe W 1 (by rw [pow_one]; omega) (by omega))) a7) (hMulLeftLe _ inferInstance (le_sup_right.trans le_sup_left) a7) ne hComp10
      (by exact_mod_cast hCastPowLe (E₁ + E₂ + Y + p + p') 2 (by nlinarith) (by omega)) (forwardStep_mono hFinalSpec2 le_self_add hMulBound)
      (forwardStep_mono hTailSpec3 le_add_self hMulBound) hDoubleG hDoubleBound
    rw [← pow_mul] at this
    exact absurd (by exact_mod_cast this) hGLe4.not_ge
  obtain ⟨W, hWidthBound, periodVector3, cube_apply_eq_zero⟩ : ∃ W : ℕ, X ≤ W ∧ 3 ≤ W ∧ W ≤ X ^ 2 := by
    have := Nat.ceil_lt_add_one (zero_le_two.trans hTwoLeSum)
    have := Nat.le_ceil X
    exact ⟨⌈X⌉₊ + 1, by push_cast; linarith, Nat.succ_le_succ (Nat.cast_le.1 (hTwoLeSum.trans this :)), by push_cast; nlinarith⟩
  obtain ⟨q, N, cartanForm_map_one, complement_mul_add, theta_structure_properties, j, hFinalSpec2⟩ := pair W 3 hWidthBound periodVector3 three_pos dvd_rfl
  obtain ⟨q', N', hFirstBound17, hSecondBound17, hMulBound2, j', hTailSpec3⟩ := pair (3 * W ^ c₃ + W) (3 * q) (hWidthBound.trans (Nat.cast_le.2 le_add_self)) (by omega)
    (Nat.mul_pos three_pos (Nat.pos_of_ne_zero fun e => by simp [e] at cartanForm_map_one)) (dvd_mul_right _ _)
  obtain ⟨a, b, h⟩ := Nat.Coprime.cast (R := ℤ) (hFirstBound17.coprime_mul_left_right.pow j' j)
  refine ⟨N * N', ⟨Nat.mul_pos theta_structure_properties hMulBound2, 0, fun i l => ?_⟩, ?_⟩
  · convert ((hTailSpec3 i l).smul (a * N)).add ((hFinalSpec2 i l).smul (b * N')) using 1
    have := congrArg (Int.cast (R := ℂ)) h
    simp only [Matrix.smul_apply, smul_eq_mul, zsmul_eq_mul]
    push_cast at this ⊢
    linear_combination -(N * N' * ψ i l) * this
  · rw [pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ W.cast_nonneg cube_apply_eq_zero c₄)
    exact_mod_cast (Nat.mul_le_mul (le_self_add.trans complement_mul_add) (le_self_add.trans hSecondBound17)).trans (hNormPowBound2 W (by omega))

end PureShimura2.GeometricPointStabilizers.R
