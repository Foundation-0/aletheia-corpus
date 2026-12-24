/- Reading edition
Develops congruence membership facts for level-three and approximately closed elements at
auxiliary primes, and combines uniform power bounds and coset classifications to assemble
the main uniform statement.
-/

import P.PureShimura.A.AdelicUnitGroupMembership
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.S.SmallElementAndPigeonholeSteps
import P.PureShimura.U.UltrametricNearIdentityAutomorphisms
import P.PureShimura.G.GaloisTorusReductionAssembly
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.B
open Matrix Datum2 K
open IsNilpotent (exp exp_eq_sum exp_add_of_commute exp_zero)
open L (harm)
open Lie (isAutomorphismMatrix)
open Transfer4 (logT queryKey)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex)
open E.Estimates31 (adCentralizer mem_centralizer_iff3)
variable {D : Datum2} {p d M N : ℕ} {α : SquareMatrix D.n ℚ} {a b k τ τ' : SquareMatrix D.n (HasBoundedProjectiveCoords p)} {q q' : PrimesAwayFromP p} {r : ℝ}
def CoprimePowerFactorizationBound : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 2)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D _ p _} _ _ => hasCoprimePPowerFactorization D p
theorem exists_uniform_power_and_coset_bound (coordStepRel_spec : EffectiveTorusFromUnipotents) (hkLe3 : EffectiveAutomorphismFiniteIndex) {C : D.ThetaFamilyData} (g : DominatesLogIterates D C) : PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.Y.Condition D).conj2 ((PureShimuraBounds2.Y.Condition C).conj2 (PureShimuraBounds2.Y.Condition g))) (PureShimuraBounds2.Y.affineLineGrading 4) PureShimuraBounds2.Y.Condition fun N => 0 < N ∧ ∀ (p : ℕ) (q : PrimesAwayFromP p),
    (∀ a, isAutomorphismMatrix D.L a → a ^ N ∈ localPreimage D q) ∧ ∃ cl : SquareMatrix D.n (HasBoundedProjectiveCoords p) → Fin N, ∀ a b, isAutomorphismMatrix D.L a → isAutomorphismMatrix D.L b → cl a = cl b → a * b⁻¹ ∈ localPreimage D q := by
  obtain ⟨σ, ⟨P, hP⟩, -, e, -⟩ := g.model_bound_of_growth_and_coordinates
  rw [← hP] at e
  obtain ⟨N, hPos13, h1, cl, h2⟩ := hkLe3 _ _ _ σ
  refine ⟨N, hPos13, fun p q => ?_⟩
  obtain ⟨χ, hχ⟩ := ratIndicator (D := D) q
  obtain ⟨f, hf⟩ : ∃ f : SquareMatrix D.n (HasBoundedProjectiveCoords p) →+* SquareMatrix D.n ℂ, ∀ a, P.1 * f a = χ.mapMatrix a * P.1 :=
    ⟨(powAct P.inv_mul P.mul_inv).comp χ.mapMatrix, fun a => (congrArg _ (mul_assoc _ _ _)).trans (P.mul_inv_cancel_left _)⟩
  have a1 : ∀ a, isAutomorphismMatrix D.L a → isAutomorphismMatrix g.H₀.L (f a) := fun a h => ⟨h.1.map f, fun x => P.isUnit.mul_left_cancel (by
    rw [← mul_assoc, hf, mul_assoc, e, ← mul_assoc, ← mul_assoc, e, mulVec_mulVec, hf, mul_assoc _ P.1, hf, ← mulVec_mulVec,
      ← mul_assoc]
    exact congrArg (· * _) (isHom_intMatrixToReal χ h.2 _))⟩
  have a2 : ∀ a, f a ∈ FiniteGrowthAlgebra.G g.H₀ ⊤ ⊤ → a ∈ localPreimage D q := fun a h => let ⟨_, m, k⟩ := intertwine_unipotent_of_section P.mul_inv e (group_le_U_of_std coordStepRel_spec σ h)
    hχ a (Set.mem_of_eq_of_mem (P.isUnit.mul_right_cancel ((hf a).symm.trans k)) m)
  refine ⟨fun a h => a2 _ (by rw [map_pow]; exact (h1 _ (a1 a h)).1), fun a => cl (f a), fun a b h h' k => a2 _ ?_⟩
  rw [map_mul, ← inv_eq_right_inv (show f b * f b⁻¹ = 1 by
    rw [← map_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 h'.1), map_one])]
  exact h2 _ _ (a1 a h) (a1 b h') k
variable [Fact p.Prime]
theorem frame_conj_mem_group_of_mem_U (hkLe3 : EffectiveAutomorphismFiniteIndex) {C : D.ThetaFamilyData} (e : Environment D C p) (h : ratMatrixToComplex α ∈ U D.L ℂ) {c : normProduct.GaussianRayAgreement e.w C e.s M} {x y E} (on : c.On2 x y E) :
    ∃ g ∈ FiniteGrowthAlgebra.G e.H ⊤ (⊤ : Subring ℂ), E * ratMatrixToComplex α = g * E := by
  have g2 : U e.s.L ℂ ≤ FiniteGrowthAlgebra.G e.H ⊤ ⊤ := e.hH.2.1 ▸ U_le_group_of_std hkLe3 e.hH.1
  obtain ⟨f1, f2, -⟩ := (c.fr x y E on).2.1
  obtain ⟨S, s1, -⟩ := exists_rightInverse_intertwining (L.killing_det_ne_zero D.mem) (e.hH.2.1 ▸ e.hH.1.killingMatrix2) f1 f2
  exact (intertwine_unipotent_of_section s1 f2 h).imp fun _ v => ⟨g2 v.1, v.2⟩
variable (h3 : 3 < p)
include h3
omit h3 in
theorem frobenius_relation_level_three : FrobeniusPowerCongruenceLift := fun D C _ _ => ⟨3, three_pos, fun p _ e _ h3 f => by
  induction f with
  | zero =>
    intro y y' u h
    obtain ⟨γ, g, -, k⟩ := (C.one y (C.wf _ _ _ _ h).1 y' u).1 h
    exact ⟨_, levelSet_three_of_mem_closure h3 (mem_closure_of_mem_level3 g), fun M m _ => congruentMod_of_sameValueAt fact_prime (k M m)⟩
  | succ f ih =>
    intro y y' u h
    obtain ⟨y₁, v, m, -⟩ := exists_frobenius_conjugate_point e (C.wf _ _ _ _ h).1
    obtain ⟨v', m', k⟩ := C.inv _ _ _ _ m
    have t := C.mul _ _ _ _ _ _ _ m' h
    rw [show e.v.σ.symm.trans (e.v.σ ^ (f + 1)) = e.v.σ ^ f from mul_inv_eq_of_eq_mul (pow_succ _ _)] at t
    obtain ⟨a, a1, a2⟩ := ih _ _ _ t
    obtain ⟨b, hScaledLe, hTagCapacity⟩ := exists_congruence_lift2 h3 e m
    refine ⟨a * b, levelSet_mul_mem a1 hScaledLe, fun M m c => congruentMod_iff_entry_bounds.2 fun q => densityProperty.trans ?_ ((congruentMod_iff_entry_bounds.1 (a2 M m c) q).computable_nat_mul
      (congruentMod_iff_entry_bounds.1 (hTagCapacity M m c) q) (norm_nonneg _) (int_matrix_entries_norm_le_one _) (entry_bound_one_of_mem_levelSet hScaledLe))⟩
    have := (congruentMod_iff_entry_bounds.1 (congruentMod_of_sameValueAt fact_prime (L.sameValueAt_mul (u M) (k M m))) q).symm
    rwa [mul_one, ← mul_assoc, castIntMatrix_mul, adelic_map_mul] at this⟩
variable (hAlgebra2 : FiniteGrowthAlgebra.JordanSl2Decomposition) (coordStepRel_spec : EffectiveTorusFromUnipotents)
include hAlgebra2 coordStepRel_spec
theorem mem_integral_of_close_to_one (h : a ∈ LinearGroup D p) {j : ℕ} (l : 1 < j * (q.1.1 - 1)) (e : densityProperty q (‖(q.1.1 : ℚ_[q.1.1])‖ ^ j) (a - 1)) : a ∈ localPreimage D q := by
  have n1 := Padic.norm_p_lt_one (p := q.1.1)
  refine mem_U_of_close_to_identity hAlgebra2 coordStepRel_spec (L.killing_det_ne_zero D.mem) (isAutomorphism_map (ψ q) (isAutomorphism_of_mem_generators h3 h)) (pow_nonneg (pos_self_pairing q q.1.2.pos).le j) (fun s t => ?_) fun i j => ?_
  · rw [← Nat.cast_succ, ← map_natCast (algebraMap ℚ_[q.1.1] (PadicAlgCl q.1.1)), norm_algebraMap', ← pow_mul]
    by_cases c : q.1.1 = s + 1
    · obtain rfl := Nat.sub_eq_of_eq_add c
      exact (pow_lt_self_of_lt_one₀ (pos_self_pairing q q.1.2.pos) n1 l).trans_eq (congrArg (fun m : ℕ => ‖(m : ℚ_[q.1.1])‖) c)
    · exact (pow_lt_one₀ (norm_nonneg _) n1 (mul_ne_zero (left_ne_zero_of_mul l.ne_bot)
        (Nat.succ_ne_succ_iff.1 t.ne_one))).trans_eq (hNormLeR t ⟨q.1, c⟩).symm
  · rw [← map_one (ψ q).mapMatrix]
    exact ((congrArg norm (map_sub (algebraMap ℚ_[q.1.1] _) _ _).symm).trans (norm_algebraMap' _ _)).trans_le (e i j)
theorem mem_integral_at_three_of_level_three (h : k ∈ levelCongruenceSet D p 3) : k ∈ localPreimage D ⟨⟨3, Nat.prime_three⟩, h3.ne⟩ :=
  mem_integral_of_close_to_one h3 hAlgebra2 coordStepRel_spec h.1 (j := 1) one_lt_two (by rw [pow_one]; exact congruentMod_iff_entry_bounds.1 h.2.1 _)
theorem mem_integral_of_approxClosure (h : k ∈ approxClosure D p) : k ∈ localPreimage D q := by
  obtain ⟨γ, g, e⟩ := h _ (pow_pos q.1.2.pos 2) (wittAdditionPullback fact_prime q 2)
  have := mul_mem (mem_localPreimage_iff.2 (mem_localPreimage_iff.1 (mem_integral_at_three_of_level_three h3 hAlgebra2 coordStepRel_spec (levelSet_three_of_mem_closure h3 (mem_closure_of_mem_level3 g))))) (mem_integral_of_close_to_one h3 hAlgebra2 coordStepRel_spec (q := q) (j := 2)
    (gen_mul_mem (mem_gen_of_admissible (admissible_inv (height_of_mem_congruence g))) (mem_gen_of_mem_closure h)) (by have := q.1.2.two_le; omega) (by
      rw [← padic_inv_mul_of_admissible (height_of_mem_congruence g), ← mul_sub, ← norm_pow, ← Nat.cast_pow, castGL_inv, ← one_mul ‖_‖]
      exact (entry_bound_one_castInt _).mul (congruentMod_iff_entry_bounds.1 e q).symm one_pos.le (norm_nonneg _)))
  rwa [← mul_assoc, padic_mul_inv_of_admissible (height_of_mem_congruence g), one_mul] at this
theorem mem_integral_of_level_three (h : k ∈ levelCongruenceSet D p 3) : k ∈ localPreimage D q := by
  have := mem_integral_at_three_of_level_three h3 hAlgebra2 coordStepRel_spec h
  obtain ⟨_, α, k, -, rfl, h2⟩ := h.1
  exact mul_mem (mem_localPreimage_iff.2 (mem_localPreimage_iff.1 (mem_of_mul_mem_right (mem_integral_of_approxClosure h3 hAlgebra2 coordStepRel_spec h2) this))) (mem_integral_of_approxClosure h3 hAlgebra2 coordStepRel_spec h2)
theorem mem_image_iff_aux_and_integral (hkLe3 : EffectiveAutomorphismFiniteIndex) (hModelBound7 : E.SourceSlot D) {C : D.ThetaFamilyData} (e : Environment D C p) (q : PrimesAwayFromP p) : a ∈ e.hImageMem4 ↔ a ∈ LinearGroup D p ∧ a ∈ localPreimage D q := by
  have hk : (killingMatrix2 e.s.L ℚ).det ≠ 0 := e.hH.2.1 ▸ e.hH.1.killingMatrix2
  have g1 : FiniteGrowthAlgebra.G e.H ⊤ ⊤ ≤ U e.s.L ℂ := e.hH.2.1 ▸ group_le_U_of_std coordStepRel_spec e.hH.1
  constructor
  · rintro ⟨d, α, k, k1_2, a1, rfl, h⟩
    refine ⟨gen_mul_mem (mem_gen_of_admissible a1) k1_2.1, mul_mem (mem_localPreimage_iff.2 ?_) (mem_integral_of_level_three h3 hAlgebra2 coordStepRel_spec k1_2)⟩
    obtain ⟨_, _, -, ⟨i, ch, -⟩, -⟩ := e.exists_iterated_contraction.hLiftCongr.2
    obtain ⟨c, m, x, E, on⟩ := e.approxData.cover 1 _ (Nat.coprime_one_left p) ⟨i, ch⟩
    obtain ⟨g, m', eg⟩ := h c m x _ E on
    obtain ⟨f1, f2, hFrameCondition, -⟩ := (c.fr x _ E on).2.1
    obtain ⟨S, s1, s2, hAdConjugation⟩ := exists_rightInverse_intertwining (L.killing_det_ne_zero D.mem) hk f1 f2
    have hAdIntertwine : ∀ x, S * ad e.s.L ℂ x = ad D.L ℂ (S *ᵥ x) * S := fun x => by rw [hAdConjugation, Matrix.mul_assoc, s1, Matrix.mul_one]
    obtain ⟨v, v1, v2⟩ := intertwine_unipotent (W := S) (fun x ⟨k, z⟩ => ⟨⟨k + 1, by
      rw [pow_succ, congrArg (_ * ·) (hAdConjugation x), ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← intertwine_pow2 (hAdIntertwine x), z, Matrix.mul_zero,
        Matrix.zero_mul, Matrix.zero_mul]⟩, hAdIntertwine x⟩) (g1 m')
    have c1 : S * E ∈ adCentralizer D.L ℂ := mem_centralizer_iff3.2 fun x => by rw [Matrix.mul_assoc, f2, ← Matrix.mul_assoc, ← s2, Matrix.mul_assoc]
    have z : E * (1 - S * E) = 0 := by rw [Matrix.mul_sub, ← Matrix.mul_assoc, s1, Matrix.one_mul, Matrix.mul_one, sub_self]
    exact mem_U_of_idempotent hModelBound7 (projMat := 1 - S * E) (fun x => (hFrameCondition _).1 (by rw [mulVec_mulVec, z, zero_mulVec])) ⟨sub_mem (one_mem _) c1, by
      rw [sub_mul, one_mul, Matrix.mul_assoc, z, Matrix.mul_zero, sub_zero], v, v1, by
      rw [sub_sub_cancel, commute_unipotent_of_mem c1 v1, Matrix.mul_assoc, eg, ← Matrix.mul_assoc, v2, Matrix.mul_assoc]⟩
  · rintro ⟨⟨d, α, k, a1, rfl, k1_2⟩, h⟩
    exact ⟨d, α, k, levelSet_three_of_mem_closure h3 k1_2, a1, rfl, fun _ _ _ _ _ => frame_conj_mem_group_of_mem_U hkLe3 e (mem_localPreimage_iff.1 (mem_of_mul_mem_right (mem_integral_of_approxClosure h3 hAlgebra2 coordStepRel_spec k1_2) h))⟩
omit h3
theorem padic_image_mem_of_hom_degree (hkLe3 : EffectiveAutomorphismFiniteIndex) : forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 7)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D _ p _} e _ => ∀ d α, IsBoundedIsogeny D D d α → auxWidth p α ∈ levelCongruenceSet D p 3 → ∀ c ∈ e.𝒜 3, ∀ x y E, c.On2 x y E →
    ∃ g ∈ FiniteGrowthAlgebra.G e.H ⊤ (⊤ : Subring ℂ), E * ratMatrixToComplex α = g * E := fun _ _ _ _ =>
  ⟨3, three_pos, fun _ _ e _ h3 _ _ _ m _ _ _ _ _ => frame_conj_mem_group_of_mem_U hkLe3 e (mem_localPreimage_iff.1 (mem_integral_at_three_of_level_three h3 hAlgebra2 coordStepRel_spec m))⟩
theorem uniform_bound_of_power_cosets (hkLe3 : EffectiveAutomorphismFiniteIndex) (model_bound_of_growth_and_coordinates : PeriodCoordinatesSatisfyDomain) : AuxiliaryGeneratorsAreAutomorphisms := fun D _ g s => by
  obtain ⟨N, hPos13, h⟩ := exists_uniform_power_and_coset_bound coordStepRel_spec hkLe3 g
  refine ⟨N * 3, by positivity, fun p _ e _ l => ?_⟩
  have h3 : 3 < p := by omega
  have k := fun q a => mem_image_iff_aux_and_integral (a := a) h3 hAlgebra2 coordStepRel_spec hkLe3 (model_bound_of_growth_and_coordinates D _ s g.hundred_le_lam).1 e q
  exact ⟨fun a m q => ((k q a).1 m).2, fun a m => ⟨isAutomorphism_of_mem_generators h3 m, (k (exists_uniform_period_probe p).some _).2 ⟨pow_mem7 m _, by
    rw [pow_mul]; exact pow_mem ((h p _).1 a (isAutomorphism_of_mem_generators h3 m)) 3⟩⟩⟩
theorem final_statement_of_components2 (hkLe3 : EffectiveAutomorphismFiniteIndex) (model_bound_of_growth_and_coordinates : PeriodCoordinatesSatisfyDomain) (approximate_nilpotent_ad_exp : E.ArithmeticElementsLiftToSiegel) (torus_scaling_assembly : CoprimePowerFactorizationBound) : GroupStructureAndHeckeTori := fun D C g s => by
  obtain ⟨c, c0, hc⟩ := coordStepRel_spec _ D.L (L.killing_det_ne_zero D.mem)
  obtain ⟨c', -, torus_scaling_assembly⟩ := torus_scaling_assembly D C g s
  have hModelBound7 := (model_bound_of_growth_and_coordinates D _ s g.hundred_le_lam).1
  refine ⟨(c' + 3) * c, by positivity, fun p _ e eg l => ?_⟩
  replace l := (Nat.le_mul_of_pos_right _ c0).trans_lt l
  have h3 : 3 < p := by omega
  have gi := fun q a => mem_image_iff_aux_and_integral (a := a) h3 hAlgebra2 coordStepRel_spec hkLe3 hModelBound7 e q
  obtain ⟨q⟩ := exists_uniform_period_probe p
  refine ⟨?_, fun a m => ((gi q a).1 m).1, fun a m => ⟨?_, ?_⟩, fun _ _ _ => exists_congruence_lift2 h3 e, fun q h z => ?_⟩
  · rintro _ ((rfl | rfl) | ⟨M, rfl⟩)
    · exact ⟨mem_gen_of_mem_closure one_mem6, fun a m => ⟨(isAutomorphism_of_mem_generators h3 m).1, (gen_mul_inv_and_inv_mem h3 m).2, fun _ => gen_mul_mem m⟩⟩
    · simp only [gi q]
      exact ⟨⟨mem_gen_of_mem_closure one_mem6, one_mem _⟩, fun a m => ⟨(isAutomorphism_of_mem_generators h3 m.1).1, ⟨(gen_mul_inv_and_inv_mem h3 m.1).2, mem_of_mul_mem_right m.2 (by
        rw [gen_inv_mul h3 m.1]; exact one_mem _)⟩, fun _ m' => ⟨gen_mul_mem m.1 m'.1, mul_mem m.2 m'.2⟩⟩⟩
    · exact ⟨one_mem_levelSet, fun a m => ⟨(isAutomorphism_of_mem_generators h3 m.1).1, levelSet_inv_mem h3 m, fun _ => levelSet_mul_mem m⟩⟩
  · have u := (isAutomorphism_of_mem_generators h3 m).1
    obtain ⟨d, α, k, a1, rfl, k1_2⟩ := m
    refine ⟨d, a1.1, u, (congr_smul_zero_iff a1.1).2 fun q => ?_, (congr_smul_zero_iff a1.1).2 fun q => ?_⟩
    · simpa only [mul_one] using (entry_bound_of_admissible a1).mul (entry_bound_one_of_mem_closure k1_2) (by positivity) one_pos.le
    · rw [Matrix.mul_inv_rev, padic_inv_eq_of_admissible a1]
      simpa only [one_mul] using (congruent_one_zero_iff.1 (levelSet_three_of_mem_closure h3 k1_2).2.2 q).mul (entry_bound_of_admissible (admissible_inv a1)) one_pos.le (by positivity)
  · obtain ⟨d, α, a1, a2, a3⟩ := binaryEquiv h3 (torus_scaling_assembly p e eg (by omega)) m
    exact ⟨d, _, a1, admissible_inv a2, by rwa [inv_eq_left_inv (padic_mul_inv_of_admissible a2)]⟩
  · obtain ⟨u, u1, huApprox⟩ := hc _ h ((q.1.1 : ℚ_[q.1.1]) ^ (c' + 3)) (pow_ne_zero _ (Nat.cast_ne_zero.2 q.1.2.ne_zero)) z
    obtain ⟨τ, t1, rfl, t2⟩ := exists_generator_lift h3 approximate_nilpotent_ad_exp hModelBound7 u1
    exact ⟨τ, (gi q τ).2 ⟨t1, unipotent_map (algebraMap _ _) u1⟩, t2, fun x i k => by
      rw [huApprox x i k, ← _root_.zpow_natCast, ← _root_.zpow_mul, Nat.cast_mul, mul_assoc]⟩
end PureShimura2.LatticeModel.B
