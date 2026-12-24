/- Reading edition
Transports domain structure along a rational matrix intertwining two Lie data, showing
adjoints, operators, coordinates, growth functions, special points and congruence actions
are compatible, plus bounds for subgroups of controlled index.
-/

import P.SpecialPoints.B.BlockMatrixAndMonomialAlgebra
import P.PureShimura.A.AutomorphyFactorTransfer
import P.PureShimura.K.KillingFormIntegralityCongruence
import P.PureShimura.C.CongruenceIndexAndProjectiveAssembly

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaCoordinateBounds.IntegralityBounds
open PureShimura2 Matrix Complex PureShimura2.L PureShimura2.SubdataAndModularForms.A PureShimura2.ModularFunctionBounds.logDisc Function
open W (isIrreducibleDatum AdmissibleExtension domainComplexDimension reindexRat)
open SubdataAndModularForms (queryKey coefficientSpace GradingRep ModelDimensionFormula)
open EntrywiseAnalyticAt (domainActionMatrix ProjectiveThetaImageInvariance)
open EntrywiseAnalyticAt.P (base_point_mem_domain arithmeticAction_mem_of_terms)
variable {D D' : Datum2} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {x y : Vec2 D.n ℝ} {M N : ℕ} {γ : IntGL D.n} {g : IntGL D'.n}

theorem iff_ad_rational (hy : y ∈ D.X) : D.IsSpecialPoint y ↔ ∀ φ ψ : ℝ →ₗ[ℚ] ℚ, ad D.L ℚ (φ ∘ y) *ᵥ (ψ ∘ y) = 0 := by
  refine ⟨fun c φ ψ => (Submodule.mem_bot ℚ).1 (c.2.le (Submodule.subset_span
    ⟨_, mem_real_span_iff_rho_add_central.1 (admissible_minimal_subspace hy).2.2 φ, _, mem_real_span_iff_rho_add_central.1 (admissible_minimal_subspace hy).2.2 ψ, rfl⟩)), fun e => ?_⟩
  obtain ⟨U, u, k⟩ : ∃ U : RationalSubspace D.n, y ∈ project2 U ∧ ∀ a, (∀ φ : ℝ →ₗ[ℚ] ℚ, ad D.L ℚ a *ᵥ (φ ∘ y) = 0) → ∀ b ∈ U, ad D.L ℚ a *ᵥ b = 0 :=
    ⟨Submodule.span ℚ (Set.range fun φ : ℝ →ₗ[ℚ] ℚ => φ ∘ y), mem_real_span_iff_rho_add_central.2 fun φ => Submodule.subset_span ⟨φ, rfl⟩, fun a h _ m =>
      (Submodule.span_le (p := LinearMap.ker (ad D.L ℚ a).mulVecLin)).2 (Set.range_subset_iff.2 h) m⟩
  have z : ∀ a ∈ U, ∀ b ∈ U, ad D.L ℚ a *ᵥ b = 0 := fun a p => k a fun φ => by rw [ad_mul_vec_antisymm, k _ (e φ) a p, neg_zero]
  have l : D.partner y ≤ U := sInf_le ⟨fun a p b q => by rw [z a p b q]; exact zero_mem _, u⟩
  exact ⟨hy, Submodule.span_eq_bot.2 (by rintro _ ⟨a, p, b, q, rfl⟩; exact z a (l p) b (l q))⟩
section
variable (h : D.Hom D' α)
include h
theorem smooth_hypersurfaces_result (hy : y ∈ D.X) : realMatrix α *ᵥ y ∈ D'.X := h.2 y hy
theorem real_ad_intertwine (x) : ad D'.L ℝ (realMatrix α *ᵥ x) * realMatrix α = realMatrix α * ad D.L ℝ x :=
  (realSpan_le_iff (W := LinearMap.eqLocus ((mulLinearMap ℝ).flip (realMatrix α) ∘ₗ adLinear D'.L ℝ ∘ₗ (realMatrix α).mulVecLin) (mulLinearMap ℝ (realMatrix α) ∘ₗ adLinear D.L ℝ))).2
    (fun x _ => show ad D'.L ℝ (realMatrix α *ᵥ _) * realMatrix α = realMatrix α * ad D.L ℝ _ by rw [realMatrix_mulVec_cast, ad_rat_cast_real, ad_rat_cast_real, ← ratMatrixToReal_mul, ← ratMatrixToReal_mul, h.1]) mem_realSpan_top
theorem hStageLe (y) : D'.complexAdjoint (realMatrix α *ᵥ y) * (realMatrix α).map ofReal = (realMatrix α).map ofReal * D.complexAdjoint y := by
  rw [Datum2.complexAdjoint, Datum2.complexAdjoint, ad_complexify, ad_complexify, ← complexMatrix_mul, ← complexMatrix_mul, real_ad_intertwine h]
theorem hpPow (y) : D'.pm (realMatrix α *ᵥ y) * (realMatrix α).map ofReal = (realMatrix α).map ofReal * D.pm y :=
  intertwines_smul _ (intertwines_sub (intertwines_smul I (hStageLe h y)) (intertwines_sq (hStageLe h y)))
theorem hLabelBound (y) : D'.bracket2 (realMatrix α *ᵥ y) * (realMatrix α).map ofReal = (realMatrix α).map ofReal * D.bracket2 y := by
  rw [Datum2.bracket2, Datum2.bracket2, ← neg_smul, ← neg_smul]
  exact intertwines_smul _ (intertwines_add (intertwines_smul I (hStageLe h y)) (intertwines_sq (hStageLe h y)))
theorem hESq (Z) : D'.e2 ((realMatrix α).map ofReal *ᵥ Z) * (realMatrix α).map ofReal = (realMatrix α).map ofReal * D.e2 Z := by
  have c : ad D'.L ℂ ((realMatrix α).map ofReal *ᵥ Z) * (realMatrix α).map ofReal = (realMatrix α).map ofReal * ad D.L ℂ Z := by
    obtain ⟨u, v, rfl⟩ := exists_iterated_contraction Z
    rw [mulVec_add, mulVec_smul, ad_add, ad_add, ad_smul, ad_smul, ← complexify_mulVec2, ← complexify_mulVec2]
    exact intertwines_add (hStageLe h u) (intertwines_smul I (hStageLe h v))
  exact intertwines_add (intertwines_add intertwines_one2 c) (intertwines_smul _ (intertwines_sq c))
theorem hSelection (hy : y ∈ D.X) (hx : x ∈ D.X) : D'.co (realMatrix α *ᵥ y) (realMatrix α *ᵥ x) = (realMatrix α).map ofReal *ᵥ D.co y x := by
  have k := inv_intertwine2 (intertwines_add (mul_intertwine3 (hpPow h x) (hpPow h y)) (mul_intertwine3 (intertwines_sub intertwines_one2 (hpPow h x)) (intertwines_sub intertwines_one2 (hpPow h y))))
    (((bounded_frobenius_prime_holds D').1 _ (smooth_hypersurfaces_result h hy)).2 _ (smooth_hypersurfaces_result h hx)).2.2.1.isUnit (((bounded_frobenius_prime_holds D).1 _ hy).2 _ hx).2.2.1.isUnit
  rw [Datum2.co, Datum2.co, complexify_mulVec2, intertwines_mulVec (hpPow h x), intertwines_mulVec k, mulVec_smul]
theorem hGrowthPullback (b : D'.y₀ = realMatrix α *ᵥ D.y₀) {f : Vec2 D'.n ℝ → ℂ} (a : f ∈ D'.polynomialGrowthFunctions) : (fun y => f (realMatrix α *ᵥ y)) ∈ D.polynomialGrowthFunctions := by
  obtain ⟨⟨F, p, r⟩, C, c, t⟩ := a
  have e : ∀ x ∈ D.X, D'.co D'.y₀ (realMatrix α *ᵥ x) = (realMatrix α).map ofReal *ᵥ D.co D.y₀ x := fun x m => by rw [b]; exact hSelection h base_point_mem_domain m
  refine ⟨⟨fun ξ => F ((realMatrix α).map ofReal *ᵥ ξ), p.comp (LinearMap.toContinuousLinearMap ((realMatrix α).map ofReal).mulVecLin).differentiableOn
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, smooth_hypersurfaces_result h hx, e x hx⟩), fun x hx => (r _ (smooth_hypersurfaces_result h hx)).trans (congrArg F (e x hx))⟩,
    |C| * (1 + ‖LinearMap.toContinuousLinearMap (realMatrix α).mulVecLin‖) ^ c, c, fun y hy => (t _ (smooth_hypersurfaces_result h hy)).trans ?_⟩
  have t : ‖realMatrix α *ᵥ y‖ ≤ _ := (LinearMap.toContinuousLinearMap (realMatrix α).mulVecLin).le_opNorm y
  rw [mul_assoc, ← mul_pow]
  gcongr
  · exact le_abs_self C
  · nlinarith [norm_nonneg y, norm_nonneg (LinearMap.toContinuousLinearMap (realMatrix α).mulVecLin)]
theorem map6 (c : D.IsSpecialPoint y) : D'.IsSpecialPoint (realMatrix α *ᵥ y) := (iff_ad_rational (smooth_hypersurfaces_result h c.1)).2 fun φ ψ => by
  rw [functional_comp_realMatrix_mulVec, functional_comp_realMatrix_mulVec, intertwines_mulVec (h.1 _).symm, (iff_ad_rational c.1).1 c, mulVec_zero]
end
theorem height_mul2 {n : ℕ} (γ δ : IntGL n) : queryKey (γ * δ) = queryKey γ * queryKey δ := cast_integral_matrix_mul γ δ
theorem hOneLeZ2 {n : ℕ} : queryKey (1 : IntGL n) = 1 := cast_integral_matrix_one
theorem augmentedCoords {n : ℕ} (γ : IntGL n) : queryKey γ * queryKey γ⁻¹ = 1 ∧ queryKey γ⁻¹ * queryKey γ = 1 := cast_integral_matrix_inv_products γ
def AuxiliaryBounds {a b : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) : Subgroup (IntGL b × IntGL a) where
  carrier := {p | queryKey p.2 * α = α * queryKey p.1}
  mul_mem' {p q} h k := show queryKey (p.2 * q.2) * α = α * queryKey (p.1 * q.1) by rw [height_mul2, height_mul2]; exact mul_intertwine3 h k
  one_mem' := show queryKey 1 * α = α * queryKey 1 by rw [hOneLeZ2, hOneLeZ2, intertwines_one2]
  inv_mem' {p} h := show queryKey p.2⁻¹ * α = α * queryKey p.1⁻¹ by
    rw [← Matrix.mul_one (queryKey _ * α), ← (augmentedCoords p.1).1, ← Matrix.mul_assoc, Matrix.mul_assoc _ α, ← show queryKey p.2 * α = _ from h,
      ← Matrix.mul_assoc, (augmentedCoords _).2, Matrix.one_mul]
theorem real_cast_intertwines_of_rat (h : queryKey g * α = α * queryKey γ) : hgZero2 ℝ g * realMatrix α = realMatrix α * hgZero2 ℝ γ := by rw [← cast_intGL_eq, ← cast_intGL_eq, ← ratMatrixToReal_mul, ← ratMatrixToReal_mul, h]
theorem arithmetic_action_intertwines (h : queryKey g * α = α * queryKey γ) (y) : act2 g (realMatrix α *ᵥ y) = realMatrix α *ᵥ act2 γ y := intertwines_mulVec (real_cast_intertwines_of_rat h) y
theorem action_matrix_intertwines (h : queryKey g * α = α * queryKey γ) : domainActionMatrix D' g * (realMatrix α).map ofReal = (realMatrix α).map ofReal * domainActionMatrix D γ := by
  rw [domainActionMatrix_eq_map, domainActionMatrix_eq_map, ← complexMatrix_mul, ← complexMatrix_mul, real_cast_intertwines_of_rat h]
theorem la (m : γ ∈ D.level2 M) : IsAut2 D.L D.y₀ γ := (((canonical_heights_holds3 D M).1 γ).1 m).1
theorem sub_one_entry_dvd (m : γ ∈ D.level2 M) (i j) : ∃ k : ℤ, (queryKey γ - 1) i j = M * k := by
  obtain ⟨k, e⟩ := (((canonical_heights_holds3 D M).1 γ).1 m).2 i j
  exact ⟨k, by rw [show (queryKey γ - 1) i j = ((γ.1 - 1) i j : ℤ) by simp [queryKey, one_apply], e]; push_cast; rfl⟩
theorem roundedWeight_le_scaled (d : M ∣ N) : D.level2 N ≤ D.level2 M :=
  Subgroup.closure_mono fun _ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
theorem grading_rep_of_bounded_index {Γ : Subgroup (IntGL D.n)} {Y : ℕ} (l : Γ ≤ D.level2 N) (a : Γ.relIndex (D.level2 N) ≠ 0 ∧ Γ.relIndex (D.level2 N) ≤ Y)
    (p : 0 < N) (d : 3 ∣ N) : GradingRep D Γ (Y * N ^ D.n ^ 2) :=
  have t := ModularFunctionBounds.GradedRelations.grading_rep (D := D) p d
  ⟨l.trans t.1, by
    rw [← Subgroup.relIndex_mul_relIndex Γ _ _ l t.1]
    exact ⟨mul_pos (Nat.pos_of_ne_zero a.1) t.2.1, Nat.mul_le_mul a.2 t.2.2⟩⟩
theorem zeroInitialVariables {ψ : Matrix (Fin D.n) (Fin D'.n) ℚ} {d d' : ℕ} (i : ψ * α = 1) (a : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α)
    (hd : ∀ i j, (d : ℚ) * ψ i j ∈ (⊥ : Subring ℚ)) (hd' : ∀ i j, (d' : ℚ) * α i j ∈ (⊥ : Subring ℚ))
    (b : ∀ (g : IntGL D'.n) A, IsAut2 D'.L D'.y₀ g → queryKey g * α = α * A → A * ψ = ψ * queryKey g → ∀ x ∈ D.X, realMatrix A *ᵥ x ∈ D.X)
    (m : g ∈ D'.level2 (N * (d * d'))) (c : queryKey g * (α * ψ) = α * ψ * queryKey g) :
    ∃ γ ∈ D.level2 N, queryKey g * α = α * queryKey γ ∧ queryKey γ * ψ = ψ * queryKey g := by
  have n : ∀ A B : SquareMatrix D.n ℚ, α * A = α * B → A = B := fun A B k => by
    rw [← one_mul A, ← i, Matrix.mul_assoc, k, ← Matrix.mul_assoc, i, one_mul]
  have k : ∀ g ∈ D'.level2 (N * (d * d')), queryKey g * (α * ψ) = α * ψ * queryKey g → ∃ A, (queryKey g * α = α * A ∧ A * ψ = ψ * queryKey g) ∧
      D.Hom D A ∧ ∀ i j, ∃ m : ℤ, (A - 1) i j = N * m := fun g m c => by
    have w : queryKey g * α = α * (ψ * (queryKey g * α)) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← c, Matrix.mul_assoc, Matrix.mul_assoc, i, Matrix.mul_one]
    have w' : ψ * (queryKey g * α) * ψ = ψ * queryKey g := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, c, Matrix.mul_assoc, ← Matrix.mul_assoc, i, Matrix.one_mul]
    refine ⟨_, ⟨w, w'⟩, ⟨fun x => n _ _ ?_, b g _ (la m) w w'⟩, ?_⟩
    · rw [← mul_intertwine3 w (a x).symm, ← mul_intertwine3 (a _).symm w, ← intertwines_mulVec w]
      exact congrArg (· * α) (cast_matrix_intertwines_ad (la m) _)
    rw [show ψ * (queryKey g * α) - 1 = ψ * ((queryKey g - 1) * α) by rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, i]]
    exact product_entries_divisible hd hd' (sub_one_entry_dvd m)
  obtain ⟨A, p1, p2, hImageEq⟩ := k g m c
  obtain ⟨A', r1, r2, hInvImageEq⟩ := k g⁻¹ (inv_mem m) ((AuxiliaryBounds (α * ψ)).inv_mem (x := (g, g)) c)
  obtain ⟨γ, u, rfl⟩ := exists_congruence_lift_of_rational (n _ _ (by rw [← mul_intertwine3 p1.1 r1.1, (augmentedCoords g).1, intertwines_one2])) p2 r2 hImageEq hInvImageEq
  exact ⟨γ, u, p1⟩
theorem hLower8 {R : Type} [Field R] {π : Matrix (Fin D.n) (Fin D'.n) R} {ι : Matrix (Fin D'.n) (Fin D.n) R}
    (h : ∀ x, ad D'.L R x * ι = ι * ad D.L R (π *ᵥ x)) (v) : ad D'.L R (ι *ᵥ v) = ι * (ad D.L R v * π) :=
  mulVec_injective (funext fun x => by
    rw [ad_mul_vec_antisymm, intertwines_mulVec (h x), ad_mul_vec_antisymm, mulVec_neg, neg_neg, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc])
variable (D) in
def CorrespondenceActsOnThetaBases (Γ : Subgroup (IntGL D.n)) (k : ℕ) : Submodule ℂ (Vec2 D.n ℝ → ℂ) where
  carrier := {f | f ∈ D.polynomialGrowthFunctions ∧ ∀ γ ∈ Γ, ∀ y ∈ D.X, f (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ k * f y}
  add_mem' a b := ⟨(EntrywiseAnalyticAt.P.relMatrix D).add_mem a.1 b.1, fun γ m y t => by rw [Pi.add_apply, Pi.add_apply, a.2 γ m y t, b.2 γ m y t, mul_add]⟩
  zero_mem' := ⟨(EntrywiseAnalyticAt.P.relMatrix D).zero_mem, fun _ _ _ _ => (mul_zero _).symm⟩
  smul_mem' c _ a := ⟨(EntrywiseAnalyticAt.P.relMatrix D).smul_mem a.1 c, fun γ m y t => by rw [Pi.smul_apply, Pi.smul_apply, a.2 γ m y t, mul_smul_comm]⟩
theorem swapLabel {Γ k f} : coefficientSpace D Γ 1 k f ↔ f ∈ CorrespondenceActsOnThetaBases D Γ k := ModularFunctionBounds.GradedRelations.mem_coefficientSpace_iff2

end PureShimuraBounds2.ThetaCoordinateBounds.IntegralityBounds
