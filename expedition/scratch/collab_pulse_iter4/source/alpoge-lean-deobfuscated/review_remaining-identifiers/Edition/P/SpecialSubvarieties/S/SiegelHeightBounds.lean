/- Reading edition
Defines a height on Siegel period matrices and bounds entries, Hodge metric diagonals and
integral actions by it, then derives summable decay and discriminant estimates for
Gaussian filtration data.
-/

import P.SpecialSubvarieties.H.HermitianDomainTransferConditions
import P.AdditionalResults.A.AbstractPoincareSeriesBounds
import P.SpecialSubvarieties.S.SiegelPoincareSeriesModularForms
import P.SpecialSubvarieties.S.SlashOperatorGrowthBounds
import P.SpecialSubvarieties.D.DatumActionBasics
set_option autoImplicit false
namespace HermitianTransfer.SiegelHeightBounds
open Matrix Complex Set Filter Siegel4 Siegel4.Uniformity2 Siegel4.HasPermutationExpansion Siegel4.uniformThetaSelfBound Siegel4.GaloisEquivThetaRatios
open Siegel2 (CoordinateFamily MatrixFamily SubFamily Lie SymplecticIndex act2 domain2 siegelProof hcLe2 extendModuli toR intToRat)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → CoordinateFamily g → CoordinateFamily g} {j : G → CoordinateFamily g → ℂ} {ν : CoordinateFamily g → ℝ} {τ : CoordinateFamily g}

theorem one_le_encoding (τ : CoordinateFamily g) : 1 ≤ growthWeight τ := le_add_of_nonneg_right (trace_transpose_mul_self_nonneg _)
theorem abs_entry_le_height2 (τ : CoordinateFamily g) (p q : SymplecticIndex g) : |hcLe2 τ p q| ≤ growthWeight τ := by
  have := Finset.single_le_sum (f := fun x : SymplecticIndex g × SymplecticIndex g => hcLe2 τ x.1 x.2 ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ (p, q))
  rw [growthWeight, trace_transpose_mul_self_eq_sum, ← sq_abs] at *
  nlinarith [sq_nonneg (|hcLe2 τ p q| - 1), abs_nonneg (hcLe2 τ p q)]
theorem hodgeMetric_diag_le_height (h : τ ∈ siegelProof g) (p : SymplecticIndex g) : extendModuli τ p p ≤ growthWeight τ ∧ (extendModuli τ)⁻¹ p p ≤ growthWeight τ := by
  have e : (extendModuli τ)⁻¹ = -(hcLe2 τ * J (Fin g) ℝ) := Matrix.inv_eq_right_inv (by
    rw [extendModuli, neg_mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (hcLe2 _), ((Siegel2.complex_structure_properties g).1 _ h).1, neg_one_mul, mul_neg,
      J_squared, neg_neg])
  have b := fun p q => abs_le'.1 (abs_entry_le_height2 τ p q)
  rw [e, extendModuli]
  rcases p with p | p
  · simpa [Matrix.mul_apply, J, one_apply] using And.intro (b (.inr p) (.inl p)).1 (b (.inl p) (.inr p)).2
  · simpa [Matrix.mul_apply, J, one_apply] using And.intro (b (.inl p) (.inr p)).2 (b (.inr p) (.inl p)).1
theorem abs_entry_le (δ : SubFamily g) (h : τ ∈ siegelProof g) (p q : SymplecticIndex g) : |(δ.1 p q : ℝ)| ≤ 2 * (growthWeight τ * growthWeight (act2 δ.1 τ)) := by
  have m := commonModelFieldGenerator.arithmeticAction_mem_of_terms δ h
  have b := abs_le_inv_diag_add ((Siegel2.complex_structure_properties g).1 _ m).2.2.1 (toR (intToRat δ.1) *ᵥ Pi.single q 1) p
  rw [(surjective_and_quadratic_invariant δ).2 τ h, single_dotProduct, one_mul, mulVec_single_one (extendModuli τ), col_apply,
    show (toR (intToRat δ.1) *ᵥ Pi.single q 1) p = δ.1 p q by simp [toR, intToRat]] at b
  nlinarith [(hodgeMetric_diag_le_height h q).1, (hodgeMetric_diag_le_height m p).2, one_le_encoding τ, one_le_encoding (act2 δ.1 τ)]
theorem norm_entry_le (h : τ ∈ siegelProof g) (p q : Fin g) : ‖τ p q‖ ≤ (2 * g + 2) * growthWeight τ ^ 2 := by
  have hY := h.2
  have d : ∀ i, τ.map im i i ≤ growthWeight τ := fun i => by
    have b := (hY.inv.posSemidef.conjTranspose_mul_mul_same (τ.map re)).diag_nonneg (i := i)
    rw [show (τ.map re)ᴴ = τ.map re from h.1.map re] at b
    have c : -(-(τ.map im i i + (τ.map re * (τ.map im)⁻¹ * τ.map re) i i)) ≤ _ := (abs_le'.1 (abs_entry_le_height2 τ (.inl i) (.inr i))).2
    linarith
  have y : ∀ i k, |τ.map im i k| ≤ 2 * growthWeight τ := fun i k => by
    have b := abs_le_inv_diag_add hY.inv (τ.map im *ᵥ Pi.single k 1) i
    rw [nonsing_inv_nonsing_inv _ hY.det_pos.ne'.isUnit, mulVec_mulVec, nonsing_inv_mul _ hY.det_pos.ne'.isUnit,
      one_mulVec, dotProduct_single, mul_one, mulVec_single_one, col_apply, col_apply] at b
    linarith [d i, d k]
  have x : |τ.map re p q| ≤ g * (growthWeight τ * (2 * growthWeight τ)) := by
    rw [← nonsing_inv_mul_cancel_right (τ.map im) (τ.map re) hY.det_pos.ne'.isUnit, Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (growthWeight τ * (2 * growthWeight τ))
      fun k _ => ?_).trans_eq (by simp))
    rw [abs_mul]
    exact mul_le_mul (abs_entry_le_height2 τ (.inl p) (.inl k)) (y k q) (abs_nonneg _) (zero_le_one.trans (one_le_encoding τ))
  exact (norm_le_abs_re_add_abs_im _).trans ((add_le_add x (y p q)).trans (by nlinarith [one_le_encoding τ]))
theorem exists_separating_function2 {h : CoordinateFamily g → ℂ} (hh : h ∈ polynomialGrowthFunctions 𝔥) (h0 : h τ ≠ 0) {T : Set (CoordinateFamily g)} (hT : T.Finite) :
    τ ∉ T → ∃ f ∈ polynomialGrowthFunctions 𝔥, f τ ≠ 0 ∧ (∀ x, h x = 0 → f x = 0) ∧ ∀ x ∈ T, f x = 0 := by
  induction T, hT using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨h, hh, h0, fun _ => id, nofun⟩
  | @insert y T _ _ ih =>
    intro n
    obtain ⟨f, ⟨f1, C, k, f2⟩, hFinite35, hMid3, hFinal34⟩ := ih fun u => n (.inr u)
    obtain ⟨p, q, b⟩ : ∃ p q, τ p q ≠ y p q := by_contra fun c =>
      n (.inl (Matrix.ext fun p q => by_contra fun z => c ⟨p, q, z⟩))
    refine ⟨fun x => (x p q - y p q) * f x, ⟨(show Differentiable ℂ fun x : Fin g → Fin g → ℂ => x p q - y p q by
      fun_prop).differentiableOn.mul f1, (2 * g + 2 + ‖y p q‖) * C, 2 + k, fun x u => ?_⟩,
      mul_ne_zero (sub_ne_zero.2 b) hFinite35, fun x u => mul_eq_zero_of_right _ (hMid3 x u),
      forall_mem_insert.2 ⟨mul_eq_zero_of_left (sub_self _) _, fun x u => mul_eq_zero_of_right _ (hFinal34 x u)⟩⟩
    rw [norm_mul, pow_add, mul_mul_mul_comm]
    refine mul_le_mul ((norm_sub_le _ _).trans ?_) (f2 x u) (norm_nonneg _) (by positivity)
    linarith [norm_entry_le u.1 p q, le_mul_of_one_le_right (norm_nonneg (y p q)) (one_le_pow₀ (n := 2) (one_le_encoding x))]

theorem size (d : GaussianFiltrationData 𝔥 a j ν) : ∃ (c : ℕ) (u : G → ℝ), Summable u ∧ ∀ γ, ∀ x ∈ domain2 𝔥,
    (growthWeight x * growthWeight (a γ x))⁻¹ ^ c ≤ u γ := by
  obtain ⟨G₀, hG0Spec, up⟩ := d.up
  have mul := fun δ γ x u => (((d.mul x u).2 γ).2 δ).1
  let N : Subgroup G := ⟨⟨⟨{γ | ∀ τ ∈ domain2 𝔥, a γ τ = τ}, fun {γ δ} u v x t => by rw [mul γ δ x t, v x t, u x t]⟩,
    fun x t => (d.mul x t).1⟩, fun {γ} u x t => by
      rw [← congrArg (a γ⁻¹) (u x t), ← mul _ _ x t, inv_mul_cancel, (d.mul x t).1]⟩
  have : Finite N := d.ker.to_subtype
  have b : ∀ γ : G, ∃ δ : SubFamily g, ∀ x ∈ domain2 𝔥, a γ x = act2 δ.1 (a ((γ⁻¹ : G) : G ⧸ G₀).out⁻¹ x) := fun γ => by
    obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul G₀ γ⁻¹
    obtain ⟨δ, -, e⟩ := up s s.2
    exact ⟨δ, fun x u => by
      rw [← e _ ((d.mul x u).2 _).1, ← mul _ _ x u, hs, _root_.mul_inv_rev, inv_inv, mul_inv_cancel_left]⟩
  choose δ hδ using b
  choose s hs using QuotientGroup.mk_out_eq_mul N
  have b : ∀ β : G, ∃ C : ℝ, ∀ x ∈ domain2 𝔥, growthWeight (a β x) ≤ C * growthWeight x := fun β => by
    obtain ⟨-, ψ, -, e⟩ := d.rat β
    exact (exists_trace_bound_linear ψ).imp fun C h x u => by rw [growthWeight, e x u]; exact h _
  choose C hC using b
  obtain ⟨B, hB⟩ := (finite_range fun q : G ⧸ G₀ => C q.out⁻¹).bddAbove
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ((G ⧸ G₀) × N)
  have r : ∀ γ, 0 ≤ ∑ p : SymplecticIndex g × SymplecticIndex g, |((δ γ).1 p.1 p.2 : ℝ)| := fun γ => by positivity
  obtain ⟨m, hm⟩ := summable_inv_pow_of_poly_bound (fun γ (i : Option (SymplecticIndex g × SymplecticIndex g)) => i.elim ((e ((γ⁻¹ : G), s γ) : ℕ) : ℤ)
      fun p => (δ γ).1 p.1 p.2) (fun γ γ' h => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj (e.injective (Fin.ext (Nat.cast_injective (R := ℤ) (congrFun h none))))
      have hDeltaEq : (δ γ).1 = (δ γ').1 := Matrix.ext fun p q => congrFun h (some (p, q))
      have hQuotEq : (γ : G ⧸ N) = γ' := QuotientGroup.eq.2 fun x u => by
        rw [mul _ _ x u, hδ γ' x u, ← e1, ← hDeltaEq, ← hδ γ x u, ← mul _ _ x u, inv_mul_cancel, (d.mul x u).1]
      exact mul_right_cancel ((hs γ).symm.trans (by rw [hQuotEq, hs γ', e2])))
    (fun γ => 1 + ∑ p : SymplecticIndex g × SymplecticIndex g, |((δ γ).1 p.1 p.2 : ℝ)|) (k + 1) 1 (fun γ => le_add_of_nonneg_right (r γ)) (by
      rintro γ (_ | p)
      · have : ((e ((γ⁻¹ : G), s γ) : ℕ) : ℝ) ≤ k := Nat.cast_le.2 (Fin.is_lt _).le
        simp only [Option.elim, Int.cast_natCast, Nat.abs_cast]
        nlinarith [r γ, k.cast_nonneg (α := ℝ)]
      · have := Finset.single_le_sum (f := fun p : SymplecticIndex g × SymplecticIndex g => |((δ γ).1 p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ p)
        simp only [Option.elim]
        nlinarith [r γ, k.cast_nonneg (α := ℝ)])
  refine ⟨m, _, hm.mul_left ((1 + Fintype.card (SymplecticIndex g × SymplecticIndex g) * (2 * B)) ^ m), fun γ x u => ?_⟩
  have p1 := one_le_encoding x
  have p2 := one_le_encoding (a γ x)
  have hRGamma := r γ
  have hSumLeCard := Finset.sum_le_card_nsmul Finset.univ (fun p : SymplecticIndex g × SymplecticIndex g => |((δ γ).1 p.1 p.2 : ℝ)|)
    (2 * (B * growthWeight x * growthWeight (a γ x))) fun p _ => (abs_entry_le (δ γ) ((d.mul x u).2 _).1.1 p.1 p.2).trans (by
      rw [← hδ γ x u]
      have := (hC _ x u).trans (mul_le_mul_of_nonneg_right (hB ⟨(γ⁻¹ : G), rfl⟩) (zero_le_one.trans p1))
      gcongr)
  rw [Finset.card_univ, nsmul_eq_mul] at hSumLeCard
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ m
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [one_le_mul_of_one_le_of_one_le p1 p2]
theorem parameterSet_of_filtration (d : GaussianFiltrationData 𝔥 a j ν) (Γ : Subgroup G) :
    transformedPolynomial2 (domain2 𝔥) (fun γ : Γ => a γ) (fun γ => j γ) (fun x => √(ν x)) growthWeight := by
  obtain ⟨C, n, n0, h⟩ := d.nu
  obtain ⟨c, u, hu, h1⟩ := size d
  refine ⟨fun γ x t => ((d.mul x t).2 γ).1, fun x t => (d.mul x t).1, fun γ δ x t => ((d.mul x t).2 δ).2 γ,
    fun γ x t => ?_, fun x t => ⟨Real.sqrt_pos.2 (h x t).1, one_le_encoding x⟩, ⟨C, 2 * n, by omega, fun x t => ?_⟩,
    c, _, hu.subtype _, fun γ => h1 γ⟩
  · rw [← d.wittVariables γ x t, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  · rw [pow_mul, Real.sq_sqrt (h x t).1.le]
    exact (h x t).2.2

theorem automorphic_closed_set_criterion : ClosedSetReduction := by
  intro hBase g 𝔥 G _ a j ν d Γ W
  have K := parameterSet_of_filtration d Γ
  obtain ⟨C, n, -, hν⟩ := d.nu
  refine ⟨fun ⟨T, t, e⟩ => ⟨⟨T, fun f u => ?_, e⟩, Subset.antisymm ?_
    fun x u => ⟨1, one_mem _, x, u, (d.mul x (e.subset u).1).1.symm⟩⟩, fun ⟨h, e⟩ => ?_⟩
  · obtain ⟨k, f1, -, B, f2⟩ := t u
    refine ⟨f1, 1 + B * C ^ k, n * k, fun x v => ?_⟩
    obtain ⟨b1, b2, -⟩ := hν x v
    have first_index_card_le_two_pow_T := one_le_pow₀ (n := n * k) (one_le_encoding x)
    have hCPos : 0 < C := pos_of_mul_pos_left (pos_of_mul_pos_left (one_pos.trans_le b2)
      (pow_nonneg (zero_le_one.trans (one_le_encoding x)) _)) b1.le
    have hSqLe := (le_mul_of_one_le_right (sq_nonneg ‖f x‖) (one_le_pow₀ (n := k) b2)).trans (le_of_eq_of_le (by ring)
      (mul_le_mul_of_nonneg_right (f2 x v) (show 0 ≤ C ^ k * growthWeight x ^ (n * k) by positivity)))
    nlinarith [sq_nonneg (‖f x‖ - 1), norm_nonneg (f x)]
  · rintro _ ⟨γ, u, x, v, rfl⟩
    exact e.superset ⟨((d.mul x (e.subset v).1).2 γ).1, fun f b => (t b).elim fun k c => by
      rw [c.2.1 γ u x (e.subset v).1, (e.subset v).2 f b, mul_zero]⟩
  obtain ⟨h1, h2⟩ := closed_iff_separating.1 h
  refine closed_iff_separating.2 ⟨h1, fun x u z => ?_⟩
  obtain ⟨h, b1, b2, first_index_card_le_two_pow_T⟩ := h2 x u z
  obtain ⟨f, ⟨f1, f2⟩, hFinite35, hMid3, hFinal34⟩ := exists_separating_function2 b1 b2 (((K.fin u).image fun γ : Γ => a γ x).diff (t := {x})) fun v => v.2 rfl
  obtain ⟨k, hKSpec, ⟨B, hBBound⟩, hLower⟩ := ((K.discriminant_ne_zero_of_adjoint f2 u hFinite35 fun γ v v' => hFinal34 _ ⟨⟨γ, v, rfl⟩, v'⟩).and_eventually
    ((K.boundedStepPoints f2).and (K.twistedKillingForm f2))).exists
  have ad : Siegel2.IsAdmissibleExtension 𝔥 x := ⟨u.1, d.sp, u.2.elim fun Y v => (((Siegel2.complex_structure_properties g).1 x u.1).2.2.2.2 Y).1 v.2 ▸ v.1⟩
  refine ⟨_, ⟨k, (hBase g 𝔥 x ad).2 Γ (unipotentCriterion_holds (fun γ : Γ => a γ) (fun γ => j γ) k f) (fun γ => ?_) fun R => ?_,
    fun γ v y t => K.extendedGroupLaw k ⟨γ, v⟩ t, B ^ 2, fun y t => ?_⟩, hKSpec, fun y t => ?_⟩
  · exact (DifferentiableOn.comp (g := fun τ : Fin g → Fin g → ℂ => f (of τ)) f1 (differentiableOn_pi.2 fun p =>
      differentiableOn_pi.2 fun q => (d.holomorphic γ).2 p q) fun y t => K.mem γ _ t).mul
      (((d.holomorphic γ).1.pow k).inv fun y t => pow_ne_zero _ (K.automorphyFactor_ne_zero γ t))
  · obtain ⟨w, hWidthBound, hWSpec⟩ := hLower R
    refine ⟨_, hWidthBound.mul_right (√(C * R ^ n) ^ k), fun γ y t r => ?_⟩
    obtain ⟨c1, c2, -⟩ := hν y t
    have hNonneg := zero_le_one.trans (one_le_encoding y)
    have hOneLeSqrt : 1 ≤ √(ν y) * √(C * R ^ n) := by
      rw [← Real.sqrt_mul c1.le, Real.one_le_sqrt, ← mul_assoc, mul_comm (ν y)]
      exact c2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hNonneg r n)
        (pos_of_mul_pos_left (one_pos.trans_le c2) (pow_nonneg hNonneg _)).le)
    refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) hOneLeSqrt)).trans ?_
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hWSpec γ y t r) (by positivity)
  · refine le_of_eq_of_le ?_ (pow_le_pow_left₀ (by positivity) (hBBound y t) 2)
    rw [mul_pow, ← pow_mul, mul_comm k, pow_mul, Real.sq_sqrt (hν y t).1.le]
    rfl
  · exact (tsum_congr fun γ : Γ => div_eq_zero_iff.2 (.inl (hMid3 _ (first_index_card_le_two_pow_T _ (e.subset ⟨γ.1, γ.2, y, t, rfl⟩))))).trans tsum_zero

end HermitianTransfer.SiegelHeightBounds
