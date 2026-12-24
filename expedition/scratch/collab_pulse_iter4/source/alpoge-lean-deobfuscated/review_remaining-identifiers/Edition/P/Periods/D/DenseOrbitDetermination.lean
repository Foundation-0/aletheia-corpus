/- Reading edition
Shows the constant function one is a weight zero lattice section, finite products of
sections are sections, and that dense orbits determine the packed mask relation.
-/

import P.Periods.C.ConcreteEstimateInterfaces
import P.Periods.A.ArithmeticThetaSystemHomomorphisms
import P.Periods.H.HomogeneousRelationsAndVanishing
import P.Periods.D.DensePointPolynomialVanishing
import P.AdditionalResults.T.ThetaNormRatioBound

namespace PeriodLatticeRealization.ConcreteEstimates

open Transcendence.K Torsion5 Matrix AbelianVarietyGalois NumberField CategoryTheory AlgebraicGeometry ArithmeticThetaSystem MvPolynomial
open scoped Pointwise

namespace DenseOrbitDetermines

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (RatCharSpace (Fin g))} {q : ℕ}

theorem lattice_section_one : IsLatticeSection Ω L 0 1 :=
  ⟨⟨fun _ => 1, differentiable_const 1, fun a => by simp [ex]⟩, fun l _ => funext fun x => by simp [translateWitt, ex]⟩

theorem isLatticeSection_prod {β : Type} (s : Finset β) {f : β → V (Fin g) → ℂ} (h : ∀ b, IsLatticeSection Ω L q (f b)) :
    IsLatticeSection Ω L (s.card * q) (∏ b ∈ s, f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (lattice_section_one : IsLatticeSection Ω L 0 1)
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.card_insert_of_notMem hb, add_mul, one_mul, add_comm]
    exact (h b).mul ih

end DenseOrbitDetermines

open DenseOrbitDetermines in
theorem dense_orbit_determines : QuarticFormLawMatch → DenseOrbitDetermines := by
  intro lift K _ A e m c U t u hu k Z X α P a law param dense r r₀ hr F hF zero
  obtain ⟨rat, nz, -⟩ := lift K A e m c U t u hu k Z X law
  obtain ⟨s, rfl⟩ := hr
  classical
  have s₀ : s ≠ 0 := by rintro rfl; exact r₀ rfl
  let auxFunctions : Option (Fin (s ^ 2) → Fin 4 → Fin m) → V (Fin (dim A)) → ℂ :=
    fun o => o.elim F fun μ => ∏ j, Z.fourFormProduct (μ j)
  have weighted_block_coord_eq_scaled (μ : Fin (s ^ 2) → Fin 4 → Fin m) (x) : auxFunctions (some μ) x = ∏ j, Z.fourFormProduct (μ j) x :=
    Finset.prod_apply ..
  have hBlocksInLattice (o) : IsLatticeSection X.Ω X.lattice ((s + s) ^ 2) (auxFunctions o) := by
    cases o with
    | none => exact hF
    | some μ =>
      have := isLatticeSection_prod Finset.univ fun j => rat.form (μ j)
      rwa [Finset.card_univ, Fintype.card_fin, show s ^ 2 * 2 ^ 2 = (s + s) ^ 2 by ring] at this
  choose h hd he using fun o => (hBlocksInLattice o).1
  obtain ⟨E, E₀, value⟩ : ∃ E : V (Fin (dim A)) → ℂ, (∀ x, E x ≠ 0) ∧ ∀ o x, auxFunctions o x = E x * h o (remaining_condition X.Ω x) :=
    ⟨fun x => ex ((((s + s) ^ 2 : ℕ) : ℝ) * (hcLe2 x.1 ⬝ᵥ remaining_condition X.Ω x)), fun x => ex_ne_zero2 _, he⟩
  obtain ⟨R, hR⟩ := X.siegelProof.exists_differential_equiv_rat
  have hExistsNonzero (w) : ∃ μ, h (some μ) w ≠ 0 := by
    obtain ⟨x, rfl⟩ : ∃ x, remaining_condition X.Ω x = w := ⟨R.symm w, by rw [← hR]; exact R.apply_symm_apply w⟩
    obtain ⟨i, hi⟩ := nz x
    refine ⟨fun _ => i, fun h0 => hi ?_⟩
    have := value (some fun _ => i) x
    rw [h0, mul_zero, weighted_block_coord_eq_scaled, Finset.prod_const, Finset.card_univ] at this
    exact (pow_eq_zero_iff (by simp [s₀])).1 this
  let W := (Z.linear.toLinearEquiv' (Z.linear.invertibleOfIsUnitDet Z.det_ne_zero.isUnit)).toContinuousLinearEquiv
  have cover (x) : Z.cover x = u (W (remaining_condition X.Ω x)) := by
    rw [Z.coverEq, law.period]
    rfl
  have T1 : ∀ (Q : MvPolynomial (Fin (s ^ 2) → Fin 4 → Fin m) ℂ) d, Q.IsHomogeneous d →
      (∀ j, eval (fun μ => h (some μ) (remaining_condition X.Ω (a j))) Q = 0) → ∀ w, eval (fun μ => h (some μ) w) Q = 0 := by
    intro Q d hQ hz w
    have key := homogeneous_vanishing_of_dense_points (A := diagonalEqualizer.stepFiber.model5 A) (P := P) ⟨hu.1, hu.2, hu.3, hu.4⟩ (e.comp (algebraMap K AlgNumbers))
      (f := fun v μ => h (some μ) (W.symm v)) (differentiable_pi.2 fun μ => (hd (some μ)).comp W.symm.differentiable)
      (fun v h0 => (hExistsNonzero (W.symm v)).elim fun μ hμ => hμ (congrFun h0 μ)) (fun τ v hτ hp b c' => ?_) dense
      (z := fun j => W (remaining_condition X.Ω (a j))) (fun j => (congrArg CoordinateFamily.schemeHom (cover (a j))).symm.trans (param j)) hQ
      (fun j => by simpa using hz j) (W w)
    · simpa using key
    · obtain ⟨x, hx⟩ : ∃ x, W (remaining_condition X.Ω x) = v := ⟨R.symm (W.symm v), by rw [← hR, R.apply_symm_apply, W.apply_symm_apply]⟩
      subst hx
      simp only [W.symm_apply_apply]
      have hTauFixes : (τ : ℂ →+* ℂ).comp (e.comp (algebraMap K AlgNumbers)) = e.comp (algebraMap K AlgNumbers) := RingHom.ext hτ
      have hTauCover : specMap2 (τ : ℂ →+* ℂ) ≫ (Z.cover x).schemeHom = (Z.cover x).schemeHom := by rw [cover]; exact hp
      have hTauCoverNeg : specMap2 (τ : ℂ →+* ℂ) ≫ (Z.cover (-x)).schemeHom = (Z.cover (-x)).schemeHom := by
        have h1 : CoordinateFamily.map A (τ : ℂ →+* ℂ) hTauFixes (Z.cover x) = Z.cover x := CoordinateFamily.ext hTauCover
        rw [map_neg]
        exact congrArg CoordinateFamily.schemeHom ((map_neg _ _).trans (congrArg Neg.neg h1))
      let co : Torsion5.ProjectiveCoordCover A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
      have scale (y) (hy : specMap2 (τ : ℂ →+* ℂ) ≫ (Z.cover y).schemeHom = (Z.cover y).schemeHom) :
          ∃ l : ℂ, l ≠ 0 ∧ ∀ i, τ (Z.form i y) = l * Z.form i y := by
        have h1 := Torsion5.ProjectiveCoordCover.FieldInequalityAt.map co (τ : ℂ →+* ℂ) (Z.unitFactor2 y)
        rw [hy] at h1
        obtain ⟨l, hl⟩ := (Torsion5.ProjectiveCoordCover.FieldInequalityAt.smul co (Z.unitFactor2 y)).1 h1
        exact ⟨l, l.ne_zero, fun i => by simpa [Units.smul_def] using congrFun hl i⟩
      obtain ⟨l₁, hScalePosArg, hl₁⟩ := scale x hTauCover
      obtain ⟨l₂, hScaleNegArg, hl₂⟩ := scale (-x) hTauCoverNeg
      have hBlocksScale (μ : Fin (s ^ 2) → Fin 4 → Fin m) :
          τ (auxFunctions (some μ) x) = ((l₁ * l₂) ^ 2) ^ (s ^ 2) * auxFunctions (some μ) x := by
        have hEntryScale (i : Fin 4 → Fin m) : τ (Z.fourFormProduct i x) = (l₁ * l₂) ^ 2 * Z.fourFormProduct i x := by
          simp only [ThetaCoordinateUniformization.fourFormProduct, map_mul, hl₁, hl₂]
          ring
        rw [weighted_block_coord_eq_scaled, map_prod, Finset.prod_congr rfl fun j _ => hEntryScale (μ j), Finset.prod_mul_distrib,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hh (μ : Fin (s ^ 2) → Fin 4 → Fin m) : h (some μ) (remaining_condition X.Ω x) = (E x)⁻¹ * auxFunctions (some μ) x := by
        rw [value, inv_mul_cancel_left₀ (E₀ x)]
      rw [hh, hh, mul_div_mul_left _ _ (inv_ne_zero (E₀ x)), map_div₀, hBlocksScale, hBlocksScale,
        mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ (mul_ne_zero hScalePosArg hScaleNegArg)))]
  have transfer : ∀ (Q : MvPolynomial (Fin (s ^ 2) → Fin 4 → Fin m) ℂ) d, Q.IsHomogeneous d →
      (∀ w, h none w = 0 → eval (fun μ => h (some μ) w) Q = 0) → ∀ w, eval (fun μ => h (some μ) w) Q = 0 :=
    fun Q d hQ H => T1 Q d hQ fun j => H _ (by
      have := value none (a j)
      rw [show auxFunctions none (a j) = F (a j) from rfl, zero (a j) ⟨j, rfl⟩] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (E₀ _))
  have splitPermuted (x : V (Fin (dim A))) (l : (Fin (dim A) → ℤ) × (Fin (dim A) → ℤ)) :
      ∃ c : ℂ, (fun o => h o (remaining_condition X.Ω (x + (k : ℝ) • localShiftPoint l))) = c • fun o => h o (remaining_condition X.Ω x) := by
    have mem : k • ofIntPair2 l ∈ X.lattice := X.exponent _ (ofIntPair_mem_intLattice l)
    have hSmulShift : withTensor (k • ofIntPair2 l) = (k : ℝ) • localShiftPoint l := by rw [withTensor_nsmul2, withTensor_ofIntPair]
    refine ⟨(E (x + (k : ℝ) • localShiftPoint l))⁻¹ *
      (ex ((((((s + s) ^ 2 : ℕ) : ℝ) * sym ((k : ℝ) • localShiftPoint l) x : ℝ) : ℂ)))⁻¹ * E x, funext fun o => ?_⟩
    have t := congrFun ((hBlocksInLattice o).2 _ mem) x
    rw [hSmulShift, translateWitt] at t
    rw [Pi.smul_apply, smul_eq_mul, ← inv_mul_cancel_left₀ (E₀ (x + (k : ℝ) • localShiftPoint l)) (h o _), ← value,
      ← inv_mul_cancel_left₀ (ex_ne_zero2 _) (auxFunctions o _), t, value]
    push_cast
    ring
  obtain ⟨K₀, hK₀, exists_shift_decomposition⟩ := Torsion5.exists_compact_fundamental_domain (n := Fin (dim A))
  have k₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Z.ne_zero
  have cp : ∃ C, IsCompact C ∧ C ⊆ Set.univ ∧ ∀ w ∈ Set.univ, ∃ y ∈ C,
      (∀ _ : Unit, ∃ c : ℂ, (fun o => h o w) = c • fun o => h o y) ∧
        ∀ _ : Unit, ∃ c : ℂ, thetaLevel 2 X.Ω w = c • thetaLevel 2 X.Ω y := by
    refine ⟨R '' ((k : ℝ) • K₀), (hK₀.smul (k : ℝ)).image R.continuous, Set.subset_univ _, fun w _ => ?_⟩
    obtain ⟨x, rfl⟩ := R.surjective w
    obtain ⟨y, hy, l, hl⟩ := exists_shift_decomposition ((k : ℝ)⁻¹ • x)
    have hx : x = (k : ℝ) • y + (k : ℝ) • localShiftPoint l := by rw [← smul_add, ← hl, smul_inv_smul₀ k₀]
    have hSmulLocalShift : (k : ℝ) • localShiftPoint l = localShiftPoint ((k : ℤ) • l) := by ext i <;> simp [localShiftPoint]
    refine ⟨R ((k : ℝ) • y), ⟨_, Set.smul_mem_smul_set hy, rfl⟩, fun _ => ?_, fun _ => ?_⟩
    · rw [hx, hR]
      exact splitPermuted _ l
    · rw [hx, hSmulLocalShift, hR]
      exact ⟨_, by rw [level_theta_eq_inv_ex_smul X.siegelProof, X.siegelProof.thetaTorsion_add_lattice even_two, X.siegelProof.shifted_eq_exp_smul, smul_smul, smul_smul]⟩
  have hAnalytic : AnalyticOnNhd ℂ (thetaLevel 2 X.Ω) Set.univ := analyticOnNhd_thetaLevel (Ω := fun _ => X.Ω) (z := fun z => z) isOpen_univ
    (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => X.siegelProof) 2
  have product_vector_ne_zero (w) : thetaLevel 2 X.Ω w ≠ 0 := by
    obtain ⟨x, rfl⟩ := R.surjective w
    rw [hR, level_theta_eq_inv_ex_smul X.siegelProof]
    exact smul_ne_zero (inv_ne_zero (ex_ne_zero2 _)) (X.siegelProof.thetaTorsion_ne_zero even_two two_ne_zero x)
  have hAnalyticFamily2 : AnalyticOnNhd ℂ (fun w o => h o w) Set.univ :=
    analyticOnNhd_of_differentiableOn2 isOpen_univ (differentiable_pi.2 hd).differentiableOn
  have hFunNeZero (w) : (fun o => h o w) ≠ 0 := fun h0 => (hExistsNonzero w).elim fun μ hμ => hμ (congrFun h0 (some μ))
  obtain ⟨S, hS⟩ := MultiCone.exists_defining_polynomials_of_auxiliary (K := Unit) (J := Unit) (g := fun _ => thetaLevel 2 X.Ω) (f := fun _ w o => h o w)
    ⟨isOpen_univ, isPreconnected_univ, fun _ => hAnalytic, fun w _ _ => product_vector_ne_zero w,
      cp.imp fun C k => ⟨k.1, k.2.1, fun w hw => (k.2.2 w hw).imp fun y hy => ⟨hy.1, hy.2.2⟩⟩,
      fun w _ t k => (k ()).elim fun c hc => X.siegelProof.eq_zero_of_fderiv_levelTwo_proportional hc⟩ (fun _ => hAnalyticFamily2) (fun w _ _ => hFunNeZero w) cp
  obtain ⟨d, Q, rel⟩ := DenseOrbitDetermines.exists_nontrivial_linear_relation (x := fun w o => h o w)
    (fun o => analyticOnNhd_of_differentiableOn2 isOpen_univ (hd o).differentiableOn) hS hExistsNonzero
  have F₀ := DenseOrbitDetermines.eq_zero_of_monic_and_zero_transfer (F := h none) (M := fun w μ => h (some μ) w) (hd none)
    (differentiable_pi.2 fun μ => hd (some μ)) transfer rel
  funext x
  rw [show F x = auxFunctions none x from rfl, value, congrFun F₀, Pi.zero_apply, mul_zero, Pi.zero_apply]

end PeriodLatticeRealization.ConcreteEstimates
