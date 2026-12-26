/- Reading edition
Uses dense theta orbits to construct abelian varieties over number fields with genus-one
theta uniformizations at nonzero levels divisible by sixteen.
-/

import P.Periods.T.ThetaUniformizationHeightCriteria
import P.Periods.A.AlgebraicPeriodLatticeRealization
import P.Periods.E.EvenThetaLevelProjectiveImmersion
import P.Periods.A.AlgebraicDenseThetaOrbitsInGenusOne
import P.Periods.T.TorsionSamplingForPeriodModels

namespace PeriodLatticeRealization

open CategoryTheory AlgebraicGeometry MvPolynomial Matrix Transcendence.K

section
open Torsion5 AbelianVarietyArithmetic Hypotheses

private theorem exists_model_containing_coordinates {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype ι] {e : AlgNumbers →+* ℂ} {Λ : AddSubgroup E} {f : E → ι → ℂ} (h : ThetaCoordinateProperties e Λ f) (y : ι → AlgNumbers) :
    ∃ (K : ComplexSubfield) (_ : NumberField K) (A : AbelianVariety3 K) (c u : _), (∀ i, y i ∈ K) ∧ ProjectiveUniformization e A c Λ f u := by
  classical
  obtain ⟨s, hs⟩ := exists_finite_set_controlling_conjugates (triple_product_preserves_family h)
  let S : Set AlgNumbers := (s ∪ Finset.univ.image y : Finset AlgNumbers)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  obtain ⟨A, c, u, hu⟩ := h.exists_abelian_variety_uniformization (IntermediateField.adjoin ℚ S) fun σ hσ => by
    have key : ∀ z z', ∃ w w', IsAutConjugate f σ z w ∧ IsAutConjugate f σ z' w' ∧ IsAutConjugate f σ (z + z') (w + w') := fun z z' => by
      obtain ⟨w, c, k⟩ := hs σ (fun x hx => hσ x (IntermediateField.subset_adjoin _ _ (by simp [S, hx]))) (z, z')
      simp only [map_prod] at k
      have := (prod_proportional_iff_each (a := fun j i => σ (f (![z, z', z + z'] j) i)) fun j k =>
        h.ne _ (funext fun i => σ.injective ((congrFun k i).trans (map_zero σ).symm))).1 ⟨c, k⟩
      exact ⟨_, _, this 0, this 1, this 2⟩
    refine exists_aut_action_of_add_rel h (Q := IsAutConjugate f σ) (fun z => (key z 0).imp fun _ ⟨_, k, _⟩ => k) (fun z w z' w' a b => ?_)
      fun _ _ => id
    obtain ⟨v, v', a', b', k⟩ := key z z'
    rw [aut_conjugate_iff_sub_mem h k, add_sub_add_comm]
    exact add_mem ((aut_conjugate_iff_sub_mem h a').1 a) ((aut_conjugate_iff_sub_mem h b').1 b)
  exact ⟨_, {}, A, c, u, fun i => IntermediateField.subset_adjoin _ _ (by simp [S]), hu⟩

private theorem dense_sequence_meets_nonempty_open {K E ι : Type} [Field K] {Y : Over (Spec (.of K))} [LocallyOfFiniteType Y.hom]
    (c : ProjectiveCoordCover Y ι) {σ : K →+* ℂ} {u : E → (spec σ ⟶ Y)} (jet_block_map_eq_top : Function.Surjective u) {f : E → ι → ℂ}
    (co : ∀ w, c.FieldInequalityAt (u w).left (f w)) {z : ℕ → E} (dense : ∀ (Q : MvPolynomial ι ℂ) n, Q.IsHomogeneous n →
      (∀ j, eval (f (z j)) Q = 0) → ∀ w, eval (f w) Q = 0) {O : Y.left.Opens} (hONonempty : (O : Set Y.left).Nonempty) :
    ∃ j, ⊤ ≤ (u (z j)).left ⁻¹ᵁ O := by
  obtain ⟨_, ⟨P, rfl⟩, hP⟩ := alg_closed_points_very_dense σ Y Set.univ O isClosed_univ O.2 (by simpa using hONonempty)
  obtain ⟨w, rfl⟩ := jet_block_map_eq_top P
  obtain ⟨b, hb, unit, -⟩ := co w
  obtain ⟨s, le, hs⟩ := (c.isAffineOpen_chart b).exists_basicOpen_le ⟨_, (hP ⟨default, rfl⟩).2⟩ (hb (Set.mem_univ default))
  obtain ⟨p, hp⟩ := c.gen b s
  let d := (map σ p).totalDegree
  let Q : MvPolynomial ι ℂ := X b * ∑ i ∈ Finset.range (d + 1), X b ^ (d - i) * homogeneousComponent i (map σ p)
  have hQ : Q.IsHomogeneous (1 + d) := (isHomogeneous_X _ b).mul (.sum _ _ _ fun i hi => by
    have := (isHomogeneous_X_pow (R := ℂ) b (d - i)).mul (homogeneousComponent_isHomogeneous i (map σ p))
    rwa [Nat.sub_add_cancel (Finset.mem_range_succ_iff.1 hi)] at this)
  have value (v) (k : f v b ≠ 0) : ⊤ ≤ (u v).left ⁻¹ᵁ c.U b ∧
      eval (f v) Q = f v b ^ (1 + d) * ev (u v).left (c.U b) s := by
    obtain ⟨k₁, k₂⟩ := ProjectiveCoordCover.FieldInequalityAt.chart2 c (co v) b
    refine ⟨k₁.2 k.isUnit, ?_⟩
    have one := (mul_eq_left₀ k).1 (k₂ k.isUnit b).symm
    rw [hp ℂ σ _ (k₁.2 k.isUnit), ← MvPolynomial.eval_map]
    refine (congrArg (eval · Q) (funext (k₂ k.isUnit))).trans ((eval_smul_of_isHomogeneous hQ _ _).trans ?_)
    conv_rhs => rw [← sum_homogeneousComponent (map σ p)]
    simp only [Q, d, map_mul, map_sum, map_pow, eval_X, one, one_pow, one_mul]
  by_contra! none
  have zero := dense Q _ hQ (fun j => by
    by_cases k : f (z j) b = 0
    · simp [Q, k]
    · rw [(value _ k).2, of_not_not (mt (EndoMap.preimage_basic_open_iff_ev_ne_zero (value _ k).1 s).2 fun m => none j fun y t => le (m t)), mul_zero]) w
  rw [(value w unit.ne_zero).2] at zero
  exact mul_ne_zero (pow_ne_zero _ unit.ne_zero) ((EndoMap.preimage_basic_open_iff_ev_ne_zero hb s).1 fun y _ => Subsingleton.elim default y ▸ hs) zero

end

open AbelianVarietyGalois

variable {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem exists_lattice_shift_of_period_mem (h : CellAssignment Ω) {a : V (Fin g)} (k : remaining_condition Ω a ∈ periodLattice3 Ω) : ∃ l, a = localShiftPoint l := by
  obtain ⟨P, hP⟩ := h.exists_differential_equiv_rat
  obtain ⟨v, hvEq⟩ := k
  refine ⟨(v ∘ Sum.inl, v ∘ Sum.inr), P.injective ?_⟩
  rw [hP, ← hvEq]
  funext i
  change (fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ fun i => (v i : ℂ)) i = _
  simp [remaining_condition, localShiftPoint, hcLe2, mulVec, dotProduct, one_apply]

private theorem theta_eq_theta_at_scaled_argument (h : CellAssignment Ω) (a : V (Fin g)) : scaledTranslatedThetaChar N Ω a = trivialAbelianVariety N Ω ((N : ℝ) • a) :=
  funext fun b => (theta_const_eq_translate h _ b).symm

private theorem diagonal_torsion_of_theta_null (h : CellAssignment Ω) (N₀ : N ≠ 0) (hN : 8 ∣ N) (e : AlgNumbers →+* ℂ) {L : Type} [Field L] [NumberField L]
    {i : L →+* ℂ} {y : LayeredIndex (Fin g) N → L} (hy : LatticeDescription i y (trivialAbelianVariety N Ω 0)) : Torsion5.ThetaCoordinateProperties e (periodLattice3 Ω) (thetaLevel N Ω) := by
  have two : 2 ∣ N := .trans (by decide) hN
  have E := theta_level_projective_immersion h (even_iff_two_dvd.2 two) N₀
  obtain ⟨P, hP⟩ := h.exists_differential_equiv_rat
  obtain ⟨κ, hKappaNe6, hκ⟩ := hy
  refine ⟨E.1, E.2, E.4, E.3, E.5, fun z n n₀ k => ?_⟩
  obtain ⟨a, rfl⟩ := P.surjective z
  rw [← map_nsmul, hP] at k
  obtain ⟨l, hl⟩ := exists_lattice_shift_of_period_mem h k
  have alg (b : LayeredIndex (Fin g) 8) : IsAlgebraic ℚ (thetaNullValue 8 Ω b / κ) := by
    obtain ⟨m, rfl⟩ := hN
    have m₀ : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul N₀)
    let b' : LayeredIndex (Fin g) (8 * m) := (fun i => ⟨b.1 i * m, Nat.mul_lt_mul_of_pos_right (b.1 i).2 m₀⟩,
      fun i => ⟨b.2 i * m, Nat.mul_lt_mul_of_pos_right (b.2 i).2 m₀⟩)
    have e₁ : point2 b' = point2 b := by
      ext i <;> simp only [b', point2, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 m₀.ne' : (m : ℝ) ≠ 0)]
    have e₂ : thetaNullValue 8 Ω b = κ * i (y b') :=
      Eq.trans (by simp [theta_const_eq_translate h, thetaNullValue, translateWitt, sym, ex, e₁]) (congrFun hκ b')
    rw [e₂, mul_div_cancel_left₀ _ hKappaNe6]
    exact (Algebra.IsAlgebraic.isAlgebraic (y b')).algHom i.toRatAlgHom
  choose x hx using fun b => exists_preimage_of_isAlgebraic e (isAlgebraic_theta_torsion_ratio h hKappaNe6 alg (mul_ne_zero N₀ n₀)
    (two.mul_right n) (dvd_mul_right N n) ((N ^ 2 : ℤ) • l) b)
  have e₁ : scaledShiftPoint (N * n) ((N ^ 2 : ℤ) • l) = (N : ℝ) • a := by
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
    rw [scaledShiftPoint, PiIExponential.latticePoint_zsmul, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
    congr 1
    push_cast
    field_simp
  refine ⟨(ex (N ^ 2 * (hcLe2 a.1 ⬝ᵥ remaining_condition Ω a)))⁻¹ * κ, x, ?_⟩
  rw [mul_smul, eq_inv_smul_iff₀ (PiIExponential.ex_ne_zero _), hP, ← h.shifted_eq_exp_smul, theta_eq_theta_at_scaled_argument h, ← e₁]
  exact funext fun b => by rw [Pi.smul_apply, hx, smul_eq_mul, mul_div_cancel₀ _ hKappaNe6]

private theorem DenseThetaOrbit.exists_abelian_variety_point {L : Type} [Field L] [NumberField L] (o : DenseThetaOrbit g N L) (N₀ : N ≠ 0)
    (hN : 8 ∣ N) : ∃ (K : ComplexSubfield) (_ : NumberField K) (A : AbelianVariety3 K) (σ : _) (m : ℕ)
      (_ : ThetaUniformization3 A σ g 1 N m) (P : CoordinateFamily A (RingHom.id K)), HasDenseMultiples P := by
  have h := o.siegelProof
  have even : Even N := even_iff_two_dvd.2 (.trans (by decide) hN)
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : AlgNumbers →+* ℂ := (IsAlgClosed.lift : AlgNumbers →ₐ[ℚ] ℂ)
  have tor := diagonal_torsion_of_theta_null h N₀ hN e (by simpa using o.hMatchesClass 0)
  choose y hy using fun b => exists_preimage_of_isAlgebraic e
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (o.y 1 b)).algHom o.i.toRatAlgHom)
  obtain ⟨K, _, A, c, u, mem, hu⟩ := exists_model_containing_coordinates tor y
  obtain rfl : dim ⟨A.X, A.grp, A.proper, A.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨U, t, w, hw⟩ := exists_normalized_exponential ⟨A.X, A.grp, A.proper, A.integral⟩ (e.comp (algebraMap K _))
  obtain ⟨T, hT⟩ := hu.exp tor (w := w) ⟨hw.1, hw.2, hw.3, hw.4⟩
  obtain ⟨P, hP⟩ := h.exists_differential_equiv_rat
  have rep (v) : w (LinearMap.toMatrix' T.symm.toLinearMap *ᵥ v) = u v := (hT _).trans (congrArg u (by
    rw [LinearMap.toMatrix'_mulVec]
    exact T.apply_symm_apply _))
  have ker (v) : u v = 0 ↔ v ∈ periodLattice3 o.Ω := SetLike.ext_iff.1 hu.ker v
  have co (x) : c.FieldInequalityAt (u (remaining_condition o.Ω x)).schemeHom (scaledTranslatedThetaChar N o.Ω x) :=
    (hu.co _).smul.2 ⟨Units.mk0 _ (PiIExponential.ex_ne_zero _), h.shifted_eq_exp_smul N x⟩
  have local_generator_dvd_ideal_section (j : ℕ) : scaledTranslatedThetaChar N o.Ω (j • (N : ℝ)⁻¹ • o.a) = trivialAbelianVariety N o.Ω (j • o.a) := by
    rw [theta_eq_theta_at_scaled_argument h, smul_comm, smul_inv_smul₀ N₁]
  obtain ⟨κ, hKappaNe6, hκ⟩ := o.hMatchesClass 1
  obtain ⟨Q, -, hQ⟩ := Torsion5.ProjectiveCoordCover.FieldInequalityAt.exists_factor_of_surjective c (RingHom.id K) (e.comp (algebraMap K AlgNumbers))
    (P := (u (remaining_condition o.Ω ((N : ℝ)⁻¹ • o.a))).hom) (x := fun b => ⟨y b, mem b⟩) ((co _).smul.2 ⟨(Units.mk0 κ hKappaNe6)⁻¹, by
      rw [eq_inv_smul_iff, ← one_nsmul ((N : ℝ)⁻¹ • o.a), local_generator_dvd_ideal_section, hκ]
      exact congrArg (κ • ·) (funext hy)⟩)
  let r := (Fintype.equivFin (LayeredIndex (Fin (dim ⟨A.X, A.grp, A.proper, A.integral⟩)) N)).symm
  refine ⟨K, ‹_›, ⟨A.X, A.grp, A.proper, A.integral⟩, _, _, ⟨U, t, w, o.Ω, LinearMap.toMatrix' T.symm.toLinearMap,
    ⟨fun j => c.U (r j), fun j i => c.t (r j) (r i), fun j => c.isAffineOpen_chart _, r.iSup_comp.trans c.cover, fun j => c.one _,
      fun i j => c.inf _ _, fun R _ P i j k => c.mul R P _ _ _, fun j s => ?_⟩, fun l x => scaledTranslatedThetaChar N o.Ω x (r l), rfl, hw, h,
    ?_, one_ne_zero, fun v k => (ker v).1 ((rep v).symm.trans k),
    fun v k => (one_nsmul _).trans ((rep v).trans ((ker v).2 k)), fun l => ?_, fun l x k => ?_, fun b => ?_,
    fun x => ?_⟩, Q, fun O hONonempty => ?_⟩
  · obtain ⟨p, hp⟩ := c.gen (r j) s
    refine ⟨rename r.symm p, fun R _ e P k => (hp R e P k).trans ?_⟩
    rw [eval₂_rename]
    exact congrArg (eval₂ e · p) (funext fun i => by rw [Function.comp_apply, r.apply_symm_apply]; rfl)
  · rw [LinearMap.det_toMatrix']
    exact T.symm.toLinearEquiv.isUnit_det'.ne_zero
  · exact ⟨_, differentiable_pi.1 tor.diff (r l), fun a => by
      rw [Nat.cast_pow, Complex.ofReal_pow, Complex.ofReal_natCast]
      exact congrFun (h.shifted_eq_exp_smul N a) _⟩
  · obtain ⟨n, rfl⟩ := exists_lattice_shift_of_period_mem h ((ker _).1 ((rep _).symm.trans k))
    funext a
    rw [translateWitt, h.thetaTorsion_add_lattice even, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← PiIExponential.ex_add, PiIExponential.sym_antisymm]
    convert one_mul _
    convert PiIExponential.ex_zero
    push_cast
    ring
  · exact Submodule.subset_span ⟨r.symm b, funext fun x => by simp only [r.apply_symm_apply, theta_eq_theta_at_scaled_argument h]⟩
  · obtain ⟨j, k₁, k₂, k₃⟩ := co x
    obtain ⟨j, rfl⟩ := r.surjective j
    rw [rep]
    exact ⟨j, k₁, k₂, fun i => k₃ _⟩
  obtain ⟨j, hj⟩ := dense_sequence_meets_nonempty_open c (u := fun x => (u (remaining_condition o.Ω x)).hom) (fun S => by
      obtain ⟨z, hz⟩ := hu.surj S
      obtain ⟨x, rfl⟩ := P.surjective z
      exact ⟨x, hP ▸ hz⟩) co (z := fun j => j • (N : ℝ)⁻¹ • o.a)
    (fun G n hG k x => theta_eq_theta_at_scaled_argument h x ▸ o.dense G n hG (fun j => local_generator_dvd_ideal_section j ▸ k j) _) hONonempty
  have e₁ : Hypotheses.CoordinateFamily.map A (e.comp (algebraMap K AlgNumbers)) (RingHom.comp_id _) Q = u (remaining_condition o.Ω ((N : ℝ)⁻¹ • o.a)) :=
    Hypotheses.CoordinateFamily.ext hQ
  rw [← hP, map_nsmul, map_nsmul, hP, ← e₁, ← (Hypotheses.CoordinateFamily.map A _ (RingHom.comp_id _)).map_nsmul j Q] at hj
  exact ⟨j, fun x _ => Subsingleton.elim (specMap2 (e.comp (algebraMap K AlgNumbers)) default) x ▸
    hj (Set.mem_univ (default : Spec (.of ℂ)))⟩

theorem exists_genus_one_theta_model : DimensionOneUniformizationExistence := by
  intro N N₀ hN
  have hEightDvd : 8 ∣ N := .trans (by decide) hN
  obtain ⟨L, _, _, ⟨o⟩⟩ := exists_dense_theta_orbit_genus_one N₀ hEightDvd
  exact o.exists_abelian_variety_point N₀ hEightDvd

end PeriodLatticeRealization
