/- Reading edition
Studies integer structure constants cast into rings and Killing-form determinants. A
nonzero multiple of each structure matrix lies in the integer span of powers of congruence
subgroup elements, and isogenies give integral lifts.
-/

import P.PureShimura.P.PrimePowerLevelAndFrobeniusAssembly
import P.PureShimura.V.ValuationNearOneAndInertia
import P.PureShimura.S.SpanProjectionOfDomain
import P.PureShimura.I.InjectivityOfPowersCongruentToOne
import P.PureShimura.L.LimitFixedSubfields
import P.PureShimura.L.LatticeActionImages
import P.PureShimura.L.LieDomainTransportUnderIsomorphism

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Lattice3.KillingCongruence
open Matrix PureShimura2.L PureShimura2.ModPFrobenius
open normProduct (Place2 IsBoundedIsogeny Eqv IsAdapted queryKey ratMatrixToComplex affineLineGrading)

section
variable {n : ℕ} {L : LieLattice2 n} {R R' : Type} [CommRing R] [CommRing R']
variable (R) in
abbrev intCastMatrix3 : SquareMatrix n ℤ →+* SquareMatrix n R := (Int.castRingHom R).mapMatrix
theorem ad_single_eq_cast (i : Fin n) : ad L R (Pi.single i 1) = intCastMatrix3 R (L.c i) := by
  simp [ad, Pi.single_apply]
theorem mapMatrix_ad (f : R →+* R') (a : Vec2 n R) : f.mapMatrix (ad L R a) = ad L R' (f ∘ a) := by
  ext j k; simp [ad, Matrix.sum_apply]
theorem map_intCast_matrix (f : R →+* R') (A : SquareMatrix n ℤ) : f.mapMatrix (intCastMatrix3 R A) = intCastMatrix3 R' A := Matrix.ext fun i j => map_intCast f (A i j)
theorem intCast_matrix_injective2 [CharZero R] : Function.Injective (intCastMatrix3 R : SquareMatrix n ℤ → _) := Matrix.map_injective Int.cast_injective
theorem intCast_eq_of_congruent {N : ℕ} {A B : SquareMatrix n ℤ} (h : (N : R) = 0) (c : sameValueAt N A B) : intCastMatrix3 R A = intCastMatrix3 R B := by
  refine sub_eq_zero.1 ((map_sub _ _ _).symm.trans (Matrix.ext fun i j => ?_))
  obtain ⟨w, e⟩ := c i j
  show (((A - B) i j : ℤ) : R) = 0
  rw [e, Int.cast_mul, Int.cast_natCast, h, zero_mul]
theorem det_killing_smul_eq_zero_of_ad_eq_zero {x : Vec2 n R} (h : ad L R x = 0) : (killingMatrix2 L ℤ).det • x = 0 := by
  have k : killingMatrix2 L R *ᵥ x = 0 := funext fun i => by
    have := killing_eq_trace_ad_mul (L := L) (Pi.single i 1) x
    rwa [h, mul_zero, trace_zero, single_one_dotProduct] at this
  have := congrArg (adjugate (killingMatrix2 L R) *ᵥ ·) k
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero] at this
  rwa [← Int.cast_smul_eq_zsmul R, (Int.cast_det (killingMatrix2 L ℤ) : ((killingMatrix2 L ℤ).det : R) = (killingMatrix2 L R).det)]

theorem killing_det_smul_sub_mul_eq_zero_of_span {u u' Δ Δ' : SquareMatrix n ℤ} {P : SquareMatrix n R} {t c : ℤ} {S : Set (SquareMatrix n ℤ)} (h1 : intCastMatrix3 R (u * u') = intCastMatrix3 R 1) (h2 : Δ * Δ' = (t * t) • 1)
    (hu : ∀ a, intCastMatrix3 R (u * ad L ℤ a) = intCastMatrix3 R (ad L ℤ (u *ᵥ a) * u)) (hd : ∀ a, t • (Δ * ad L ℤ a) = ad L ℤ (Δ *ᵥ a) * Δ)
    (pu : intCastMatrix3 R u * P = P * intCastMatrix3 R u) (pd : intCastMatrix3 R Δ * P = P * intCastMatrix3 R Δ) (pd' : intCastMatrix3 R Δ' * P = P * intCastMatrix3 R Δ')
    (pc : ∀ i, intCastMatrix3 R (L.c i) * P = P * intCastMatrix3 R (L.c i)) (hs : ∀ i, c • L.c i ∈ Submodule.span ℤ S)
    (hS : ∀ G ∈ S, ∃ d d' g, G = d * g ∧ intCastMatrix3 R g * P = intCastMatrix3 R 1 * P ∧ Δ' * d' = d * Δ' ∧ intCastMatrix3 R (u * d) * P = intCastMatrix3 R (d' * u) * P) :
    intCastMatrix3 R ((c * t * t * (killingMatrix2 L ℤ).det) • (t • u - Δ)) * P = 0 := by
  have w : intCastMatrix3 R Δ' * intCastMatrix3 R u * P = P * intCastMatrix3 R Δ' * intCastMatrix3 R u := by rw [mul_assoc, pu, ← mul_assoc, pd']
  have A : ∀ G ∈ Submodule.span ℤ S, intCastMatrix3 R Δ' * intCastMatrix3 R u * intCastMatrix3 R G * P = intCastMatrix3 R G * (intCastMatrix3 R Δ' * intCastMatrix3 R u * P) := fun G m => by
    induction m using Submodule.span_induction with
    | mem G m =>
      obtain ⟨d, d', g, rfl, a, b, e⟩ := hS G m
      have b := congrArg (intCastMatrix3 R) b
      simp only [map_mul, map_one, one_mul] at a b e ⊢
      linear_combination (norm := noncomm_ring) intCastMatrix3 R Δ' * intCastMatrix3 R u * intCastMatrix3 R d * a + intCastMatrix3 R Δ' * e + b * (intCastMatrix3 R u * P) + intCastMatrix3 R d * w -
        intCastMatrix3 R d * a * (intCastMatrix3 R Δ' * intCastMatrix3 R u) - intCastMatrix3 R d * intCastMatrix3 R g * w
    | zero => simp
    | add _ _ _ _ a b => simp only [map_add, mul_add, add_mul, a, b]
    | smul r _ _ a => simp only [map_zsmul, mul_smul_comm, smul_mul_assoc, a]
  have pa : ∀ x, ad L R x * P = P * ad L R x := fun x => by
    simp only [ad, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (pc i)
  have pb : ∀ x, ad L R (P *ᵥ x) = ad L R x * P := fun x => mulVec_injective (funext fun z => by
    rw [ad_mul_vec_antisymm, mulVec_mulVec, pa, ← mulVec_mulVec, ad_mul_vec_antisymm z, mulVec_neg, neg_neg, mulVec_mulVec, pa])
  have h2 := congrArg (intCastMatrix3 R) h2
  simp only [map_mul, map_one, map_zsmul] at h1 h2
  have q : intCastMatrix3 R u * P * intCastMatrix3 R u' = P := by rw [pu, mul_assoc, h1, mul_one]
  have pt : intCastMatrix3 R (t • u - Δ) * P = P * intCastMatrix3 R (t • u - Δ) := by
    rw [map_sub, map_zsmul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, pu, pd]
  rw [map_zsmul, smul_mul_assoc, pt]
  ext j i
  have a := A _ (hs i)
  have b := hu (Pi.single i 1)
  have d := congrArg (intCastMatrix3 R) (hd (Pi.single i 1))
  rw [ad_single_eq_cast, show intCastMatrix3 ℤ (L.c i) = L.c i from rfl] at b d
  simp only [map_mul, map_zsmul] at a b d
  have g : (c * t * t) • ((t • intCastMatrix3 R (ad L ℤ (u *ᵥ Pi.single i 1)) - intCastMatrix3 R (ad L ℤ (Δ *ᵥ Pi.single i 1))) * P) = 0 := by
    generalize intCastMatrix3 R (ad L ℤ (u *ᵥ Pi.single i 1)) = A₁ at b
    generalize intCastMatrix3 R (ad L ℤ (Δ *ᵥ Pi.single i 1)) = A₂ at d
    linear_combination (norm := skip) t • (intCastMatrix3 R Δ * a * intCastMatrix3 R u') - (c * t) • (h2 * (intCastMatrix3 R u * intCastMatrix3 R (L.c i) * P * intCastMatrix3 R u')) -
      (c * t * t * t) • (b * (P * intCastMatrix3 R u')) - (c * t * t * t) • (A₁ * q) + c • (d * (intCastMatrix3 R Δ' * intCastMatrix3 R u * P * intCastMatrix3 R u')) +
      c • (A₂ * h2 * (intCastMatrix3 R u * P * intCastMatrix3 R u')) + (c * t * t) • (A₂ * q)
    simp only [sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
    module
  rw [← map_zsmul, ← map_sub, ← ad_smul, ← ad_sub, ← smul_mulVec, ← sub_mulVec, mapMatrix_ad, ← pb, ad_eq_ad_linear, ← map_zsmul] at g
  have := congrFun (det_killing_smul_eq_zero_of_ad_eq_zero g) j
  rw [smul_smul, mul_comm, mulVec_single_one] at this
  exact this

theorem flat [IsDomain R] [CharZero R] (P : SquareMatrix n R) :
    P ∈ Submodule.span R (intCastMatrix3 R '' {z | ∀ C, intCastMatrix3 R C * P = P * intCastMatrix3 R C → C * z = z * C}) := by
  let W := Submodule.span ℤ (Set.range fun a : Fin n × Fin n => P a.1 a.2)
  have : Module.Finite ℤ W := Module.Finite.span_of_finite ℤ (Set.finite_range _)
  let b := Module.Free.chooseBasis ℤ W
  let w : Fin n → Fin n → W := fun i j => ⟨P i j, Submodule.subset_span ⟨(i, j), rfl⟩⟩
  have e : ∑ t, (b t : R) • intCastMatrix3 R (of fun i j => b.repr (w i j) t) = P := Matrix.ext fun i j => by
    have := congrArg W.subtype (b.sum_repr (w i j))
    rw [map_sum] at this
    rw [Matrix.sum_apply]
    exact (Finset.sum_congr rfl fun t _ => by simp [mul_comm]).trans this
  have : ∑ t, (b t : R) • intCastMatrix3 R (of fun i j => b.repr (w i j) t) ∈
      Submodule.span R (intCastMatrix3 R '' {z | ∀ C, intCastMatrix3 R C * P = P * intCastMatrix3 R C → C * z = z * C}) :=
    Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun C h => Matrix.ext fun i j => by
      have k : ∑ l, C i l • w l j = ∑ l, C l j • w i l := Subtype.ext (by
        simpa [w, mul_apply, mul_comm] using congrFun₂ h i j)
      simpa [mul_apply, mul_comm] using congrArg (b.repr · t) k, rfl⟩)
  rwa [e] at this
end

variable {D : Datum2}
theorem height_bound_of_growth_and_placement (main_statement_of_theta_inputs : AdjointBasisCongruenceSpan) {M e : ℕ} (M0 : 0 < M) (hCubeMul : 3 ∣ M) (e0 : 0 < e) (t : D.IsMinimalLie ⊤ D.y₀) : ∃ c : ℤ, c ≠ 0 ∧
    ∀ i, c • D.L.c i ∈ Submodule.span ℤ {G | ∃ γ ∈ D.level2 M, G = (γ ^ e).1} := by
  let ι : SquareMatrix D.n ℤ →ₗ[ℤ] SquareMatrix D.n ℚ := (intCastMatrix3 ℚ).toAddMonoidHom.toIntLinearMap
  have k : ∀ i, ι (D.L.c i) ∈ Submodule.span ℚ (ι '' {G | ∃ γ ∈ D.level2 M, G = (γ ^ e).1}) := fun i => by
    have := main_statement_of_theta_inputs D M M0 hCubeMul t (Pi.single i 1)
    rw [ad_single_eq_cast] at this
    refine Submodule.span_le.2 ?_ this
    rintro _ ⟨γ, g, rfl⟩
    have := scaleFactor5.PowerInjectivity.pow _ γ e e0 fun i j => (Int.natCast_dvd_natCast.2 hCubeMul).trans ((((canonical_heights_holds3 D M).1 γ).1 g).2 i j)
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at this
    refine Submodule.span_mono (fun x m => ?_) this
    obtain ⟨l, rfl⟩ := Submonoid.mem_closure_singleton.1 m
    refine ⟨_, ⟨γ ^ l, pow_mem g l, rfl⟩, ?_⟩
    rw [← pow_mul, ← pow_mul, mul_comm, Units.val_pow_eq_pow_val]
    exact map_pow (intCastMatrix3 ℚ) _ _
  choose s hs using fun i => multiple_mem_span_of_mem_localization_span (nonZeroDivisors ℤ) ℚ _ _ (k i)
  refine ⟨∏ i, (s i).1, Finset.prod_ne_zero_iff.2 fun i _ => nonZeroDivisors.ne_zero (s i).2, fun i => ?_⟩
  have := hs i
  rw [Submodule.span_image] at this
  obtain ⟨B, m, f⟩ := this
  obtain ⟨r, g⟩ := Finset.dvd_prod_of_mem (fun i => (s i).1) (Finset.mem_univ i)
  rw [g, mul_comm, mul_smul, ← intCast_matrix_injective2 (R := ℚ) (f.trans (ι.map_smul (s i).1 _).symm)]
  exact Submodule.smul_mem _ _ m

theorem local_rules {n : ℕ} (A : SquareMatrix n ℝ) (x : Vec2 n ℂ) :
    Complex.ofRealHom.mapMatrix A *ᵥ x = 0 ↔ A *ᵥ (fun i => (x i).re) = 0 ∧ A *ᵥ (fun i => (x i).im) = 0 := by
  simp [funext_iff, mulVec, dotProduct, Complex.ext_iff, forall_and]
theorem consequence_of_common_and_shared (D : Datum2) : ∃ (m : ℤ) (P : SquareMatrix D.n ℂ), m ≠ 0 ∧ (∀ i j, IsIntegral ℤ (P i j)) ∧ (∀ y ∈ D.X, D.complexAdjoint y * P = 0) ∧
    (∀ x, (∀ y ∈ D.X, D.complexAdjoint y *ᵥ x = 0) → P *ᵥ x = m • x) ∧ (∀ a, intCastMatrix3 ℂ (ad D.L ℤ a) * P = P * intCastMatrix3 ℂ (ad D.L ℤ a)) ∧
    ∀ (β β' : SquareMatrix D.n ℚ) (t : ℤ) B, D.Hom D β → β * β' = 1 → intCastMatrix3 ℚ B = t • β → intCastMatrix3 ℂ B * P = P * intCastMatrix3 ℂ B := by
  obtain ⟨e, h⟩ := scaleFactor5.SpanProjection.ex D
  have c : ∀ y, D.complexAdjoint y = Complex.ofRealHom.mapMatrix (ad D.L ℝ y) := fun y => (mapMatrix_ad Complex.ofRealHom y).symm
  choose s s0 hs using fun a : Fin D.n × Fin D.n =>
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).2 (scaleFactor5.SpanProjection.curve_valuation_ratio_cases h scaleFactor5.LimitFixedSubfields.approximatingTranslateExists a.1 a.2)).exists_integral_multiple
  have k : ∀ B, intCastMatrix3 ℝ B * e = e * intCastMatrix3 ℝ B → intCastMatrix3 ℂ B * Complex.ofRealHom.mapMatrix ((∏ a, s a) • (1 - e)) =
      Complex.ofRealHom.mapMatrix ((∏ a, s a) • (1 - e)) * intCastMatrix3 ℂ B := fun B b => by
    rw [← map_intCast_matrix Complex.ofRealHom, ← map_mul, ← map_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, b, mul_one, one_mul]
  refine ⟨∏ a, s a, Complex.ofRealHom.mapMatrix ((∏ a, s a) • (1 - e)), Finset.prod_ne_zero_iff.2 fun a _ => s0 a, fun i j => ?_,
    fun y hy => ?_, fun x hx => ?_, fun a => k _ ?_, fun β β' t B b i f => k _ ?_⟩
  · obtain ⟨r, g⟩ := Finset.dvd_prod_of_mem s (Finset.mem_univ (i, j))
    refine IsIntegral.map (Complex.ofRealAm.restrictScalars ℤ) (?_ : IsIntegral ℤ ((∏ a, s a) • ((1 : SquareMatrix D.n ℝ) i j - e i j)))
    rw [smul_sub]
    refine .sub (.smul _ ?_) (by rw [g, mul_comm, mul_smul]; exact (hs (i, j)).smul _)
    rw [one_apply]; split_ifs
    exacts [isIntegral_one, isIntegral_zero]
  · rw [c, ← map_mul, mul_smul_comm, show ad D.L ℝ y * (1 - e) = 0 from mulVec_injective (funext fun v => by
      rw [← mulVec_mulVec, sub_mulVec, one_mulVec, (h.2 v).2 y hy, zero_mulVec]), smul_zero, map_zero]
  · simp only [c, local_rules] at hx
    rw [map_zsmul, map_sub, map_one, smul_mulVec, sub_mulVec, one_mulVec, (local_rules e x).2 ⟨scaleFactor5.SpanProjection.val h (zero_mem _) fun y hy => by
      rw [sub_zero]; exact (hx y hy).1, scaleFactor5.SpanProjection.val h (zero_mem _) fun y hy => by rw [sub_zero]; exact (hx y hy).2⟩, sub_zero]
  · rw [mapMatrix_ad]; exact scaleFactor5.SpanProjection.slotOf h _
  · rw [← map_intCast_matrix (Rat.castHom ℝ), f, map_zsmul, smul_mul_assoc, mul_smul_comm]
    exact congrArg _ (scaleFactor5.SpanProjection.hZero5 h (g := realMatrix β) ⟨⟨isUnit_det_of_right_inverse (B := realMatrix β') (by rw [← ratMatrixToReal_mul, i, realMatrix_one]), realMatrix_mul_ad_eq_ad_mul b⟩, b.2⟩)

theorem height_properties_of_number_field_eq {d : ℕ} {δ : SquareMatrix D.n ℚ} (h : IsBoundedIsogeny D D d δ) : ∃ Δ Δ' : SquareMatrix D.n ℤ, intCastMatrix3 ℚ Δ = (d : ℤ) • δ ∧ Δ * Δ' = ((d : ℤ) * d) • 1 ∧
    (∀ a, (d : ℤ) • (Δ * ad D.L ℤ a) = ad D.L ℤ (Δ *ᵥ a) * Δ) ∧ (∀ g g', intCastMatrix3 ℚ g' * δ = δ * intCastMatrix3 ℚ g → Δ' * g' = g * Δ') ∧
    ∃ β, D.Hom D β ∧ β * δ = 1 ∧ δ * β = 1 ∧ intCastMatrix3 ℚ Δ' = (d : ℤ) • β := by
  obtain ⟨-, a, β, b, i, i', e⟩ := h
  have k : ∀ α : SquareMatrix D.n ℚ, (∀ i j, (d * α i j).den = 1) → ∃ A, intCastMatrix3 ℚ A = (d : ℤ) • α := fun α z =>
    ⟨of fun i j => (d * α i j).num, Matrix.ext fun i j => (Rat.coe_int_num_of_den_eq_one (z i j)).trans (by simp)⟩
  obtain ⟨Δ, f⟩ := k δ fun i j => (e i j).1
  obtain ⟨Δ', f'⟩ := k β fun i j => (e j i).2
  refine ⟨Δ, Δ', f, intCast_matrix_injective2 (R := ℚ) ?_, fun x => intCast_matrix_injective2 (R := ℚ) ?_, fun g g' s => intCast_matrix_injective2 (R := ℚ) ?_, β, b, i, i', f'⟩
  · rw [map_mul, map_zsmul, map_one, f, f', smul_mul_smul_comm, i']
  · rw [map_zsmul, map_mul, map_mul, mapMatrix_ad, mapMatrix_ad, show Int.castRingHom ℚ ∘ (Δ *ᵥ x) = intCastMatrix3 ℚ Δ *ᵥ (Int.castRingHom ℚ ∘ x) from
      funext fun l => (Int.castRingHom ℚ).map_mulVec Δ x l, f, smul_mulVec, ad_eq_ad_linear (_ • _), map_zsmul, smul_mul_assoc, smul_mul_assoc, a.1,
      mul_smul_comm, ad_eq_ad_linear]
  · rw [map_mul, map_mul, f', smul_mul_assoc, mul_smul_comm, ← mul_one (intCastMatrix3 ℚ g'), ← i', ← mul_assoc (intCastMatrix3 ℚ g'), s, ← mul_assoc, ← mul_assoc, i,
      one_mul]

theorem coordWeight {p : ℕ} (v : Place2 p) (hp : p.Prime) {C : ℤ} (C0 : C ≠ 0) : ∃ s : ℕ, (p : ℂ) ^ s / C ∈ v.V := by
  obtain ⟨s, m, a, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.2 C0) p hp.ne_one
  have : v.V.valuation C = v.V.valuation (C.natAbs : ℂ) := by obtain ⟨m, rfl | rfl⟩ := C.eq_nat_or_neg <;> simp
  refine ⟨s, (v.V.valuation_le_one_iff _).1 ?_⟩
  rw [map_div₀, this, e, Nat.cast_mul, map_mul, AsympMonotone.T.valuation_natCast_eq_one7 v.V hp v.lt a, mul_one, Nat.cast_pow]
  exact div_le_one_of_le₀ le_rfl zero_le

theorem similitude_congr_of_span (main_statement_of_theta_inputs : AdjointBasisCongruenceSpan) : CentralizerSimilitudeCongr := by
  intro D M e M0 hCubeMul e0 hEBound
  obtain ⟨c, c0, hs⟩ := height_bound_of_growth_and_placement main_statement_of_theta_inputs M0 hCubeMul e0 hEBound
  have hDetNe : (killingMatrix2 D.L ℤ).det ≠ 0 := fun z => killing_det_ne_zero (R := ℚ) D.mem ((Int.cast_det (killingMatrix2 D.L ℤ)).symm.trans (by rw [z, Int.cast_zero]))
  refine ⟨(c * (killingMatrix2 D.L ℤ).det).natAbs, Int.natAbs_pos.2 (mul_ne_zero c0 hDetNe), fun p v a N₁ i δ u u' hp hNOneEq H _ _ wf hWfSpec => ?_⟩
  obtain ⟨Δ, Δ', f, h2, hd, hDeltaSpec, β, b, hOneLeITwo, hAlphaLe, f'⟩ := height_properties_of_number_field_eq H
  have dg : ∀ d γ : IntGL D.n, γ.1 = d.1 * (d⁻¹ * γ).1 := fun d γ => by rw [← Units.val_mul, mul_inv_cancel_left]
  refine ⟨fun N hNSpec powAct => ?_, fun powAct j x xV hXSpec l => ?_⟩
  · have hNOneNe : N₁ ≠ 0 := fun z => mul_ne_zero c0 hDetNe (Int.natAbs_eq_zero.1 (by rw [hNOneEq, z, mul_zero]))
    have K0 := mul_pos hNSpec (Nat.pos_of_ne_zero hNOneNe)
    obtain ⟨s, K, nd, eK⟩ := Nat.exists_eq_pow_mul_and_not_dvd K0.ne' p hp.ne_one
    have z : ((N * N₁ : ℕ) : ZMod K) = 0 := by rw [eK, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    have := killing_det_smul_sub_mul_eq_zero_of_span (P := (1 : SquareMatrix D.n (ZMod K))) (intCast_eq_of_congruent z (wf.inv _ K0).2) h2 (fun x => intCast_eq_of_congruent z (wf.monoElt _ K0 x).1) hd (by simp) (by simp) (by simp)
      (by simp) hs (by
        rintro _ ⟨γ, g, rfl⟩
        obtain ⟨d, d', m, s, ⟨k, A, q⟩, -⟩ := powAct γ g
        refine ⟨d, d', _, dg d _, by rw [intCast_eq_of_congruent z (((canonical_heights_holds3 D _).1 _).1 m.1).2], hDeltaSpec _ _ s, congrArg (· * 1) (intCast_eq_of_congruent (ZMod.natCast_self K) fun r r' => ?_)⟩
        rw [pow_zero, mul_one] at q
        have q : (p : ℤ) ^ k • (u (N * N₁) * d.1 - d'.1 * u (N * N₁)) = ((N * N₁ : ℕ) : ℤ) • A := intCast_matrix_injective2 (R := ℚ) (by
          rw [map_zsmul, map_zsmul, map_sub, map_mul, map_mul, ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_pow,
            Int.cast_natCast, Int.cast_natCast]; exact q)
        refine (Nat.isCoprime_iff_coprime.2 (hp.coprime_iff_not_dvd.2 nd).symm).pow_right.dvd_of_dvd_mul_left (?_ : _ ∣ (p : ℤ) ^ k * _)
        rw [show (p : ℤ) ^ k * _ = ((N * N₁ : ℕ) : ℤ) * A r r' from congrFun₂ q r r']
        exact (Int.natCast_dvd_natCast.2 (Dvd.intro_left _ eK.symm)).mul_right _)
    rw [mul_one] at this
    have w : ∀ r r', (N : ℤ) ∣ (p : ℤ) ^ (s + a + i + i) * (Δ r r' - p ^ i * u N r r') := fun r r' => by
      have y := (ZMod.intCast_zmod_eq_zero_iff_dvd _ K).1 (congrFun₂ this r r')
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Nat.cast_pow] at y
      have hDetDvd2 : c * (killingMatrix2 D.L ℤ).det ∣ (p : ℤ) ^ a * N₁ := Int.natAbs_dvd.1 (by rw [hNOneEq]; simp)
      obtain ⟨o, hDetDvd2⟩ := hDetDvd2
      obtain ⟨o', y⟩ := y
      obtain ⟨hRR, y2⟩ := (wf.action_entry_compatible N _ K0 (Dvd.intro _ rfl)).1 r r'
      rw [Matrix.sub_apply] at y2
      have eK : (N : ℤ) * N₁ = p ^ s * K := by exact_mod_cast eK
      refine ⟨-(o * o') - p ^ (s + a + i + i) * p ^ i * hRR, mul_left_cancel₀ (Int.natCast_ne_zero.2 hNOneNe) ?_⟩
      linear_combination (-(p : ℤ) ^ s * o) * y - p ^ s * p ^ i * p ^ i * (p ^ i * u (N * N₁) r r' - Δ r r') * hDetDvd2 + o * o' * eK -
        N₁ * p ^ (s + a + i + i) * p ^ i * y2
    choose A w using w
    refine ⟨s + a + i + i + i, of A, Matrix.ext fun r r' => ?_⟩
    have w := congrArg (Int.cast : ℤ → ℚ) (w r r')
    have f : (Δ r r' : ℚ) = p ^ i * δ r r' := (congrFun₂ f r r').trans (by simp)
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, map_apply, of_apply]
    push_cast at w
    linear_combination w - p ^ (s + a + i + i) * f
  obtain ⟨m, Q, m0, hBoundedDefinable, hScalarsFormula, hEvalAdNeg, fourCoordTensor, hJacobianDefinable⟩ := consequence_of_common_and_shared D
  have t0 : ((p ^ i : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (pow_pos hp.pos i).ne'
  have C0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero c0 t0) t0) hDetNe) t0) m0
  obtain ⟨s, hSSpec⟩ := coordWeight v hp C0
  choose P₀ hEntryEq5 using fun r r' => IsIntegrallyClosed.algebraMap_eq_of_integral ((hBoundedDefinable r r').tower_top (A := v.V))
  obtain ⟨P, rfl⟩ : ∃ P : SquareMatrix D.n v.V, v.V.subtype.mapMatrix P = Q := ⟨of P₀, Matrix.ext hEntryEq5⟩
  let q := Ideal.Quotient.mk (Ideal.span {(p : v.V) ^ (j + s)})
  have hPowPos := pow_pos hp.pos (j + s)
  have z : ((p ^ (j + s) : ℕ) : v.V ⧸ Ideal.span {(p : v.V) ^ (j + s)}) = 0 := by
    rw [← map_natCast q, Nat.cast_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have hMulZeroIff : ∀ B, intCastMatrix3 _ B * q.mapMatrix P = 0 ↔ ∀ r r', ∃ w ∈ v.V, (intCastMatrix3 ℂ B * v.V.subtype.mapMatrix P) r r' = p ^ (j + s) * w := fun B => by
    rw [← map_intCast_matrix q, ← map_mul, ← map_intCast_matrix v.V.subtype, ← map_mul, ← Matrix.ext_iff]
    refine forall₂_congr fun r r' => (Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton).trans
      ⟨fun ⟨w, e⟩ => ⟨w, w.2, (congrArg v.V.subtype e).trans (by simp)⟩, fun ⟨w, a, e⟩ => ⟨⟨w, a⟩, Subtype.ext (e.trans (by simp))⟩⟩
  have off : ∀ A B, IsAdapted v D (j + s) (intCastMatrix3 ℚ A) (intCastMatrix3 ℚ B) → intCastMatrix3 _ A * q.mapMatrix P = intCastMatrix3 _ B * q.mapMatrix P := fun A B o => by
    rw [← sub_eq_zero, ← sub_mul, ← map_sub, hMulZeroIff]
    intro r r'
    have := o (fun k => P k r') (fun k => (P k r').2) (fun y hy => funext fun k => congrFun₂ (hScalarsFormula y hy) k r') r
    rwa [← map_sub, show ratMatrixToComplex (intCastMatrix3 ℚ (A - B)) = intCastMatrix3 ℂ (A - B) from map_intCast_matrix (Rat.castHom ℂ) _] at this
  have up : ∀ B, intCastMatrix3 ℂ B * v.V.subtype.mapMatrix P = v.V.subtype.mapMatrix P * intCastMatrix3 ℂ B → intCastMatrix3 _ B * P = P * intCastMatrix3 _ B := fun B h =>
    Matrix.map_injective v.V.subtype_injective (show v.V.subtype.mapMatrix _ = v.V.subtype.mapMatrix _ by rwa [map_mul, map_mul, map_intCast_matrix])
  have hCommute : ∀ B, intCastMatrix3 ℂ B * v.V.subtype.mapMatrix P = v.V.subtype.mapMatrix P * intCastMatrix3 ℂ B → intCastMatrix3 _ B * q.mapMatrix P = q.mapMatrix P * intCastMatrix3 _ B :=
    fun B h => by rw [← map_intCast_matrix q, ← map_mul, up B h, map_mul]
  have pu : ∀ X ∈ Submodule.span v.V (intCastMatrix3 v.V '' {z | ∀ C, intCastMatrix3 v.V C * P = P * intCastMatrix3 v.V C → C * z = z * C}),
      intCastMatrix3 _ (u (p ^ (j + s))) * q.mapMatrix X = q.mapMatrix X * intCastMatrix3 _ (u (p ^ (j + s))) := fun X h => by
    induction h using Submodule.span_induction with
    | mem X h =>
      obtain ⟨Z, h, rfl⟩ := h
      rw [map_intCast_matrix, ← map_mul, ← map_mul, intCast_eq_of_congruent z (hWfSpec Z (fun x => (h _ (up _ (fourCoordTensor x))).symm) _ hPowPos)]
    | zero => simp
    | add _ _ _ _ a b => rw [map_add, mul_add, add_mul, a, b]
    | smul r X _ a =>
      rw [show q.mapMatrix (r • X) = q r • q.mapMatrix X from Matrix.ext fun k k' => map_mul q r (X k k'), mul_smul_comm, smul_mul_assoc, a]
  have := (hMulZeroIff _).1 (killing_det_smul_sub_mul_eq_zero_of_span (intCast_eq_of_congruent z (wf.inv _ hPowPos).2) h2 (fun x => intCast_eq_of_congruent z (wf.monoElt _ hPowPos x).1) hd (pu _ (flat P)) (hCommute _ (hJacobianDefinable _ _ _ _ H.2.1 hAlphaLe f))
    (hCommute _ (hJacobianDefinable _ _ _ _ b hOneLeITwo f')) (fun k => hCommute _ (by have := fourCoordTensor (Pi.single k 1); rwa [ad_single_eq_cast] at this)) hs (by
      rintro _ ⟨γ, g, rfl⟩
      obtain ⟨d, d', m, s, -, o⟩ := powAct (j + s) γ g
      rw [one_mul] at o
      exact ⟨d, d', _, dg d _, off _ _ (by rw [map_one]; exact m.2), hDeltaSpec _ _ s, off _ _ (by rw [map_mul, map_mul]; exact o)⟩)) l
  choose w hMemV7 hEvalSingle using this
  choose B eB using (wf.action_entry_compatible (p ^ j) _ hPowPos (pow_dvd_pow p (Nat.le_add_right j s))).1 l
  have y : ((intCastMatrix3 ℂ ((c * (p ^ i : ℕ) * (p ^ i : ℕ) * (killingMatrix2 D.L ℤ).det) • (((p ^ i : ℕ) : ℤ) • u (p ^ (j + s)) - Δ)) *
      v.V.subtype.mapMatrix P) *ᵥ x) l = p ^ (j + s) * ∑ r, w r * x r := by
    simp only [mulVec, dotProduct, hEvalSingle]
    simp only [Finset.mul_sum, mul_assoc]
  rw [← mulVec_mulVec, hEvalAdNeg x hXSpec, mulVec_smul, map_zsmul, map_sub, map_zsmul, ← map_intCast_matrix (Rat.castHom ℂ) Δ, f, map_zsmul, ← smul_sub, smul_smul,
    smul_mulVec, smul_smul, mul_comm m, Pi.smul_apply, zsmul_eq_mul, sub_mulVec, Pi.sub_apply] at y
  have y' : (intCastMatrix3 ℂ (u (p ^ j) - u (p ^ (j + s))) *ᵥ x) l = p ^ j * ∑ r, B r * x r := by
    simp [mulVec, dotProduct, eB, Finset.mul_sum, mul_assoc, -Matrix.sub_apply, -map_sub]
  rw [map_sub, sub_mulVec, Pi.sub_apply] at y'
  refine ⟨_, sub_mem (neg_mem (mul_mem hSSpec (sum_mem (t := Finset.univ) fun r _ => mul_mem (hMemV7 r) (xV r))))
    (sum_mem (t := Finset.univ) fun r _ => mul_mem (intCast_mem _ (B r)) (xV r)), ?_⟩
  rw [show ratMatrixToComplex (δ - queryKey (u (p ^ j))) = (Rat.castHom ℂ).mapMatrix δ - intCastMatrix3 ℂ (u (p ^ j)) from (map_sub (Rat.castHom ℂ).mapMatrix _ _).trans
    (congrArg _ (map_intCast_matrix (Rat.castHom ℂ) _)), sub_mulVec, Pi.sub_apply]
  have C0 := Int.cast_ne_zero (α := ℂ).2 C0
  generalize ((c * (p ^ i : ℕ) * (p ^ i : ℕ) * (killingMatrix2 D.L ℤ).det * (p ^ i : ℕ) * m : ℤ) : ℂ) = C at y C0
  linear_combination -C⁻¹ * y - y' + (((intCastMatrix3 ℂ (u (p ^ (j + s)))) *ᵥ x) l - ((Rat.castHom ℂ).mapMatrix δ *ᵥ x) l) * inv_mul_cancel₀ C0

end PureShimura2.Lattice3.KillingCongruence
