/- Reading edition
Establishes rigidity of isometries congruent to the identity modulo four, theta scaling
invariance, trace double orthogonality, and lifting of integral matrix congruences.
-/

import P.AdditionalResults.B.BoundedProjectionsOntoMatrixAlgebras

set_option autoImplicit false
noncomputable section
namespace ThetaMatrixArithmetic
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem hAtZero3 : hFirstFamily := by
  intro A _ B ρ hRhoProp hBProp is h x
  have nn : ∀ y, 0 ≤ B y y := fun y => by
    obtain rfl | h := eq_or_ne y 0
    exacts [by simp, (hBProp y h).le]
  suffices H : ∀ n : ℕ, ∀ x y, ρ x - x = 4 • y → B y y < n → y = 0 by
    obtain ⟨y, hy⟩ := h x
    rw [H ((B y y).toNat + 1) x y hy (by omega), smul_zero, sub_eq_zero] at hy
    exact hy
  intro n
  induction n with
  | zero => exact fun _ y _ h => absurd (nn y) (by omega)
  | succ n ih =>
    intro x y hy hn
    by_contra hyPos
    obtain ⟨z, hz⟩ := h y
    have a := hBProp y hyPos
    have b := nn (y + 2 • z)
    have c := is y y
    have d := is x y
    have e := nn (y + 4 • z + z)
    have f := hRhoProp y z
    have g := nn z
    have k := nn (2 • y + z)
    have l := nn (y + z)
    rw [sub_eq_iff_eq_add'.1 hz] at c d
    simp only [map_add, map_nsmul, AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul] at b c
    obtain rfl := ih y z hz (by push_cast at *; omega)
    rw [sub_eq_iff_eq_add'.1 hy] at d
    simp only [map_add, map_nsmul, AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul, map_zero] at d
    push_cast at d
    omega

omit [DecidableEq ι] in
theorem thetaTranslate_smul (E : Matrix ι ι ℤ) (y : ι → ℝ) (s : ℂ) (θ : (ι → ℝ) → ℂ) : twistedTranslate E y (s • θ) = s • twistedTranslate E y θ := by
  ext p
  simp only [twistedTranslate, Pi.smul_apply, smul_eq_mul]
  ring

theorem cast_finrank_pos : ThetaScalingInvariance := by
  refine fun ι _ _ E J θ s s0 => ⟨fun T => ⟨T.right_base_of_compatible_forms, ⟨T.holomorphic.cont.const_smul s, fun q w => ?_⟩, fun a => ?_,
    fun x => congrArg (s * ·) (T.even x), smul_ne_zero s0 T.ne⟩, fun g ⟨t, t1, h⟩ => ⟨t, t1, fun x y z w => ?_⟩,
    fun k Q G σ hσ N hNProp => ?_⟩
  · simpa only [thetaTranslate_smul, Pi.smul_apply, smul_eq_mul, mul_assoc] using (T.holomorphic.partitionEntropy q w).const_mul s
  · rw [thetaTranslate_smul]
    exact (T.remaining_condition a).imp (by rw [·]) (by rw [·, smul_neg])
  · have := congrArg (s ^ 4 * ·) (h x y z w)
    simp only [Finset.mul_sum] at this
    simp only [thetaTranslate_smul, Pi.smul_apply, smul_eq_mul]
    refine Eq.trans (by ring) (this.trans (Finset.sum_congr rfl fun c _ => by ring))
  · obtain ⟨u, ⟨⟨κ, e, h⟩, h'⟩, q⟩ := G σ hσ N hNProp
    refine ⟨u, ⟨⟨σ s * κ / s, e, fun a => ?_⟩, h'⟩, q⟩
    simp only [thetaTranslate_smul, Pi.smul_apply, smul_eq_mul, map_mul, h]
    field_simp

theorem trace_map_mul_eq_sum {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (f : ι → ι → R) (y : Matrix ι ι S) :
    ((of fun j i => f i j).map φ * y).trace = ∑ i, ∑ j, y i j * φ (f i j) := by
  simp only [Matrix.trace, diag_apply, mul_apply, map_apply, of_apply, mul_comm]
  exact Finset.sum_comm

theorem hScalePow {V : Type} [AddCommGroup V] [Module ℚ V] (p : Matrix ι ι ℚ →ₗ[ℚ] V) (y : Matrix ι ι ℚ) :
    p y = ∑ i, ∑ j, y i j • p (single i j 1) := by
  conv_lhs => rw [matrix_eq_sum_single y]
  simp only [map_sum, ← map_smul, smul_single, smul_eq_mul, mul_one]

theorem mem_span_iff_trace_orthogonal (U : Submodule ℚ (Matrix ι ι ℚ)) (Y : Matrix ι ι ℝ) :
    Y ∈ realSpan (U : Set (Matrix ι ι ℚ)) ↔ ∀ B ∈ traceOrthogonal (U : Set (Matrix ι ι ℚ)), (realMatrix B * Y).trace = 0 := by
  refine ⟨fun h B hB => (Submodule.span_le (p := LinearMap.ker (traceLinearMap ι ℝ ℝ ∘ₗ
    LinearMap.mulLeft ℝ (realMatrix B)))).2 ?_ h, fun h => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    change (realMatrix B * realMatrix y).trace = 0
    rw [← ratMatrixToReal_mul, trace_ratMatrixToReal, hB y hy, Rat.cast_zero]
  obtain ⟨p, hp⟩ := LinearMap.exists_extend (LinearMap.id (R := ℚ) (M := U))
  have e : Y = ∑ i, ∑ j, Y i j • realMatrix (p (single i j 1)) := by
    ext a b
    have := h (of fun j i => (LinearMap.id - U.subtype ∘ₗ p : _ →ₗ[ℚ] Matrix ι ι ℚ) (single i j 1) a b) fun y hy => by
      have := Matrix.ext_iff.2 (hScalePow (LinearMap.id - U.subtype ∘ₗ p) y) a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at this
      refine (trace_map_mul_eq_sum (RingHom.id ℚ) _ y).trans (this.symm.trans ?_)
      simp [show p y = ⟨y, hy⟩ from LinearMap.congr_fun hp ⟨y, hy⟩]
    replace := (trace_map_mul_eq_sum (Rat.castHom ℝ) _ Y).symm.trans this
    simpa [Matrix.sum_apply, realMatrix, mul_sub, single, ite_and, sub_eq_zero, apply_ite (Rat.cast : ℚ → ℝ)] using this
  exact e ▸ Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, (p _).2, rfl⟩)

theorem traceOrthogonal_traceOrthogonal (U : Submodule ℚ (Matrix ι ι ℚ)) : traceOrthogonal (traceOrthogonal (U : Set (Matrix ι ι ℚ))) = U := by
  refine Set.Subset.antisymm (fun x hx => ?_) fun x hx y hy => (trace_mul_comm _ _).trans (hy x hx)
  by_contra h
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  have e : ∀ y, ((of fun j i => f (single i j 1)) * y).trace = f y := fun y =>
    (trace_map_mul_eq_sum (RingHom.id ℚ) _ y).trans (hScalePow f y).symm
  exact f1 ((e x).symm.trans ((trace_mul_comm _ _).trans (hx _ fun y hy =>
    (e y).trans (f2.le (Submodule.mem_map_of_mem hy)))))

theorem trace_duality_and_real_span : hSizeBound8 := fun _ _ _ U => ⟨traceOrthogonal_traceOrthogonal U, fun x => ⟨fun h => (traceOrthogonal_traceOrthogonal U).le fun B hB => by
  have := (mem_span_iff_trace_orthogonal U _).1 h B hB
  rw [← ratMatrixToReal_mul, trace_ratMatrixToReal, trace_mul_comm] at this
  exact_mod_cast this, fun h => Submodule.subset_span ⟨x, h, rfl⟩⟩, mem_span_iff_trace_orthogonal U⟩

theorem hK6 : baseKernel := by
  refine fun ι _ _ => ⟨fun T => ?_, fun U A h => (traceOrthogonal_traceOrthogonal U).le fun y hy => ?_⟩
  · let φ : Matrix ι ι ℚ →ₗ[ℚ] T → ℚ := LinearMap.pi fun B => traceLinearMap ι ℚ ℚ ∘ₗ LinearMap.mulLeft ℚ (queryKey B.1)
    obtain ⟨s, hs⟩ := φ.rangeRestrict.exists_rightInverse_of_surjective φ.range_rangeRestrict
    obtain ⟨ψ, hψ⟩ := s.exists_extend
    have e1 : ∀ x, φ (ψ (φ x)) = φ x := fun x => by
      rw [show ψ (φ x) = s (φ.rangeRestrict x) from LinearMap.congr_fun hψ (φ.rangeRestrict x)]
      exact congrArg Subtype.val (LinearMap.congr_fun hs (φ.rangeRestrict x))
    choose e z e0 hz using fun B : T => exists_integral_matrix_multiple (ψ (Pi.single B 1))
    refine ⟨∏ B, e B, Finset.prod_pos fun B _ => e0 B, fun N A h => ?_⟩
    choose m hm using fun B : T => (mul_dvd_mul_right (Int.natCast_dvd_natCast.2
      (Finset.dvd_prod_of_mem e (Finset.mem_univ B))) N).trans (h B B.2)
    have e2 : queryKey (N • ∑ B, m B • z B) = ψ (φ (queryKey A)) := by
      rw [intMatrixToRat_zsmul, show queryKey (∑ B, m B • z B) = ∑ B, queryKey (m B • z B) from map_sum intMatrixToRatHom _ _, Finset.smul_sum,
        LinearMap.pi_apply_eq_sum_univ]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [intMatrixToRat_zsmul, ← hz, smul_smul, smul_smul, show φ (queryKey A) B = (queryKey B.1 * queryKey A).trace from rfl, ← intMatrixToRat_mul, trace_intMatrixToRat, hm]
      congr 1
      · push_cast
        ring
      · congr 1
        ext C
        simp [Pi.single_apply, eq_comm]
    refine ⟨A - N • ∑ B, m B • z B, fun B hB => ?_, fun i j => by rw [sub_sub_cancel]; exact Dvd.intro _ rfl⟩
    have : (queryKey B * ψ (φ (queryKey A))).trace = (queryKey B * queryKey A).trace := congrFun (e1 (queryKey A)) ⟨B, hB⟩
    rw [← e2, ← intMatrixToRat_mul, ← intMatrixToRat_mul, trace_intMatrixToRat, trace_intMatrixToRat] at this
    rw [mul_sub, trace_sub, Int.cast_injective this, sub_self]
  · obtain ⟨e, z, e0, hz⟩ := exists_integral_matrix_multiple y
    obtain ⟨B, hB, c⟩ := h ((z * A).trace.natAbs + 1) (by omega)
    have hTraceZero : (z * B).trace = 0 := by
      have := hy _ hB
      exact_mod_cast (show ((z * B).trace : ℚ) = 0 by rw [← trace_intMatrixToRat, intMatrixToRat_mul, ← hz, Matrix.smul_mul, trace_smul, this, smul_zero])
    have : (((z * A).trace.natAbs + 1 : ℕ) : ℤ) ∣ (z * (A - B)).trace :=
      Finset.dvd_sum fun i _ => Finset.dvd_sum fun j _ => (c j i).mul_left _
    rw [mul_sub, trace_sub, hTraceZero, sub_zero] at this
    have a0 : (queryKey (z * A)).trace = 0 := by
      rw [trace_intMatrixToRat, Int.eq_zero_of_dvd_of_natAbs_lt_natAbs this (by omega), Int.cast_zero]
    rw [intMatrixToRat_mul, ← hz, Matrix.smul_mul, trace_smul, trace_mul_comm] at a0
    exact (smul_eq_zero.1 a0).resolve_left (by positivity)

end ThetaMatrixArithmetic
