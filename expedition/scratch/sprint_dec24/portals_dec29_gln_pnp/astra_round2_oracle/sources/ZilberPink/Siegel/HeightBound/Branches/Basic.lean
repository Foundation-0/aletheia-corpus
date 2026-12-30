import ZilberPink.Siegel.HeightBound.Branches.ThetaMonodromy
import ZilberPink.Siegel.HeightBound.Classes.GeneratorValues
import ZilberPink.Siegel.ThetaNullArithmetic.Valuation.LargestNull
import ZilberPink.Siegel.GaloisAction.Lemmas
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.SiegelHeightBound.R
open Matrix Complex Filter Topology
open SiegelZilberPink.AxSchanuelOnArc (SymmetricCoordinateSpace sym upperTriangleCoords HS Tot Fib IsCov UpperHalfPlaneSet₃ actF actV SiegelComplexStructureOfCoords)
open SiegelZilberPink.ScaleAuxiliaryFunction (IC AZ IntegralClosureRat K0 val intPolyEval Model HasPolyHouseBound PS)
variable {g M m n : ℕ}

theorem exists_levelCharacteristic_add_four_smul (hM : 0 < M) (h4 : 4 ∣ M) (b : SymplecticIntVec g) : ∃ (c : LevelCharacteristic g M) (b₀ k : SymplecticIntVec g), b = b₀ + (4 : ℤ) • k ∧
    ∀ i, 4 * ((c i : ℕ) : ℤ) = M * b₀ i := by
  obtain ⟨e, rfl⟩ := h4
  have h : ∀ i, ∃ a : ℕ, a < 4 ∧ (a : ℤ) = b i % 4 := fun i => ⟨(b i % 4).toNat, by omega, by omega⟩
  choose a h1 h2 using h
  refine ⟨fun i => ⟨a i * e, Nat.mul_lt_mul_of_pos_right (h1 i) (by omega)⟩, fun i => a i, fun i => b i / 4,
    funext fun i => ?_, fun i => by push_cast; ring⟩
  have := h2 i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; omega
theorem system_add_four_smul_eq_mul {F : Type} [CommRing F] {l : ℤ} {ζ : ℤ → F} {u : SymplecticIntVec g → F} (S : Sys (2 * l) ζ u) (b k : SymplecticIntVec g) :
    ∃ j, u (l • (b + (4 : ℤ) • k)) = ζ j * u (l • b) :=
  ⟨_, by rw [← S.per (l • b) k]; congr 1; module⟩
theorem uC_smul_eq_thetaNull (hM : 0 < M) {l : ℕ} (hl : 0 < l) {c : LevelCharacteristic g M} {b : SymplecticIntVec g} (h : ∀ i, 4 * ((c i : ℕ) : ℤ) = M * b i)
    (τ : Pt g) : uC (2 * l) τ ((l : ℤ) • b) = thetaNull₂ M τ c := by
  rw [uC, thetaNull₂]; congr 1; ext i
  have : (4 : ℚ) * (c i : ℕ) = M * b i := by exact_mod_cast h i
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast; field_simp; linear_combination -this
theorem normalisedNulls_smul_eq_ratio (hM : 0 < M) {l : ℕ} (hl : 0 < l) {c : LevelCharacteristic g M} {b : SymplecticIntVec g} (h : ∀ i, 4 * ((c i : ℕ) : ℤ) = M * b i)
    (c₀ : LevelCharacteristic g M) (τ : Pt g) : un l c₀ τ ((l : ℤ) • b) = ratio M c₀ τ c := by rw [un, uC_smul_eq_thetaNull hM hl h, ratio]
theorem system_thetaNulls_and_nullNonzeroInEachClass (H : SiegelNullsSystem) {l : ℕ} (hl : 0 < l) {τ : Pt g} (hτ : τ ∈ siegel g) :
    Sys (2 * (l : ℤ)) (zC (2 * l)) (uC (2 * l) τ) ∧ NullNonzeroInEachClass (2 * (l : ℤ)) (uC (2 * l) τ) := H g (2 * l) (by omega) τ hτ
theorem system_normalisedNulls (H : SiegelNullsSystem) {l : ℕ} (hl : 0 < l) (c₀ : LevelCharacteristic g M) {τ : Pt g} (hτ : τ ∈ siegel g) :
    Sys (2 * (l : ℤ)) (zC (2 * l)) (un l c₀ τ) := by
  have : un l c₀ τ = fun a => (thetaNull₂ M τ c₀)⁻¹ * uC (2 * l) τ a := by ext a; rw [un, div_eq_inv_mul]
  rw [this]; exact ThetaNullArithmetic.sys_smul (system_thetaNulls_and_nullNonzeroInEachClass H hl hτ).1 _
theorem int_sys {F : Type} [Field F] (hM : 0 < M) (h4 : 4 ∣ M) {l : ℤ} (hl : l ≠ 0) {ζ : ℤ → F} {u : SymplecticIntVec g → F}
    (S : Sys (2 * l) ζ u) (s : Set F)
    (h : ∀ (b : SymplecticIntVec g) (c : LevelCharacteristic g M), (∀ i, 4 * ((c i : ℕ) : ℤ) = M * b i) → u (l • b) ∈ IC s) :
    (∀ k, ζ k ∈ IC s) ∧ ∀ a, 2 ^ g * u a ∈ IC s := by
  have h0 : 2 * l ≠ 0 := by omega
  refine ⟨fun k => ScaleAuxiliaryFunction.mem_IC_iff_forall_valuationSubring.2 fun O _ => (O.valuation_le_one_iff _).1 (ThetaNullArithmetic.v_zeta _ S h0 k).le,
    fun a => ScaleAuxiliaryFunction.mem_IC_iff_forall_valuationSubring.2 fun O hO => (O.valuation_le_one_iff _).1 (ThetaNullArithmetic.v_bound _ S h0 (fun x => ?_) a)⟩
  obtain ⟨c, b, k, e, hc⟩ := exists_levelCharacteristic_add_four_smul hM h4 ((2 : ℤ) • x)
  obtain ⟨j, hj⟩ := system_add_four_smul_eq_mul S b k
  rw [mul_comm, mul_smul, e, hj, map_mul, ThetaNullArithmetic.v_zeta _ S h0, one_mul]
  exact (O.valuation_le_one_iff _).2 (ScaleAuxiliaryFunction.mem_IC_iff_forall_valuationSubring.1 (h b c hc) O hO)

theorem isIntegralElem_aeval_iff_mem_ratIntegralClosure {σ L : Type} [Field L] [CharZero L] {T : σ → L} {a : L} :
    (MvPolynomial.aeval T : MvPolynomial σ ℚ →ₐ[ℚ] L).toRingHom.IsIntegralElem a ↔ a ∈ IntegralClosureRat T := by
  rw [ScaleAuxiliaryFunction.int_iff, ScaleAuxiliaryFunction.mem_integralClosureRat]
  refine ⟨fun h O h1 h2 => h O fun x => ?_, fun h O h1 => h O (fun i => by simpa using h1 (MvPolynomial.X i))
    fun q => by simpa using h1 (MvPolynomial.C q)⟩
  induction x using MvPolynomial.induction_on with
  | C q => simpa using h2 q
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul]; exact mul_mem hp (by simpa using h1 i)
theorem val_mem_ratIntegralClosure {σ L : Type} [Field L] [CharZero L] {T : σ → L} (φ : IntegralClosureRat T →+* ℂ) {a : L} (h : a ∈ IntegralClosureRat T) :
    val φ a ∈ IntegralClosureRat fun i => val φ (T i) := by
  obtain ⟨P, hP, e⟩ := isIntegralElem_aeval_iff_mem_ratIntegralClosure.2 h
  let j := (MvPolynomial.aeval T : MvPolynomial σ ℚ →ₐ[ℚ] L).toRingHom.codRestrict (IntegralClosureRat T) fun x =>
    isIntegralElem_aeval_iff_mem_ratIntegralClosure.1 (RingHom.isIntegralElem_map _)
  have h1 : P.eval₂ j ⟨a, h⟩ = 0 := Subtype.ext ((Polynomial.hom_eval₂ P j (IntegralClosureRat T).subtype _).trans e)
  have h2 : (MvPolynomial.aeval fun i => val φ (T i) : MvPolynomial σ ℚ →ₐ[ℚ] ℂ).toRingHom = φ.comp j :=
    MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i => by
      refine (MvPolynomial.aeval_X _ i).trans ((ScaleAuxiliaryFunction.val_of φ (ScaleAuxiliaryFunction.apply_mem_integralClosureRat T i)).trans (congrArg φ (Subtype.ext ?_)))
      exact (MvPolynomial.aeval_X T i).symm
  refine isIntegralElem_aeval_iff_mem_ratIntegralClosure.1 ⟨P, hP, ?_⟩
  rw [h2, ScaleAuxiliaryFunction.val_of φ h, ← Polynomial.hom_eval₂, h1, map_zero]
theorem is_val {L : Type} [Field L] {A : Subring L} (φ : A →+* ℂ) {I : Idx g M m} {X : ℕ} {ξ : Fin m → L}
    (hξ : ∀ i, ξ i ∈ A) {t : ThetaNullType g M} (h : IsOfThetaNullType I X ξ t) : IsOfThetaNullType I X (fun i => val φ (ξ i)) t := by
  rcases t with ⟨T, c₁⟩ | ⟨Z, a, c₁⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    refine ⟨h1, ?_, ?_, ?_, fun c => ?_⟩
    · rw [← ScaleAuxiliaryFunction.val_prod φ T fun c _ => hξ _, ← ScaleAuxiliaryFunction.val_mul φ (hξ _) (prod_mem fun c _ => hξ _), h2, ScaleAuxiliaryFunction.val_one]
    · rw [← ScaleAuxiliaryFunction.val_prod φ T fun c _ => hξ _, ← ScaleAuxiliaryFunction.val_mul φ (hξ _) (prod_mem fun c _ => hξ _), h3, ScaleAuxiliaryFunction.val_one]
    · exact (congrArg (val φ) h4).trans (ScaleAuxiliaryFunction.val_sub φ (hξ _) (hξ _))
    · exact (ScaleAuxiliaryFunction.val_sub φ (hξ _) (hξ _)).symm.trans ((congrArg (val φ) (h5 c)).trans (ScaleAuxiliaryFunction.val_mul φ (hξ _) (hξ _)))
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    refine ⟨h1, h2, h3, congrArg (val φ) h4, fun c => congrArg (val φ) (h5 c),
      fun c hc => (congrArg (val φ) (h6 c hc)).trans (ScaleAuxiliaryFunction.val_zero φ), fun c hc => ⟨?_, ?_⟩, h8⟩
    · rw [← ScaleAuxiliaryFunction.val_pow φ (hξ _), ← ScaleAuxiliaryFunction.val_pow φ (hξ _), ← ScaleAuxiliaryFunction.val_mul φ (pow_mem (hξ _) _) (hξ _), (h7 c hc).1]
    · rw [← ScaleAuxiliaryFunction.val_mul φ (hξ _) (hξ _), (h7 c hc).2, ScaleAuxiliaryFunction.val_one]

section
variable {d : Type} [Fintype d] {r : ℝ} {y : d → ℂ} {f f' : ℂ → ℂ}
theorem predicate_iff_characterization : IsAnalyticIntegralOnRay r y f ↔ AnalyticOnNhd ℂ f UpperHalfPlaneSet₃ ∧ ∀ u ∈ UpperHalfPlaneSet₃, f u ∈ IntegralClosureRat (ray r y u) := by
  refine ⟨fun ⟨a, P, b, c⟩ => ⟨a, fun u hu => isIntegralElem_aeval_iff_mem_ratIntegralClosure.1 ⟨P, b, c u hu⟩⟩, fun ⟨a, b⟩ => ⟨a, ThetaGaloisAction.one_poly
    (isOpen_lt continuous_const continuous_im) ((convex_halfSpace_im_gt 0).isConnected ⟨I, by simp⟩) ?_ a
    fun u hu => isIntegralElem_aeval_iff_mem_ratIntegralClosure.2 (b u hu)⟩⟩
  rintro (_ | i)
  · exact fun u _ => (ThetaGaloisAction.diff_ex.const_mul (r : ℂ)).analyticAt u
  · exact analyticOnNhd_const
theorem integralOnRay_fun_mul (h : IsAnalyticIntegralOnRay r y f) (h' : IsAnalyticIntegralOnRay r y f') : IsAnalyticIntegralOnRay r y fun u => f u * f' u :=
  predicate_iff_characterization.2 ⟨h.1.mul h'.1, fun u hu => mul_mem ((predicate_iff_characterization.1 h).2 u hu) ((predicate_iff_characterization.1 h').2 u hu)⟩
theorem integralOnRay_fun_sub (h : IsAnalyticIntegralOnRay r y f) (h' : IsAnalyticIntegralOnRay r y f') : IsAnalyticIntegralOnRay r y fun u => f u - f' u :=
  predicate_iff_characterization.2 ⟨h.1.sub h'.1, fun u hu => sub_mem ((predicate_iff_characterization.1 h).2 u hu) ((predicate_iff_characterization.1 h').2 u hu)⟩
theorem integralOnRay_fun_pow (h : IsAnalyticIntegralOnRay r y f) (k : ℕ) : IsAnalyticIntegralOnRay r y fun u => f u ^ k :=
  predicate_iff_characterization.2 ⟨h.1.pow k, fun u hu => pow_mem ((predicate_iff_characterization.1 h).2 u hu) k⟩
theorem integralOnRay_ratCast (q : ℚ) : IsAnalyticIntegralOnRay r y fun _ => (q : ℂ) := predicate_iff_characterization.2 ⟨analyticOnNhd_const, fun _ _ => ScaleAuxiliaryFunction.ratCast_mem_integralClosureRat _ q⟩
theorem integralOnRay_congr (h : IsAnalyticIntegralOnRay r y f) (e : ∀ u ∈ UpperHalfPlaneSet₃, f u = f' u) : IsAnalyticIntegralOnRay r y f' :=
  predicate_iff_characterization.2 ⟨h.1.congr (isOpen_lt continuous_const continuous_im) e, fun u hu => e u hu ▸ (predicate_iff_characterization.1 h).2 u hu⟩
theorem asymptoticExpAtImInfty_pow {q : ℚ} (h : AsymptoticExpAtImInfty f q) (k : ℕ) : AsymptoticExpAtImInfty (fun u => f u ^ k) (k * q) := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c ^ k, pow_ne_zero k hc, (h.pow k).congr fun u => ?_⟩
  rw [div_pow, ← zpow_natCast (ex _), ← ThetaGaloisAction.ex_zpow]; congr 2; push_cast; ring
theorem axis : Tendsto (fun t : ℝ => (t : ℂ) * I) atTop (comap im atTop) :=
  tendsto_comap_iff.2 (tendsto_id.congr fun t => by simp)
theorem tendsto_zero_of_asymptoticExpAtImInfty_pos {q : ℚ} (h : AsymptoticExpAtImInfty f q) (hq : 0 < q) : Tendsto (fun t : ℝ => f (t * I)) atTop (𝓝 0) := by
  obtain ⟨c, -, h⟩ := h
  have h1 : Tendsto (fun t : ℝ => ex (q * (t * I))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (r := 2 * Real.pi * q) (by positivity))).congr fun t => ?_
    simp [ThetaGaloisAction.norm_ex, mul_assoc]
  have := (h.comp axis).mul h1
  rw [mul_zero] at this
  exact this.congr fun t => div_mul_cancel₀ _ (ThetaGaloisAction.ex_ne _)
theorem exists_tendsto_ne_zero_of_asymptoticExpAtImInfty_zero (h : AsymptoticExpAtImInfty f 0) : ∃ c, c ≠ 0 ∧ Tendsto (fun t : ℝ => f (t * I)) atTop (𝓝 c) := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, hc, (h.comp axis).congr fun t => by simp [ThetaGaloisAction.ex_zero]⟩
theorem exists_tendsto_of_integralOnRay (pu : PeriodicAlgebraicAsymptotic) (h : IsAnalyticIntegralOnRay r y f) : ∃ c, Tendsto (fun t : ℝ => f (t * I)) atTop (𝓝 c) := by
  by_cases h0 : ∃ u ∈ UpperHalfPlaneSet₃, f u ≠ 0
  · obtain ⟨q, hq, a⟩ := pu d r y f h h0
    rcases hq.eq_or_lt with rfl | hq
    · exact let ⟨c, _, b⟩ := exists_tendsto_ne_zero_of_asymptoticExpAtImInfty_zero a; ⟨c, b⟩
    · exact ⟨0, tendsto_zero_of_asymptoticExpAtImInfty_pos a hq⟩
  · refine ⟨0, tendsto_const_nhds.congr' ((axis.eventually ev_Hc).mono fun t ht => ?_)⟩
    by_contra e; exact h0 ⟨_, ht, Ne.symm e⟩
end
theorem sym_coord_of_isSymm {τ : Pt g} (h : τ.IsSymm) : sym (upperTriangleCoords τ) = τ := by
  ext i j; simp only [sym, upperTriangleCoords, of_apply]; split_ifs
  exacts [rfl, h.apply i j]
theorem coord_sym (v : SymmetricCoordinateSpace g) : upperTriangleCoords (sym v) = v := by ext p; simp [sym, upperTriangleCoords, p.2]
theorem th_lim (tha : ThetaRationalCharAnalytic) {β : ℂ → SymmetricCoordinateSpace g} {b : SymmetricCoordinateSpace g} (h : Lim β b) (x : SymplecticIndex g → ℚ) :
    Tendsto (fun t : ℝ => th (sym (β (t * I))) x) atTop (𝓝 (th (sym b) x)) :=
  (tha g x b h.1).continuousAt.tendsto.comp h.2

end SiegelZilberPink.SiegelHeightBound.R
