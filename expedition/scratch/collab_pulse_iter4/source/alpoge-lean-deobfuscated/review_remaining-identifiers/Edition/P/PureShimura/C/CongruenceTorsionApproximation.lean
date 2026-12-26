/- Reading edition
Develops congruence torsion approximation for automorphisms of a lattice Lie algebra,
combining ring-hom compatibility of Killing data, ℓ-adic density of rationals and eventual
integrality to approximate semisimple automorphisms by congruence-level elements.
-/

import P.PureShimura.P.PadicFrameReductionData
import P.PureShimura.L.LevelThreeCongruenceApproximation
import P.PureShimura.S.SpecialPointDensityCriterion

set_option autoImplicit false
noncomputable section
namespace PureShimura2.E.TorsionApproximation
open Matrix Filter Topology IsUltrametricDist PureShimura2.L
open Transfer4 (queryKey Lower2 Eqv)
variable {n : ℕ} {L : LieLattice2 n} {l : ℕ}

theorem ad_map_ringHom {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (x : Vec2 n R) :
    f.mapMatrix (ad L R x) = ad L R' fun i => f (x i) := by
  ext p q; simp [ad, Matrix.sum_apply]
theorem killingMatrix_mapMatrix {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') : f.mapMatrix (killingMatrix2 L R) = killingMatrix2 L R' := by
  ext p q; simp [killingMatrix2]
theorem mapMatrix_mulVec {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (A : SquareMatrix n R) (x : Vec2 n R) :
    (f.mapMatrix A *ᵥ fun i => f (x i)) = fun i => f ((A *ᵥ x) i) := by
  ext p; simp [mulVec, dotProduct]

theorem eventually_posDef_near_period {y : Vec2 n ℝ} (h : y ∈ periodPoints2 L) : ∀ᶠ t in 𝓝 y, (-(killingMatrix2 L ℝ * twistMatrix L t)).PosDef := by
  have c0 : Continuous (ad L ℝ) := (adLinear L ℝ).continuous_on_pi
  have c1 : Continuous fun z : Vec2 n ℝ × Vec2 n ℝ => z.2 ⬝ᵥ (-(killingMatrix2 L ℝ * twistMatrix L z.1)) *ᵥ z.2 :=
    continuous_snd.dotProduct ((continuous_const.mul (continuous_const.add
      (((c0.comp continuous_fst).pow 2).const_smul (2 : ℝ)))).neg.matrix_mulVec continuous_snd)
  filter_upwards [(isCompact_sphere (0 : Vec2 n ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun t x => 0 < x ⬝ᵥ (-(killingMatrix2 L ℝ * twistMatrix L t)) *ᵥ x) fun x hx => (c1.tendsto (y, x)).eventually (lt_mem_nhds (by
      simpa [twistMatrix] using h.2.dotProduct_mulVec_pos (x := x) (by rintro rfl; simp at hx)))] with t ht
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x x0 => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_neg, transpose_mul, killing_matrix_transpose, twistMatrix, transpose_add,
      transpose_one, transpose_smul, pow_two, transpose_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc, ad_transpose_killing,
      mul_neg, ← mul_assoc, ad_transpose_killing, neg_mul, neg_neg, mul_assoc, one_mul, mul_one]
  · have p := norm_pos_iff.2 x0
    have := ht (‖x‖⁻¹ • x) (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ p.ne'])
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
    simpa using pos_of_mul_pos_left2 (pos_of_mul_pos_left2 this (inv_pos.2 p)) (inv_pos.2 p)
where pos_of_mul_pos_left2 {a b : ℝ} (h : 0 < a * b) (h' : 0 < a) : 0 < b := (mul_pos_iff_of_pos_left h').1 h

theorem exists_factor_of_ker_le2 {A B : SquareMatrix n ℚ} (h : ∀ x, A *ᵥ x = 0 → B *ᵥ x = 0) : ∃ C, B = C * A := by
  obtain ⟨g, hg⟩ := A.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨G, hG⟩ := g.exists_extend
  refine ⟨B * LinearMap.toMatrix' G, matrix_ext_of_dot_mul_vec fun u x => ?_⟩
  have e1 : G (A *ᵥ x) = g ⟨_, x, rfl⟩ := LinearMap.congr_fun hG ⟨_, x, rfl⟩
  have e2 : A *ᵥ g ⟨_, x, rfl⟩ = A *ᵥ x := congrArg Subtype.val (LinearMap.congr_fun hg ⟨_, x, rfl⟩)
  have e3 := h (x - g ⟨_, x, rfl⟩) (by rw [mulVec_sub, e2, sub_self])
  rw [mulVec_sub, sub_eq_zero] at e3
  rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, e1, e3]

theorem supportedOn_pow {R : Type} [CommRing R] {S : Subring R} {A : SquareMatrix n R} (h : Support2 S A) (k : ℕ) : Support2 S (A ^ k) := by
  induction k with
  | zero => intro i j; rw [pow_zero, one_apply]; split_ifs; exacts [S.one_mem, S.zero_mem]
  | succ k ih => rw [pow_succ]; exact ih.mul h

theorem eventually_pow_mul_domainAction {τ : SquareMatrix n ℚ} (h : Support2 (integersAwayFrom l) τ) : ∀ᶠ j : ℕ in atTop, ∃ A, domainActionMatrix ℚ A = ((l ^ j : ℕ) : ℚ) • τ := by
  have k : ∀ᶠ j : ℕ in atTop, ∀ a b, ∃ z : ℤ, (z : ℚ) = (l : ℚ) ^ j * τ a b := eventually_all.2 fun a => eventually_all.2 fun b => by
    obtain ⟨j, z, e⟩ := h a b
    refine eventually_atTop.2 ⟨j, fun j' hj => ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact ⟨l ^ d * z, by push_cast; rw [← e]; ring⟩
  filter_upwards [k] with j hj
  choose A hA using hj
  exact ⟨of A, Matrix.ext fun a b => by simpa using hA a b⟩

theorem exists_pow_denominator_bound (relativeMass : 0 < l) {τ τ' : SquareMatrix n ℚ} (i : τ * τ' = 1) (h : Support2 (integersAwayFrom l) τ) (h' : Support2 (integersAwayFrom l) τ') : ∃ j, Lower2 (l ^ j) τ := by
  obtain ⟨j, ⟨A, a⟩, B, b⟩ := ((eventually_pow_mul_domainAction h).and (eventually_pow_mul_domainAction h')).exists
  exact ⟨j, by positivity, det_ne_zero_of_right_inverse i, A, B, a, by rw [inv_eq_right_inv i]; exact b⟩

theorem exists_pow_congruent_one {M : ℕ} (M0 : 0 < M) (c : M.Coprime l) {τ τ' : SquareMatrix n ℚ} (i : τ * τ' = 1) (h : Support2 (integersAwayFrom l) τ) (h' : Support2 (integersAwayFrom l) τ') :
    ∃ m, 0 < m ∧ Eqv l M (τ ^ m) 1 := by
  obtain ⟨j, ⟨A, a⟩, B, b⟩ := ((eventually_pow_mul_domainAction h).and (eventually_pow_mul_domainAction h')).exists
  haveI : NeZero M := ⟨M0.ne'⟩
  obtain ⟨E, hE⟩ : ∃ E : SquareMatrix n ℤ, E = ((l ^ j : ℕ) : ℤ) • 1 := ⟨_, rfl⟩
  have e0 : ∀ (R : Type) [CommRing R], domainActionMatrix R E = ((l ^ j : ℕ) : R) • 1 := fun R _ => by rw [hE, map_zsmul2, map_one, Int.cast_natCast]
  have e1 : A * B = E * E := Matrix.map_injective (Int.cast_injective (α := ℚ)) (show domainActionMatrix ℚ _ = domainActionMatrix ℚ _ by
    rw [map_mul, map_mul, a, b, e0, smul_mul_smul_comm, smul_mul_smul_comm, i, one_mul])
  have hEIsUnit : IsUnit (domainActionMatrix (ZMod M) E) := by
    rw [e0, ← Algebra.algebraMap_eq_smul_one]
    exact ((ZMod.isUnit_iff_coprime _ M).2 (c.symm.pow_left j)).map _
  have hAIsUnit : IsUnit (domainActionMatrix (ZMod M) A) := by
    have := hEIsUnit.mul hEIsUnit
    rw [← map_mul, ← e1, map_mul, isUnit_iff_isUnit_det, det_mul] at this
    exact (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_left this)
  have hUnitPowCardEqOne : ∀ X : SquareMatrix n (ZMod M), IsUnit X → X ^ Nat.card (SquareMatrix n (ZMod M))ˣ = 1 := by
    rintro _ ⟨u, rfl⟩
    rw [← Units.val_pow_eq_pow_val, pow_card_eq_one', Units.val_one]
  refine ⟨Nat.card (SquareMatrix n (ZMod M))ˣ, Nat.card_pos, ?_⟩
  generalize Nat.card (SquareMatrix n (ZMod M))ˣ = m at hUnitPowCardEqOne
  have e2 : domainActionMatrix (ZMod M) (A ^ m - E ^ m) = 0 := by rw [map_sub, map_pow, map_pow, hUnitPowCardEqOne _ hAIsUnit, hUnitPowCardEqOne _ hEIsUnit, sub_self]
  choose C hC using fun p q => (ZMod.intCast_zmod_eq_zero_iff_dvd ((A ^ m - E ^ m) p q) M).1 (congrFun (congrFun e2 p) q)
  have e3 := congrArg (domainActionMatrix ℚ) (show A ^ m - E ^ m = (M : ℤ) • (of C : SquareMatrix n ℤ) from Matrix.ext hC)
  rw [map_sub, map_pow, map_pow, a, e0, map_zsmul2, smul_pow, smul_pow, one_pow, ← smul_sub, Nat.cast_pow, ← pow_mul,
    Int.cast_natCast] at e3
  exact ⟨_, _, e3⟩

variable [Fact l.Prime]

theorem exists_rat_point_near {y : Vec2 n ℝ} {a : Vec2 n ℚ_[l]} {U : Set (Vec2 n ℝ)} {V : Set (Vec2 n ℚ_[l])} (hU : U ∈ 𝓝 y) (hV : V ∈ 𝓝 a) :
    ∃ t : Vec2 n ℚ, (fun i => (t i : ℝ)) ∈ U ∧ (fun i => (t i : ℚ_[l])) ∈ V := by
  have d1 : DenseRange fun (t : Vec2 n ℚ) i => (t i : ℝ) := DenseRange.piMap fun _ => Rat.denseRange_cast
  have d2 : DenseRange fun (t : Vec2 n ℚ) i => (t i : ℚ_[l]) := DenseRange.piMap fun _ => Padic.denseRange_ratCast l
  obtain ⟨t₁, m₁⟩ := d1.mem_nhds (interior_mem_nhds.2 hU)
  obtain ⟨t₂, m₂⟩ := d2.mem_nhds (interior_mem_nhds.2 hV)
  have r : Tendsto (fun k : ℕ => (1 + (l : ℝ) ^ k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : l.Prime).one_lt)))
  have r' : Tendsto (fun k : ℕ => (1 + (l : ℚ_[l]) ^ k)⁻¹) atTop (𝓝 1) := by
    simpa using ((tendsto_pow_prime_zero (l := l)).const_add 1).inv₀ (by simp)
  have k1_2 : Tendsto (fun (k : ℕ) i => ((t₁ i + (1 + (l : ℚ) ^ k)⁻¹ * (t₂ i - t₁ i) : ℚ) : ℝ)) atTop (𝓝 fun i => (t₁ i : ℝ)) :=
    tendsto_pi_nhds.2 fun i => by simpa using (r.mul_const ((t₂ i : ℝ) - t₁ i)).const_add (t₁ i : ℝ)
  have k2 : Tendsto (fun (k : ℕ) i => ((t₁ i + (1 + (l : ℚ) ^ k)⁻¹ * (t₂ i - t₁ i) : ℚ) : ℚ_[l])) atTop
      (𝓝 fun i => (t₂ i : ℚ_[l])) :=
    tendsto_pi_nhds.2 fun i => by simpa using (r'.mul_const ((t₂ i : ℚ_[l]) - t₁ i)).const_add (t₁ i : ℚ_[l])
  obtain ⟨k, h1, h2⟩ := ((k1_2.eventually (mem_interior_iff_mem_nhds.1 m₁)).and (k2.eventually (mem_interior_iff_mem_nhds.1 m₂))).exists
  exact ⟨_, h1, h2⟩

theorem tor {J : Vec2 n ℝ} (hIndexJ : J ∈ periodPoints2 L) {w : SquareMatrix n ℚ_[l]} {t : Vec2 n ℚ_[l]} (a : harm L w) (d : ‖w - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2)
    (f : w *ᵥ t = t) : ∃ y, ad L ℚ_[l] t *ᵥ y = 0 ∧ (∀ z, ad L ℚ_[l] y *ᵥ z = 0 → w *ᵥ z = z) ∧
      ∀ s, harm L s → s *ᵥ y = y → w * s = s * w := by
  obtain ⟨b, X, a1, a2, a3⟩ := size2 (l := l) d
  obtain ⟨y, rfl⟩ := LevelThreeApproximation.shiftDerivation hIndexJ X _ b (fun k => ⟨pow_ne_zero k relativeMass, by rw [a1]; exact isAut_pow a _⟩) tendsto_pow_prime_zero a2
  refine ⟨y, ?_, fun z hz => ?_, fun s hs e => log_mul_le d a1 a2 (by rw [hs y, e])⟩
  · have k : ∀ k, b k * (of fun i _ => t i : SquareMatrix n ℚ_[l]) = 0 := fun k => by
      have := pow_mulVec_eq_of_fixed f (l ^ k)
      rw [← a1, add_mulVec, one_mulVec, add_eq_left, smul_mulVec, smul_eq_zero_iff_right (pow_ne_zero k relativeMass)] at this
      exact Matrix.ext fun i _ => congrFun this i
    have := tendsto_nhds_unique (a2.mul_const (of fun i _ => t i)) (tendsto_const_nhds.congr fun i => (k i).symm)
    rw [ad_mul_vec_antisymm, neg_eq_zero]
    exact funext fun i => congrFun (congrFun this i) i
  · have e1 := a3 (of fun i _ => z i) (Matrix.ext fun i _ => congrFun hz i)
    have e2 : (w - 1) *ᵥ z = 0 := funext fun i => congrFun (congrFun e1 i) i
    rwa [sub_mulVec, one_mulVec, sub_eq_zero] at e2

theorem exists_adic_approximation (D : Datum2) (mk : extendLie D.n) {M : ℕ} (M0 : 0 < M) (c : M.Coprime l) {t : Vec2 D.n ℚ} {x : Vec2 D.n ℝ} (hx : x ∈ D.X)
    (hAdKernel : (ad D.L ℝ fun i => (t i : ℝ)) *ᵥ x = 0) (pd : (-(killingMatrix2 D.L ℝ * twistMatrix D.L fun i => (t i : ℝ))).PosDef)
    {s s' : SquareMatrix D.n ℚ_[l]} (i : s * s' = 1) (a : harm D.L s) (h : ∀ z, (ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ z = 0 → s *ᵥ z = z ∧
      ∀ z', (ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ z' = 0 → ad D.L ℚ_[l] z *ᵥ z' = 0) {ε : ℝ} (e : 0 < ε) :
    ∃ τ ∈ UniformResiduesBelowDepth D l M, ∃ (j : ℕ) (w : SquareMatrix D.n ℚ_[l]), 0 < j ∧ W.reindexRat τ x = x ∧ harm D.L w ∧ ‖w - 1‖ < ε ∧ toPadicSquareMatrix τ = s ^ j * w ∧
      s * w = w * s := by
  obtain ⟨⟨d, d0⟩, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) t
  choose T hT using hd
  replace d0 := nonZeroDivisors.ne_zero d0
  have hCastTEqSmul : ∀ (K : Type) [Field K] [CharZero K], (fun i => (T i : K)) = (d : K) • fun i => (t i : K) := fun K _ _ =>
    funext fun i => by simpa using congrArg (Rat.cast : ℚ → K) (hT i)
  have hCastKillingProduct : ∀ (K : Type) [Field K] [CharZero K], domainActionMatrix K (-(killingMatrix2 D.L ℤ * ((d * d) • 1 + (2 : ℤ) • ad D.L ℤ T ^ 2))) =
      ((d : K) * d) • -(killingMatrix2 D.L K * twistMatrix D.L fun i => (t i : K)) := fun K _ _ => by
    have := ad_map_ringHom (L := D.L) (Int.castRingHom K) T
    simp only [eq_intCast] at this
    rw [map_neg, map_mul, map_add, map_zsmul2, map_zsmul2, map_one, map_pow, killingMatrix_mapMatrix, this, hCastTEqSmul, ad_smul, twistMatrix, smul_pow]
    simp only [mul_add, mul_smul_comm]
    push_cast
    module
  have st := (h _ (ad_mulVec_self _)).1
  have i' := mul_eq_one_comm.1 i
  have p2 : 0 < ‖(l : ℚ_[l])‖ ^ 2 := pow_pos hrZeroCond 2
  obtain ⟨τ, τ', k, j, w, hTau15, hMulInv12, hTauCondition, hTauGram, hAnalyticOn, hTauAction, hLtBound2, hEvalSingle⟩ := exists_rational_aut_approx_padic_pow (l := l) mk
    (Q := -(killingMatrix2 D.L ℤ * ((d * d) • 1 + (2 : ℤ) • ad D.L ℤ T ^ 2)))
    (by rw [hCastKillingProduct]; exact pd.smul (mul_self_pos.2 (Int.cast_ne_zero.2 d0))) T i' a (by rw [hCastTEqSmul, mulVec_smul, st]) (by
      have e1 := harm.twistMatrix (y := fun i => (t i : ℚ_[l])) a i
      rw [st] at e1
      rw [hCastKillingProduct, mul_smul_comm, smul_mul_assoc, mul_neg, neg_mul]
      conv_lhs => rw [e1]
      rw [mul_assoc, mul_assoc, mul_assoc, i', mul_one, ← mul_assoc, ← mul_assoc, a.killingMatrix2 i]) (lt_min e p2)
  have hSPrimeFixesCastT : (s' *ᵥ fun i => (t i : ℚ_[l])) = fun i => (t i : ℚ_[l]) := by
    conv_lhs => rw [← st, mulVec_mulVec, i', one_mulVec]
  have hTauFixesT : τ *ᵥ t = t := by
    rw [hCastTEqSmul, mulVec_smul] at hTauAction
    exact smul_right_injective _ (Int.cast_ne_zero.2 d0) hTauAction
  have hTauCastFix : (ratMatrixCastHom ℚ_[l] τ *ᵥ fun i => (t i : ℚ_[l])) = fun i => (t i : ℚ_[l]) := by
    have := mapMatrix_mulVec (Rat.castHom ℚ_[l]) τ t
    rwa [hTauFixesT] at this
  have hHomog12 : harm D.L w := hEvalSingle ▸ ((isAut_pow (a.inv2 i) _).mul (isAut_map_ringHom _ hAnalyticOn)).mul (isAut_pow a _)
  obtain ⟨y, hYCondition, y2, hYCompat⟩ := tor D.mem hHomog12 (hLtBound2.trans_le (min_le_right _ _)).le (t := fun i => (t i : ℚ_[l])) (by
    rw [hEvalSingle, ← mulVec_mulVec, ← mulVec_mulVec, pow_mulVec_eq_of_fixed st, hTauCastFix, pow_mulVec_eq_of_fixed hSPrimeFixesCastT])
  have cm : Commute s w := (hYCompat s a (h y hYCondition).1).symm
  have hPowEq22 : ratMatrixCastHom ℚ_[l] τ = s ^ j * w := by
    have e1 : s ^ (k + j) * w * s' ^ k = ratMatrixCastHom ℚ_[l] τ := by
      rw [hEvalSingle, ← mul_assoc, ← mul_assoc, pow_mul_pow_eq_one _ i, one_mul, mul_assoc, pow_mul_pow_eq_one _ i, mul_one]
    rw [← e1, add_comm, pow_add, mul_assoc (s ^ j), (cm.pow_left k).eq, ← mul_assoc, mul_assoc, pow_mul_pow_eq_one _ i, mul_one]
  obtain ⟨C, hC⟩ := exists_factor_of_ker_le2 (A := ad D.L ℚ t) (B := τ - 1) fun z hz => by
    have k1_2 := mapMatrix_mulVec (Rat.castHom ℚ_[l]) (ad D.L ℚ t) z
    rw [hz, ad_map_ringHom] at k1_2
    replace k1_2 : ((ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ fun i => (z i : ℚ_[l])) = 0 := k1_2.trans (funext fun _ => map_zero _)
    have k2 : (ratMatrixCastHom ℚ_[l] τ *ᵥ fun i => (z i : ℚ_[l])) = _ := mapMatrix_mulVec (Rat.castHom ℚ_[l]) τ z
    rw [hPowEq22, ← mulVec_mulVec, y2 _ ((h y hYCondition).2 _ k1_2), pow_mulVec_eq_of_fixed (h _ k1_2).1] at k2
    rw [sub_mulVec, one_mulVec, sub_eq_zero]
    exact funext fun i => (Rat.castHom ℚ_[l]).injective (congrFun k2 i).symm
  have hRealTauFixesX : ratMatrixCastHom ℝ τ *ᵥ x = x := by
    have := congrArg (fun A => ratMatrixCastHom ℝ A *ᵥ x) hC
    simp only [map_sub, map_mul, map_one, ad_map_ringHom, ← mulVec_mulVec, sub_mulVec, one_mulVec, eq_ratCast, hAdKernel, mulVec_zero] at this
    exact sub_eq_zero.1 this
  obtain ⟨m, m0, hm⟩ := exists_pow_congruent_one M0 c hMulInv12 hTauCondition hTauGram
  have im := pow_mul_pow_eq_one m hMulInv12
  have fx : ratMatrixCastHom ℝ (τ ^ m) *ᵥ x = x := by rw [map_pow]; exact pow_mulVec_eq_of_fixed hRealTauFixesX m
  refine ⟨τ ^ m, ⟨⟨isAut_pow hAnalyticOn m, fun z hz => ?_⟩, exists_pow_denominator_bound (Fact.out : l.Prime).pos im (supportedOn_pow hTauCondition m) (supportedOn_pow hTauGram m), hm⟩, j * m, w ^ m,
    mul_pos hTau15 m0, fx, isAut_pow hHomog12 m, (norm_pow_sub_one_le2 ((hLtBound2.trans_le (min_le_right _ _)).le.trans (pow_le_one₀ hrZeroCond.le trace_duality_and_real_span.le)) m).trans_lt
      (hLtBound2.trans_le (min_le_left _ _)), ?_, (cm.pow_right m).eq⟩
  · exact R.mulVec_mem_domain_of_translate (isAut_map_ringHom (Rat.castHom ℝ) (isAut_pow hAnalyticOn m)) (g' := ratMatrixCastHom ℝ (τ' ^ m)) (by rw [← map_mul, im, map_one])
      (connectedComponentIn_subset _ _ hx) (fx.symm ▸ hx) (show z ∈ connectedComponentIn _ x from connectedComponentIn_eq hx ▸ hz)
  · show ratMatrixCastHom ℚ_[l] (τ ^ m) = _
    rw [map_pow, hPowEq22, (cm.pow_left j).mul_pow, ← pow_mul]

def KernelSquareTorsionApproximation : Prop := ∀ (D : Datum2) (l : ℕ) [Fact l.Prime] (M : ℕ) (s : SquareMatrix D.n ℚ_[l]) (a : Vec2 D.n ℚ_[l]), 0 < M → M.Coprime l →
  Lie.isAutomorphismMatrix D.L s → (∀ x, ad D.L ℚ_[l] a *ᵥ ad D.L ℚ_[l] a *ᵥ x = 0 → ad D.L ℚ_[l] a *ᵥ x = 0) →
  (∀ b, ad D.L ℚ_[l] a *ᵥ b = 0 → s *ᵥ b = b ∧
    ∀ b', ad D.L ℚ_[l] a *ᵥ b' = 0 → ad D.L ℚ_[l] b *ᵥ b' = 0) → ∀ ε > 0, ∃ τ ∈ UniformResiduesBelowDepth D l M, ∃ (j : ℕ) (v v' : SquareMatrix D.n ℚ_[l]),
      0 < j ∧ (∃ x ∈ D.X, W.reindexRat τ x = x) ∧ Lie.isAutomorphismMatrix D.L v ∧ Lie.isAutomorphismMatrix D.L v' ∧ FormAlgebra ε v 1 ∧ FormAlgebra ε v' 1 ∧ toPadicSquareMatrix τ * v = v * s ^ j * v' ∧
        s * v' = v' * s

omit [Fact l.Prime] in
theorem of_basis_and_gram_bounds (gatherAt : Siegel2.AdaptedPolynomialBasis) (routing_lower_bound : Siegel2.GramDeterminantBounds) : KernelSquareTorsionApproximation := by
  intro D l _ M s a M0 c as sp h ε e
  have e1 : 0 < min ε 1 := lt_min e one_pos
  have hBaseMemX : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have hTopInclusionContinuous : Continuous fun t : Vec2 D.n ℝ => (⟨t, trivial⟩ : (⊤ : Submodule ℝ (Vec2 D.n ℝ))) := continuous_id.subtype_mk _
  obtain ⟨t, ⟨⟨x, -, hx, -, hAdKernel⟩, pd⟩, v, a', hVCondition, hVBound, ta, hKernelTransfer⟩ := exists_rat_point_near
    (((hTopInclusionContinuous.tendsto D.y₀).eventually (eventually_exists_annihilated_point (V := ⊤) hBaseMemX (fun _ _ _ _ => trivial) trivial univ_mem)).and (eventually_posDef_near_period D.mem))
    (exists_integral_conjugate sp (fun b b' m m' => (h b m).2 b' m') e1)
  obtain ⟨v', hMulInv12, hVPrimeCondition, hVPrimeBound⟩ := exists_inverse_norm_le_one (hVBound.trans_le (min_le_right _ _))
  obtain ⟨s', is⟩ := as.1.exists_right_inv
  have hVPrimeMulVEqOne := mul_eq_one_comm.1 hMulInv12
  have hVPrimeMulVCancel : ∀ X : SquareMatrix D.n ℚ_[l], v' * (v * X) = X := fun X => by rw [← mul_assoc, hVPrimeMulVEqOne, one_mul]
  have hVMulVPrimeCancel : ∀ X : SquareMatrix D.n ℚ_[l], v * (v' * X) = X := fun X => by rw [← mul_assoc, hMulInv12, one_mul]
  have hAdKernelTransfer : ∀ z, (ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ z = 0 → ad D.L ℚ_[l] a *ᵥ v' *ᵥ z = 0 := fun z hz => hKernelTransfer _ (by
    have := (hVCondition.inv2 hMulInv12).monoElt (v *ᵥ a') z
    rwa [mulVec_mulVec a', hVPrimeMulVEqOne, one_mulVec, ← ta, hz, mulVec_zero, eq_comm] at this)
  obtain ⟨τ, tauPrime, j, w, hTau15, fx, hHomog12, hLtBound2, hPowEq22, cm⟩ := exists_adic_approximation D (R.finite_order_congruent_four_eq_id gatherAt routing_lower_bound _) M0 c hx hAdKernel pd (s := v * s * v') (s' := v * s' * v')
    (by rw [mul_assoc, mul_assoc v s', hVPrimeMulVCancel, mul_assoc, ← mul_assoc s, is, one_mul, hMulInv12]) ((hVCondition.mul as.2).mul (hVCondition.inv2 hMulInv12))
    (fun z hz => ⟨by rw [← mulVec_mulVec, ← mulVec_mulVec, (h _ (hAdKernelTransfer z hz)).1, mulVec_mulVec, hMulInv12, one_mulVec], fun z' hz' => by
      have := hVCondition.monoElt (v' *ᵥ z) (v' *ᵥ z')
      rwa [(h _ (hAdKernelTransfer z hz)).2 _ (hAdKernelTransfer z' hz'), mulVec_zero, mulVec_mulVec z, mulVec_mulVec z', hMulInv12, one_mulVec, one_mulVec,
        eq_comm] at this⟩) e1
  have d' : ‖v' * w * v - 1‖ < min ε 1 := by
    rw [show v' * w * v - 1 = v' * (w - 1) * v by rw [mul_sub, sub_mul, mul_one, hVPrimeMulVEqOne]]
    exact ((hProd5 hVPrimeCondition _).trans (norm_mul_le_of_norm_le_one hVPrimeBound _)).trans_lt hLtBound2
  obtain ⟨u, hMulUEqOne, -⟩ := exists_inverse_norm_le_one (d'.trans_le (min_le_right _ _))
  have pj : ∀ j : ℕ, (v * s * v') ^ j = v * s ^ j * v' := fun j => by
    induction j with
    | zero => rw [pow_zero, pow_zero, mul_one, hMulInv12]
    | succ j ih => rw [pow_succ, pow_succ, ih]; simp only [mul_assoc, hVPrimeMulVCancel]
  refine ⟨τ, tauPrime, j, v, v' * w * v, hTau15, ⟨x, hx, fx⟩, ⟨IsUnit.of_mul_eq_one _ hMulInv12, hVCondition⟩,
    ⟨IsUnit.of_mul_eq_one _ hMulUEqOne, ((hVCondition.inv2 hMulInv12).mul hHomog12).mul hVCondition⟩, (norm_lt_iff_entries e).1 (hVBound.trans_le (min_le_left _ _)),
    (norm_lt_iff_entries e).1 (d'.trans_le (min_le_left _ _)), ?_, ?_⟩
  · rw [hPowEq22, pj]; simp only [mul_assoc]
  · have := congrArg (fun X => v' * (X * v)) cm
    simpa only [mul_assoc, hVPrimeMulVCancel, hVPrimeMulVEqOne, mul_one] using this

omit [Fact l.Prime] in
theorem tau2 (gatherAt : Siegel2.AdaptedPolynomialBasis) (routing_lower_bound : Siegel2.GramDeterminantBounds) : SemisimpleTorsionApproximation := fun D l _ M s a M0 c as sp =>
  of_basis_and_gram_bounds gatherAt routing_lower_bound D l M s a M0 c as fun _ => mulVec_eq_zero_of_sq_separable sp

end PureShimura2.E.TorsionApproximation
