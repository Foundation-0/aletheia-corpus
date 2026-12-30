import AbelianVarieties.EffectiveTheta.Torsion.Dense
import AbelianVarieties.EffectiveTheta.Torsion.Sections
import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.Torus
import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.ThetaCone.Statement

noncomputable section

namespace AbcNumberFields.ThetaHeights.TorusJoin

open Complex Matrix AnalyticThetaSeries.K ThetaBound MvPolynomial

variable {g : ℕ}

def characteristicFirst (M : ℕ) (c : Characteristic g M) : Fin g → ℂ := fun j => ((c.1 j : ℕ) : ℂ) / M

def characteristicSecond (M : ℕ) (c : Characteristic g M) : Fin g → ℂ := fun j => ((c.2 j : ℕ) : ℂ) / M

theorem thetaFunction_eq_theta {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (w : Fin g → ℂ)
    (c : Characteristic g M) :
    thetaFunction M τ w c = ex (characteristicFirst M c ⬝ᵥ τ *ᵥ characteristicFirst M c +
      2 * (characteristicFirst M c ⬝ᵥ (w + characteristicSecond M c))) *
      theta τ (w + τ *ᵥ characteristicFirst M c + characteristicSecond M c) := by
  unfold thetaFunction theta
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← ex_add₂]
  unfold ex
  set a := characteristicFirst M c with ha
  set b := characteristicSecond M c with hb
  have hu : (fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) = (fun i => (n i : ℂ)) + a := rfl
  have hz : (fun j => w j + ((c.2 j : ℕ) : ℂ) / M) = w + b := rfl
  simp only [hu, hz, two_nsmul, add_dotProduct, dotProduct_add, mulVec_add]
  rw [dotProduct_mulVec_comm_of_isSymm₂ hτ a (fun i => (n i : ℂ))]
  ring_nf

end AbcNumberFields.ThetaHeights.TorusJoin


noncomputable section

namespace AbcNumberFields.ThetaHeights.TorusJoin

open Complex Matrix AnalyticThetaSeries.K ThetaBound MvPolynomial

variable {g : ℕ}

theorem cx_fst_characteristicPoint {M : ℕ} (c : Characteristic g M) : cx (pt (n := Fin g) c).1 = characteristicFirst M c := by
  funext j; simp [cx, pt, characteristicFirst]

theorem cx_snd_characteristicPoint {M : ℕ} (c : Characteristic g M) : cx (pt (n := Fin g) c).2 = characteristicSecond M c := by
  funext j; simp [cx, pt, characteristicSecond]

theorem per_pt {M : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (c : Characteristic g M) :
    per Ω (pt c) = Ω *ᵥ characteristicFirst M c + characteristicSecond M c := by
  rw [per, cx_fst_characteristicPoint, cx_snd_characteristicPoint]

theorem hvec_eq_mul_thetaFunction {m : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (hΩ : Ω.IsSymm) (z : Fin g → ℂ)
    (c : Characteristic g m) :
    hvec m Ω z c = ex (-(characteristicFirst m c ⬝ᵥ characteristicSecond m c)) *
      thetaFunction m Ω ((m : ℂ) • z) c := by
  rw [thetaFunction_eq_theta hΩ, ← mul_assoc, ← ex_add₂, hvec, cx_fst_characteristicPoint, per_pt]
  congr 2
  · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring_nf
  · abel

theorem point_eq {N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : InSiegelHalfSpace₂ Ω) (a : V (Fin g)) (c : Characteristic g N) :
    point N Ω a c = ex (cx a.1 ⬝ᵥ per Ω a - characteristicFirst N c ⬝ᵥ characteristicSecond N c) *
      thetaFunction N Ω (per Ω a) c := by
  rw [point_eq_tr h, thetaFunction_eq_theta h.1, ← mul_assoc, ← ex_add₂, tr, ThetaSeriesValue, ← mul_assoc, ← ex_add₂]
  have hper : per Ω (a + pt c) = per Ω a + Ω *ᵥ characteristicFirst N c + characteristicSecond N c := by
    simp only [per, Prod.fst_add, Prod.snd_add, cx_add_eq, mulVec_add, cx_fst_characteristicPoint, cx_snd_characteristicPoint]; abel
  have hs : ((sym (pt c) a : ℝ) : ℂ) = cx (pt (n := Fin g) c).1 ⬝ᵥ cx a.2 - cx (pt (n := Fin g) c).2 ⬝ᵥ cx a.1 := by
    simp [sym, cx, dotProduct]
  rw [hper]
  congr 1
  rw [Complex.ofReal_one, one_mul, hs, Prod.fst_add, cx_add_eq, cx_fst_characteristicPoint, cx_snd_characteristicPoint]
  set x := characteristicFirst N c
  set y := characteristicSecond N c
  simp only [per, add_dotProduct, dotProduct_add]
  rw [dotProduct_mulVec_comm_of_isSymm₂ h.1 (cx a.1) x, dotProduct_comm (cx a.1) y]
  ring_nf

end AbcNumberFields.ThetaHeights.TorusJoin


noncomputable section

namespace AbcNumberFields.ThetaHeights.TorusJoin

open Complex Matrix AnalyticThetaSeries.K ThetaBound MvPolynomial

variable {g : ℕ}

theorem exists_per_eq {Ω : Matrix (Fin g) (Fin g) ℂ} (h : InSiegelHalfSpace₂ Ω) (z : Fin g → ℂ) : ∃ a : V (Fin g), per Ω a = z := by
  obtain ⟨P, hP⟩ := h.exists_equiv
  exact ⟨P.symm z, by rw [← hP]; simp⟩

theorem thetaVectorNonzeroEven : ThetaVectorNonzeroEven := by
  intro g N τ z hN hN2 hτ
  have h : InSiegelHalfSpace₂ τ := hτ
  obtain ⟨a, rfl⟩ := exists_per_eq h z
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (point_ne_zero h (even_iff_two_dvd.2 hN2) hN.ne' a)
  intro e
  apply hc
  have e' := congrFun e c
  simp only [thetaFunctionVector, Pi.zero_apply] at e'
  rw [point_eq h, e', mul_zero, Pi.zero_apply]

theorem halfPeriodsNoCommonZero : HalfPeriodsNoCommonZero := by
  intro g τ hτ z
  exact Function.ne_iff.1 (thetaVectorNonzeroEven g 2 τ z two_pos dvd_rfl hτ)

def characteristicLift {N : ℕ} (hN : 0 < N) (c : Characteristic g 2) : Characteristic g N :=
  (fun j => ⟨N / 2 * (c.1 j : ℕ), lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (c.1 j).isLt))
      (by omega)⟩,
    fun j => ⟨N / 2 * (c.2 j : ℕ), lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (c.2 j).isLt))
      (by omega)⟩)

theorem thetaFunction_lift {N : ℕ} (hN : 0 < N) (hN2 : 2 ∣ N) (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ)
    (c : Characteristic g 2) : thetaFunction N τ w (characteristicLift hN c) = thetaFunction 2 τ w c := by
  have key : ∀ x : ℕ, ((N / 2 * x : ℕ) : ℂ) / N = (x : ℂ) / 2 := by
    intro x
    obtain ⟨k, rfl⟩ := hN2
    have hk : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    rw [show 2 * k / 2 = k by omega]
    push_cast
    field_simp
  simp only [thetaFunction, characteristicLift, key]
  norm_num

end AbcNumberFields.ThetaHeights.TorusJoin


noncomputable section

namespace AbcNumberFields.ThetaHeights.TorusJoin

open Complex Matrix AnalyticThetaSeries.K ThetaBound MvPolynomial

variable {g : ℕ}

theorem thetaMapImmersionEven : ThetaMapImmersionEven := by
  intro g N τ z hN hN2 hτ
  have h : InSiegelHalfSpace₂ τ := hτ
  have dv : Differentiable ℂ (hvec 2 τ) := differentiableOn_univ.1
    (analyticOnNhd_hvec (E := Fin g → ℂ) isOpen_univ (Ω := fun _ => τ) (z := fun z => z)
      (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 2).differentiableOn
  have e2 : ∀ (c : Characteristic g 2) (w : Fin g → ℂ), thetaFunction 2 τ w c =
      ex (characteristicFirst 2 c ⬝ᵥ characteristicSecond 2 c) * hvec 2 τ ((2 : ℂ)⁻¹ • w) c := by
    intro c w
    rw [hvec_eq_mul_thetaFunction h.1, ← mul_assoc, ← ex_add₂, smul_smul]
    norm_num [ex]
  set D := fderiv ℂ (hvec 2 τ) ((2 : ℂ)⁻¹ • z) with hDdef
  have hd : ∀ (c : Characteristic g 2) (v : Fin g → ℂ),
      fderiv ℂ (fun w => thetaFunction N τ w (characteristicLift hN c)) z v =
        ex (characteristicFirst 2 c ⬝ᵥ characteristicSecond 2 c) * D ((2 : ℂ)⁻¹ • v) c := by
    intro c v
    have hf : (fun w => thetaFunction N τ w (characteristicLift hN c)) = fun w =>
        ex (characteristicFirst 2 c ⬝ᵥ characteristicSecond 2 c) * hvec 2 τ ((2 : ℂ)⁻¹ • w) c := by
      funext w; rw [thetaFunction_lift hN hN2, e2]
    have hi : HasFDerivAt (fun w : Fin g → ℂ => (2 : ℂ)⁻¹ • w) ((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ _) z :=
      ((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ (Fin g → ℂ)).hasFDerivAt
    have hD : HasFDerivAt (fun w => hvec 2 τ ((2 : ℂ)⁻¹ • w)) (D.comp ((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ _)) z :=
      (dv _).hasFDerivAt.comp z hi
    have hc : HasFDerivAt (fun w => ex (characteristicFirst 2 c ⬝ᵥ characteristicSecond 2 c) *
        hvec 2 τ ((2 : ℂ)⁻¹ • w) c) (ex (characteristicFirst 2 c ⬝ᵥ characteristicSecond 2 c) •
          ((ContinuousLinearMap.proj c).comp (D.comp ((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ _)))) z :=
      ((ContinuousLinearMap.proj c).hasFDerivAt.comp z hD).const_mul _
    rw [hf, hc.fderiv]
    simp
  rw [Fintype.linearIndependent_iff]
  intro l hl
  set t : Fin g → ℂ := (2 : ℂ)⁻¹ • fun j => l (some j) with ht
  have hDt : ∀ c : Characteristic g 2, D t c = ∑ j, l (some j) * D ((2 : ℂ)⁻¹ • Pi.single j 1) c := by
    intro c
    have : t = ∑ j, l (some j) • ((2 : ℂ)⁻¹ • (Pi.single j 1 : Fin g → ℂ)) := by
      rw [ht]; funext i; simp [Finset.sum_apply, Pi.single_apply, mul_comm]
    rw [this, map_sum]
    simp [Finset.sum_apply]
  have key : ∀ c : Characteristic g 2, l none * hvec 2 τ ((2 : ℂ)⁻¹ • z) c + D t c = 0 := by
    intro c
    have e := congrFun hl (characteristicLift hN c)
    simp only [Fintype.sum_option, Option.elim, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      thetaFunctionVector, Pi.zero_apply] at e
    rw [thetaFunction_lift hN hN2, e2] at e
    simp only [hd] at e
    rw [hDt]
    have hne := ex_ne_zero₂ (characteristicFirst 2 c ⬝ᵥ characteristicSecond 2 c)
    apply mul_left_cancel₀ hne
    rw [mul_zero, ← e, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      ring
  have hDt' : D t = (-l none) • hvec 2 τ ((2 : ℂ)⁻¹ • z) := by
    funext c
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination key c
  have t0 : t = 0 := h.eq_zero_of_fderiv_thetaVector_eq_smul hDt'
  have hs : ∀ j, l (some j) = 0 := by
    intro j
    have := congrFun t0 j
    simpa [ht] using this
  have hnone : l none = 0 := by
    have e := hl
    simp only [Fintype.sum_option, Option.elim, hs, zero_smul, Finset.sum_const_zero, add_zero] at e
    exact (smul_eq_zero.1 e).resolve_right (thetaVectorNonzeroEven g N τ z hN hN2 hτ)
  intro s
  cases s with
  | none => exact hnone
  | some j => exact hs j

end AbcNumberFields.ThetaHeights.TorusJoin


noncomputable section

namespace AbcNumberFields.ThetaHeights.TorusJoin

open Complex Matrix AnalyticThetaSeries.K ThetaBound MvPolynomial

variable {g : ℕ}

theorem eval_smul_of_isHomogeneous {ι : Type} {G : MvPolynomial ι ℂ} {k : ℕ} (hG : G.IsHomogeneous k) (r : ℂ)
    (x : ι → ℂ) : eval (r • x) G = r ^ k * eval x G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i ∈ d.support, d i = k := by
    have := hG (mem_support_iff.1 hd)
    simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

theorem per_torsion (Ω : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    per Ω (torsion M l) = torsionPoint Ω M l.1 l.2 := by
  funext i
  simp [per, torsion, lat, cx, torsionPoint, latticePoint, mulVec, dotProduct, Finset.mul_sum, mul_add]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem thetaTorsionDenseEven : ThetaTorsionDenseEven := by
  intro g N k hN hN2 hk
  refine ⟨N * k.factorial, Nat.mul_pos hN (Nat.factorial_pos k), fun τ G hτ hG hvan z => ?_⟩
  have h : InSiegelHalfSpace₂ τ := hτ
  by_contra hz
  set G' : MvPolynomial (Characteristic g N) ℂ :=
    bind₁ (fun c => C (ex (characteristicFirst N c ⬝ᵥ characteristicSecond N c)) * X c) G with hG'def
  have hG' : G'.IsHomogeneous k := by
    simpa using hG.aeval (fun c => C (ex (characteristicFirst N c ⬝ᵥ characteristicSecond N c)) * X c)
      (fun c => (isHomogeneous_X ℂ c).C_mul _)
  have ev : ∀ a : V (Fin g), eval (point N τ a) G' =
      ex (cx a.1 ⬝ᵥ per τ a) ^ k * eval (thetaFunctionVector N τ (per τ a)) G := by
    intro a
    rw [← eval_smul_of_isHomogeneous hG, hG'def]
    change eval₂Hom (RingHom.id ℂ) (point N τ a) (bind₁ _ G) = _
    rw [eval₂Hom_bind₁]
    change eval (fun c => eval (point N τ a)
      (C (ex (characteristicFirst N c ⬝ᵥ characteristicSecond N c)) * X c)) G = _
    refine congrArg (fun x => eval x G) ?_
    funext c
    simp only [eval_mul, eval_C, eval_X, Pi.smul_apply, smul_eq_mul, thetaFunctionVector, point_eq h,
      ← mul_assoc, ← ex_add₂]
    congr 2
    ring
  obtain ⟨a0, rfl⟩ := exists_per_eq h z
  set H : MvPolynomial (Fin 1 × ThetaIndex (Fin g) N) ℂ := rename (fun c : Characteristic g N => ((0 : Fin 1), c)) G'
    with hHdef
  have hw : H.IsWeightedHomogeneous (fun v : Fin 1 × ThetaIndex (Fin g) N => (Pi.single v.1 1 : Fin 1 → ℕ)) fun _ => k := by
    intro d hd
    have hH : H.IsHomogeneous k := hG'.rename_isHomogeneous
    have := hH hd
    funext j
    simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] at this
    rw [← this, Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Pi.smul_apply, Subsingleton.elim v.1 j, Pi.single_eq_same, smul_eq_mul, mul_one]
  obtain ⟨l, hl⟩ := torsionDense g N (N * k.factorial) k 1 τ {H} h (even_iff_two_dvd.2 hN2)
    (Nat.mul_pos hN (Nat.factorial_pos k)).ne' dvd_rfl
    (by rw [Finset.sum_singleton]; exact (totalDegree_rename_le _ _).trans hG'.totalDegree_le)
    (by
      intro H' hH'
      rw [Finset.mem_singleton] at hH'
      subst hH'
      refine ⟨⟨fun _ => k, hw⟩, fun _ => a0, ?_⟩
      rw [hHdef, eval_rename]
      change eval (point N τ a0) G' ≠ 0
      rw [ev]
      exact mul_ne_zero (pow_ne_zero _ (ex_ne_zero₂ _)) hz)
  have hl0 := hl H (Finset.mem_singleton_self _)
  rw [hHdef, eval_rename] at hl0
  change eval (point N τ (torsion (N * k.factorial) (l 0))) G' ≠ 0 at hl0
  rw [ev, per_torsion, hvan, mul_zero] at hl0
  exact hl0 rfl

end AbcNumberFields.ThetaHeights.TorusJoin
