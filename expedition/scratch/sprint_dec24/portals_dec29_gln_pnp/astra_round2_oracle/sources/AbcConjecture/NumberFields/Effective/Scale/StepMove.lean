import AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites
import AbcConjecture.NumberFields.Effective.Scale.Arithmetic

open scoped NNReal
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact

theorem dist_nu_natSmul_le {A : Arith} (q : Nat.Primes) (m : ℕ) (x y : A.M.F) :
    dist ((A.pl q).nu ((m : ℝ≥0) • x)) ((A.pl q).nu ((m : ℝ≥0) • y)) ≤ m * dist x y := by
  refine ((A.pl q).nu_ray_laws _ _).1.trans ?_
  rw [Fil.centering_smul, Fil.centering_smul, HCone.dist_smul, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (Fil.dist_centered_le₂ (A.pl q).mass_one x y) (Nat.cast_nonneg m)

theorem dist_inv_natSmul {A : Arith} {k : ℕ} (hk : k ≠ 0) (x z : A.M.F) :
    dist x ((k : ℝ≥0)⁻¹ • z) = (k : ℝ)⁻¹ * dist ((k : ℝ≥0) • x) z := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  conv_lhs => rw [← one_smul ℝ≥0 x, ← inv_mul_cancel₀ hk', mul_smul]
  rw [HCone.dist_smul, NNReal.coe_inv, NNReal.coe_natCast]

theorem dist_inv_natSmul_le {A : Arith} {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : 1 ≤ e) {x z : A.M.F}
    (h : dist ((k : ℝ≥0) • x) z ≤ k * e + k * (2 * e) + 1) : dist x ((k : ℝ≥0)⁻¹ • z) ≤ 4 * e := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [dist_inv_natSmul (by omega) x z, inv_mul_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul hk1 he zero_le_one (by linarith : (0 : ℝ) ≤ k)]

theorem stepMoveOf : StepMoveOf := by
  intro kits standardRepLaws₂ famOfMove rpDist A d n K hK σ _ _ Z z α γ a y hc
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, confShr, confExistsMv⟩ := kits.var
  have hN := hK.num
  obtain ⟨h, hRp, hMostTorsionFarFromZeros⟩ := hK.step Z z α γ a y hc
  obtain ⟨B, hB, hMostTorsionFarFromZeros⟩ := hMostTorsionFarFromZeros
  refine ⟨B, hB, fun q hqW hqB m hgap hJ => ?_⟩
  have hstep := hMostTorsionFarFromZeros q hqW hqB m
  have hq : (1 : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt
  have hu_exp : (((q : ℕ) ^ m : ℕ) : ℝ) = Real.exp (m * Real.log (q : ℕ)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by linarith), Nat.cast_pow]
  set u : ℕ := (q : ℕ) ^ m with hu
  have hsmall : 2 * |((u : ℤ) : ℝ)| * Real.exp (z γ - z α) ≤ K.π / (K.Q : ℝ) ^ 20 := by
    have h1 : |((u : ℤ) : ℝ)| * Real.exp (z γ - z α) ≤ Real.exp (-K.zX) := by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), hu_exp, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-K.zX) ≤ K.π / (K.Q : ℝ) ^ 60 := by
      rw [le_div_iff₀ (hN.pow_pos' 60), mul_comm]
      exact hN.prob.2.1
    have h3 := hN.mul_div_le hN.prob.1.le (show 20 < 60 by norm_num)
    have h4 : 0 ≤ K.π / (K.Q : ℝ) ^ 60 := div_nonneg hN.prob.1.le (hN.pow_pos' 60).le
    rw [mul_assoc]
    linarith
  have hconf := hc.conf
  have hshr := confShr Z z 0 hconf α γ hc.ne (u : ℤ)
  obtain ⟨g, hg⟩ := confExistsMv Z (variableShear Z α γ 1 (u : ℤ)) z 0 _ hconf hshr
  have hOff : Off (mvF g Z) (variableShear Z α γ 1 (u : ℤ)) (K.π / (K.Q : ℝ) ^ 20) := by
    unfold Off at hg ⊢
    linarith
  have hπ : K.π / (K.Q : ℝ) ^ 20 ≤ K.π := div_le_self hN.prob.1.le (hN.one_le_pow 20)
  have hOffπ : Off (mvF g Z) (variableShear Z α γ 1 (u : ℤ)) K.π := by
    unfold Off at hOff ⊢
    linarith
  have happ : app (fun v => Function.update v α (v α + ((q : ℕ) : ℤ) ^ m * v γ)) Z = variableShear Z α γ 1 (u : ℤ) := by
    funext β ω
    by_cases hβ : β = α
    · subst hβ
      simp [app, variableShear, hu]
    · simp [app, variableShear, hβ]
  refine ⟨g, happ ▸ hOff, ?_⟩
  have hk1 : 1 ≤ K.k := le_trans (by norm_num) hN.nodes.1
  have he1 : 1 ≤ K.er 60 := hN.one_le_errorUnit le_rfl
  have hL := standardRepLaws₂ K hN σ
  have hFam := famOfMove K hN Z (variableShear Z α γ 1 (u : ℤ)) z g hconf hc.big hc.card
  have hcc : 1 + 2 ≤ K.Q ^ 59 := le_trans (by norm_num) (hN.Q_ge.trans (Nat.le_self_pow (by norm_num) _))
  have hy : K.IsEffectiveStandardRep Z ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * K.er 60) 100 1 :=
    hL.slim Z a y (K.er 60) 100 hc.slim hc.rp
  have hshr0 : variableShear Z α γ 1 ((0 : ℕ) : ℤ) = Z := by
    funext β ω
    by_cases hβ : β = α
    · subst hβ
      simp [variableShear]
    · simp [variableShear, hβ]
  have h0 : K.IsEffectiveStandardRep Z ((K.k : ℝ≥0) • a) (h 0) (K.k * (2 * K.er 60)) 98 2 := by
    have := hRp 0 (by simpa using (Real.exp_pos K.J).le)
    rwa [hshr0] at this
  have d0 := rpDist K hN Z _ _ _ _ _ _ 100 98 1 2 hFam.2.1 hy h0 (by norm_num) (by norm_num) hcc
  have A0 : dist y ((K.k : ℝ≥0)⁻¹ • h 0) ≤ 4 * K.er 60 := by
    refine dist_inv_natSmul_le hk1 he1 ?_
    have := d0.1
    rw [d0.2.2.2.2, sub_zero] at this
    exact (le_abs_self _).trans this
  have hu_le : (u : ℝ) ≤ Real.exp K.J := by
    rw [hu_exp]
    exact Real.exp_le_exp.2 hJ
  have hU := hRp u hu_le
  have hgy : K.IsEffectiveStandardRep (variableShear Z α γ 1 (u : ℤ)) ((K.k : ℝ≥0) • a) (g • ((K.k : ℝ≥0) • y)) (K.k * K.er 60) 99 1 :=
    hL.off _ _ _ _ _ _ _ hOffπ (hL.mv Z _ _ _ _ _ g hconf.1 hy)
  have d1 := rpDist K hN (variableShear Z α γ 1 (u : ℤ)) _ _ _ _ _ _ 99 98 1 2 (hFam.2.2 hOffπ) hgy hU
    (by norm_num) (by norm_num) hcc
  have hcomm : g • ((K.k : ℝ≥0) • y) = (K.k : ℝ≥0) • (g • y) := A.mv_smul g _ y
  have A1 : dist (g • y) ((K.k : ℝ≥0)⁻¹ • h u) ≤ 4 * K.er 60 := by
    refine dist_inv_natSmul_le hk1 he1 ?_
    have := d1.1
    rw [d1.2.2.2.2, sub_zero, hcomm] at this
    exact (le_abs_self _).trans this
  have hnu : g • (A.pl q).nu ((m : ℝ≥0) • y) = (A.pl q).nu ((m : ℝ≥0) • (g • y)) := by
    rw [← (A.nu_smul q g ((m : ℝ≥0) • y) 0 ((A.pl q).nu 0)).1]
    exact congrArg _ (A.mv_smul g _ y)
  have e1 := (dist_nu_natSmul_le q m (g • y) ((K.k : ℝ≥0)⁻¹ • h u)).trans
    (mul_le_mul_of_nonneg_left A1 (Nat.cast_nonneg m))
  have e3 := (dist_nu_natSmul_le q m y ((K.k : ℝ≥0)⁻¹ • h 0)).trans
    (mul_le_mul_of_nonneg_left A0 (Nat.cast_nonneg m))
  rw [dist_comm] at e3 hstep
  have h59 := mul_le_mul_of_nonneg_left (hN.hundred_mul_er_le_of_lt (show 59 < 60 by norm_num)) (Nat.cast_nonneg (α := ℝ) m)
  have hme : 0 ≤ (m : ℝ) * K.er 60 := mul_nonneg (Nat.cast_nonneg m) (hN.errorUnit_pos₂ 60).le
  rw [hnu]
  calc _ ≤ _ := dist_triangle4 _ ((A.pl q).nu ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h u))
        ((A.pl q).nu ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h 0)) _
    _ ≤ m * (4 * K.er 60) + m * K.er 60 + m * (4 * K.er 60) := add_le_add (add_le_add e1 hstep) e3
    _ ≤ m * K.er 59 := by linarith

end AbcNumberFields.E.Scale
