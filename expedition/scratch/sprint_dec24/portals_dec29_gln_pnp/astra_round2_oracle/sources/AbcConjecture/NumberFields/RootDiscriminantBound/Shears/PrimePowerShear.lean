import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic

open scoped NNReal
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality
open AbcNumberFields.E (IVar IsConfiguration₂ Off mvF)
open AbcNumberFields.E.Scale (app)

namespace StepMove

theorem dist_nu_natSmul_le {A : Host} (q : Nat.Primes) (m : ℕ) (x y : A.M.F) :
    dist ((A.pl q).nu ((m : ℝ≥0) • x)) ((A.pl q).nu ((m : ℝ≥0) • y)) ≤ m * dist x y := by
  refine ((A.pl q).nu_ray_laws _ _).1.trans ?_
  rw [Fil.centering_smul, Fil.centering_smul, HCone.dist_smul, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (Fil.dist_centered_le₂ (A.pl q).mass_one x y) (Nat.cast_nonneg m)

theorem dist_inv_natSmul {A : Host} {k : ℕ} (hk : k ≠ 0) (x z : A.M.F) :
    dist x ((k : ℝ≥0)⁻¹ • z) = (k : ℝ)⁻¹ * dist ((k : ℝ≥0) • x) z := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  conv_lhs => rw [← one_smul ℝ≥0 x, ← inv_mul_cancel₀ hk', mul_smul]
  rw [HCone.dist_smul, NNReal.coe_inv, NNReal.coe_natCast]

theorem dist_inv_natSmul_le {A : Host} {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : 1 ≤ e) {x z : A.M.F}
    (h : dist ((k : ℝ≥0) • x) z ≤ k * e + k * (2 * e) + 1) : dist x ((k : ℝ≥0)⁻¹ • z) ≤ 4 * e := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [dist_inv_natSmul (by omega) x z, inv_mul_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul hk1 he zero_le_one (by linarith : (0 : ℝ) ≤ k)]

theorem step_le {A : Host} {n : ℕ} {K : Ctx A n} (hK : K.Nums) (m : ℕ) {g : ℝ}
    (hg : g ≤ K.k / (4 * (K.ρ₀ + 1))) :
    2 * m + √(m ^ 2 * (8 * K.ρ₀ + 4) + 4 * m * (K.ρ₀ + 1) * g / K.k) ≤ m * K.er 60 := by
  have hk : (0 : ℝ) < K.k := by
    have : 1 ≤ K.k := le_trans (hK.nat_one_le_pow 122) hK.nodes.1
    exact_mod_cast this
  have hρ : (1 : ℝ) ≤ K.ρ₀ := by
    have : 1 ≤ K.ρ₀ :=
      le_trans hK.slim.2.1 (le_trans (Nat.le_mul_of_pos_left _ (hK.nat_one_le_pow 45)) hK.slim.1)
    exact_mod_cast this
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmm : (m : ℝ) ≤ m ^ 2 := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h
      nlinarith
  have h4 : 4 * m * (K.ρ₀ + 1) * g / K.k ≤ m := by
    rw [div_le_iff₀ hk]
    rw [le_div_iff₀ (by positivity)] at hg
    nlinarith [mul_le_mul_of_nonneg_left hg hm]
  have hsq : √(m ^ 2 * (8 * K.ρ₀ + 4) + 4 * m * (K.ρ₀ + 1) * g / K.k) ≤ 4 * m * √(K.ρ₀ : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have h6 := hK.slim.2.2.2
  have hs1 : (1 : ℝ) ≤ √(K.ρ₀ : ℝ) := Real.one_le_sqrt.2 hρ
  nlinarith

end StepMove

open StepMove in
theorem stepMoveOf : StepMoveOf := by
  intro pairCountingLawsOf houseFacts standardRepLaws₂ rowFacts boxMoves rpDist translateCurveRep A n K hK σ _ _ _ Z z α γ a y hc
    hzX hcard hne hkind hgap hslim hrp hil
  have hM := pairCountingLawsOf K.S
  have hrow := (rowFacts K).1 σ
  have hbox := (boxMoves K hK).2 Z z hc hcard
  have hL := standardRepLaws₂ K hK Z (K.rows σ)
  have hloc : ∀ l, Loc (Z l) := hc.1
  obtain ⟨-, -, -, -, -, -, hlhN, -, -⟩ := houseFacts (F := A.F) 0 0
  have hk1 : 1 ≤ K.k := le_trans (hK.nat_one_le_pow 122) hK.nodes.1
  have hk2 : 2 ≤ K.k := by
    have := hK.nat_mul_pow_le (i := 0) (j := 122) (by norm_num)
    have := hK.nodes.1
    rw [pow_zero] at *
    omega
  have hkR : (0 : ℝ) < K.k := by exact_mod_cast hk1
  have he1 : 1 ≤ K.er 60 := hK.one_le_geomScale le_rfl
  have hπ : K.π / (K.Q : ℝ) ^ 20 ≤ K.π := div_le_self hK.prob.1.le (hK.one_le_pow 20)
  have hcc : 1 + 2 ≤ K.Q ^ 59 := by
    have := hK.nat_mul_pow_le (i := 0) (j := 59) (by norm_num)
    rw [pow_zero] at this
    omega
  have hFam : K.S.Fam Z ((10 : ℕ) * K.π) := hbox.1 hzX 10 (by norm_num)
  let N : Fin K.k → ℤ := fun v => -((v : ℕ) : ℤ) - 1
  have hNneg : ∀ v, N v < 0 := fun v => by simp only [N]; omega
  have hNinj : Function.Injective N := fun v w h => by simp only [N] at h; exact Fin.ext (by omega)
  have hNle : ∀ v, |N v| ≤ K.k := fun v => by
    have := v.isLt
    simp only [N]
    rw [abs_le]
    constructor <;> omega
  have hNsh : ∀ v, |((N v : ℤ) : ℝ)| * Real.exp (z γ + K.zX) ≤ Real.exp (z α) := fun v => by
    have h1 : |((N v : ℤ) : ℝ)| ≤ Real.exp K.zX := by
      have : |((N v : ℤ) : ℝ)| ≤ (K.k : ℝ) := by
        rw [← Int.cast_abs]
        exact_mod_cast hNle v
      exact this.trans hK.nodes.2.2.2.2.1
    calc |((N v : ℤ) : ℝ)| * Real.exp (z γ + K.zX) ≤ Real.exp K.zX * Real.exp (z γ + K.zX) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (z γ + 2 * K.zX) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (z α) := Real.exp_le_exp.2 hgap
  choose g hg using fun v => hbox.2.1 α γ (N v) hne (hNsh v)
  obtain ⟨C, hDsum, exists_place_above₆⟩ := translateCurveRep K hK Z (K.rows σ) (K.rows σ) α γ a y N g
    (fun v => each (addTo α γ (N v))) hloc hne hil hNinj hNle hslim hrp hrow.frame
    fun v => ⟨le_trans (hg v) hπ, hrow.add α γ (N v) hne hkind⟩
  obtain ⟨G, hGsum, hGstep⟩ := K.S.laws.curve.step C hk2 hNneg
  rw [hDsum] at hGsum
  have hρ₀ : (1 : ℝ) ≤ K.ρ₀ := by
    have : 1 ≤ K.ρ₀ :=
      le_trans hK.slim.2.1 (le_trans (Nat.le_mul_of_pos_left _ (hK.nat_one_le_pow 45)) hK.slim.1)
    exact_mod_cast this
  have hεpos : (0 : ℝ) < K.k / (4 * (K.ρ₀ + 1)) := by positivity
  have hmost := hM.of_prime hGsum hεpos
  have hX :
      2 * (K.k * A.D y + curveMargin K.S.c₀ K.k K.ρ₀ K.k) / (K.k / (4 * (K.ρ₀ + 1))) ≤ K.μ := by
    have hD₀ := hK.D₀_pos
    have h1 : K.k * A.D y + curveMargin K.S.c₀ K.k K.ρ₀ K.k ≤ 2 * K.D₀ := by
      have := mul_le_mul_of_nonneg_left hslim.2.2 hkR.le
      linarith [hK.nodes.2.2.1, hK.nodes.2.2.2.2.2.1, hK.low.2.2.1]
    have hkρ : (K.k : ℝ) * K.ρ₀ ≤ K.ρ := by exact_mod_cast hK.nodes.2.1
    have h20 : 100 * (K.Q : ℝ) ^ 0 ≤ (K.Q : ℝ) ^ 20 := hK.mul_pow_le (by norm_num)
    have h3 : 32 * (K.k * K.ρ₀) * K.D₀ ≤ K.μ := by
      have hl := hK.lost.2.2
      have hη := hK.eta_le_one
      have hμ := hK.mu_nonneg
      have hρD : 0 ≤ (K.ρ : ℝ) * K.D₀ := by positivity
      rw [pow_zero, mul_one] at h20
      nlinarith [mul_le_mul_of_nonneg_right hkρ hD₀.le]
    rw [div_le_iff₀ hεpos, mul_div_assoc', le_div_iff₀ (by positivity)]
    have hk1' : (1 : ℝ) ≤ K.k := by exact_mod_cast hk1
    have h4 : 16 * (K.ρ₀ + 1) * K.D₀ ≤ 32 * (K.k * K.ρ₀) * K.D₀ := by
      have : (K.ρ₀ + 1 : ℝ) ≤ 2 * (K.k * K.ρ₀) := by nlinarith
      nlinarith
    have h5 : K.μ ≤ K.μ * K.k := le_mul_of_one_le_right hK.mu_nonneg hk1'
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * (K.ρ₀ + 1))]
  refine hM.mono hmost hX fun P _ hP m hm hmJ => ?_
  have hq1 : (1 : ℝ) < ((P.1 : ℕ) : ℝ) := by exact_mod_cast P.1.2.one_lt
  have hlog : 0 ≤ m * Real.log (P.1 : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hq1.le)
  have hu : |((((P.1 : ℕ) : ℤ) ^ m : ℤ) : ℝ)| = Real.exp (m * Real.log (P.1 : ℕ)) := by
    rw [Int.cast_pow, Int.cast_natCast, abs_of_nonneg (by positivity), Real.exp_nat_mul,
      Real.exp_log (by linarith)]
  have hush : |((((P.1 : ℕ) : ℤ) ^ m : ℤ) : ℝ)| * Real.exp (z γ + K.zX) ≤ Real.exp (z α) := by
    rw [hu, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨g', hg'⟩ := hbox.2.1 α γ (((P.1 : ℕ) : ℤ) ^ m) hne hush
  refine ⟨g', hg', ?_⟩
  have hy : K.IsStandardRep Z (K.rows σ) ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * K.er 60) 100 1 :=
    hL.slim a y (K.er 60) 100 hslim hrp
  have hsN : ∀ u : ℤ, 0 ≤ u → ∀ v, (u : A.O) ≠ (N v : A.O) := fun u hu v h => by
    have := Int.cast_injective h
    linarith [hNneg v]
  have hlh0 : lh (0 : A.O) ≤ 3 * K.J := by
    have := hlhN 0 0 le_rfl (by simp)
    rw [Int.cast_zero] at this
    linarith [hK.J_pos]
  have h0 := exists_place_above₆ 0 hlh0 (by simpa using hsN 0 le_rfl)
  have hsh0 :
      shearO (fun _ : Unit => α) (fun _ => γ) (fun _ => (0 : A.O)) (K.rows σ) = K.rows σ := by
    funext β l
    simp [shearO]
  rw [hsh0] at h0
  have d0 := rpDist K hK Z _ _ _ _ _ _ _ 100 99 1 2 hFam hy h0 (by norm_num) (by norm_num) hcc
  have A0 : dist y ((K.k : ℝ≥0)⁻¹ • C.fib 0) ≤ 4 * K.er 60 := by
    refine dist_inv_natSmul_le hk1 he1 ?_
    have := d0.1
    rw [d0.2.2.2.2, sub_zero] at this
    exact (le_abs_self _).trans this
  have hlhu : lh (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.O) ≤ 3 * K.J := by
    have := hlhN _ _ hlog hu.le
    linarith [hK.J_pos]
  have hU := exists_place_above₆ _ hlhu (hsN _ (by positivity))
  have hgy := hL.carry Z (each (addTo α γ (((P.1 : ℕ) : ℤ) ^ m))) _ g' _ _ _ 99 1 _ hloc
    (le_trans hg' (by rw [Nat.cast_one, one_mul]; exact hπ)) (hrow.add α γ _ hne hkind) hy
  have d1 := rpDist K hK Z _ _ _ _ _ _ _ 99 99 1 2 hFam hgy hU (by norm_num) (by norm_num) hcc
  have hcomm : g' • ((K.k : ℝ≥0) • y) = (K.k : ℝ≥0) • (g' • y) := A.toLeveledPartitionPartyModel.mv_smul g' _ y
  have A1 :
      dist (g' • y) ((K.k : ℝ≥0)⁻¹ • C.fib (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.O)) ≤ 4 * K.er 60 := by
    refine dist_inv_natSmul_le hk1 he1 ?_
    have := d1.1
    rw [d1.2.2.2.2, sub_zero, hcomm] at this
    exact (le_abs_self _).trans this
  have hnu : g' • (A.pl P.1).nu ((m : ℝ≥0) • y) = (A.pl P.1).nu ((m : ℝ≥0) • (g' • y)) := by
    rw [← (A.nu_smul P.1 g' ((m : ℝ≥0) • y) 0 Chain.o).1]
    exact congrArg _ (A.toLeveledPartitionPartyModel.mv_smul g' _ y)
  have hstep := (hGstep P.1 m).trans (step_le hK m hP)
  have hcast : (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.O) = ((P.1 : ℕ) : A.O) ^ m := by push_cast; rfl
  have e1 := (dist_nu_natSmul_le P.1 m (g' • y) _).trans
    (mul_le_mul_of_nonneg_left A1 (Nat.cast_nonneg m))
  have e3 := (dist_nu_natSmul_le P.1 m y _).trans (mul_le_mul_of_nonneg_left A0 (Nat.cast_nonneg m))
  rw [dist_comm] at e3 hstep
  rw [hcast] at e1
  have h59 := mul_le_mul_of_nonneg_left (hK.hundred_mul_geomScale_le (show 59 < 60 by norm_num))
    (Nat.cast_nonneg (α := ℝ) m)
  have hme : 0 ≤ (m : ℝ) * K.er 60 := mul_nonneg (Nat.cast_nonneg m) (hK.geomScale_pos 60).le
  rw [hnu]
  calc _ ≤ _ := dist_triangle4 _
        ((A.pl P.1).nu ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • C.fib (((P.1 : ℕ) : A.O) ^ m)))
        ((A.pl P.1).nu ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • C.fib 0)) _
    _ ≤ m * (4 * K.er 60) + m * K.er 60 + m * (4 * K.er 60) := add_le_add (add_le_add e1 hstep) e3
    _ ≤ m * K.er 59 := by linarith

end AbcNumberFields.DegreeFree.Layer.Bounded
