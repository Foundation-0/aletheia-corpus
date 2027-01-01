import Physics.Scalar.Spectrum

open FieldTheory.Scalar.RoundBasis FieldTheory.Scalar.RoundClosed
open FieldTheory.Scalar.RoundEigenvalues
open FieldTheory.Vacuum.PolynomialSymmetry MeasureTheory Filter Topology
namespace Audit486
noncomputable section
set_option maxHeartbeats 1600000
local notation "Space" => Lp ℂ 2 (roundMeasure (E := EuclideanSpace ℝ (Fin 5)))

private theorem extCoeff {u v : Space} (h : ∀ k, coeff u k = coeff v k) : u = v := by
  apply (completedBasis 5).repr.injective
  apply lp.ext
  funext k
  simp only [HilbertBasis.repr_apply_apply, completedBasis_apply]
  exact h k

private theorem saturate {x y : Space} {a : ℝ} (unit : ‖x‖ = 1)
    (diag : inner ℂ x y = (a : ℂ)) (bound : ‖y‖ ≤ a) :
    y = (a : ℂ) • x := by
  have ha := (norm_nonneg y).trans bound
  apply Eq.symm
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have q := norm_sub_sq (𝕜 := ℂ) ((a : ℂ) • x) y
  rw [norm_smul, Complex.norm_of_nonneg ha, unit, inner_smul_left, Complex.conj_ofReal, diag,
      ← Complex.ofReal_mul,mul_one] at q
  change _ = a ^ 2 - 2 * (a * a) + _ at q
  nlinarith [pow_le_pow_left₀ (norm_nonneg y) bound 2]

private theorem modeAction (i : Mode 5) :
    massiveResolvent 2 (by norm_num) (fullMode i) =
      (((eigenvalue i + 2)⁻¹ : ℝ) : ℂ) • fullMode i := by
  apply extCoeff
  intro j
  rw [massiveResolvent_coeff, coeff, coeff, inner_smul_right]
  by_cases h : j = i
  · subst j; rfl
  · simp [orthonormal_fullMode.inner_eq_zero h]

theorem norm_test (C : Space →L[ℂ] Space) :
    (∀ i : Mode 5, coeff (C (fullMode i)) i = (((eigenvalue i + 2)⁻¹ : ℝ) : ℂ)) ∧
    (∀ i : Mode 5, ‖C (fullMode i)‖ ≤ (eigenvalue i + 2)⁻¹) ↔
    C = massiveResolvent 2 (by norm_num) := by
  constructor
  · rintro ⟨d,b⟩
    apply ContinuousLinearMap.ext_on fullMode_dense
    rintro _ ⟨i,rfl⟩
    exact (saturate (orthonormal_fullMode.norm_eq_one i) (d i) (b i)).trans (modeAction i).symm
  rintro rfl
  constructor
  · intro i
    rw [modeAction,coeff,inner_smul_right,inner_self_eq_norm_sq_to_K,
      orthonormal_fullMode.norm_eq_one]
    norm_num
  · intro i
    have h := eigenvalue_nonneg i
    rw [modeAction,norm_smul,orthonormal_fullMode.norm_eq_one,mul_one,
      Complex.norm_of_nonneg (by positivity)]

private theorem recurrence (a : ℝ) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
      Tendsto (fun k => Real.cos ((2*(m k:ℝ)+3)*a)) atTop (𝓝 (Real.cos (3*a))) := by
  let z (n : ℕ) := Complex.exp (((2*(n:ℝ)*a : ℝ) : ℂ)*Complex.I)
  have hz (n : ℕ) : z n ∈ Metric.sphere (0:ℂ) 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
    exact Complex.norm_exp_ofReal_mul_I _
  obtain ⟨w,hw,f,hf,lim⟩ := (isCompact_sphere (0:ℂ) 1).tendsto_subseq hz
  rw [Metric.mem_sphere,dist_zero_right] at hw
  have nw : w ≠ 0 := by rintro rfl; simp at hw
  let m (k : ℕ) := f (k+k) - f k
  have big (k : ℕ) : k ≤ m k := by
    have j : ∀ n : ℕ, f k + n ≤ f (k+n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hf (by omega)))
    unfold m
    exact Nat.le_sub_of_add_le' (j k)
  refine ⟨m,tendsto_atTop_mono big tendsto_id,?_⟩
  have t : Tendsto (fun k : ℕ => k+k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_right k k) tendsto_id
  let u := Complex.exp (((3*a:ℝ):ℂ)*Complex.I)
  have p := ((lim.comp t).div lim nw).mul_const u
  rw [div_self nw, one_mul] at p
  have eq (k : ℕ) : z (f (k+k)) / z (f k) * u =
      Complex.exp ((((2*(m k:ℝ)+3)*a : ℝ):ℂ)*Complex.I) := by
    unfold z u m
    rw [← Complex.exp_sub, ← Complex.exp_add, Nat.cast_sub (hf.monotone (Nat.le_add_right k k))]
    congr 1
    push_cast
    ring
  have e := (Complex.continuous_re.tendsto u).comp p
  change Tendsto (fun k => (z (f (k+k)) / z (f k) * u).re) atTop (𝓝 u.re) at e
  simp_rw [eq, Complex.exp_ofReal_mul_I_re] at e
  simpa only [u, Complex.exp_ofReal_mul_I_re] using e

private theorem shell (m : ℕ) : ∃ i : Mode 5, i.1 = m := by
  obtain ⟨i,h⟩ := FieldTheory.Scalar.RoundSpectrum.realized (d := 5) (by decide) m
  refine ⟨i,?_⟩
  rw [eigenvalue_exact] at h
  unfold lambda at h
  push_cast at h
  have v : ((i.1:ℝ) - m) * ((i.1:ℝ) + m + 3) = 0 := by
    linear_combination h
  exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp v).resolve_right (by positivity))

theorem alias_bound (a t : ℝ) (ht : 0 < t) (n : ℕ) (nz : |Real.cos (3*a)|^n ≠ 0)
    {b : ℝ} (bound : ∀ i : Mode 5,
      abs (|Real.cos ((2*(i.1:ℝ)+3)*a)|^n / |Real.cos (3*a)|^n -
        Real.exp (-(t*eigenvalue i))) ≤ b) : 1 ≤ b := by
  obtain ⟨m,hm,h⟩ := recurrence a
  choose i hi using fun k => shell (m k)
  have lt : Tendsto (fun k => eigenvalue (i k)) atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop.comp hm)
    intro k
    rw [eigenvalue_exact,hi]
    change (m k:ℝ) ≤ _
    unfold lambda
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) (m k)]
  have e := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (lt.const_mul_atTop ht))
  have c := (((h.abs.pow n).div_const (|Real.cos (3*a)| ^ n)).sub e).abs
  rw [div_self nz,sub_zero,abs_one] at c
  apply le_of_tendsto c
  apply Eventually.of_forall
  intro k
  simpa only [hi,Function.comp_apply] using bound (i k)

end
end Audit486
