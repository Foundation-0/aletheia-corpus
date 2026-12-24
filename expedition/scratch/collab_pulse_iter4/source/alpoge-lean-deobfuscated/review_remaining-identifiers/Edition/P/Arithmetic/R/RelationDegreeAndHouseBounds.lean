/- Reading edition
Bounds the seven auxiliary relations by total degree 6r⁴ and absolute coefficient 3 for r
≥ 2, and establishes basic logarithmic height and norm estimates.
-/

module
public import P.Arithmetic.U.UniformHeightBoundsFromRuleExposure

@[expose] public section

noncomputable section
namespace ArithmeticCore.HeightElimination
open MvPolynomial NumberField
open AuxiliaryTheory.CoordinateModels.PrimeFactorGroups (ex ex_bounds)

section Poly
variable {σ : Type} {f g : MvPolynomial σ ℤ} {n n' : ℕ} {c c' : ℤ}

def IsBoundedMonomial2 (f : MvPolynomial σ ℤ) (n : ℕ) : Prop := (∃ s, f = monomial s 1) ∧ f.totalDegree ≤ n
def Control (f : MvPolynomial σ ℤ) (n : ℕ) (c : ℤ) : Prop := f.totalDegree ≤ n ∧ ∀ a, |f.coeff a| ≤ c

theorem bounded_monomial_X (x : σ) : IsBoundedMonomial2 (X x : MvPolynomial σ ℤ) 1 := ⟨⟨_, rfl⟩, by simp⟩
theorem bounded_monomial_one : IsBoundedMonomial2 (1 : MvPolynomial σ ℤ) 0 := ⟨⟨0, by simp⟩, by simp⟩
theorem IsBoundedMonomial2.mono (hf : IsBoundedMonomial2 f n) (h : n ≤ n') : IsBoundedMonomial2 f n' := ⟨hf.1, hf.2.trans h⟩
theorem IsBoundedMonomial2.mul (hf : IsBoundedMonomial2 f n) (hg : IsBoundedMonomial2 g n') : IsBoundedMonomial2 (f * g) (n + n') := by
  refine ⟨?_, (totalDegree_mul _ _).trans (add_le_add hf.2 hg.2)⟩
  obtain ⟨s, rfl⟩ := hf.1
  obtain ⟨s', rfl⟩ := hg.1
  exact ⟨s + s', by rw [MvPolynomial.monomial_mul_monomial, one_mul]⟩
theorem IsBoundedMonomial2.pow (hf : IsBoundedMonomial2 f n) (e : ℕ) : IsBoundedMonomial2 (f ^ e) (e * n) := by
  induction e with
  | zero => rw [pow_zero, zero_mul]; exact bounded_monomial_one
  | succ e ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hf
theorem bounded_monomial_prod {ι : Type} (t : Finset ι) {F : ι → MvPolynomial σ ℤ} (h : ∀ i ∈ t, IsBoundedMonomial2 (F i) n) :
    IsBoundedMonomial2 (∏ i ∈ t, F i) (t.card * n) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.card_empty, zero_mul]; exact bounded_monomial_one
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem IsBoundedMonomial2.rowSchedule (hf : IsBoundedMonomial2 f n) (h : n ≤ n') : Control f n' 1 := by
  classical
  refine ⟨hf.2.trans h, fun a => ?_⟩
  obtain ⟨s, rfl⟩ := hf.1
  rw [coeff_monomial]
  split_ifs <;> simp
theorem Control.sub2 (hf : Control f n c) (hg : Control g n c') : Control (f - g) n (c + c') := by
  refine ⟨(totalDegree_sub _ _).trans (max_le hf.1 hg.1), fun a => ?_⟩
  rw [MvPolynomial.coeff_sub]
  exact (abs_sub _ _).trans (add_le_add (hf.2 a) (hg.2 a))
theorem Control.mono (hf : Control f n c) (h : c ≤ c') : Control f n c' := ⟨hf.1, fun a => (hf.2 a).trans h⟩
end Poly

theorem tensor_pow_bounded_monomial {r : ℕ} (hr : 1 ≤ r) (v : Fin 3) : IsBoundedMonomial2 (scale2 r v) ((r ^ 2 + 1) * r ^ 2) := by
  have := bounded_monomial_prod (n := r ^ 2) Finset.univ (F := fun j => (X (AuxVar2.u v j) : MvPolynomial (AuxVar2 r) ℤ) ^ ex r j)
    fun j _ => ((bounded_monomial_X _).pow _).mono (by rw [mul_one]; exact (ex_bounds hr j).2)
  rwa [Finset.card_univ, Fintype.card_fin] at this

theorem energy_bounded_monomial {r : ℕ} (hr : 1 ≤ r) : IsBoundedMonomial2 (uReducedPowerProduct r)
    (3 * ((r ^ 2 + 1) * r ^ 2)) := by
  have := bounded_monomial_prod (n := (r ^ 2 + 1) * r ^ 2) Finset.univ
    (F := fun v : Fin 3 => ∏ j, (X (AuxVar2.u v j) : MvPolynomial (AuxVar2 r) ℤ) ^ (ex r j - 1)) fun v _ => by
      have := bounded_monomial_prod (n := r ^ 2) Finset.univ
        (F := fun j => (X (AuxVar2.u v j) : MvPolynomial (AuxVar2 r) ℤ) ^ (ex r j - 1))
        fun j _ => ((bounded_monomial_X _).pow _).mono (by rw [mul_one]; exact (Nat.sub_le _ _).trans (ex_bounds hr j).2)
      rwa [Finset.card_univ, Fintype.card_fin] at this
  rwa [Finset.card_univ, Fintype.card_fin] at this

theorem relation_degree_coeff_bound {r : ℕ} (hr : 2 ≤ r) (i : Fin 7) : Control (rel r i) (6 * r ^ 4) 3 := by
  have hr1 : 1 ≤ r := by omega
  have h2 : 2 * r ≤ r ^ 2 := by nlinarith
  have h4 : 4 * r ^ 2 ≤ r ^ 4 := by nlinarith
  have hP : (r ^ 2 + 1) * r ^ 2 = r ^ 4 + r ^ 2 := by ring
  have scale2 := fun v => hP ▸ tensor_pow_bounded_monomial hr1 v
  have hRewritten := hP ▸ energy_bounded_monomial hr1
  have x := fun y : AuxVar2 r => bounded_monomial_X y
  have hDegreeSpec := fun y : AuxVar2 r => (x y).rowSchedule (n' := 6 * r ^ 4) (by omega)
  fin_cases i
  · have := ((hDegreeSpec AuxVar2.prodA).sub2 (((scale2 0).mul ((scale2 2).mul (x (AuxVar2.q 1)))).rowSchedule (by omega))).sub2
      (((scale2 0).mul ((((x AuxVar2.unitB).pow r).mul (scale2 1)).mul (x (AuxVar2.q 2)))).rowSchedule (by omega))
    convert this.mono (c' := 3) (by norm_num) using 1
    simp only [rel, Fin.zero_eta, Matrix.cons_val_zero]
    ring
  · have := (hDegreeSpec AuxVar2.base_specialization).sub2 ((((scale2 1).mul ((scale2 2).mul (x
      (AuxVar2.q 0)))).rowSchedule (n' := 6 * r ^ 4) (by omega)).sub2
      (((scale2 1).mul ((((x AuxVar2.unitA).pow r).mul (scale2 0)).mul (x (AuxVar2.q 2)))).rowSchedule (by omega)))
    convert this.mono (c' := 3) (by norm_num) using 1
    simp only [rel, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  · exact ((hDegreeSpec AuxVar2.a).sub2 ((((x AuxVar2.unitA).pow r).mul (x AuxVar2.prodA)).rowSchedule (by omega))).mono (by norm_num)
  · exact ((hDegreeSpec AuxVar2.b).sub2 ((((x AuxVar2.unitB).pow r).mul (x AuxVar2.base_specialization)).rowSchedule
      (by omega))).mono (by norm_num)
  · have := ((hDegreeSpec AuxVar2.c).sub2 (hDegreeSpec AuxVar2.a)).sub2 (hDegreeSpec AuxVar2.b)
    rw [sub_sub] at this
    exact this
  · have := ((hDegreeSpec AuxVar2.m).sub2 (((x AuxVar2.s).mul (x AuxVar2.b)).rowSchedule (by omega))).sub2
      (((x AuxVar2.t).mul (x AuxVar2.a)).rowSchedule (by omega))
    rw [sub_sub] at this
    exact this
  · exact ((hDegreeSpec AuxVar2.energy).sub2 (hRewritten.rowSchedule (by omega))).mono (by norm_num)

section Field
variable {F : Type} [Field F] [NumberField F]

theorem logHouse_nonneg2 (x : 𝓞 F) : 0 ≤ logHouse x := Real.log_nonneg (le_max_left _ _)
theorem integerLogHeight_nonneg (x : ℤ) : 0 ≤ integerLogHeight x := Real.log_nonneg (le_max_left _ _)
theorem one_le_lD2 (F : Type) [Field F] [NumberField F] : 1 ≤ onePlusLogAbsDiscriminant F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold onePlusLogAbsDiscriminant
  linarith

theorem logHeight_mul_le2 (x y : ℤ) : integerLogHeight (x * y) ≤ integerLogHeight x + integerLogHeight y := by
  unfold integerLogHeight
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

theorem abs_int_norm_le_house_pow_finrank (x : 𝓞 F) : |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h2 := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F)
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← h1]
    simp
  rw [h3, h2, norm_prod, ← AlgHom.card ℚ F ℂ, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom

theorem integer_log_height_norm_le (x : 𝓞 F) : integerLogHeight (Algebra.norm ℤ x) ≤ Module.finrank ℚ F * logHouse x := by
  unfold integerLogHeight logHouse
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity) (max_le (one_le_pow₀ (le_max_left _ _)) ((abs_int_norm_le_house_pow_finrank x).trans ?_))
  exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _

theorem log_house_int_cast_le_two {c : ℤ} (hc : |c| ≤ 3) : logHouse (c : 𝓞 F) ≤ 2 := by
  have h1 : house (((c : 𝓞 F)) : F) ≤ 3 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun φ => ?_
    have : (canonicalEmbedding F (((c : 𝓞 F)) : F)) φ = (c : ℂ) := by simp
    rw [this, Complex.norm_intCast]
    exact_mod_cast hc
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < max 1 (house (((c : 𝓞 F)) : F)) by positivity)
  have h3 : max 1 (house (((c : 𝓞 F)) : F)) ≤ 3 := max_le (by norm_num) h1
  unfold logHouse
  linarith
end Field

end ArithmeticCore.HeightElimination
