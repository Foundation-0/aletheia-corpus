import PCurvature.AbelianIntegrals.PolydiscNormBounds
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

noncomputable section
namespace PCurvatureTheory.Abel
open MvPowerSeries NumberField NNReal
variable {K σ : Type} [Field K] [NumberField K]

theorem summable_iff_normLe {r : ℝ≥0} {f : MvPowerSeries σ K} :
    (Summable fun α => house (coeff α f) * (r : ℝ) ^ α.degree) ↔ ∃ B, NormLe r f B :=
  ⟨fun h => ⟨_, fun s => h.sum_le_tsum s fun _ _ => NormLe.term_nonneg ..⟩, fun ⟨_, h⟩ => summable_of_sum_le (NormLe.term_nonneg r f) h⟩

def conv (r : ℝ≥0) : Subalgebra K (MvPowerSeries σ K) where
  carrier := {f | Summable fun α => house (coeff α f) * (r : ℝ) ^ α.degree}
  mul_mem' := by
    simp only [summable_iff_normLe]
    exact fun ⟨_, hf⟩ ⟨_, hg⟩ => ⟨_, hf.mul hg⟩
  add_mem' := by
    simp only [summable_iff_normLe]
    exact fun ⟨_, hf⟩ ⟨_, hg⟩ => ⟨_, hf.add hg⟩
  algebraMap_mem' c := summable_iff_normLe.2 ⟨_, .const c⟩

def mero (r : ℝ≥0) : Subalgebra K (MvPowerSeries σ K) where
  carrier := {f | ∃ d ∈ conv (K := K) (σ := σ) r, d ≠ 0 ∧ d * f ∈ conv r}
  mul_mem' := by
    rintro f g ⟨d, hd, d0, hf⟩ ⟨e, he, e0, hg⟩
    exact ⟨d * e, mul_mem hd he, mul_ne_zero d0 e0, by rw [mul_mul_mul_comm]; exact mul_mem hf hg⟩
  add_mem' := by
    rintro f g ⟨d, hd, d0, hf⟩ ⟨e, he, e0, hg⟩
    exact ⟨d * e, mul_mem hd he, mul_ne_zero d0 e0, by convert add_mem (mul_mem he hf) (mul_mem hd hg) using 1; ring⟩
  algebraMap_mem' c := ⟨1, one_mem _, one_ne_zero, by simp⟩

variable {r : ℝ≥0} {f d : MvPowerSeries σ K}

theorem mem_conv_iff_normLe : f ∈ conv r ↔ ∃ B, NormLe r f B := summable_iff_normLe

theorem conv_le_mero : conv (K := K) (σ := σ) r ≤ mero r := fun f h => ⟨1, one_mem _, one_ne_zero, by rwa [one_mul]⟩

theorem conv_anti {s : ℝ≥0} (h : s ≤ r) : conv (K := K) (σ := σ) r ≤ conv s := fun f hf =>
  Summable.of_nonneg_of_le (NormLe.term_nonneg s f) (fun α => mul_le_mul_of_nonneg_left (by gcongr) (house_nonneg _)) hf

theorem X_mem_conv (i : σ) : X i ∈ conv (K := K) r := mem_conv_iff_normLe.2 ⟨_, .monomial _ 1⟩

theorem mem_mero_of_mul (hd : d ∈ mero r) (h0 : d ≠ 0) (h : d * f ∈ mero r) : f ∈ mero r := by
  obtain ⟨a, ha, a0, hd⟩ := hd
  obtain ⟨b, hb, b0, h⟩ := h
  exact ⟨b * (a * d), mul_mem hb hd, mul_ne_zero b0 (mul_ne_zero a0 h0), by convert mul_mem ha h using 1; ring⟩

theorem exists_house_le (h : f ∈ conv r) : ∃ C, ∀ α, house (coeff α f) * (r : ℝ) ^ α.degree ≤ C :=
  (mem_conv_iff_normLe.1 h).imp fun _ h => h.term_le

open Finset in
theorem sum_half_pow_degree_le [Fintype σ] (s : Finset (σ →₀ ℕ)) : ∑ α ∈ s, (1 / 2 : ℝ) ^ α.degree ≤ 2 ^ Fintype.card σ := by
  classical
  calc _ = ∑ α ∈ s.image (⇑), ∏ i, (1 / 2 : ℝ) ^ α i := by
        rw [sum_image fun _ _ _ _ h => DFunLike.coe_injective h]
        simp only [prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
    _ ≤ ∑ α ∈ Fintype.piFinset fun _ : σ => range (s.sup (·.degree) + 1), ∏ i, (1 / 2 : ℝ) ^ α i :=
      sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun α h => Fintype.mem_piFinset.2 fun i =>
        mem_range_succ_iff.2 ((Finsupp.le_degree i α).trans (le_sup h))) (by intros; positivity)
    _ ≤ _ := by grw [← prod_univ_sum _ fun _ n => (1 / 2 : ℝ) ^ n, prod_const, sum_geometric_two_le, card_univ]

theorem exists_mem_conv [Finite σ] {C : ℝ} (h : ∀ α, house (coeff α f) ≤ C ^ (α.degree + 1)) : ∃ r > 0, f ∈ conv r := by
  have := Fintype.ofFinite σ
  have hC : 0 ≤ C := by simpa using (house_nonneg _).trans (h 0)
  obtain ⟨r, hr, h2⟩ := exists_pos_mul_lt one_half_pos C
  lift r to ℝ≥0 using hr.le
  refine ⟨r, hr, mem_conv_iff_normLe.2 ⟨C * 2 ^ Fintype.card σ, fun s => ?_⟩⟩
  grw [← sum_half_pow_degree_le s, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  grw [h, ← h2]
  exact le_of_eq (by ring)

theorem exists_inv_mem_conv [Fintype σ] : ∃ r > 0, (1 - ∑ i, X i : MvPowerSeries σ K)⁻¹ ∈ conv r := by
  classical
  have e := MvPowerSeries.mul_inv_cancel (1 - ∑ i, X i : MvPowerSeries σ K) (by simp)
  generalize (1 - ∑ i, X i : MvPowerSeries σ K)⁻¹ = f at e ⊢
  rw [sub_mul, one_mul, sub_eq_iff_eq_add, Finset.sum_mul] at e
  suffices ∀ n (α : σ →₀ ℕ), α.degree < n → house (coeff α f) ≤ (1 + Fintype.card σ : ℝ) ^ n from
    exists_mem_conv fun α => this _ α (lt_add_one _)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro α hα
    rw [e, map_add, map_sum, pow_succ', add_mul, one_mul, ← nsmul_eq_mul]
    grw [house_add_le, house_sum_le_sum_house]
    refine add_le_add (le_trans ?_ (one_le_pow₀ (by simp))) (Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_)
    · rw [coeff_one]; split_ifs <;> simp [house]
    rw [X, coeff_monomial_mul, one_mul]
    split_ifs with h
    · obtain ⟨β, rfl⟩ := exists_add_of_le h
      exact ih _ (by simp at hα ⊢; omega)
    · rw [house, map_zero, norm_zero]; positivity

theorem exists_common_den {ι : Type} [Fintype ι] {v : ι → MvPowerSeries σ K} (h : ∀ i, v i ∈ mero r) :
    ∃ d ∈ conv r, d ≠ 0 ∧ ∀ i, d * v i ∈ conv r := by
  classical
  choose d hd h0 h using h
  refine ⟨∏ i, d i, prod_mem fun i _ => hd i, Finset.prod_ne_zero_iff.2 fun i _ => h0 i, fun i => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
  exact mul_mem (prod_mem fun i _ => hd i) (h i)

end PCurvatureTheory.Abel
