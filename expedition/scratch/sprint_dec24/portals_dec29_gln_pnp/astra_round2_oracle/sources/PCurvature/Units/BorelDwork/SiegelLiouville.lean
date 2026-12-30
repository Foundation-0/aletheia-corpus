import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.NumberTheory.SiegelsLemma
import Mathlib.Algebra.Polynomial.Roots

namespace PCurvatureTheory.Diag.Rational
open Finset IsUltrametricDist
variable {K : Type*} [NormedField K] {d : ℕ} {A B : ℝ} {x y : K}

def Size (d : ℕ) (A : ℝ) (x : K) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (c : J → ℤ) (ζ : J → K), ∑ i, |(c i : ℝ)| ≤ A ∧ (∀ i, ζ i ^ d = 1) ∧ x = ∑ i, c i * ζ i

theorem Size.mono (h : Size d A x) (hB : A ≤ B) : Size d B x :=
  let ⟨J, i, c, ζ, hc, h⟩ := h; ⟨J, i, c, ζ, hc.trans hB, h⟩

theorem size_int {t : ℤ} (h : |(t : ℝ)| ≤ A) : Size d A (t : K) := ⟨Unit, inferInstance, fun _ => t, 1, by simpa⟩

theorem size_zero (h : 0 ≤ A) : Size d A (0 : K) := by simpa using size_int (K := K) (d := d) (t := 0) (A := A) (by simpa)

theorem Size.add (hx : Size d A x) (hy : Size d B y) : Size d (A + B) (x + y) := by
  obtain ⟨I, _, a, ζ, ha, hζ, rfl⟩ := hx
  obtain ⟨J, _, b, η, hb, hη, rfl⟩ := hy
  exact ⟨I ⊕ J, inferInstance, Sum.elim a b, Sum.elim ζ η, by simpa using add_le_add ha hb, by simp [*]⟩

theorem Size.mul (hx : Size d A x) (hy : Size d B y) : Size d (A * B) (x * y) := by
  obtain ⟨I, _, a, ζ, ha, hζ, rfl⟩ := hx
  obtain ⟨J, _, b, η, hb, hη, rfl⟩ := hy
  refine ⟨I × J, inferInstance, fun i => a i.1 * b i.2, fun i => ζ i.1 * η i.2, ?_, by simp [mul_pow, *], ?_⟩
  · simpa [Fintype.sum_prod_type, sum_mul_sum] using mul_le_mul_of_nonneg ha hb (sum_nonneg (by simp)) ((sum_nonneg (by simp)).trans hb)
  · simp only [Fintype.sum_prod_type, sum_mul_sum, Int.cast_mul]
    congr! 2; ring

theorem Size.pow (h : Size d A x) (n : ℕ) : Size d (A ^ n) (x ^ n) := by
  induction n with
  | zero => simpa using size_int (K := K) (d := d) (t := 1) le_rfl
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem Size.sum {N : ℕ} {x : Fin N → K} (h : ∀ i, Size d A (x i)) : Size d (N * A) (∑ i, x i) := by
  induction N with
  | zero => simpa using size_zero (K := K) (d := d) le_rfl
  | succ N ih => simpa [Fin.sum_univ_castSucc, add_mul] using (ih fun i => h i.castSucc).add (h (.last N))

theorem siegel (K : Type*) [NormedField K] (hd : 0 < d) : ∃ D > 0, ∀ L > 0, ∀ A ≥ 1, ∀ a : Fin L → Fin (D * L) → K, (∀ i j, Size d A (a i j)) →
    ∃ t : Fin (D * L) → ℤ, t ≠ 0 ∧ (∀ j, |(t j : ℝ)| ≤ (D * L : ℕ) * A) ∧ ∀ i, ∑ j, t j * a i j = 0 := by
  classical
  set μ := Polynomial.nthRootsFinset d (1 : K)
  have pos : 0 < #μ := card_pos.2 ⟨1, by simp [μ, Polynomial.mem_nthRootsFinset hd]⟩
  refine ⟨2 * #μ, by positivity, fun L hL A hA a ha => ?_⟩
  have this (i j) : ∃ e : μ → ℤ, (∀ ζ, |(e ζ : ℝ)| ≤ A) ∧ a i j = ∑ ζ, e ζ * (ζ : K) := by
    obtain ⟨J, _, c, ζ, hc, hζ, h⟩ := ha i j
    let u i : μ := ⟨ζ i, (Polynomial.mem_nthRootsFinset hd _).2 (hζ i)⟩
    refine ⟨fun η => ∑ i with u i = η, c i, fun η => ?_, ?_⟩
    · rw [Int.cast_sum]
      exact (abs_sum_le_sum_abs _ _).trans ((sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _).trans hc)
    · simp only [Int.cast_sum, sum_mul]
      rw [h, ← sum_fiberwise univ u]
      exact sum_congr rfl fun η _ => sum_congr rfl fun i hi => by rw [← (mem_filter.1 hi).2]
  choose e he eq using this
  let _ := Matrix.seminormedAddCommGroup (m := μ × Fin L) (n := Fin (2 * #μ * L)) (α := ℤ)
  obtain ⟨t, h0, ht, hb⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le (.of fun (i : μ × Fin L) j => e i.2 j i.1)
    (by simp [*]) (by simpa [-card_pos] using ⟨pos, hL⟩)
  refine ⟨t, h0, fun j => ((norm_le_pi_norm t j).trans hb).trans ?_, fun i => ?_⟩
  · have : (Fintype.card (μ × Fin L) : ℝ) / (Fintype.card (Fin (2 * #μ * L)) - Fintype.card (μ × Fin L)) = 1 := by
      simp [two_mul, add_mul, pos.ne', hL.ne']
    rw [this, Real.rpow_one, Fintype.card_fin]
    gcongr
    exact max_le hA ((Matrix.norm_le_iff (by linarith)).2 fun i j => he _ _ _)
  · simp only [eq, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun ζ _ => ?_
    have : ∑ j, e i j ζ * t j = 0 := congrFun ht (ζ, i)
    simpa [sum_mul, mul_assoc, mul_left_comm] using congr(($this : ℤ) * (ζ : K))

variable [IsUltrametricDist K]

theorem Size.norm_le (h : Size d A x) (hd : 0 < d) : ‖x‖ ≤ 1 := by
  obtain ⟨J, _, c, ζ, -, hζ, rfl⟩ := h
  refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  grw [norm_mul, norm_intCast_le_one, one_mul, ← pow_le_one_iff_of_nonneg (norm_nonneg _) hd.ne', ← norm_pow, hζ, norm_one]

theorem liouville (hK : ∀ t : ℤ, t ≠ 0 → 1 ≤ |(t : ℝ)| * ‖(t : K)‖) (hd : 0 < d) :
    ∃ e : ℕ, ∀ A ≥ 2, ∀ x : K, x ≠ 0 → Size d A x → 1 ≤ A ^ e * ‖x‖ := by
  obtain ⟨D, -, H⟩ := siegel K hd
  refine ⟨D + D, fun A hA x hx h => ?_⟩
  have h1 : 1 ≤ A := by linarith
  obtain ⟨t, h0, hb, ht⟩ := H 1 one_pos (A ^ D) (one_le_pow₀ h1) (fun _ j => x ^ (j : ℕ))
    fun _ j => (h.pow j).mono (pow_le_pow_right₀ h1 (by omega))
  obtain ⟨j, hj, least⟩ := wellFounded_lt.has_min {j | t j ≠ 0} (Function.ne_iff.1 h0)
  have : ‖t j * x ^ (j : ℕ)‖ ≤ ‖x‖ ^ (j + 1 : ℕ) := by
    rw [eq_neg_of_add_eq_zero_left ((add_sum_erase _ (fun j => t j * x ^ (j : ℕ)) (mem_univ j)).trans (ht 0)), norm_neg]
    refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
    by_cases hi0 : t i = 0
    · simp [hi0]
    grw [norm_mul, norm_intCast_le_one, one_mul, norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg x) (h.norm_le hd) (by have := least i hi0; have := ne_of_mem_erase hi; omega)
  rw [norm_mul, norm_pow, pow_succ', mul_le_mul_iff_left₀ (by positivity)] at this
  grw [hK _ hj, this, hb j, pow_add, mul_one]
  gcongr
  grw [hA]
  exact mod_cast D.lt_two_pow_self.le

end PCurvatureTheory.Diag.Rational
