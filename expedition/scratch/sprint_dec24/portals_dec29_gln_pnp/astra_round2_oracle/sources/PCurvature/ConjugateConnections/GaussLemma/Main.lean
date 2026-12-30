import PCurvature.Basic.BaseChange
import PCurvature.ConjugateConnections.GaussLemma.Lemmas

noncomputable section
namespace PCurvatureTheory.Conjugate
open Polynomial Matrix Filter Topology Real
open scoped PowerSeries
variable {F μ : Type} [Field F] [NumberField F] [Fintype μ] [DecidableEq μ]

def mix (a : ℕ → ℕ) (n : ℕ) (y : F⟦X⟧) : F⟦X⟧ :=
  .mk fun k => ∑ j ∈ Finset.range n, (a j * (k + j).choose j : ℕ) * PowerSeries.coeff (k + j) y

namespace Gauss
open Module
variable {q g : F[X]} {A : Matrix μ μ F[X]} {y : μ → F⟦X⟧} {z : F⟦X⟧} {n : ℕ}

def Related (y : μ → F⟦X⟧) (z : F⟦X⟧) (n : ℕ) (r s : ℝ) : Prop :=
  ∀ a : ℕ → ℕ, (∀ j, a j ≤ r) → ∃ (δ : F[X]) (B : μ → F[X]), δ ≠ 0 ∧ Hull.Low s (fun k => δ.coeff k) ∧
    (∀ j, B j ∈ O) ∧ (δ : F⟦X⟧) * mix a n z = ∑ j, (B j : F⟦X⟧) * y j

omit [DecidableEq μ] in
theorem Related.common {r s : ℝ} (h₀ : Related y z n 1 r) (h₁ : Related y z n (r ^ finrank ℚ F) s) (hr : 0 ≤ r)
    (free : ∀ h : μ → F[X], ∑ i, (h i : F⟦X⟧) * y i = 0 → h = 0) (hq : q ∈ O) {u : ℕ → μ → F[X]}
    (hu : ∀ l < n, (q : F⟦X⟧) * hasse l z = ∑ j, (u l j : F⟦X⟧) * y j) :
    ∃ D : ℕ, 0 < D ∧ D ≤ s ^ finrank ℚ F ∧ ∀ l < n, ∀ j, D * u l j ∈ O := by
  let H : AddSubgroup (μ → F[X]) := .pi .univ fun _ => O.toAddSubgroup
  obtain ⟨L, hL⟩ : ∃ L : (μ → F[X]) →ₗ[F[X]] F⟦X⟧, ∀ h, ∑ j, (h j : F⟦X⟧) * y j = L h :=
    ⟨Fintype.linearCombination _ y, fun h => by simp only [Fintype.linearCombination_apply, Fund.poly_smul]⟩
  simp only [hL] at free hu
  have key {r s : ℝ} (h : Related y z n r s) (hr : 0 ≤ r) (a : Fin n → ℕ) (ha : ∀ l, a l ≤ r) :
      ∃ D : ℕ, 0 < D ∧ D ≤ s ^ finrank ℚ F ∧ D • ∑ l, a l • u l ∈ H := by
    obtain ⟨δ, B, h0, hδ, hB, e⟩ := h (fun l => if h : l < n then a ⟨l, h⟩ else 0) fun l => by split_ifs <;> simp [ha, hr]
    obtain ⟨D, hD, hs, hc⟩ := exists_cancel h0 hδ
    have e1 : mix (fun l => if h : l < n then a ⟨l, h⟩ else 0) n z = ∑ l, a l • hasse l z := by
      ext k
      simp only [map_sum, map_nsmul]
      simp [mix, hasse, Finset.sum_range, mul_assoc]
    have e2 : L (∑ l, a l • u l) = (q : F⟦X⟧) * ∑ l, a l • hasse l z := by
      simp only [map_sum, map_nsmul, ← hu _ (Fin.is_lt _), Finset.mul_sum, mul_smul_comm]
    have e3 := sub_eq_zero.1 (free (δ • ∑ l, a l • u l - q • B) (by
      rw [map_sub, map_smul, map_smul, e2, ← hL, ← e, e1, Fund.poly_smul, Fund.poly_smul]; ring))
    refine ⟨D, hD, hs, fun j _ => ?_⟩
    rw [Pi.smul_apply, nsmul_eq_mul]
    refine hc _ ?_
    rw [mul_comm, ← smul_eq_mul, ← Pi.smul_apply, e3]
    exact mul_mem hq (hB j)
  choose d hd hdr hdu using fun l => key h₀ zero_le_one (Pi.single l 1) fun m => by rw [Pi.single_apply]; split_ifs <;> simp
  obtain ⟨a, ha, hc⟩ := exists_combination H (fun l : Fin n => u l) hd fun l => by
    simpa only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hdu l
  obtain ⟨D, hD, hs, hH⟩ := key h₁ (by positivity) a fun l => (Nat.cast_le.2 (ha l).le).trans (hdr l)
  exact ⟨D, hD, hs, fun l hl j => by simpa using hc D hH ⟨l, hl⟩ j trivial⟩

theorem invert {P : ℕ → F[X]} {D : F[X]} (h : ∀ m < n, D * ∑ l ∈ Finset.range (m + 1), P l * hasseDeriv (m - l) g ∈ O) (m : ℕ) (hm : m < n) :
    D * P m * g ∈ O := by
  induction m using Nat.strong_induction_on with | _ m ih =>
  have h1 := h m hm
  simp only [Finset.sum_range_succ, mul_add, Finset.mul_sum, ← mul_assoc, Nat.sub_self, hasseDeriv_zero'] at h1
  exact (add_mem_cancel_left (sum_mem fun l hl => mul_hasseDeriv_mem (ih l (Finset.mem_range.1 hl) ((Finset.mem_range.1 hl).trans hm)) _)).1 h1

def divided (q : F[X]) (A : Matrix μ μ F[X]) (m : ℕ) (i j : μ) : F[X] := C (m.factorial : F)⁻¹ * higher q A m i j

theorem hasse_solution (hy : ∀ i, (q : F⟦X⟧) * PowerSeries.derivative (y i) = ∑ j, (A i j : F⟦X⟧) * y j) (m : ℕ) (i : μ) :
    (q : F⟦X⟧) ^ m * hasse m (y i) = ∑ j, (divided q A m i j : F⟦X⟧) * y j := by
  have h : (q : F⟦X⟧) ^ m * (PowerSeries.derivative (R := F))^[m] (y i) = ∑ j, (higher q A m i j : F⟦X⟧) * y j :=
    congrFun₂ (higher_solves (q := q) (A := A) (Y := .of fun i (_ : Unit) => y i) (coeToPowerSeries.ringHom (R := F))
      (PowerSeries.derivative (R := F)).toLinearMap.toAddMonoidHom (fun a b => by simp) PowerSeries.derivative_coe (Matrix.ext fun i _ => hy i) m) i ()
  have h1 : PowerSeries.C (m.factorial : F)⁻¹ * (m.factorial : F⟦X⟧) = 1 := by
    rw [← map_natCast PowerSeries.C, ← map_mul, inv_mul_cancel₀ (mod_cast m.factorial_ne_zero), map_one]
  simp only [divided, Polynomial.coe_mul, coe_C, mul_assoc, ← Finset.mul_sum, ← h, iterate_derivative, nsmul_eq_mul]
  linear_combination -(q : F⟦X⟧) ^ m * hasse m (y i) * h1

theorem Related.row {r s t : ℝ} {i : μ} {M : ℕ} (h₀ : Related y (g * y i) n 1 r) (h₁ : Related y (g * y i) n (r ^ finrank ℚ F) s) (hr : 0 ≤ r)
    (free : ∀ h : μ → F[X], ∑ i, (h i : F⟦X⟧) * y i = 0 → h = 0)
    (hy : ∀ i, (q : F⟦X⟧) * PowerSeries.derivative (y i) = ∑ j, (A i j : F⟦X⟧) * y j)
    (hq : q ≠ 0) (hM : M * q ∈ O) (hM' : IsIntegral ℤ (M / q.leadingCoeff)) (hg : g ≠ 0) (ht : Hull.Low t fun k => g.coeff k) :
    ∃ D : ℕ, 0 < D ∧ D ≤ (s * t) ^ finrank ℚ F ∧ ∀ m < n, ∀ j, (D * (M ^ 2) ^ n : ℕ) * divided q A m i j ∈ O := by
  let P (l : ℕ) (j : μ) : F[X] := M ^ n * q ^ (n - l) * divided q A l i j
  have hP (l : ℕ) (hl : l < n) : ∑ j, (P l j : F⟦X⟧) * y j = ((M * q) ^ n : F[X]) * hasse l (y i) := by
    simp only [P, Polynomial.coe_mul, Polynomial.coe_pow, mul_assoc, ← Finset.mul_sum, ← hasse_solution hy, mul_pow]
    rw [← mul_assoc (_ ^ (n - l)), pow_sub_mul_pow _ hl.le]
  obtain ⟨D, hD, hs, h⟩ := h₀.common h₁ hr free (pow_mem hM n) (u := fun m j => ∑ l ∈ Finset.range (m + 1), P l j * hasseDeriv (m - l) g) fun m hm => by
    rw [mul_comm _ (y i), hasse_mul, Finset.mul_sum]
    simp only [← coeToPowerSeries.ringHom_apply (φ := Finset.sum _ _), map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [← mul_assoc, ← hP l (by simp at hl; omega), Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul, mul_right_comm]; rfl
  obtain ⟨E, hE, hEt, hc⟩ := exists_cancel hg ht
  refine ⟨D * E, by positivity, ?_, fun m hm j => ?_⟩
  · rw [Nat.cast_mul, mul_pow]
    exact mul_le_mul hs hEt E.cast_nonneg (D.cast_nonneg.trans hs)
  have h2 := hc _ (invert (P := (P · j)) (fun m hm => h m hm j) m hm)
  have h3 := cancel (F := F) (f := E * D * M ^ n * divided q A m i j) (D := M ^ (n - m)) (pow_ne_zero (n - m) hq)
    (by simpa [div_pow] using hM'.pow (n - m)) (by convert h2 using 1; simp only [P]; ring)
  convert mul_mem (natCast_mem O (M ^ m)) h3 using 1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm.le
  rw [Nat.add_sub_cancel_left]
  push_cast
  ring

end Gauss
open Gauss

theorem galochkin_of_relations (e : F →+* ℂ) {q : F[X]} {A : Matrix μ μ F[X]} {y : μ → F⟦X⟧} (hq : q ≠ 0)
    (free : ∀ h : μ → F[X], ∑ i, (h i : F⟦X⟧) * y i = 0 → h = 0)
    (hy : ∀ i, (q : F⟦X⟧) * PowerSeries.derivative (y i) = ∑ j, (A i j : F⟦X⟧) * y j)
    (g : ℕ → F[X]) (h : ∀ b : ℝ, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, g n ≠ 0 ∧ Hull.Low (exp (C * n)) (fun k => (g n).coeff k) ∧
      ∀ a : ℕ → ℕ, (∀ j, a j ≤ exp (b * n)) → ∀ i, ∃ (δ : F[X]) (B : μ → F[X]), δ ≠ 0 ∧ Hull.Low (exp (C * n)) (fun k => δ.coeff k) ∧
        (∀ j k, IsIntegral ℤ ((B j).coeff k)) ∧ (δ : F⟦X⟧) * mix a n ((g n : F⟦X⟧) * y i) = ∑ j, (B j : F⟦X⟧) * y j) :
    Galochkin (q.map e) (A.map (Polynomial.map e)) := by
  classical
  have alg (x : F) : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ F).2 (.of_finite ℚ x)
  obtain ⟨M, hM, hint⟩ := Fund.exists_denominator (insert q.leadingCoeff⁻¹ q.coeffs) fun x _ => alg x
  have hMq : M * q ∈ O := fun k => by
    rw [coeff_natCast_mul]
    by_cases hk : q.coeff k = 0
    · simp [hk, isIntegral_zero]
    · exact hint _ (Finset.mem_insert_of_mem (coeff_mem_coeffs hk))
  obtain ⟨b, h₀⟩ := h 0
  obtain ⟨c, h₁⟩ := h (Module.finrank ℚ F * b)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h₀.and h₁)
  obtain ⟨K, hK⟩ := exists_nat_ge (exp (Module.finrank ℚ F * (c + b)))
  have row (n : ℕ) (hn : N ≤ n) (i : μ) : ∃ D : ℕ, 0 < D ∧ D ≤ (K * M ^ 2) ^ n ∧ ∀ m < n, ∀ j, D * divided q A m i j ∈ O := by
    obtain ⟨⟨hg, ht, h₀⟩, -, -, h₁⟩ := hN n hn
    obtain ⟨D, hD, hle, h⟩ := Related.row (r := exp (b * n)) (fun a ha => h₀ a (by simpa using ha) i)
      (fun a ha => h₁ a (by rwa [mul_assoc, exp_nat_mul]) i) (exp_nonneg _) free hy hq hMq (by rw [div_eq_mul_inv]; exact hint _ (by simp)) hg ht
    refine ⟨_, by positivity, ?_, h⟩
    rw [mul_pow]
    gcongr
    rw [← Nat.cast_le (α := ℝ), Nat.cast_pow]
    refine hle.trans (le_of_eq_of_le ?_ (pow_le_pow_left₀ (exp_nonneg _) hK n))
    rw [← exp_add, ← exp_nat_mul, ← exp_nat_mul]
    ring_nf
  have alg' (x : F) : IsAlgebraic ℤ (e x) := (alg x).algHom e.toIntAlgHom
  refine ⟨Polynomial.map_ne_zero hq, by simp [alg'], (K * M ^ 2) ^ ((N + 1) * Fintype.card μ), fun n => ?_⟩
  obtain rfl | hn := n.eq_zero_or_pos
  · exact ⟨1, by simp⟩
  choose D hD hle hO using row ((N + 1) * n) (by nlinarith)
  refine ⟨∏ i, D i, Finset.prod_pos fun i _ => hD i, (Finset.prod_le_pow_card _ _ _ fun i _ => hle i).trans_eq ?_, fun m hm i j k => ?_⟩
  · rw [← pow_mul, ← pow_mul, Finset.card_univ, mul_right_comm]
  obtain ⟨E, hE⟩ := Finset.dvd_prod_of_mem D (Finset.mem_univ i)
  convert (Fund.isIntegral_map e).2 ((isIntegral_natCast E).mul (hO i m (by nlinarith) j k)) using 1
  simp [hE, higher_map, divided]
  ring

end PCurvatureTheory.Conjugate
