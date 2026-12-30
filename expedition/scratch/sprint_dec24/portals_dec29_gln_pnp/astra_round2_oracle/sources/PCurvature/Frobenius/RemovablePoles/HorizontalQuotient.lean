import PCurvature.Frobenius.RemovablePoles.DividedCovariantDerivatives

namespace PCurvatureTheory.Frob
open Polynomial Finset
variable {O A ι : Type} [CommRing O] [CommRing A] [Fintype ι] {p l l' j : ℕ}

theorem sum_hasseDeriv {P : O[X]} {n : ℕ} (h : P.natDegree ≤ n) (k : ℕ) :
    ∑ j ∈ range (n + 1), (j.choose k : O[X]) * (-X) ^ (j - k) * hasseDeriv j P = C (P.coeff k) := by
  have e (j) : (taylor X (P.map C)).coeff j = hasseDeriv j P := by
    have : hasseDeriv j (P.map C) = (hasseDeriv j P).map C := by ext1; simp [hasseDeriv_coeff]
    rw [taylor_coeff, this, eval_map, eval₂_C_X]
  have : (taylor (-X) (taylor X (P.map C))).coeff k = C (P.coeff k) := by simp [taylor_taylor]
  rw [← this, taylor_coeff, hasseDeriv_apply, sum_over_range' _ (by simp) (n + 1)
    (by rw [natDegree_taylor]; exact Nat.lt_succ_of_le (natDegree_map_le.trans h)), eval_finsetSum]
  exact sum_congr rfl fun j _ => by rw [eval_monomial, e]; ring

namespace Diff
variable (δ : Diff O A) {M B G : Matrix ι ι A} {a : A}

theorem d_pow (a : A) (n : ℕ) : δ.d (a ^ (n + 1)) = (n + 1) • (a ^ n * δ.d a) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, δ.d_mul, ih]; ring

theorem iterate_pow_smul (a : A) (n j : ℕ) (G : Matrix ι ι A) :
    ∃ H, (nabla δ.d M B)^[j] (a ^ (n + 1) • G) = a ^ (n + 1) • (nabla δ.d M B)^[j] G + (n + 1) • H := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨H, e⟩ := ih
    refine ⟨(a ^ n * δ.d a) • (nabla δ.d M B)^[j] G + nabla δ.d M B H, ?_⟩
    simp only [Function.iterate_succ_apply', e, map_add, map_nsmul, δ.nabla_smul, δ.d_pow]; module

theorem iterate_smul {c : A} {f : Matrix ι ι A} {i k : ι} (h : ∀ t, 0 < t → t ≤ j → t.factorial * c ∣ (nabla δ.d M B)^[t] f i k) (a : A) :
    j.factorial * c ∣ (nabla δ.d M B)^[j] (a • f) i k - δ.d^[j] a * f i k := by
  rw [iterate_leibniz HSMul.hSMul _ _ _ δ.nabla_smul, Matrix.sum_apply, ← add_sum_erase _ _ (a := (j, 0)) (by simp)]
  simp only [Nat.choose_self, one_smul, Matrix.smul_apply, smul_eq_mul, Function.iterate_zero_apply, add_sub_cancel_left]
  refine dvd_sum fun ⟨s, t⟩ e => ?_
  obtain ⟨ne, rfl⟩ : (s = j → t ≠ 0) ∧ s + t = j := by simpa using e
  convert mul_dvd_mul_left ((s + t).choose s : A) (mul_dvd_mul (δ.dvd s a) (h t (by omega) (by omega))) using 1
  · rw [Nat.choose_symm_add, ← Nat.add_choose_mul_factorial_mul_factorial]; push_cast; ring
  · simp

variable [IsDomain A] (h : Adic O p) (hp : Prime (p : A))
include δ h hp

theorem cancel {n : ℕ} {x : A} (hn : n ≠ 0) (ha : ¬(p : A) ∣ a) (d : (n : A) ∣ a * x) : (n : A) ∣ x := by
  have e := (h.associated hn).map (δ.φ.comp C)
  simp only [map_pow, map_natCast] at e
  exact e.symm.dvd.trans (hp.pow_dvd_of_dvd_mul_left _ ha (e.dvd.trans d))

theorem dvd_iterate (ha : ¬(p : A) ∣ a) (hl : l' ≤ l) (hG : ∀ i k, (p : A) ^ l ∣ a * nabla δ.d M B G i k - δ.d a * G i k)
    (small : ∀ f, (∀ i k, (p : A) ^ l ∣ nabla δ.d M B f i k) → ∀ t, 0 < t → t ≤ j → ∀ i k, (t.factorial * p ^ l' : A) ∣ (nabla δ.d M B)^[t] f i k)
    (i k : ι) : (j.factorial * p ^ l' : A) ∣ a * (nabla δ.d M B)^[j] G i k - δ.d^[j] a * G i k := by
  have pos (l) : 0 < j.factorial * p ^ l := Nat.mul_pos j.factorial_pos (pow_pos h.prime.pos l)
  obtain ⟨n, hn⟩ : ∃ n, n + 2 = 2 * (j.factorial * p ^ l) := ⟨_, Nat.sub_add_cancel (by linarith [pos l])⟩
  have d : (j.factorial * p ^ l : A) ∣ n + 2 := by exact_mod_cast Nat.cast_dvd_cast (α := A) (Dvd.intro_left 2 hn.symm)
  have x := δ.iterate_smul (fun t pos le => small (a ^ (n + 1) • G) (fun i k => by
    convert dvd_add ((hG i k).mul_left (a ^ n)) ((dvd_of_mul_left_dvd d).mul_left (a ^ n * δ.d a * G i k)) using 1
    simp only [δ.nabla_smul, δ.d_pow, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring) t pos le i k) a
  obtain ⟨H, e⟩ := δ.iterate_pow_smul (M := M) (B := B) a (n + 1) j G
  rw [smul_smul, ← pow_succ', e] at x
  rw [← Nat.cast_pow, ← Nat.cast_mul]
  refine δ.cancel h hp (pos l').ne' (a := a ^ (n + 1)) (mt hp.dvd_of_dvd_pow ha) ?_
  push_cast
  convert dvd_sub x (((mul_dvd_mul_left _ (pow_dvd_pow _ hl)).trans d).mul_right (H i k)) using 1
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

end Diff
end PCurvatureTheory.Frob
