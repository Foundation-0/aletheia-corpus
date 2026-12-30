import PCurvature.Units.Diagonal.DerivativeIdeal

noncomputable section
namespace PCurvatureTheory.Diag.Theta
open MvPolynomial Matrix Finset
open scoped PowerSeries
variable {R ι : Type*} [CommRing R] {w : ι → ℕ} {d e : ℤ} {f g : MvPolynomial ι R}

theorem low_zero : Low w d (0 : MvPolynomial ι R) := by simp [Low]

theorem low_mono (h : Low w d f) (he : d ≤ e) : Low w e f := fun m hm => (h m hm).trans he

theorem low_add (hf : Low w d f) (hg : Low w d g) : Low w d (f + g) := fun m hm => by
  classical exact (mem_union.1 (support_add hm)).elim (hf m) (hg m)

theorem low_mul (hf : Low w d f) (hg : Low w e g) : Low w (d + e) (f * g) := fun m hm => by
  classical
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 (support_mul f g hm)
  have := hf a ha; have := hg b hb
  rw [_root_.map_add]; omega

theorem slow_map (a : R⟦X⟧) : Slow w (a.map C) := ⟨0, fun m n hn => by
  classical
  obtain rfl : n = 0 := by simpa using support_monomial_subset hn
  simp⟩

variable (R w) in
def slow : Subsemiring (MvPolynomial ι R)⟦X⟧ where
  carrier := {a | Slow w a}
  zero_mem' := by simpa using slow_map (w := w) (0 : R⟦X⟧)
  one_mem' := by simpa using slow_map (w := w) (1 : R⟦X⟧)
  add_mem' := fun ⟨c, h⟩ ⟨c', h'⟩ => ⟨max c c', fun m => low_add (low_mono (h m) (by omega)) (low_mono (h' m) (by omega))⟩
  mul_mem' := fun ⟨c, h⟩ ⟨c', h'⟩ => ⟨c + c', fun m => by
    rw [PowerSeries.coeff_mul]
    exact sum_induction _ (Low w _) (fun _ _ => low_add) low_zero fun x hx =>
      low_mono (low_mul (h _) (h' _)) (by rw [mem_antidiagonal] at hx; omega)⟩

theorem slow_expand {p : ℕ} [NeZero p] (hp : 2 ≤ p) {a : (MvPolynomial ι R)⟦X⟧} (h : ∀ n : ℕ, Low w (2 * n + d) (PowerSeries.coeff n a)) :
    Slow w (a.expand p (NeZero.ne p)) := ⟨d, fun m => by
  rw [PowerSeries.coeff_expand]; split_ifs
  · have := Nat.div_le_div_left (a := m) hp two_pos
    exact low_mono (h _) (by generalize m / p = n at *; omega)
  · exact low_zero⟩

variable {k s p : ℕ} [Fact p.Prime] (D : Nodes p s) (l : Fin k × Fin s → ℂ_[p]) (j : Fin s)

theorem sum_pair (θ : Matrix (Fin k) (Fin k) R⟦X⟧) (K L : MvPolynomial (Fin k) R) (x : R) (N : ℕ) :
    ∑ m ∈ range (N + 1), N.choose m • (x ^ (N - m) * pair θ (K * (L - C x) ^ m)) = pair θ (K * L ^ N) := by
  conv_rhs => rw [← sub_add_cancel L (C x), add_pow, mul_sum, map_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [← smul_eq_mul, ← _root_.map_smul, ← map_nsmul, smul_eq_C_mul, nsmul_eq_mul, _root_.map_pow]; congr 1; ring

def term (ν : Fin k × Fin s) : Matrix (Fin k) (Fin k) ℂ_[p]⟦X⟧ :=
  of fun a b => if (a : ℕ) + 1 = k ∧ b.rev = ν.1 then D.basis j ν.2 else 0

theorem system_centred : D.system (centred l) j = (D.system l j).map (PowerSeries.map C) +
    ∑ ν, (X ν : MvPolynomial (Fin k × Fin s) ℂ_[p]) • (term D j ν).map (PowerSeries.map (C (σ := Fin k × Fin s))) := by
  ext a b : 1
  by_cases h : (a : ℕ) + 1 = k
  · simp [Nodes.system, companion, term, h, Matrix.sum_apply, centred, Fintype.sum_prod_type, apply_ite (PowerSeries.map _), add_mul,
      sum_add_distrib, PowerSeries.smul_eq_C_mul]
    exact add_comm ..
  · simp [Nodes.system, companion, term, h, Matrix.sum_apply]

theorem system_map : (D.system (centred l) j).map (PowerSeries.map constantCoeff) = D.system l j := by
  ext a b n
  simp [system_centred, Matrix.sum_apply]

end PCurvatureTheory.Diag.Theta
