import PCurvature.Frobenius.Divisibility

namespace PCurvatureTheory.Frob
open Polynomial
open scoped PowerSeries
variable {O : Type} [CommRing O] {p i i' n n' : ℕ} {q : O[X]} {f g : O⟦X⟧}

def Size (p : ℕ) (q : O[X]) (i n : ℕ) (f : O⟦X⟧) : Prop :=
  ∃ G : O[X], G.natDegree ≤ (q.natDegree + 1) * n ∧ (p : O⟦X⟧) ^ i ∣ (q : O⟦X⟧) ^ n * f - G

namespace Size

theorem coe_natCast (n : ℕ) : ((n : O[X]) : O⟦X⟧) = n := map_natCast coeToPowerSeries.ringHom n

theorem trivial : Size p q 0 n f := ⟨0, by simp⟩

theorem zero : Size p q i n 0 := ⟨0, by simp⟩

theorem coe {G : O[X]} (h : G.natDegree ≤ n) : Size p q i n G :=
  ⟨q ^ n * G, (natDegree_mul_le_of_le natDegree_pow_le h).trans_eq (by ring), by simp⟩

theorem add : Size p q i n f → Size p q i n g → Size p q i n (f + g) := fun ⟨F, a, x⟩ ⟨G, b, y⟩ =>
  ⟨F + G, natDegree_add_le_of_degree_le a b, by convert dvd_add x y using 1; push_cast; ring⟩

theorem sub : Size p q i n f → Size p q i n g → Size p q i n (f - g) := fun ⟨F, a, x⟩ ⟨G, b, y⟩ =>
  ⟨F - G, (natDegree_sub_le _ _).trans (max_le a b), by convert dvd_sub x y using 1; push_cast; ring⟩

theorem sum {ι : Type*} {s : Finset ι} {f : ι → O⟦X⟧} (h : ∀ k ∈ s, Size p q i n (f k)) : Size p q i n (∑ k ∈ s, f k) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem mul : Size p q i n f → Size p q i n' g → Size p q i (n + n') (f * g) := fun ⟨F, a, x⟩ ⟨G, b, y⟩ =>
  ⟨F * G, (natDegree_mul_le_of_le a b).trans_eq (by ring), by
    convert dvd_add (x.mul_right (q ^ n' * g)) (y.mul_right F) using 1; push_cast; ring⟩

theorem mono (h : Size p q i n f) (l : n ≤ n') : Size p q i n' f := by
  simpa [l] using h.mul (coe (G := 1) (n := n' - n) (by simp))

theorem anti (h : Size p q i n f) (l : i' ≤ i) : Size p q i' n f := h.imp fun _ h => ⟨h.1, (pow_dvd_pow _ l).trans h.2⟩

theorem congr (h : Size p q i n f) (e : (p : O⟦X⟧) ^ i ∣ g - f) : Size p q i n g :=
  h.imp fun _ h => ⟨h.1, by convert dvd_add h.2 (e.mul_left (q ^ n)) using 1; ring⟩

theorem of_pow_mul : Size p q i n (q ^ n' * f) → Size p q i (n + n') f := fun ⟨F, a, x⟩ =>
  ⟨F, a.trans (by gcongr; omega), by rwa [pow_add, mul_assoc]⟩

theorem derivative : Size p q i n f → Size p q i (n + 1) (PowerSeries.derivative f) := fun ⟨F, a, y, e⟩ => by
  refine ⟨q * F.derivative - n * (q.derivative * F), (natDegree_sub_le _ _).trans (max_le ?_ ?_),
    q * PowerSeries.derivative y - n * PowerSeries.derivative (q : O⟦X⟧) * y, ?_⟩
  · exact (natDegree_mul_le_of_le le_rfl (((natDegree_derivative_le _).trans (Nat.sub_le _ _)).trans a)).trans (by linarith)
  · exact (natDegree_mul_le_of_le (natDegree_natCast n).le
      (natDegree_mul_le_of_le ((natDegree_derivative_le _).trans (Nat.sub_le _ _)) a)).trans (by linarith)
  have : (F : O⟦X⟧) = q ^ n * f - p ^ i * y := by linear_combination -e
  simp only [Polynomial.coe_sub, Polynomial.coe_mul, coe_natCast, ← PowerSeries.derivative_coe, this]
  cases n <;> simp <;> ring

theorem pow_mul (h : Size p q i n f) (k : ℕ) : Size p q (i + k) n (p ^ k * f) := by
  obtain ⟨F, a, y, e⟩ := h
  refine ⟨(p ^ k : ℕ) * F, (natDegree_mul_le_of_le (natDegree_natCast _).le a).trans (by simp), y, ?_⟩
  rw [Polynomial.coe_mul, coe_natCast]; push_cast; linear_combination (p : O⟦X⟧) ^ k * e

theorem of_C_mul [IsDomain O] {c : O} {k : ℕ} (h : Size p q (i + k) n (.C c * f)) (hc : c ≠ 0) (d : c ∣ p ^ k) : Size p q i n f := by
  obtain ⟨F, a, y, e⟩ := h
  obtain ⟨z, hz⟩ : .C c ∣ (p : O⟦X⟧) ^ k := by simpa using _root_.map_dvd PowerSeries.C d
  rw [pow_add, hz] at e
  have : .C c ∣ (F : O⟦X⟧) := ⟨q ^ n * f - p ^ i * z * y, by linear_combination -e⟩
  obtain ⟨G, rfl⟩ := (C_dvd_iff_dvd_coeff c F).2 (by simpa using C_dvd_series.1 this)
  refine ⟨G, by rwa [natDegree_C_mul hc] at a, z * y, mul_left_cancel₀ ((map_ne_zero_iff _ PowerSeries.C_injective).2 hc) ?_⟩
  push_cast at e; linear_combination e

theorem degree {d : ℕ} (h : Size p q i n f) (l : (q.natDegree + 1) * n ≤ d) : Degree p q i d f :=
  ⟨n, h.imp fun _ h => ⟨(Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans l, h.1.trans l, h.2⟩⟩

theorem of_degree : Degree p q i n f → Size p q i n f := fun ⟨k, G, l, a, x⟩ => by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le l
  exact ⟨q ^ r * G, (natDegree_mul_le_of_le natDegree_pow_le a).trans (by nlinarith), by
    convert x.mul_left (q ^ r) using 1; push_cast; ring⟩

end Size
end PCurvatureTheory.Frob
