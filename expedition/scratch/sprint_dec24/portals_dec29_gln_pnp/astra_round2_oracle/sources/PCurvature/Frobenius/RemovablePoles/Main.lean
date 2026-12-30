import PCurvature.Frobenius.RemovablePoles.HorizontalQuotient
import PCurvature.Frobenius.RemovablePoles.CovariantDerivative

namespace PCurvatureTheory.Frob
open Polynomial Filter
open scoped PowerSeries

namespace Remove
variable {O ι κ : Type} [CommRing O] [Fintype ι] [DecidableEq ι] [Fintype κ] {m b p D E l n : ℕ} {T T' : Framed O ι κ m b} {P : O[X]}

theorem not_dvd_coe : ¬(p : O[X]) ∣ P → ¬(p : O⟦X⟧) ∣ P := by simp [natCast_dvd_series, natCast_dvd_poly]

theorem exists_divided (h : Adic O p) (w : Wide p T.toSys E) (hE : 8 * D < E) (hp : E < p) (T' : Sys O ι) :
    ∀ᶠ l in atTop, ∀ (P : O[X]) (G : Matrix ι ι O⟦X⟧), ¬(p : O⟦X⟧) ∣ P →
      (∀ i k, (p : O⟦X⟧) ^ l ∣ P * cov p T.toSys T' G i k - PowerSeries.derivative (P : O⟦X⟧) * G i k) → ∀ j ≤ D * p * l, ∀ i k,
      ∃ f : O⟦X⟧, (cov p T.toSys T')^[j] G i k = j.factorial * f ∧ (p : O⟦X⟧) ^ (l / 2) ∣ P * f - (hasseDeriv j P : O[X]) * G i k := by
  have := h.domain; have := h.charZero
  filter_upwards [w.dvd_nabla h hE hp (.series O) T.isUnit_coe_q (M := T.A.map fun a : O[X] => Ring.inverse (T.q : O⟦X⟧) * a)
    (Matrix.ext fun i k => by simpa using Ring.mul_inverse_cancel_left _ (T.A i k : O⟦X⟧) T.isUnit_coe_q)] with l small P G hP flat j hj i k
  have x : (j.factorial * p ^ (l / 2) : O⟦X⟧) ∣ P * (cov p T.toSys T')^[j] G i k - (Diff.series O).d^[j] ((Diff.series O).φ P) * G i k :=
    (Diff.series O).dvd_iterate h h.prime_series hP (l.div_le_self 2) flat
      (fun f hf t pos le => small _ (fun _ _ => dvd_mul_right _ _) f hf t pos (le.trans hj)) i k
  rw [← Function.Semiconj.iterate_right (fun a => ((Diff.series O).d_φ a).symm) j P, ← factorial_smul_hasseDeriv,
    LinearMap.smul_apply, map_nsmul, nsmul_eq_mul, mul_assoc] at x
  obtain ⟨f, e⟩ := (Diff.series O).cancel h h.prime_series j.factorial_ne_zero hP ((dvd_sub_left (dvd_mul_right _ _)).1 (dvd_of_mul_right_dvd x))
  rw [e, mul_left_comm, ← mul_sub, mul_dvd_mul_iff_left fun z => j.factorial_ne_zero (by simpa using congr(PowerSeries.constantCoeff $z))] at x
  exact ⟨f, e, x⟩

theorem exists_quotient (h : Adic O p) {q : O[X]} {d : ℕ} {G : O⟦X⟧} (hP : ¬(p : O[X]) ∣ P) (dP : P.natDegree ≤ d)
    (divided : ∀ j ≤ d, ∃ f, Size p q l n f ∧ (p : O⟦X⟧) ^ l ∣ P * f - (hasseDeriv j P : O[X]) * G) :
    ∃ g, Size p q l (d + n) g ∧ (p : O⟦X⟧) ^ l ∣ P * g - G := by
  choose! f size hf using divided
  obtain ⟨k, hk⟩ := not_forall.1 (mt natCast_dvd_poly.2 hP)
  obtain ⟨u, hu⟩ := (h.isUnit_iff.2 hk).exists_left_inv
  obtain ⟨c, dc, one⟩ : ∃ c : ℕ → O[X], (∀ j, (c j).natDegree ≤ j - k) ∧ ∑ j ∈ Finset.range (d + 1), c j * hasseDeriv j P = 1 :=
    ⟨fun j => C u * ((j.choose k : O[X]) * (-X) ^ (j - k)), fun j => by beta_reduce; compute_degree,
      by simp only [mul_assoc (C u), ← Finset.mul_sum, sum_hasseDeriv dP, ← map_mul, hu, map_one]⟩
  replace one := congr(coeToPowerSeries.ringHom $one)
  rw [map_sum, map_one] at one
  refine ⟨∑ j ∈ Finset.range (d + 1), c j * f j, .sum fun j hj => ?_, ?_⟩
  · rw [Finset.mem_range_succ_iff] at hj
    exact (Size.coe ((dc j).trans (by omega))).mul (size j hj)
  rw [← one_mul G, ← one, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun j hj => (hf j (Finset.mem_range_succ_iff.1 hj)).trans ⟨c j, by simp; ring⟩

omit [DecidableEq ι] in
theorem dvd_cov (h : Adic O p) {T T' : Sys O ι} {P : O⟦X⟧} {G g : Matrix ι ι O⟦X⟧} (hP : ¬(p : O⟦X⟧) ∣ P) {i k : ι}
    (flat : (p : O⟦X⟧) ^ l ∣ P * cov p T T' G i k - PowerSeries.derivative P * G i k) (hg : ∀ i k, (p : O⟦X⟧) ^ l ∣ P * g i k - G i k) :
    (p : O⟦X⟧) ^ l ∣ cov p T T' g i k := by
  have := h.domain
  obtain ⟨H, e⟩ := exists_nsmul_matrix (n := p ^ l) (g := P • g - G) (by simpa using hg)
  replace e := congr(cov p T T' $e i k)
  rw [map_sub, map_nsmul, show cov p T T' (P • g) = P • cov p T T' g + PowerSeries.derivative P • g from Diff.nabla_smul ..] at e
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at e
  rw [nsmul_eq_mul, Nat.cast_pow] at e
  obtain ⟨x, hx⟩ := flat
  obtain ⟨y, hy⟩ := hg i k
  exact h.prime_series.pow_dvd_of_dvd_mul_left (a := P ^ 2) _ (mt h.prime_series.dvd_of_dvd_pow hP)
    ⟨P * cov p T T' H i k + x - PowerSeries.derivative P * y, by linear_combination P * e + hx - PowerSeries.derivative P * hy⟩

end Remove

open Remove
variable (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (m b : ℕ)

theorem exists_approx (D : ℕ) : ∃ E > 0, ∃ D', ∀ p > E, ∀ (O : Type) [CommRing O], Adic O p → ∀ T T' : Framed O ι κ m b,
    Matched p T T' → Wide p T.toSys E → Rough p T.toSys T'.toSys D → Approx p T.toSys T'.toSys D' := by
  obtain ⟨K, hK⟩ : ∃ K, K = D + (b + 1) * D + (b + 2) * (1 + 2 * D) := ⟨_, rfl⟩
  refine ⟨8 * D + 1, by omega, 3 * (b + 1) * (D + K), fun p hp O _ h T T' hT w rough => ?_⟩
  have := h.domain; have := h.charZero; have := h.prime.two_le
  refine (Nat.tendsto_div_const_atTop two_ne_zero).frequently
    ((rough.and_eventually ((exists_divided (D := D) h w (by omega) hp T'.toSys).and (eventually_ge_atTop 2))).mono ?_)
  rintro l ⟨⟨P, G, hP, ⟨r, s, hG⟩, dP, dG, flat⟩, divided, hl⟩
  replace flat (i k) : (p : O⟦X⟧) ^ l ∣
      P * cov p T.toSys T'.toSys (G.map fun a : O[X] => (a : O⟦X⟧)) i k - PowerSeries.derivative (P : O⟦X⟧) * G i k := by
    rw [← (T.isUnit_coe_q.mul (isUnit_expand h.prime.pos T'.toSys)).dvd_mul_left]
    refine (flat i k).trans (dvd_of_eq ?_)
    rw [defect_eq h.prime.pos, PowerSeries.derivative_coe]; push_cast; ring
  have this (i k) := exists_quotient (q := T.q) (l := l / 2) (n := K * p * l) (G := G i k) h hP dP fun j hj => by
    obtain ⟨f, e, x⟩ := divided P (G.map fun a : O[X] => (a : O⟦X⟧)) (not_dvd_coe hP) flat j hj i k
    refine ⟨f, .of_C_mul (k := 2 * D * l) ?_ (Nat.cast_ne_zero.2 j.factorial_ne_zero)
      ((h.factorial_dvd j).trans (pow_dvd_pow _ (Nat.div_le_of_le_mul ?_))), x⟩
    · rw [map_natCast, ← e]
      exact (size_iterate h hT dG j i k _).mono (by grw [hj, l.div_le_self 2, hK]; exact le_of_eq (by ring))
    · linarith [Nat.mul_le_mul_left (D * l) (show p ≤ 2 * (p - 1) by omega)]
  choose g size hg using this
  refine ⟨.of g, ⟨r, s, fun d => not_dvd_coe hG ?_⟩, fun i k => ⟨(size i k).degree ?_, ?_⟩⟩
  · exact (dvd_iff_dvd_of_dvd_sub ((dvd_pow_self _ (by omega)).trans (hg r s))).1 (d.mul_left _)
  · calc _ = (T.q.natDegree + 1) * ((D + K) * p) * l := by ring
      _ ≤ (b + 1) * ((D + K) * p) * (3 * (l / 2)) := by gcongr; exacts [T.degree_q, by omega]
      _ = _ := by ring
  rw [defect_eq h.prime.pos]
  exact (dvd_cov (G := G.map fun a : O[X] => (a : O⟦X⟧)) (g := .of g) h (not_dvd_coe hP)
    ((pow_dvd_pow _ (l.div_le_self 2)).trans (flat i k)) hg).mul_left _

end PCurvatureTheory.Frob
