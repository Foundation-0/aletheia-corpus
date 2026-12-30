import PCurvature.ConjugateConnections.Relations.LimitSystem

namespace PCurvatureTheory.Conjugate
open Polynomial Matrix Filter Topology Real
open scoped PowerSeries

variable {F μ : Type} [Field F] [NumberField F] [Fintype μ] [DecidableEq μ] {e : F →+* ℂ} {y : μ → ℂ⟦X⟧}

namespace Relations

theorem comb_defect {q q' G : ℂ[X]} {A A' P : Matrix μ μ ℂ[X]} {z : μ → ℂ⟦X⟧} (hy : ∀ j, q * PowerSeries.derivative (y j) = comb (A j) y)
    (hz : ∀ j, q' * PowerSeries.derivative (z j) = comb (A' j) z) (j : μ) : let E j := comb (P j) y - G * z j
    ↑(q * q' * G) * mix id 2 (E j) + ↑(-(q * q') * derivative G) * E j + ↑(-q * G) * comb (A' j) E = comb (defect q A q' A' G P j) y := by
  change _ = comb (fun k => q * q' * (G * derivative (P j k) - derivative G * P j k) + G * (q' * ∑ l, P j l * A l k - q * ∑ l, A' j l * P l k)) y
  simp only [add_comb, sub_comb, mul_comb, comb_comb, comb_sub, comb_mul, mix_id, map_sub, Derivation.leibniz, PowerSeries.derivative_coe, smul_eq_mul,
    Polynomial.coe_mul, Polynomial.coe_neg]
  linear_combination (q' * G : ℂ⟦X⟧) * derivative_comb (P j) hy - (q * G * G : ℂ⟦X⟧) * hz j

theorem Tower.nearly {T : Sol ℂ μ} (e : F →+* ℂ) (hR : Rigid T.y) (d : ℕ) {q : ℂ[X]} {A : Matrix μ μ ℂ[X]}
    (hy : ∀ j, q * PowerSeries.derivative (T.y j) = comb (A j) T.y) :
    ∀ᶠ w in atTop, ∀ ⦃Z : Sol F μ⦄ ⦃Δ⦄, Tower T e d (w + 1) Z.y Δ → NearlyEquivalent q A (Z.q.map e) (Z.A.map (Polynomial.map e)) := by
  filter_upwards [rigid hR (4 * d + 2)] with w hw Z Δ h
  obtain ⟨Q, P, hQ, bQ, hP, bP, ht⟩ := h.frame.full
  have hG := hQ.mul (h.int.poly e)
  have bG := bQ.mul (h.int.big (large_two ▸ h.ne) e)
  have c := Poly.const (2 ^ · : ℕ → ℕ)
  let D i := defect q A (Z.q.map e) (Z.A.map (Polynomial.map e)) (Q i * (Δ i).map e) (P i)
  have hD j k : Poly (2 ^ ·) (4 * d + 2) (D · j k) :=
    (((c (q * Z.q.map e)).mul ((hG.mul (hP j k).derivative).sub (hG.derivative.mul (hP j k)))).mono (by omega)).add
      ((hG.mul (((c (Z.q.map e)).mul (.sum (fun l => (hP j l).mul (c (A l k))) .univ)).sub
        ((c q).mul (.sum (fun l => ((c ((Z.A j l).map e)).mul (hP l k)).mono (add_comm ..).le) .univ)))).mono (by omega))
  replace ht j : Tiny (2 ^ ·) (w + 1) fun i => comb (P i j) T.y - ↑(Q i * (Δ i).map e) * PowerSeries.map e (Z.y j) :=
    (ht j).congr fun i => by rw [map_mul, map_coe, Polynomial.coe_mul, mul_assoc]
  replace hw j := hw (D · j) (hD j) <|
    (((((ht j).mix (small_id _)).mul ((c _).mul hG)).add (((ht j).mono w.le_succ).mul ((c _).mul hG.derivative))).add
      (((Tiny.comb ht fun k => c (Z.A.map (Polynomial.map e) j k)).mono w.le_succ).mul ((c _).mul hG))).congr fun i =>
        comb_defect (q' := Z.q.map e) (z := fun j => PowerSeries.map e (Z.y j)) hy (fun j => by
          rw [Fund.derivative_map, ← map_coe, ← map_mul, Z.eq, map_comb]; rfl) j
  obtain ⟨C, hC, h1, h2, h3, h4⟩ := ((eventually_ge_atTop 0).and (hG.eventually.and ((eventually_all.2 fun j : μ × μ => (hP j.1 j.2).eventually).and
    ((bG.coeff hG).and (bP.coeff (.det hP)))))).exists
  have hN i : 2 ^ i ≤ (4 * d + 2) * 2 ^ i := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨C, fun L => (tendsto_atTop_mono (fun i => Nat.lt_two_pow_self.le.trans (hN i)) tendsto_id).frequently (Eventually.frequently ?_)⟩
  rw [← large_two]
  filter_upwards [h1, eventually_all.2 h2, h3, h4, eventually_all.2 fun j => hw j (-L * (4 * d + 2 : ℕ))] with i h1 h2 h3 h4 h5
  have := mul_le_mul_of_nonneg_left (Nat.cast_le.2 (hN i)) hC
  have up {s p} (hs : s ≤ 4 * d + 2) (h : Size (s * 2 ^ i) (exp (C * (2 ^ i : ℕ))) p) : Size ((4 * d + 2) * 2 ^ i) (exp (C * ((4 * d + 2) * 2 ^ i : ℕ))) p :=
    ⟨h.1.trans (by gcongr), fun k => (h.2 k).trans (exp_le_exp.2 this)⟩
  exact ⟨_, P i, up (by omega) h1, fun j k => up (by omega) (h2 (j, k)), h3.imp fun _ h => le_trans (exp_le_exp.2 (by linarith)) h.le,
    h4.imp fun _ h => le_trans (exp_le_exp.2 (by linarith)) h.le, by rwa [Nat.cast_mul, ← mul_assoc]⟩

end Relations

open Relations in
theorem Framed.exists_system {q₀ : ℂ[X]} (h : Framed e q₀ y) (hq : q₀.eval 0 ≠ 0) (hR : Rigid y) (S : Sys ℂ μ)
    (hy : ∀ i, (S.q : ℂ⟦X⟧) * PowerSeries.derivative (y i) = ∑ j, (S.A i j : ℂ⟦X⟧) * y j) :
    ∃ q A, Galochkin q A ∧ NearlyEquivalent S.q S.A q A := by
  let T : Sol ℂ μ := ⟨q₀ * S.q, fun j k => q₀ * S.A j k, y, mul_ne_zero (by rintro rfl; simp at hq) S.q_ne_zero, fun j => by
    rw [mul_comb, Polynomial.coe_mul, mul_assoc, hy]; rfl⟩
  change Rigid T.y at hR
  obtain ⟨_, h⟩ := exists_frames (T := T) h hq (dvd_mul_right ..)
  obtain ⟨d, h⟩ := exists_tower hR h
  obtain ⟨w, h1, h2, h3⟩ := ((Tower.solves e hR d).and ((Tower.galochkin e hR d).and (Tower.nearly e hR d hy))).exists
  obtain ⟨z, Δ, h⟩ := h (w + 1)
  obtain ⟨Z, rfl⟩ := h1 h
  exact ⟨_, _, h2 h, h3 h⟩

end PCurvatureTheory.Conjugate
