import PCurvature.Basic.Operations
import PCurvature.Frobenius.PoleBounds.PoleAtPoint
import PCurvature.Frobenius.RemovablePoles.PoleOrder

namespace PCurvatureTheory.Frob
open Polynomial Filter
open scoped PowerSeries LaurentSeries

namespace Local
variable {O R k ι κ : Type} [CommRing O] [CommRing R] [Field k] [Fintype ι] [DecidableEq ι] [Fintype κ] {m b p n : ℕ} {T T' : Framed O ι κ m b}
  {g : Matrix ι ι O⟦X⟧} {P : Matrix ι ι O[X]}

theorem exists_global (π : O →+* R) {c N : ℕ} (hc : (c : R) = 0) (hP : ∀ i j, (c : O⟦X⟧) ∣ (T.q : O⟦X⟧) ^ n * g i j - P i j)
    {r : Option κ → Matrix ι ι O⸨X⸩} (h : ∀ a, IdelesOfOrders (-N) (frac T a n P + c • r a)) (i j : ι) :
    ∃ G : R[X], G.natDegree ≤ (b + 1) * N ∧ ((T.q.map π : R[X]) : R⟦X⟧) ^ N * (g i j).map π = G ∧
      ∀ a, germ (T.map π) a G = germ (T.map π) a (T.map π).q ^ N * lmap π ((frac T a n P + c • r a) i j) := by
  have m (a : Option κ) (Q : O[X]) : lmap π (germ T a Q) = germ (T.map π) a (Q.map π) := by rw [germ, lmap_loc, Option.map_map]; rfl
  have e (a : Option κ) : germ (T.map π) a (T.map π).q ^ n * lmap π ((frac T a n P + c • r a) i j) = germ (T.map π) a ((P i j).map π) := by
    have : lmap π (c * r a i j) = 0 := by ext; rw [coeff_lmap, coeff_natCast_mul]; simp [hc]
    rw [Matrix.add_apply, Matrix.smul_apply, nsmul_eq_mul, map_add, this, add_zero, show (T.map π).q = T.q.map π from rfl, ← m, ← m, ← map_pow, ← map_mul]
    exact congr(lmap π ($(smul_frac T a n P) i j))
  obtain ⟨G, d, hG⟩ := glue (T.map π) fun a => ⟨_, (h a i j).lmap π, e a⟩
  refine ⟨G, d, ((T.map π).isUnit_coe_q.pow n).mul_left_cancel ?_, fun a => ((isUnit_germ (T.map π) a).pow n).mul_left_cancel ?_⟩
  · have := _root_.map_dvd (PowerSeries.map π) (hP i j)
    rw [map_natCast, ← map_natCast (PowerSeries.C (R := R)), hc, map_zero, zero_dvd_iff, map_sub, map_mul, map_pow, ← polynomial_map_coe,
      ← polynomial_map_coe, sub_eq_zero] at this
    rw [mul_left_comm]
    exact congr(_ * $this).trans (mod_cast hG)
  · rw [mul_left_comm, e]; simp only [← map_pow, ← map_mul, hG]

theorem degree_of_entryOrders {l N : ℕ} (hP : ∀ i j, (p : O⟦X⟧) ^ l ∣ (T.q : O⟦X⟧) ^ n * g i j - P i j)
    (h : ∀ a, ∃ r : Matrix ι ι O⸨X⸩, IdelesOfOrders (-N) (frac T a n P + p ^ l • r)) (i j : ι) : Degree p T.q l ((b + 1) * N) (g i j) := by
  choose r h using h
  let π := Ideal.Quotient.mk (.span {(p : O) ^ l})
  have z (x : O) : (p : O) ^ l ∣ x ↔ π x = 0 := (Ideal.Quotient.eq_zero_iff_dvd _ _).symm
  obtain ⟨G, d, e, -⟩ := exists_global π (by simpa using (z _).1 dvd_rfl) (mod_cast hP) h i j
  obtain ⟨G, rfl, deg⟩ := exists_natDegree_eq_of_mem_lifts (map_surjective π Ideal.Quotient.mk_surjective G)
  refine ⟨N, G, Nat.le_mul_of_pos_left _ b.succ_pos, deg.trans_le d, pow_dvd_series.2 fun s => ?_⟩
  rw [z, ← PowerSeries.coeff_map, map_sub (PowerSeries.map π), map_mul, map_pow, ← polynomial_map_coe, ← polynomial_map_coe, e]; simp

theorem exists_cartier [CharP k p] (π : O →+* k) (h : Adic O p) (hT : Matched p T T') (ne : ∃ i j, ¬(p : O⟦X⟧) ∣ g i j)
    (hg : Divides (p : O⟦X⟧) (defect p T.toSys T'.toSys g)) (hP : ∀ i j, (p : O⟦X⟧) ∣ (T.q : O⟦X⟧) ^ n * g i j - P i j)
    (hr : ∀ a, ∃ r : Matrix ι ι O⸨X⸩, Respects p T' a (frac T a n P + p • r)) : ∃ G, Cartier p (T.map π) (T'.map π) G ∧ Reduces p π T g G := by
  choose r hr using hr
  choose G deg red e using exists_global π (N := (2 * b + 1) * p) (r := r) (CharP.cast_eq_zero k p) hP fun a => ((hr a).order_bound_of_respects h.prime.ne_zero).mono (by simp)
  refine ⟨.of G, ⟨fun a => ?_, fun z => ?_, fun i j => (deg i j).trans_eq (mul_assoc ..).symm, ?_, fun a i j => ?_⟩, red⟩
  · exact show π _ = π _ ^ p by simpa [sub_eq_zero] using (h.map_eq_zero π).2 (hT.pt a)
  · obtain ⟨i, j, ne⟩ := ne
    exact ne ((h.series_map_eq_zero π).1 (((T.map π).isUnit_coe_q.pow _).mul_right_eq_zero.1 ((red i j).trans (by simp [show G i j = 0 from congr($z i j)]))))
  · refine Matrix.ext fun i j => coe_injective k ?_
    have p0 : (p : k⟦X⟧) = 0 := by rw [← map_natCast (PowerSeries.C (R := k)), CharP.cast_eq_zero, map_zero]
    have u := ((T'.toSys.expand p h.prime.ne_zero).isUnit_coe_q.map (PowerSeries.map π)).ne_zero
    have := (h.series_map_eq_zero π).2 (hg i j)
    simp only [Sys.expand] at u
    simp [defect, p0, u, Matrix.mul_apply, sub_eq_zero] at this
    change ((T.q.map π * derivative (G i j) : k[X]) : k⟦X⟧) = coeToPowerSeries.ringHom (∑ s, (T.A i s).map π * G s j)
    simp only [map_sum, coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, ← PowerSeries.derivative_coe, ← red, polynomial_map_coe,
      mul_left_comm _ (_ ^ _), ← Finset.mul_sum, ← this]
    simp [p0, Fund.derivative_map, mul_left_comm]
  · have : ((Matrix.of G).map (germ (T.map π) a) * ((T'.map π).H a).map (stretch p)) i j = germ (T.map π) a (T.map π).q ^ ((2 * b + 1) * p) *
        lmap π (((frac T a n P + p • r a) * (T'.H a).map (stretch p)) i j) := by
      simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, e, map_sum, map_mul, lmap_stretch, Finset.mul_sum, mul_assoc]; rfl
    rw [this, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (isUnit_germ (T.map π) a).ne_zero, one_pow, one_mul]
    exact (hr a i j).lmap π

end Local

open Local
variable (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (m b : ℕ)

theorem exists_tower (D : ℕ) : ∃ E > 0, ∀ p > E, ∀ (O : Type) [CommRing O], Adic O p → ∀ T T' : Framed O ι κ m b,
    Matched p T T' → Wide p T.toSys E → Approx p T.toSys T'.toSys D →
    ∀ (k : Type) [Field k] [CharP k p] (π : O →+* k), Tower p π T T' := by
  refine ⟨8 * (m * (2 * b + 1) * (D + 3)) + 2, by omega, fun p hp O _ h T T' hT wide approx k _ _ π => ⟨(b + 1) * (2 * ((2 * b + 1) * p)), fun l₀ => ?_⟩⟩
  obtain ⟨l, ⟨g, ne, hg⟩, hl, pole⟩ := (approx.and_eventually ((eventually_gt_atTop (2 * l₀)).and
    (eventually_all.2 (eventually_local (D := D) h hT wide (by omega) hp)))).exists
  choose G deg hG using fun i j => Size.of_degree (hg i j).1
  have pole a := pole a G (fun i j => (deg i j).trans (by gcongr; exact T.degree_q)) (divides_fault hG fun i j => (hg i j).2)
  have d : (p : O⟦X⟧) ∣ (p : O⟦X⟧) ^ l := dvd_pow_self _ (by omega)
  obtain ⟨G', c, r⟩ := exists_cartier π h hT ne (fun i j => d.trans (hg i j).2) (fun i j => d.trans (hG i j)) fun a => (pole a).1
  refine ⟨g, G', c, r, fun i j => ⟨(pow_dvd_pow _ (by omega)).trans (hg i j).2, fun s hs => ?_⟩⟩
  rw [mul_assoc]
  exact degree_of_entryOrders (fun i j => (pow_dvd_pow _ (by omega)).trans (hG i j)) (fun a => (pole a).2 s (by omega)) i j

end PCurvatureTheory.Frob
