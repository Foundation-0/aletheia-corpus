import PCurvature.Frobenius.PoleBounds.TaylorChangeOfLift
import PCurvature.Frobenius.PoleBounds.NegativeWeights

noncomputable section
namespace PCurvatureTheory.Frob.Local
open Polynomial Matrix Finset Filter
open scoped PowerSeries LaurentSeries
variable {O A ι κ : Type} [CommRing O] [CommRing A] [Fintype ι] [DecidableEq ι] [Fintype κ] {m b p : ℕ}

section
variable (p) (S S' : Sys O ι) (φ : O[X] →+* A) (d : A →+ A) (n : ℕ)

def fault : Matrix ι ι A →+ Matrix ι ι A := .mk' (fun g => φ (expand O p S'.q) • (φ S.q • g.map d - S.A.map φ * g - (n * φ (derivative S.q)) • g) +
  φ (derivative (X ^ p) * S.q) • (g * (S'.A.map (expand O p)).map φ)) fun f g => by
    simp only [Matrix.map_add _ d.map_add, mul_add, add_mul]; module

variable {φ d}

theorem fault_map (h : ∀ P, d (φ P) = φ (derivative P)) (G : Matrix ι ι O[X]) :
    fault p S S' φ d n (G.map φ) = (fault p S S' (.id _) (derivative (R := O)).toAddMonoidHom n G).map φ := by
  ext1; simp [fault, Matrix.mul_apply, h]

theorem fault_smul (h : ∀ P, d (φ P) = φ (derivative P)) (hd : ∀ a b, d (a * b) = a * d b + b * d a) (g : Matrix ι ι A) :
    fault p S S' φ d n (φ S.q ^ n • g) = φ S.q ^ n • fault p S S' φ d 0 g := by
  simp only [fault, AddMonoidHom.mk'_apply, Fund.leibniz_smul d hd, Matrix.smul_mul, Matrix.mul_smul, ← h]
  linear_combination (norm := module) φ (expand O p S'.q) • Fund.leibniz_pow d hd (φ S.q) n • g

theorem fault_zero (h : ∀ P, d (φ P) = φ (derivative P)) {M : Matrix ι ι A} (hM : φ S.q • M = S.A.map φ) (g : Matrix ι ι A) : fault p S S' φ d 0 g =
    φ S.q • (φ (expand O p S'.q) • nabla d M 0 g + d (φ (expand O p X)) • (g * S'.A.map fun P => φ (expand O p P))) := by
  simp only [fault, AddMonoidHom.mk'_apply, nabla_apply, ← hM, h, expand_X, map_mul, Matrix.map_map, Function.comp_def, Matrix.smul_mul, mul_zero]
  module

variable {p S S' n}

theorem divides_fault {g : Matrix ι ι O⟦X⟧} {G : Matrix ι ι O[X]} {l : ℕ} (hG : ∀ i k, (p : O⟦X⟧) ^ l ∣ (S.q : O⟦X⟧) ^ n * g i k - G i k)
    (hg : Divides ((p : O⟦X⟧) ^ l) (defect p S S' g)) : Divides ((p : O[X]) ^ l) (fault p S S' (.id _) (derivative (R := O)).toAddMonoidHom n G) := by
  let φ : O[X] →+* O⟦X⟧ := coeToPowerSeries.ringHom
  let d := (PowerSeries.derivative (R := O)).toLinearMap.toAddMonoidHom
  have h (P : O[X]) : d (φ P) = φ (derivative P) := PowerSeries.derivative_coe P
  have : fault p S S' φ d 0 g = defect p S S' g := by
    ext1; simp [fault, defect, Matrix.mul_apply, derivative_X_pow]; simp [φ, d]
  obtain ⟨r, e⟩ := exists_nsmul_matrix (n := p ^ l) (g := φ S.q ^ n • g - G.map φ) (by simpa [φ] using hG)
  have e := congr(fault p S S' φ d n $e)
  rw [map_sub, map_nsmul, fault_smul _ _ _ _ h (by simp [d]), fault_map _ _ _ _ h, this] at e
  intro i k
  have : (p : O⟦X⟧) ^ l ∣ (p ^ l • fault p S S' φ d n r) i k := by rw [Matrix.smul_apply]; simp
  rw [← e] at this
  simpa [pow_dvd_poly, pow_dvd_series, φ] using (dvd_iff_dvd_of_dvd_sub this).1 (hg.smul _ i k)

end

theorem entryOrders_of_frobenius_change {K : ℚ} (hK : 0 ≤ K) {w : ℕ → Matrix ι ι O⸨X⸩} (hw : ∀ j : ℕ, IdelesOfOrders (-(K * j)) (w j)) {g r : Matrix ι ι O⸨X⸩} {N l : ℕ}
    (h : IdelesOfOrders (-K) (∑ j ∈ range N, p ^ (j / 2 + 1) • (g * w (j + 1)) + g + p ^ l • r)) (i : ℕ) (hi : i ≤ l) :
    ∃ r : Matrix ι ι O⸨X⸩, IdelesOfOrders (-(2 * K * i)) (g + p ^ i • r) := by
  induction i using Nat.strong_induction_on with | _ i ih => ?_
  have zero (n : ℚ) : IdelesOfOrders n (0 : Matrix ι ι O⸨X⸩) := fun _ _ => .zero
  obtain rfl | pos := i.eq_zero_or_pos
  · exact ⟨-g, by simp [zero]⟩
  have (j : ℕ) : ∃ r : Matrix ι ι O⸨X⸩, IdelesOfOrders (-(2 * K * i)) (p ^ (j / 2 + 1) • (g * w (j + 1)) + p ^ i • r) := by
    have : (j + 1 : ℚ) ≤ 2 * (j / 2 + 1 : ℕ) := by norm_cast; omega
    obtain c | c := le_total i (j / 2 + 1) <;> obtain ⟨v, e⟩ := Nat.exists_eq_add_of_le c
    · exact ⟨-(p ^ v • (g * w (j + 1))), by rw [e, pow_add, mul_smul, smul_neg, add_neg_cancel]; exact zero _⟩
    obtain ⟨r, o⟩ := ih v (by omega) (by omega)
    refine ⟨r * w (j + 1), fun s k => ?_⟩
    rw [e, pow_add p _ v, mul_smul, ← smul_add, ← Matrix.smul_mul, ← add_mul, Matrix.smul_apply, nsmul_eq_mul]
    exact ((Ord.natCast _).mul (o.mul (hw _) s k)).mono (by push_cast at this ⊢; nlinarith)
  choose s o using this
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hi
  have e : g + p ^ i • (p ^ v • r - ∑ j ∈ range N, s j) = (∑ j ∈ range N, p ^ (j / 2 + 1) • (g * w (j + 1)) + g + p ^ (i + v) • r) -
      ∑ j ∈ range N, (p ^ (j / 2 + 1) • (g * w (j + 1)) + p ^ i • s j) := by
    rw [sum_add_distrib, smul_sub, Finset.smul_sum, pow_add p i, mul_smul]; abel
  refine ⟨p ^ v • r - ∑ j ∈ range N, s j, fun x y => ?_⟩
  rw [e, Matrix.sub_apply, Matrix.sum_apply]
  have : (1 : ℚ) ≤ i := mod_cast pos
  exact ((h x y).mono (by nlinarith)).sub (.sum fun j _ => o j x y)

theorem eventually_local {T T' : Framed O ι κ m b} {D E : ℕ} (h : Adic O p) (hT : Matched p T T') (wide : Wide p T.toSys E)
    (hE : 8 * (m * (2 * b + 1) * (D + 3)) + 1 < E) (hp : E < p) (a : Option κ) : ∀ᶠ l in atTop, ∀ G : Matrix ι ι O[X],
    (∀ i k, (G i k).natDegree ≤ (b + 1) * (D * p * l)) →
    Divides ((p : O[X]) ^ l) (fault p T.toSys T'.toSys (.id _) (derivative (R := O)).toAddMonoidHom (D * p * l) G) →
    (∃ r : Matrix ι ι O⸨X⸩, Respects p T' a (frac T a (D * p * l) G + p • r)) ∧
      ∀ i ≤ l / 2, ∃ r : Matrix ι ι O⸨X⸩, IdelesOfOrders (-(2 * ((2 * b + 1) * p) * i : ℕ)) (frac T a (D * p * l) G + p ^ i • r) := by
  have := h.domain; have := h.charZero; have p0 := h.prime.ne_zero
  obtain ⟨w, w0, ow, hw⟩ := exists_change a h (by omega) hT
  filter_upwards [wide.dvd_nabla h (Nat.lt_of_succ_lt hE) hp (diff T a) (isUnit_germ T a) (smul_mat T a), eventually_ge_atTop 2] with l small hl G deg hG
  have og := entryOrders_fraction T a (D * p * l) deg
  have hg := hw l (frac T a (D * p * l) G) fun i k => by
    have := _root_.map_dvd (germ T a) (hG i k)
    rwa [← Matrix.map_apply (f := germ T a), ← fault_map _ _ _ _ (localDerivative_germ T a), ← smul_frac T a (D * p * l), fault_smul _ _ _ _ (localDerivative_germ T a) (localDerivative_mul a),
      fault_zero _ _ _ (localDerivative_germ T a) (smul_mat T a), smul_smul, ← pow_succ, Matrix.smul_apply, smul_eq_mul, ((isUnit_germ T a).pow _).dvd_mul_left,
      map_pow, map_natCast] at this
  generalize frac T a (D * p * l) G = g at og hg
  have oτ : IdelesOfOrders (-((2 * b + 1) * p * (2 * l : ℕ))) (∑ j ∈ range (2 * l + 1), p ^ (j - j / 2) • w j) := fun i k => by
    rw [Matrix.sum_apply]
    refine .sum fun j m => ?_
    rw [Matrix.smul_apply, nsmul_eq_mul]
    exact ((Ord.natCast _).mul (ow j i k)).mono (by rw [zero_add]; gcongr; exact mem_range_succ_iff.1 m)
  obtain ⟨r, hr⟩ := exists_respects (T := T) (T' := T') (a := a) (B := pull p T' a) (c := (p : O⸨X⸩) ^ (l / 2)) p0 (by
    ext1
    simp only [pull, RingHom.mapMatrix_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, nsmul_eq_mul, mul_assoc]
    rw [mul_left_comm, theta_germ_X, ← mul_assoc (HahnSeries.single _ _), HahnSeries.single_mul_single, ← Int.cast_mul, sgn_mul]; simp)
    (IdelesOfOrders.heavy (P := (2 * b + 1) * (D + 2) * p * l) ((og.mul oτ).mono (by push_cast; linarith)) p0
      (by linarith [Nat.le_mul_of_pos_right (m * (2 * b + 1) * p) (show 0 < l by omega)]) : WeightsGe _ _ _ _ (-(m * (2 * b + 1) * (D + 3) * p * l : ℕ)) _)
    (small _ (divides_smul (dvd_mul_right _ _) _) _ hg)
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, sum_range_succ'] at hr
  simp only [show ∀ j, j + 1 - (j + 1) / 2 = j / 2 + 1 by omega, w0, Nat.zero_sub, pow_zero, one_smul, mul_add, mul_one, Finset.mul_sum, Matrix.mul_smul] at hr
  refine ⟨?_, fun i hi => mod_cast entryOrders_of_frobenius_change (by positivity) ow (hr.order_bound_of_respects p0) i hi⟩
  obtain ⟨v, e⟩ := Nat.exists_eq_add_one.2 (show 0 < l / 2 by omega)
  simp only [e, pow_succ', mul_smul, ← Finset.smul_sum] at hr
  rw [add_comm _ g, add_assoc, ← smul_add] at hr
  exact ⟨_, hr⟩

end PCurvatureTheory.Frob.Local
