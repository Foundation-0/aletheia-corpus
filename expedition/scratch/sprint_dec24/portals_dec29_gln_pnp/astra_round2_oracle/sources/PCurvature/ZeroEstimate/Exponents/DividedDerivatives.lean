import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Ring.Divisibility.Lemmas
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.RingTheory.PowerSeries.Basic

noncomputable section
namespace PCurvatureTheory.Zero.Expo
open Polynomial Matrix Finset
open scoped PowerSeries

variable {R R' κ ι : Type} [CommRing R] [CommRing R'] [Field κ] [Fintype ι] {p d n i : ℕ}

def shift (q : R[X]) : R[X] →* R[X]⟦X⟧ where
  toFun f := .mk fun k => q ^ k * hasseDeriv k f
  map_one' := PowerSeries.ext fun k => by cases k <;> simp [hasseDeriv_apply_one]
  map_mul' f g := PowerSeries.ext fun k => by
    simp only [PowerSeries.coeff_mul, PowerSeries.coeff_mk, hasseDeriv_mul, Finset.mul_sum]
    exact sum_congr rfl fun a h => by rw [← show a.1 + a.2 = k by simpa using h]; ring

@[simp] theorem coeff_shift (q f : R[X]) : PowerSeries.coeff i (shift q f) = q ^ i * hasseDeriv i f := by simp [shift]

def divided (q : R[X]) (G : ℕ → Matrix ι ι R[X]) (i : ℕ) (h : ι → R[X]) : ι → R[X] :=
  ∑ k ∈ antidiagonal i, (fun a => q ^ k.1 * hasseDeriv k.1 (h a)) ᵥ* G k.2

section
variable (q : R[X]) (G : ℕ → Matrix ι ι R[X]) (i : ℕ) (f : R[X]) (h : ι → R[X])

theorem divided_apply (b : ι) : divided q G i h b = ∑ k ∈ antidiagonal i, ∑ a, q ^ k.1 * hasseDeriv k.1 (h a) * G k.2 a b := by
  simp [divided, vecMul, dotProduct]

theorem divided_eq (b : ι) : divided q G i h b = PowerSeries.coeff i (∑ a, shift q (h a) * .mk (G · a b)) := by
  rw [divided_apply, sum_comm]; simp [PowerSeries.coeff_mul]

theorem divided_smul : divided q G i (f • h) = ∑ k ∈ antidiagonal i, (q ^ k.1 * hasseDeriv k.1 f) • divided q G k.2 h := by
  funext b
  simp only [Finset.sum_apply, Pi.smul_apply, divided_eq, smul_eq_mul, ← coeff_shift, ← PowerSeries.coeff_mul, map_mul]
  simp only [Finset.mul_sum, mul_assoc]

theorem divided_add (h' : ι → R[X]) : divided q G i (h + h') = divided q G i h + divided q G i h' := by
  funext b; simp [divided_apply, mul_add, add_mul, sum_add_distrib]

@[simp] theorem divided_zero : divided q G i 0 = 0 := by funext b; simp [divided_apply]

variable {q G i h}

theorem divided_map (φ : R →+* R') {G' : ℕ → Matrix ι ι R'[X]} (e : ∀ k ≤ i, ∀ a b, G' k a b = (G k a b).map φ) (b : ι) :
    (divided q G i h b).map φ = divided (q.map φ) G' i (fun a => (h a).map φ) b := by
  simp only [divided_apply, Polynomial.map_sum]
  exact sum_congr rfl fun k hk => by simp [e k.2 (by simp at hk; omega), hasseDeriv_map]

theorem divided_pow_smul [CharP R p] (hp : p.Prime) (hi : i < p ^ 2) (g : R[X]) :
    divided q G i (g ^ p ^ 2 • h) = g ^ p ^ 2 • divided q G i h := by
  have : CharP R[X]⟦X⟧ p := charP_of_injective_ringHom PowerSeries.C_injective p
  have := Fact.mk hp
  obtain ⟨r, e⟩ : PowerSeries.X ∣ shift q g - PowerSeries.C g := by
    rw [PowerSeries.X_dvd_iff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, coeff_shift]; simp
  funext b
  simp only [Pi.smul_apply, divided_eq, smul_eq_mul, map_mul, map_pow, mul_assoc, ← Finset.mul_sum]
  rw [sub_eq_iff_eq_add.1 e, add_pow_char_pow, add_mul, mul_pow, mul_assoc, map_add, PowerSeries.coeff_X_pow_mul', ← map_pow,
    PowerSeries.coeff_C_mul, ite_eq_right hi.not_ge, zero_add]

end

theorem dvd_hasseDeriv {f : R[X]} (h : X ^ (n + i) ∣ f) : X ^ n ∣ hasseDeriv i f :=
  X_pow_dvd_iff.2 fun k hk => by rw [hasseDeriv_coeff, X_pow_dvd_iff.1 h _ (by omega), mul_zero]

theorem sq_dvd [CharP κ p] (hp : p.Prime) (h : ∀ i, i = 1 ∨ i = p → (n.choose i : κ) = 0) : p ^ 2 ∣ n := by
  have := Fact.mk hp
  simp only [CharP.cast_eq_zero_iff κ p] at h
  obtain ⟨m, rfl⟩ : p ∣ n := by simpa using h 1
  have := (Choose.choose_modEq_choose_mod_mul_choose_div_nat.dvd_iff dvd_rfl).1 (h p (.inr rfl))
  rw [sq]
  exact mul_dvd_mul_left p (by simpa [hp.pos] using this)

variable [DecidableEq ι]

structure Reduced (q : κ[X]) (G : ℕ → Matrix ι ι κ[X]) (Y : Matrix ι ι κ[X]) (p d : ℕ) : Prop where
  q_zero : q.coeff 0 ≠ 0
  q_le : q.natDegree ≤ d
  G_le (i a b) : (G i a b).natDegree ≤ i * d
  Y_zero : Y.map (coeff · 0) = 1
  solves : ∀ i ≤ p, ∀ a b, X ^ (p ^ 2 - i) ∣ (G i * Y) a b - q ^ i * hasseDeriv i (Y a b)

variable {q : κ[X]} {G : ℕ → Matrix ι ι κ[X]} {Y : Matrix ι ι κ[X]}

theorem Reduced.natDegree_le (H : Reduced q G Y p d) (i : ℕ) {h : ι → κ[X]} {n : ℕ} (hn : ∀ a, (h a).natDegree ≤ n) (a : ι) :
    (divided q G i h a).natDegree ≤ n + i * d := by
  rw [divided_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
  refine (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_pow_le_of_le _ H.q_le)
    ((natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le _ _).trans (hn b)))) (H.G_le _ _ _)).trans_eq ?_
  rw [← show k.1 + k.2 = i by simpa using hk]; ring

theorem Reduced.coeff_zero (H : Reduced q G Y p d) (h : ι → κ[X]) (b : ι) : ((h ᵥ* Y) b).coeff 0 = (h b).coeff 0 := by
  have e (a) : (Y a b).coeff 0 = _ := congr($H.Y_zero a b)
  simp [vecMul, dotProduct, e, one_apply]

theorem Reduced.divided (H : Reduced q G Y p d) {i : ℕ} (hi : i ≤ p) (h : ι → κ[X]) (b : ι) :
    X ^ (p ^ 2 - i) ∣ (divided q G i h ᵥ* Y) b - q ^ i * hasseDeriv i ((h ᵥ* Y) b) := by
  simp only [Expo.divided, sum_vecMul, vecMul_vecMul, Finset.sum_apply]
  simp only [vecMul, dotProduct, map_sum, hasseDeriv_mul, Finset.mul_sum]
  rw [sum_comm]
  simp only [← sum_sub_distrib]
  refine dvd_sum fun a _ => dvd_sum fun k hk => ?_
  obtain rfl : k.1 + k.2 = i := by simpa using hk
  exact (pow_dvd_pow _ (by omega)).trans ((H.solves k.2 (by omega) a b).trans ⟨q ^ k.1 * hasseDeriv k.1 (h a), by ring⟩)

theorem Reduced.pair (H : Reduced q G Y p d) {i : ℕ} (hi : i ≤ p) (h : ι → κ[X]) (c : ι → κ) :
    X ^ (p ^ 2 - i) ∣ ∑ b, c b • (Expo.divided q G i h ᵥ* Y) b - q ^ i * hasseDeriv i (∑ b, c b • (h ᵥ* Y) b) := by
  simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm, ← sum_sub_distrib, ← smul_sub]
  exact dvd_sum fun b _ => dvd_smul_of_dvd _ (H.divided hi h b)

end PCurvatureTheory.Zero.Expo
