import PCurvature.ZeroEstimate.Basic
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Order.Filter.Ultrafilter.Basic

noncomputable section

namespace PCurvatureTheory.Zero.Limit

open Polynomial Filter Function
open scoped PowerSeries

section

variable {A : ℕ → Type} [∀ k, CommRing (A k)] {B : Type} [CommRing B] (ψ : (∀ k, A k) →+* B)

def mvSeries (σ : Type) : (∀ k, MvPowerSeries σ (A k)) →+* MvPowerSeries σ B where
  toFun y d := ψ fun k => MvPowerSeries.coeff d (y k)
  map_zero' := funext fun _ => ψ.map_zero
  map_add' _ _ := funext fun _ => ψ.map_add _ _
  map_one' := MvPowerSeries.ext fun d => by
    classical
    show ψ _ = _
    simp only [Pi.one_apply, MvPowerSeries.coeff_one]
    split_ifs
    exacts [ψ.map_one, ψ.map_zero]
  map_mul' y z := MvPowerSeries.ext fun d => by
    classical
    refine Eq.trans ?_ (MvPowerSeries.coeff_mul _ _ _).symm
    show ψ _ = ∑ _ ∈ _, ψ _ * ψ _
    simp only [← map_mul, ← map_sum]
    exact congrArg ψ (funext fun k => by simp [MvPowerSeries.coeff_mul])

def series : (∀ k, (A k)⟦X⟧) →+* B⟦X⟧ := mvSeries ψ Unit

theorem coeff_series (y : ∀ k, (A k)⟦X⟧) (n : ℕ) : PowerSeries.coeff n (series ψ y) = ψ fun k => PowerSeries.coeff n (y k) := rfl

theorem series_mul (y z : ∀ k, (A k)⟦X⟧) : series ψ (fun k => y k * z k) = series ψ y * series ψ z := map_mul _ y z

theorem series_sub (y z : ∀ k, (A k)⟦X⟧) : series ψ (fun k => y k - z k) = series ψ y - series ψ z := map_sub _ y z

theorem series_sum {ι : Type*} [Fintype ι] (y : ι → ∀ k, (A k)⟦X⟧) : series ψ (fun k => ∑ i, y i k) = ∑ i, series ψ (y i) := by
  rw [← map_sum, Finset.sum_fn]

theorem series_derivative (y : ∀ k, (A k)⟦X⟧) :
    series ψ (fun k => PowerSeries.derivative (y k)) = PowerSeries.derivative (series ψ y) := by
  ext n
  simp only [coeff_series, PowerSeries.coeff_derivative]
  exact (ψ.map_mul _ (n + 1)).trans (by simp)

theorem series_C (c : ∀ k, A k) : series ψ (fun k => PowerSeries.C (c k)) = PowerSeries.C (ψ c) := by
  ext n
  simp only [coeff_series, PowerSeries.coeff_C]
  split_ifs
  exacts [rfl, ψ.map_zero]

theorem exists_limit {D : ℕ} (p : ∀ k, (A k)[X]) (h : ∀ k, (p k).natDegree ≤ D) :
    ∃ P : B[X], P.natDegree ≤ D ∧ series ψ (fun k => p k) = P := by
  refine ⟨(series ψ fun k => p k).trunc (D + 1), Nat.le_of_lt_succ (PowerSeries.natDegree_trunc_lt _ _), ?_⟩
  ext n
  simp only [coeff_coe, PowerSeries.coeff_trunc, coeff_series]
  split_ifs with hn
  · rfl
  · exact (congrArg ψ (funext fun k => coeff_eq_zero_of_natDegree_lt ((h k).trans_lt (by omega)))).trans ψ.map_zero

theorem exists_lift (hψ : Surjective ψ) {D : ℕ} {P : B[X]} (h : P.natDegree ≤ D) :
    ∃ p : ∀ k, (A k)[X], (∀ k, (p k).natDegree ≤ D) ∧ series ψ (fun k => p k) = P := by
  choose c hc using fun n => hψ (P.coeff n)
  refine ⟨fun k => (PowerSeries.mk (c · k)).trunc (D + 1), fun k => Nat.le_of_lt_succ (PowerSeries.natDegree_trunc_lt _ _), ?_⟩
  ext n
  simp only [coeff_coe, PowerSeries.coeff_trunc, coeff_series, PowerSeries.coeff_mk]
  split_ifs with hn
  · exact hc n
  · exact ψ.map_zero.trans (coeff_eq_zero_of_natDegree_lt (by omega)).symm

end

variable {κ : ℕ → Type} [∀ k, Field (κ k)] {K : Type} [Field K]

structure IsUltra (φ : (∀ k, κ k) →+* K) : Prop where
  onto : Surjective φ
  eq_zero {x} : φ x = 0 ↔ ∀ᶠ k in hyperfilter ℕ, x k = 0

theorem large (i : ℕ) : ∀ᶠ k in hyperfilter ℕ, i ≤ k := Nat.hyperfilter_le_atTop (eventually_ge_atTop i)

def almost {A : ℕ → Type} [∀ k, CommRing (A k)] (I : ∀ k, Ideal (A k)) : Ideal (∀ k, A k) where
  carrier := {x | ∀ᶠ k in hyperfilter ℕ, x k ∈ I k}
  zero_mem' := Eventually.of_forall fun _ => zero_mem _
  add_mem' h h' := (Eventually.and h h').mono fun _ h => add_mem h.1 h.2
  smul_mem' _ _ h := Eventually.mono h fun _ => Ideal.mul_mem_left _ _

variable (κ) in
theorem exists_ultra : ∃ (K : Type) (_ : Field K) (φ : (∀ k, κ k) →+* K), IsUltra φ := by
  let I := almost fun k => (⊥ : Ideal (κ k))
  have hI x : x ∈ I ↔ ∀ᶠ k in hyperfilter ℕ, x k = 0 := .rfl
  have : I.IsMaximal := by
    refine Ideal.isMaximal_iff.2 ⟨fun h => ((hI _).1 h).exists.elim fun _ => one_ne_zero, fun J x hJ hx hxJ => ?_⟩
    have : 1 - x⁻¹ * x ∈ I := (hI _).2 ((Ultrafilter.eventually_not.2 ((hI x).not.1 hx)).mono fun k hk => by simp [hk])
    simpa using add_mem (hJ this) (J.mul_mem_left x⁻¹ hxJ)
  let := Ideal.Quotient.field I
  exact ⟨_, this, Ideal.Quotient.mk I, Ideal.Quotient.mk_surjective, Ideal.Quotient.eq_zero_iff_mem⟩

namespace IsUltra

variable {φ : (∀ k, κ k) →+* K} (hφ : IsUltra φ) {ι : Type*} [Fintype ι] [DecidableEq ι] {D W : ℕ}
include hφ

theorem charZero (h : ∀ k, (k.factorial : κ k) ≠ 0) : CharZero K := by
  refine charZero_of_inj_zero fun n hn => by_contra fun h0 => ?_
  obtain ⟨k, hk, hk'⟩ := ((large n).and (hφ.eq_zero.1 ((map_natCast φ n).trans hn))).exists
  obtain ⟨d, hd⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero h0) hk
  exact h k (by rw [hd, Nat.cast_mul]; exact mul_eq_zero_of_left hk' _)

theorem dvd {y : ∀ k, (κ k)⟦X⟧} (h : PowerSeries.X ^ W ∣ series φ y) : ∀ᶠ k in hyperfilter ℕ, PowerSeries.X ^ W ∣ y k := by
  simp only [PowerSeries.X_pow_dvd_iff, coeff_series, hφ.eq_zero] at h ⊢
  exact (Set.finite_lt_nat W).eventually_all.2 h

theorem poly_eq_zero {p : ∀ k, (κ k)[X]} {P : K[X]} (e : series φ (fun k => p k) = P) (h : ∀ᶠ k in hyperfilter ℕ, p k = 0) : P = 0 := by
  ext n
  rw [← coeff_coe, ← e, coeff_series]
  exact hφ.eq_zero.2 (h.mono fun k hk => by simp [hk])

variable {Z Z' : ∀ k, Matrix ι ι (κ k)⟦X⟧}

theorem independent (h : ∀ᶠ k in hyperfilter ℕ, Independent (Z k) D W) : Independent (.of fun a b => series φ (Z · a b)) D W := by
  intro P hP hd
  choose p hp e using fun a b => exists_lift φ hφ.onto (hP a b)
  have := hφ.dvd (W := W) (y := fun k => ∑ a, ∑ b, (p a b k : (κ k)⟦X⟧) * Z k a b) (by simpa only [series_sum, series_mul, e, Matrix.of_apply] using hd)
  exact Matrix.ext fun a b => hφ.poly_eq_zero (e a b) <| (h.and this).mono fun k hk =>
    congrFun₂ (hk.1 (.of fun a b => p a b k) (fun a b => hp a b k) hk.2) a b

theorem moves (h : ∀ᶠ k in hyperfilter ℕ, Moves (Z k) (Z' k) D W) :
    Moves (.of fun a b => series φ (Z · a b)) (.of fun a b => series φ (Z' · a b)) D W := by
  intro G F c hG hF hd
  obtain ⟨g, hg, eg⟩ := exists_lift φ hφ.onto hG
  choose f hf ef using fun a b => exists_lift φ hφ.onto (hF a b)
  choose c' hc using fun a b => hφ.onto (c a b)
  have (a b : ι) := hφ.dvd (W := W)
    (y := fun k => g k * (Z' k a b - ∑ j, Z k a j * PowerSeries.C (c' j b k)) - ∑ j, (f a j k : (κ k)⟦X⟧) * Z k j b)
    (by simpa only [series_sum, series_mul, series_sub, series_C, eg, ef, hc, Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply] using hd a b)
  simp only [← eventually_all] at this
  exact hφ.poly_eq_zero eg <| (h.and this).mono fun k hk =>
    hk.1 (g k) (.of fun a b => f a b k) (.of fun a b => c' a b k) (hg k) (fun a b => hf a b k) hk.2

end IsUltra

end PCurvatureTheory.Zero.Limit
