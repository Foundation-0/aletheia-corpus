-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeJointEulerian.Proof_joint_equidistribution.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeJointEulerian

open Prove2MeJointEulerian

open scoped BigOperators

namespace Prove2MeJointEulerian.Proof_joint_equidistribution

theorem geo_sum {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    q * ∑ i ∈ Finset.range k, (1+q)^i = (1+q)^k - 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

theorem geo_sum2 {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    q^2 * ∑ i ∈ Finset.range k, ((k:R) - i) * (1+q)^i = (1+q) * ((1+q)^k - 1) - k * q := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : ∑ i ∈ Finset.range (k+1), (((k+1:ℕ):R) - i) * (1+q)^i
      = ∑ i ∈ Finset.range k, ((k:R) - i) * (1+q)^i + ∑ i ∈ Finset.range (k+1), (1+q)^i := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ (fun i => (1+q)^i), ← add_assoc,
        ← Finset.sum_add_distrib]
      push_cast
      congr 1
      · apply Finset.sum_congr rfl; intros; ring
      · ring
    rw [h, mul_add, ih, pow_two, mul_assoc, geo_sum]
    push_cast; ring

/-- operators, 0-based -/
def SysX {R : Type*} [CommRing R] (z x y : R) (g : ℕ → R) (gB : R) (gQ : ℕ → R) (A B Q : ℕ → R) : Prop :=
  (∀ k, A k = g k + z * (x*y*(∑ i ∈ Finset.range (k+1), A i) + x*y*(∑ i ∈ Finset.range (k+1), B i)
      + x*y*y*(∑ i ∈ Finset.range (k+1), ((k:R)-i)*B i) + A (k+1))) ∧
  (∀ k, B k = gB + z * (x*y*(∑ i ∈ Finset.range (k+1), B i) + B (k+1) + Q (k+1))) ∧
  (∀ k, Q k = gQ k + z * (x*y*(∑ i ∈ Finset.range k, A i) + x*y*(∑ i ∈ Finset.range k, B i)
      + x*y*y*(∑ i ∈ Finset.range k, ((k:R)-i)*B i) + x * A k + x*y*B k + x*y*Q k))

def SysY {R : Type*} [CommRing R] (z x y : R) (g : ℕ → R) (gB : R) (gQ : ℕ → R) (A B Q : ℕ → R) : Prop :=
  (∀ k, A k = g k + z * ((∑ i ∈ Finset.range (k+1), A i) + y*(∑ i ∈ Finset.range (k+1), B i)
      + (∑ i ∈ Finset.range (k+1), ((k:R)-i)*B i) + x*y*A (k+1))) ∧
  (∀ k, B k = gB + z * ((∑ i ∈ Finset.range (k+1), B i) + x*y*B (k+1) + x*Q (k+1))) ∧
  (∀ k, Q k = gQ k + z * ((∑ i ∈ Finset.range k, A i) + (2*y-1)*(∑ i ∈ Finset.range k, B i)
      + (∑ i ∈ Finset.range k, ((k:R)-i)*B i) + y * A k + y*y*B k + x*y*Q k))

theorem rootY {R : Type*} [CommRing R] [IsDomain R] (z x y u W G is : R) (hu : u ≠ 0)
    (his : (1+u)*is = 1)
    (hW : W * ((1+y*u)*(1-z*(x*y)*(1+u))) = (1-x*y*z)*(u-z*(1+u)*(1+x*y*u)))
    (hE : W * (u-z*(1+u)*(1+x*y*u)) = z^2*x*(1+u)*(1+y*u))
    (hG : u*G = z*W+z^2*x) :
    SysY z x y (fun k => G + ((k:R)+1+y)*z^2*x) (z^2*x) (fun k => G + (2*y+k)*z^2*x)
      (fun k => W*(1+u)^k) (fun k => z*x*u*(1+u)^k)
      (fun k => (u-z*(1+u)*(1+x*y*u))*is*(1+u)^k) := by
  have e1 : ∀ k, u * ∑ i ∈ Finset.range k, W*(1+u)^i = W*((1+u)^k-1) := by
    intro k; rw [← Finset.mul_sum]; linear_combination W * geo_sum u k
  have e2 : ∀ k, ∑ i ∈ Finset.range k, z*x*u*(1+u)^i = z*x*((1+u)^k-1) := by
    intro k; rw [← Finset.mul_sum]; linear_combination z*x * geo_sum u k
  have e3 : ∀ k : ℕ, u * ∑ i ∈ Finset.range k, ((k:R)-i)*(z*x*u*(1+u)^i) = z*x*((1+u) * ((1+u)^k - 1) - k * u) := by
    intro k; rw [← geo_sum2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intros; ring
  have e3' : ∀ k : ℕ, ∑ i ∈ Finset.range (k+1), ((k:R)-i)*(z*x*u*(1+u)^i) = ∑ i ∈ Finset.range k, ((k:R)-i)*(z*x*u*(1+u)^i) := by
    intro k; rw [Finset.sum_range_succ]; simp
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
  · apply mul_left_cancel₀ hu
    simp only [e3', e2]
    linear_combination (1+u)^k * hE - z * e1 (k+1) - z * e3 k - hG
  · simp only [e2]
    linear_combination (-z*x*(u-z*(1+u)*(1+x*y*u))*(1+u)^k) * his
  · apply mul_left_cancel₀ hu
    simp only [e2]
    linear_combination (-z) * e1 k - z * e3 k - hG + (1+u)^k*is*(1+y*u) * hE - (1+u)^k*is*u*hW + (1+u)^k * (z^2*x*(1+y*u)^2+z*W*(1+y*u))* his

theorem rootX {R : Type*} [CommRing R] [IsDomain R] (z x y v W G ir : R) (hv : v ≠ 0) (hxy : x*y ≠ 0)
    (hir : (1+x*y*v)*ir = 1)
    (hW : W * ((1+x*y*v)*(1-z*(1+x*y-x+x*y*v))) = x*(1-x*y*z)*(v-z*(1+v)*(1+x*y*v)))
    (hE : W * (v-z*(1+v)*(1+x*y*v)) = z^2*(1+x*y*v)*(1+x*v))
    (hG : v*G = z*W+z^2) :
    SysX z x y (fun k => G + (x+((k:R)+1)*x*y)*z^2) (z^2*x) (fun k => G + (x+((k:R)+1)*x*y)*z^2)
      (fun k => W*(1+x*y*v)^k) (fun k => x*z*v*(1+x*y*v)^k)
      (fun k => x*(v-z*(1+v)*(1+x*y*v))*ir*(1+x*y*v)^k) := by
  have e1 : ∀ k, v*(x*y * ∑ i ∈ Finset.range k, W*(1+x*y*v)^i) = W*((1+x*y*v)^k-1) := by
    intro k; rw [← Finset.mul_sum]; linear_combination W * geo_sum (x*y*v) k
  have e2 : ∀ k, x*y*∑ i ∈ Finset.range k, x*z*v*(1+x*y*v)^i = x*z*((1+x*y*v)^k-1) := by
    intro k; rw [← Finset.mul_sum]; linear_combination x*z * geo_sum (x*y*v) k
  have e3 : ∀ k : ℕ, v * (x*y*y*∑ i ∈ Finset.range k, ((k:R)-i)*(x*z*v*(1+x*y*v)^i)) = z*((1+x*y*v) * ((1+x*y*v)^k - 1) - k * (x*y*v)) := by
    intro k; rw [← geo_sum2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intros; ring
  have e3' : ∀ k : ℕ, ∑ i ∈ Finset.range (k+1), ((k:R)-i)*(x*z*v*(1+x*y*v)^i) = ∑ i ∈ Finset.range k, ((k:R)-i)*(x*z*v*(1+x*y*v)^i) := by
    intro k; rw [Finset.sum_range_succ]; simp
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
  · apply mul_left_cancel₀ hv
    simp only [e3', e2]
    linear_combination (1+x*y*v)^k * hE - z * e1 (k+1) - z * e3 k - hG
  · simp only [e2]
    linear_combination (-z*x*(v-z*(1+v)*(1+x*y*v))*(1+x*y*v)^k) * hir
  · apply mul_left_cancel₀ hv
    simp only [e2]
    linear_combination (-z) * e1 k - z * e3 k - hG + (1+x*y*v)^k*ir * hE*(1+x*y*v) - (1+x*y*v)^k*ir*v*hW + (1+x*y*v)^k * (z*(1+x*v)*(W+z*(1+x*y*v)))* hir

theorem moebius {R : Type*} [CommRing R] [IsDomain R] (z x y u v W G d : R) (hu : u ≠ 0) (hx : x ≠ 0)
    (hd : d = 1-(x-1)*y*z*(1+u)) (hd0 : d ≠ 0) (hE0 : u-z*(1+u)*(1+x*y*u) ≠ 0)
    (hv : x*v*d = u+(x-1)*z*(1+u))
    (hW : W * ((1+y*u)*(1-z*(x*y)*(1+u))) = (1-x*y*z)*(u-z*(1+u)*(1+x*y*u)))
    (hE : W * (u-z*(1+u)*(1+x*y*u)) = z^2*x*(1+u)*(1+y*u))
    (hG : u*G = z*W+z^2*x) :
    W * ((1+x*y*v)*(1-z*(1+x*y-x+x*y*v))) = x*(1-x*y*z)*(v-z*(1+v)*(1+x*y*v)) ∧
    W * (v-z*(1+v)*(1+x*y*v)) = z^2*(1+x*y*v)*(1+x*v) ∧ v*G = z*W+z^2 := by
  have r1 : (1+x*y*v)*d = 1+y*u := by rw [hd]; rw [hd] at hv; linear_combination y*hv
  have r2 : (1+x*v)*d = (1+u)*(1-z*(1-x)*(1-y)) := by rw [hd]; rw [hd] at hv; linear_combination hv
  have r3 : (1-z*(1+x*y-x+x*y*v))*d = (1-z*(x*y)*(1+u))*(1-z*(1-x)*(1-y)) := by
    rw [hd]; rw [hd] at hv; linear_combination (-z*y)*hv
  have r4 : x*(v-z*(1+v)*(1+x*y*v))*d^2 = (1-z*(1-x)*(1-y))*(u-z*(1+u)*(1+x*y*u)) := by
    have : x*(v-z*(1+v)*(1+x*y*v))*d^2 = x*v*d*d - z*(x*d+x*v*d)*((1+x*y*v)*d) := by ring
    rw [this, r1, hv, hd]; ring
  have k2 : W * (v-z*(1+v)*(1+x*y*v)) = z^2*(1+x*y*v)*(1+x*v) := by
    apply mul_left_cancel₀ (mul_ne_zero hx (pow_ne_zero 2 hd0))
    have : x*d^2*(z^2*(1+x*y*v)*(1+x*v)) = x*z^2*((1+x*y*v)*d)*((1+x*v)*d) := by ring
    rw [this, r1, r2]
    linear_combination W*r4 + (1-z*(1-x)*(1-y))*hE
  refine ⟨?_, k2, ?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 hd0)
    have : d^2*(W * ((1+x*y*v)*(1-z*(1+x*y-x+x*y*v)))) = W*(((1+x*y*v)*d)*((1-z*(1+x*y-x+x*y*v))*d)) := by ring
    rw [this, r1, r3]
    linear_combination (1-z*(1-x)*(1-y))*hW - (1-x*y*z)*r4
  · have key : W*(u-v) = z*(x*v-u) := by
      apply mul_left_cancel₀ (mul_ne_zero hE0 (mul_ne_zero hx hd0))
      rw [hd] at hv ⊢
      linear_combination (x*(1-(x-1)*y*z*(1+u))*(u-v))*hE - (z^2*x*(1+u)*(1+y*u) + z*x*(u-z*(1+u)*(1+x*y*u)))*hv
    apply mul_left_cancel₀ hu
    linear_combination v*hG - z*key

theorem uniqX {K : Type*} [Field K] (x y : PowerSeries K) (A B Q : ℕ → PowerSeries K)
    (h : SysX PowerSeries.X x y (fun _ => 0) 0 (fun _ => 0) A B Q) : ∀ k, A k = 0 ∧ B k = 0 ∧ Q k = 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  have key : ∀ n k, PowerSeries.X^n ∣ A k ∧ PowerSeries.X^n ∣ B k ∧ PowerSeries.X^n ∣ Q k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have a := fun k => (ih k).1
      have b := fun k => (ih k).2.1
      have q := fun k => (ih k).2.2
      have sa : ∀ k, PowerSeries.X^n ∣ ∑ i ∈ Finset.range k, A i := fun k => Finset.dvd_sum fun i _ => a i
      have sb : ∀ k, PowerSeries.X^n ∣ ∑ i ∈ Finset.range k, B i := fun k => Finset.dvd_sum fun i _ => b i
      have sc : ∀ (k l : ℕ), PowerSeries.X^n ∣ ∑ i ∈ Finset.range k, ((l:PowerSeries K)-(i:PowerSeries K))*B i := fun k l => Finset.dvd_sum fun i _ => (b i).mul_left _
      intro k
      rw [h1 k, h2 k, h3 k, pow_succ']
      simp only [zero_add]
      refine ⟨mul_dvd_mul_left _ ?_, mul_dvd_mul_left _ ?_, mul_dvd_mul_left _ ?_⟩
      · exact dvd_add (dvd_add (dvd_add ((sa _).mul_left _) ((sb _).mul_left _)) ((sc _ _).mul_left _)) (a _)
      · exact dvd_add (dvd_add ((sb _).mul_left _) (b _)) (q _)
      · exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add ((sa _).mul_left _) ((sb _).mul_left _)) ((sc _ _).mul_left _)) ((a _).mul_left _)) ((b _).mul_left _)) ((q _).mul_left _)
  have z : ∀ f : PowerSeries K, (∀ n, PowerSeries.X^n ∣ f) → f = 0 := by
    intro f hf; ext m
    simpa using (PowerSeries.X_pow_dvd_iff.1 (hf (m+1))) m (Nat.lt_succ_self m)
  exact fun k => ⟨z _ fun n => (key n k).1, z _ fun n => (key n k).2.1, z _ fun n => (key n k).2.2⟩

theorem uniqY {K : Type*} [Field K] (x y : PowerSeries K) (A B Q : ℕ → PowerSeries K)
    (h : SysY PowerSeries.X x y (fun _ => 0) 0 (fun _ => 0) A B Q) : ∀ k, A k = 0 ∧ B k = 0 ∧ Q k = 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  have key : ∀ n k, PowerSeries.X^n ∣ A k ∧ PowerSeries.X^n ∣ B k ∧ PowerSeries.X^n ∣ Q k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have a := fun k => (ih k).1
      have b := fun k => (ih k).2.1
      have q := fun k => (ih k).2.2
      have sa : ∀ k, PowerSeries.X^n ∣ ∑ i ∈ Finset.range k, A i := fun k => Finset.dvd_sum fun i _ => a i
      have sb : ∀ k, PowerSeries.X^n ∣ ∑ i ∈ Finset.range k, B i := fun k => Finset.dvd_sum fun i _ => b i
      have sc : ∀ (k l : ℕ), PowerSeries.X^n ∣ ∑ i ∈ Finset.range k, ((l:PowerSeries K)-(i:PowerSeries K))*B i := fun k l => Finset.dvd_sum fun i _ => (b i).mul_left _
      intro k
      rw [h1 k, h2 k, h3 k, pow_succ']
      simp only [zero_add]
      refine ⟨mul_dvd_mul_left _ ?_, mul_dvd_mul_left _ ?_, mul_dvd_mul_left _ ?_⟩
      · exact dvd_add (dvd_add (dvd_add (sa _) ((sb _).mul_left _)) (sc _ _)) ((a _).mul_left _)
      · exact dvd_add (dvd_add (sb _) ((b _).mul_left _)) ((q _).mul_left _)
      · exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (sa _) ((sb _).mul_left _)) (sc _ _)) ((a _).mul_left _)) ((b _).mul_left _)) ((q _).mul_left _)
  have z : ∀ f : PowerSeries K, (∀ n, PowerSeries.X^n ∣ f) → f = 0 := by
    intro f hf; ext m
    simpa using (PowerSeries.X_pow_dvd_iff.1 (hf (m+1))) m (Nat.lt_succ_self m)
  exact fun k => ⟨z _ fun n => (key n k).1, z _ fun n => (key n k).2.1, z _ fun n => (key n k).2.2⟩

theorem fixpt {K : Type*} [Field K] (Φ : PowerSeries K → PowerSeries K)
    (hc : ∀ n (a b : PowerSeries K), (PowerSeries.X)^n ∣ a - b → (PowerSeries.X)^(n+1) ∣ Φ a - Φ b) :
    ∃ η : PowerSeries K, η = Φ η := by
  let s : ℕ → PowerSeries K := fun n => Nat.rec 0 (fun _ w => Φ w) n
  have hs : ∀ n, s (n+1) = Φ (s n) := fun n => rfl
  have h1 : ∀ n, (PowerSeries.X)^n ∣ s (n+1) - s n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [hs (n+1), hs n]; exact hc n _ _ ih
  have h2 : ∀ n k, (PowerSeries.X)^n ∣ s (n+k) - s n := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
      have := dvd_add ((pow_dvd_pow _ (Nat.le_add_right n k)).trans (h1 (n+k))) ih
      simpa [← add_assoc] using this
  let η : PowerSeries K := PowerSeries.mk fun n => PowerSeries.coeff n (s (n+1))
  have h3 : ∀ n, (PowerSeries.X)^n ∣ η - s n := by
    intro n
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show m+1 ≤ n from hm)
    have := (PowerSeries.X_pow_dvd_iff.1 (h2 (m+1) k)) m (Nat.lt_succ_self m)
    simp only [map_sub, η, PowerSeries.coeff_mk] at this ⊢
    rw [← neg_sub, this, neg_zero]
  refine ⟨η, ?_⟩
  rw [← sub_eq_zero]
  ext m
  have h4 : (PowerSeries.X)^(m+1) ∣ η - Φ η := by
    have a := h3 (m+1)
    have b := hc m _ _ (h3 m)
    rw [← hs] at b
    have := dvd_sub a b
    simpa using this
  simpa using (PowerSeries.X_pow_dvd_iff.1 h4) m (Nat.lt_succ_self m)

theorem root_exists (c y : ℝ) (hc : c ≠ 0) :
    ∃ w : PowerSeries ℝ, PowerSeries.constantCoeff w = 1 + c ∧
      ∀ z x t yy: PowerSeries ℝ, z = PowerSeries.X → x = PowerSeries.C (c^2) → yy = PowerSeries.C y → t = x*yy →
      (1-t*z)*(w-(1+z*w)*(1+t*(z*w)))^2 = x*(1+z*w)*(1+yy*(z*w))^2*(1-z*t*(1+z*w)) := by
  let z : PowerSeries ℝ := PowerSeries.X
  let x : PowerSeries ℝ := PowerSeries.C (c^2)
  let y' : PowerSeries ℝ := PowerSeries.C y
  let t := x*y'
  let c' : PowerSeries ℝ := PowerSeries.C c
  let h : PowerSeries ℝ := PowerSeries.C (1/(2*c))
  let M : PowerSeries ℝ → PowerSeries ℝ := fun T => (1+t)*(1+c'+T)+t*z*(1+c'+T)^2
  let N : PowerSeries ℝ → PowerSeries ℝ := fun T => (1+c'+T)*(1+(1+z*(1+c'+T))*(2*y'+y'^2*(z*(1+c'+T)))) - (1+z*(1+c'+T))^2*(1+y'*(z*(1+c'+T)))^2*t
  let f : PowerSeries ℝ → PowerSeries ℝ := fun T => 2*(c'+T)*M T - z*(M T)^2 + t*(c'+T-z*M T)^2 + x*N T
  have hf : ∀ a b, a - b ∣ f a - f b := by
    intro a b
    let P : Polynomial (PowerSeries ℝ) :=
      let T : Polynomial (PowerSeries ℝ) := Polynomial.X
      let w := Polynomial.C (1+c') + T
      let Mp := Polynomial.C (1+t)*w+Polynomial.C (t*z)*w^2
      let Np := w*(1+(1+Polynomial.C z*w)*(Polynomial.C (2*y')+Polynomial.C (y'^2)*(Polynomial.C z*w))) - (1+Polynomial.C z*w)^2*(1+Polynomial.C y'*(Polynomial.C z*w))^2*Polynomial.C t
      Polynomial.C 2*(Polynomial.C c'+T)*Mp - Polynomial.C z*Mp^2+Polynomial.C t*(Polynomial.C c'+T-Polynomial.C z*Mp)^2+Polynomial.C x*Np
    have hP : ∀ a, f a = P.eval a := by
      intro a
      simp only [f, M, N, P, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    rw [hP, hP]; exact Polynomial.sub_dvd_eval_sub _ _ _
  obtain ⟨η, hη⟩ := fixpt (fun a => h * (f (z*a) - z*a^2)) (by
    intro n a b hab
    have e : h * (f (z*a) - z*a^2) - h * (f (z*b) - z*b^2) = h*((f (z*a) - f (z*b)) - (z*(a-b))*(a+b)) := by ring
    have h0 : (PowerSeries.X)^(n+1) ∣ z*(a-b) := by rw [pow_succ']; exact mul_dvd_mul_left _ hab
    show _ ∣ h * (f (z*a) - z*a^2) - h * (f (z*b) - z*b^2)
    rw [e]
    refine Dvd.dvd.mul_left (dvd_sub ?_ (h0.mul_right _)) _
    refine h0.trans ?_
    have := hf (z*a) (z*b)
    rwa [← mul_sub] at this)
  have hh : 2*c'*h = 1 := by
    have : (2:PowerSeries ℝ) = PowerSeries.C 2 := (map_ofNat _ 2).symm
    simp only [c', h]; rw [this, ← map_mul, ← map_mul]
    rw [show 2*c*(1/(2*c)) = 1 by field_simp]; simp
  have hx : x = c'^2 := by simp [x, c']
  have h5 : 2*c'*η = f (z*η) - z*η^2 := by
    calc 2*c'*η = 2*c'*(h * (f (z*η) - z*η^2)) := by rw [← hη]
      _ = (2*c'*h)*(f (z*η) - z*η^2) := by ring
      _ = _ := by rw [hh, one_mul]
  refine ⟨1+c'+z*η, by simp [z, c'], ?_⟩
  rintro _ _ _ _ rfl rfl rfl rfl
  change (1-t*z)*(1+c'+z*η-(1+z*(1+c'+z*η))*(1+t*(z*(1+c'+z*η))))^2 = x*(1+z*(1+c'+z*η))*(1+y'*(z*(1+c'+z*η)))^2*(1-z*t*(1+z*(1+c'+z*η)))
  simp only [f, M, N] at h5
  linear_combination z*h5 - hx

set_option maxHeartbeats 1600000 in
theorem pack (c y : ℝ) (hc : c ≠ 0) (hc1 : 1 + c ≠ 0) (hy : y ≠ 0) :
    ∃ w W G : PowerSeries ℝ, ∃ AX BX QX AY BY QY : ℕ → PowerSeries ℝ,
      PowerSeries.constantCoeff w = 1 + c ∧ AX 0 = W ∧ AY 0 = W ∧
      BY 0 = PowerSeries.X * PowerSeries.C (c^2) * (PowerSeries.X * w) ∧
      SysY PowerSeries.X (PowerSeries.C (c^2)) (PowerSeries.C y)
        (fun k => G + ((k:PowerSeries ℝ)+1+PowerSeries.C y)*PowerSeries.X^2*PowerSeries.C (c^2)) (PowerSeries.X^2*PowerSeries.C (c^2))
        (fun k => G + (2*PowerSeries.C y+(k:PowerSeries ℝ))*PowerSeries.X^2*PowerSeries.C (c^2)) AY BY QY ∧
      SysX PowerSeries.X (PowerSeries.C (c^2)) (PowerSeries.C y)
        (fun k => G + (PowerSeries.C (c^2)+((k:PowerSeries ℝ)+1)*PowerSeries.C (c^2)*PowerSeries.C y)*PowerSeries.X^2) (PowerSeries.X^2*PowerSeries.C (c^2))
        (fun k => G + (PowerSeries.C (c^2)+((k:PowerSeries ℝ)+1)*PowerSeries.C (c^2)*PowerSeries.C y)*PowerSeries.X^2) AX BX QX := by
  obtain ⟨w, hw, hker⟩ := root_exists c y hc
  have hker := hker _ _ _ _ rfl rfl rfl rfl
  have cz : PowerSeries.constantCoeff (PowerSeries.X : PowerSeries ℝ) = 0 := by simp
  have cx : PowerSeries.constantCoeff (PowerSeries.C (c^2) : PowerSeries ℝ) = c^2 := by simp
  have cy : PowerSeries.constantCoeff (PowerSeries.C y : PowerSeries ℝ) = y := by simp
  have hz : (PowerSeries.X : PowerSeries ℝ) ≠ 0 := PowerSeries.X_ne_zero
  have cne : ∀ f : PowerSeries ℝ, PowerSeries.constantCoeff f ≠ 0 → f ≠ 0 := by
    rintro f hf rfl; simp at hf
  have hx : (PowerSeries.C (c^2) : PowerSeries ℝ) ≠ 0 := cne _ (by rw [cx]; exact pow_ne_zero 2 hc)
  have hy' : (PowerSeries.C y : PowerSeries ℝ) ≠ 0 := cne _ (by rw [cy]; exact hy)
  have hxi : (PowerSeries.C (c^2) : PowerSeries ℝ) * PowerSeries.C (1/c^2) = 1 := by
    rw [← map_mul, show c^2*(1/c^2) = 1 by field_simp]; simp
  generalize (PowerSeries.C (c^2) : PowerSeries ℝ) = x at *
  generalize (PowerSeries.C y : PowerSeries ℝ) = y' at *
  generalize (PowerSeries.C (1/c^2) : PowerSeries ℝ) = xi at *
  generalize hzz : (PowerSeries.X : PowerSeries ℝ) = z at *
  have hD1 : PowerSeries.constantCoeff ((1+y'*(z*w))*(1-z*(x*y')*(1+z*w))) = 1 := by simp [cz]
  have hD := PowerSeries.mul_inv_cancel _ (show PowerSeries.constantCoeff ((1+y'*(z*w))*(1-z*(x*y')*(1+z*w))) ≠ 0 by rw [hD1]; exact one_ne_zero)
  have hdc : PowerSeries.constantCoeff (1-(x-1)*y'*z*(1+z*w)) = 1 := by simp [cz]
  have hd := PowerSeries.mul_inv_cancel _ (show PowerSeries.constantCoeff (1-(x-1)*y'*z*(1+z*w)) ≠ 0 by rw [hdc]; exact one_ne_zero)
  have hs := PowerSeries.mul_inv_cancel _ (show PowerSeries.constantCoeff (1+z*w) ≠ 0 by simp [cz])
  have hwi := PowerSeries.mul_inv_cancel w (by rw [hw]; exact hc1)
  have hw0 : w ≠ 0 := cne _ (by rw [hw]; exact hc1)
  have hu : z*w ≠ 0 := mul_ne_zero hz hw0
  have hE0 : z*w - z*(1+z*w)*(1+x*y'*(z*w)) ≠ 0 := by
    have : z*w - z*(1+z*w)*(1+x*y'*(z*w)) = z*(w-(1+z*w)*(1+x*y'*(z*w))) := by ring
    rw [this]
    refine mul_ne_zero hz (cne _ ?_)
    simp [cz, hw, hc]
  have hd0 : (1-(x-1)*y'*z*(1+z*w)) ≠ 0 := cne _ (by rw [hdc]; exact one_ne_zero)
  have hD0 : ((1+y'*(z*w))*(1-z*(x*y')*(1+z*w))) ≠ 0 := cne _ (by rw [hD1]; exact one_ne_zero)
  generalize ((1+y'*(z*w))*(1-z*(x*y')*(1+z*w)))⁻¹ = iD at *
  generalize (1-(x-1)*y'*z*(1+z*w))⁻¹ = id at *
  generalize (1+z*w)⁻¹ = is at *
  generalize w⁻¹ = iw at *
  obtain ⟨W, hWd⟩ : ∃ W, W = (1-x*y'*z)*(z*w-z*(1+z*w)*(1+x*y'*(z*w)))*iD := ⟨_, rfl⟩
  obtain ⟨G, hGd⟩ : ∃ G, G = iw*(W+z*x) := ⟨_, rfl⟩
  obtain ⟨v, hvd⟩ : ∃ v, v = xi*(z*w+(x-1)*z*(1+z*w))*id := ⟨_, rfl⟩
  have hW : W * ((1+y'*(z*w))*(1-z*(x*y')*(1+z*w))) = (1-x*y'*z)*(z*w-z*(1+z*w)*(1+x*y'*(z*w))) := by
    rw [hWd]; linear_combination ((1-x*y'*z)*(z*w-z*(1+z*w)*(1+x*y'*(z*w))))*hD
  have hE : W * (z*w-z*(1+z*w)*(1+x*y'*(z*w))) = z^2*x*(1+z*w)*(1+y'*(z*w)) := by
    apply mul_left_cancel₀ hD0
    linear_combination (z*w-z*(1+z*w)*(1+x*y'*(z*w)))*hW + z^2*hker
  have hG : (z*w)*G = z*W+z^2*x := by rw [hGd]; linear_combination z*(W+z*x)*hwi
  have hv : x*v*(1-(x-1)*y'*z*(1+z*w)) = z*w+(x-1)*z*(1+z*w) := by
    rw [hvd]
    linear_combination (z*w+(x-1)*z*(1+z*w))*(1-(x-1)*y'*z*(1+z*w))*id*hxi + (z*w+(x-1)*z*(1+z*w))*hd
  have hv0 : v ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_mul] at hv
    have h1 : z*(w+(x-1)*(1+z*w)) = 0 := by linear_combination -hv
    refine (mul_ne_zero hz (cne _ ?_)) h1
    have h2 : c*(1+c) ≠ 0 := mul_ne_zero hc hc1
    simp only [map_add, map_mul, map_sub, map_one, cz, cx, hw]
    intro h; apply h2; linear_combination h
  obtain ⟨m1, m2, m3⟩ := moebius z x y' (z*w) v W G _ hu hx rfl hd0 hE0 hv hW hE hG
  have hcv : PowerSeries.constantCoeff v = 0 := by rw [hvd]; simp [cz]
  have hr := PowerSeries.mul_inv_cancel (1+x*y'*v) (by simp [hcv])
  exact ⟨w, W, G, _, _, _, _, _, _, hw, by simp, by simp, by simp, rootY z x y' (z*w) W G is hu hs hW hE hG,
    rootX z x y' v W G _ hv0 (mul_ne_zero hx hy') hr m1 m2 m3⟩

theorem linX {R : Type*} [CommRing R] (z x y c : R) (g1 g2 g3 q1 q2 q3 : ℕ → R) (b1 b2 b3 : R)
    (A1 B1 Q1 A2 B2 Q2 A3 B3 Q3 : ℕ → R) (h1 : SysX z x y g1 b1 q1 A1 B1 Q1)
    (h2 : SysX z x y g2 b2 q2 A2 B2 Q2) (h3 : SysX z x y g3 b3 q3 A3 B3 Q3) :
    SysX z x y (fun k => g1 k - g2 k - c * g3 k) (b1 - b2 - c * b3) (fun k => q1 k - q2 k - c * q3 k)
      (fun k => A1 k - A2 k - c * A3 k) (fun k => B1 k - B2 k - c * B3 k) (fun k => Q1 k - Q2 k - c * Q3 k) := by
  obtain ⟨a1, a2, a3⟩ := h1
  obtain ⟨c1, c2, c3⟩ := h2
  obtain ⟨d1, d2, d3⟩ := h3
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
  · simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ c, ← Finset.mul_sum]
    linear_combination a1 k - c1 k - c * d1 k
  · simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ c, ← Finset.mul_sum]
    linear_combination a2 k - c2 k - c * d2 k
  · simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ c, ← Finset.mul_sum]
    linear_combination a3 k - c3 k - c * d3 k

theorem linY {R : Type*} [CommRing R] (z x y c : R) (g1 g2 g3 q1 q2 q3 : ℕ → R) (b1 b2 b3 : R)
    (A1 B1 Q1 A2 B2 Q2 A3 B3 Q3 : ℕ → R) (h1 : SysY z x y g1 b1 q1 A1 B1 Q1)
    (h2 : SysY z x y g2 b2 q2 A2 B2 Q2) (h3 : SysY z x y g3 b3 q3 A3 B3 Q3) :
    SysY z x y (fun k => g1 k - g2 k - c * g3 k) (b1 - b2 - c * b3) (fun k => q1 k - q2 k - c * q3 k)
      (fun k => A1 k - A2 k - c * A3 k) (fun k => B1 k - B2 k - c * B3 k) (fun k => Q1 k - Q2 k - c * Q3 k) := by
  obtain ⟨a1, a2, a3⟩ := h1
  obtain ⟨c1, c2, c3⟩ := h2
  obtain ⟨d1, d2, d3⟩ := h3
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
  · simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ c, ← Finset.mul_sum]
    linear_combination a1 k - c1 k - c * d1 k
  · simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ c, ← Finset.mul_sum]
    linear_combination a2 k - c2 k - c * d2 k
  · simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ c, ← Finset.mul_sum]
    linear_combination a3 k - c3 k - c * d3 k

theorem alg_main (c y : ℝ) (hc : 1 < c) (hy : y ≠ 0) (AX BX QX AY BY QY : ℕ → PowerSeries ℝ)
    (hX : SysX PowerSeries.X (PowerSeries.C (c^2)) (PowerSeries.C y) (fun _ => 1) 0 (fun _ => 1) AX BX QX)
    (hY : SysY PowerSeries.X (PowerSeries.C (c^2)) (PowerSeries.C y) (fun _ => 1) 0 (fun _ => 1) AY BY QY) :
    AX 0 = AY 0 := by
  obtain ⟨w1, W1, G1, A1, B1, Q1, A1', B1', Q1', hw1, e1, e1', f1, sY1, sX1⟩ := pack c y (by linarith) (by linarith) hy
  obtain ⟨w2, W2, G2, A2, B2, Q2, A2', B2', Q2', hw2, e2, e2', f2, sY2, sX2⟩ := pack (-c) y (by linarith) (by intro h; linarith) hy
  rw [neg_sq] at f2 sY2 sX2
  have LX := linX _ _ _ (G1-G2) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sX1 sX2 hX
  have LY := linY _ _ _ (G1-G2) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sY1 sY2 hY
  have UX := uniqX _ _ _ _ _ (by
    convert LX using 1
    · funext k; ring
    · ring
    · funext k; ring) 0
  have UY := uniqY _ _ _ _ _ (by
    convert LY using 1
    · funext k; ring
    · ring
    · funext k; ring) 0
  have hg : G1 - G2 ≠ 0 := by
    intro h
    have := UY.2.1
    simp only [h, zero_mul, sub_zero, f1, f2] at this
    have h2 : PowerSeries.X * PowerSeries.C (c^2) * PowerSeries.X * (w1 - w2) = 0 := by linear_combination this
    have hx : (PowerSeries.C (c^2) : PowerSeries ℝ) ≠ 0 := by
      intro h; have := congrArg PowerSeries.constantCoeff h
      simp at this; linarith
    have h3 := (mul_eq_zero.1 h2).resolve_left (mul_ne_zero (mul_ne_zero PowerSeries.X_ne_zero hx) PowerSeries.X_ne_zero)
    have := congrArg PowerSeries.constantCoeff h3
    simp [hw1, hw2] at this
    linarith
  apply mul_left_cancel₀ hg
  have a := UX.1
  have b := UY.1
  simp only [e1, e2, e1', e2'] at a b
  linear_combination b - a

def insL {n : ℕ} (π : Perm n) (v : Fin (n+1)) : Perm (n+1) :=
  (finSuccEquiv' (Fin.last n)).trans ((Equiv.optionCongr π).trans (finSuccEquiv' v).symm)

theorem insL_last {n : ℕ} (π : Perm n) (v : Fin (n+1)) : insL π v (Fin.last n) = v := by
  simp [insL]

theorem insL_cast {n : ℕ} (π : Perm n) (v : Fin (n+1)) (i : Fin n) :
    ((insL π v i.castSucc : Fin (n+1)) : ℕ) = if (π i : ℕ) < v then (π i : ℕ) else (π i : ℕ) + 1 := by
  have h : insL π v i.castSucc = v.succAbove (π i) := by
    have := finSuccEquiv'_succAbove (Fin.last n) i
    rw [Fin.succAbove_last] at this
    simp [insL, this]
  rw [h, Fin.succAbove]
  simp only [Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp

theorem insL_bij {n : ℕ} : Function.Bijective (fun p : Perm n × Fin (n+1) => insL p.1 p.2) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨π, v⟩ ⟨ρ, w⟩ h
    simp only at h
    have h1 : v = w := by rw [← insL_last π v, h, insL_last]
    subst h1
    congr 1
    ext i
    have := congrArg (fun s : Perm (n+1) => ((s i.castSucc : Fin (n+1)):ℕ)) h
    simp only [insL_cast] at this
    split_ifs at this <;> omega
  · simp [Fintype.card_perm, Nat.factorial_succ, mul_comm]

theorem sum_insL {n : ℕ} (f : Perm (n+1) → ℝ) : ∑ s, f s = ∑ π : Perm n, ∑ v : Fin (n+1), f (insL π v) := by
  rw [← Fintype.sum_prod_type']
  exact (Function.Bijective.sum_comp insL_bij f).symm

def NewX {n : ℕ} (π : Perm n) (v : ℕ) : Prop :=
  (∃ i j k : Fin n, i<j ∧ j<k ∧ (π j:ℕ)<π i ∧ (π i:ℕ)<π k ∧ (π k:ℕ)<v) ∨
  (∃ h i j k : Fin n, h<j ∧ i<j ∧ j<k ∧ (π j:ℕ)<π i ∧ (π i:ℕ)<v ∧ v ≤ (π h:ℕ) ∧ (π h:ℕ)<π k)

def NewY {n : ℕ} (π : Perm n) (v : ℕ) : Prop :=
  (∃ i j k : Fin n, i<j ∧ j<k ∧ (π j:ℕ)<π i ∧ (π i:ℕ)<v ∧ v ≤ (π k:ℕ)) ∨
  (∃ h i j k : Fin n, h<j ∧ i<j ∧ j<k ∧ (π j:ℕ)<π i ∧ (π i:ℕ)<π k ∧ (π k:ℕ)<π h ∧ (π h:ℕ)<v)

def BadX {n : ℕ} (π : Perm n) : Prop := ∃ l : Fin n,
  (∃ i j k : Fin n, i<j ∧ j<k ∧ k<l ∧ (π j:ℕ)<π i ∧ (π i:ℕ)<π k ∧ (π k:ℕ)<π l) ∨
  (∃ h i j k : Fin n, h<j ∧ i<j ∧ j<k ∧ k<l ∧ (π j:ℕ)<π i ∧ (π i:ℕ)<π l ∧ (π l:ℕ)<(π h:ℕ) ∧ (π h:ℕ)<π k)

def BadY {n : ℕ} (π : Perm n) : Prop := ∃ l : Fin n,
  (∃ i j k : Fin n, i<j ∧ j<k ∧ k<l ∧ (π j:ℕ)<π i ∧ (π i:ℕ)<π l ∧ (π l:ℕ)<π k) ∨
  (∃ h i j k : Fin n, h<j ∧ i<j ∧ j<k ∧ k<l ∧ (π j:ℕ)<π i ∧ (π i:ℕ)<π k ∧ (π k:ℕ)<(π h:ℕ) ∧ (π h:ℕ)<π l)

theorem cont4 {n : ℕ} (π : Perm n) (p : Fin 4 → ℕ) : Contains π p ↔ ∃ a b c d : Fin n, a<b ∧ b<c ∧ c<d ∧
    ∀ i j, π (![a,b,c,d] i) < π (![a,b,c,d] j) ↔ p i < p j := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f 0, f 1, f 2, f 3, by simp, by simp, by simp, ?_⟩
    have : ![f 0, f 1, f 2, f 3] = f := by funext i; fin_cases i <;> rfl
    rw [this]; exact hf
  · rintro ⟨a,b,c,d,h1,h2,h3,h⟩
    refine ⟨OrderEmbedding.ofStrictMono ![a,b,c,d] ?_, h⟩
    rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i <;> simpa

theorem cont5 {n : ℕ} (π : Perm n) (p : Fin 5 → ℕ) : Contains π p ↔ ∃ a b c d e : Fin n, a<b ∧ b<c ∧ c<d ∧ d<e ∧
    ∀ i j, π (![a,b,c,d,e] i) < π (![a,b,c,d,e] j) ↔ p i < p j := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f 0, f 1, f 2, f 3, f 4, by simp, by simp, by simp, by simp, ?_⟩
    have : ![f 0, f 1, f 2, f 3, f 4] = f := by funext i; fin_cases i <;> rfl
    rw [this]; exact hf
  · rintro ⟨a,b,c,d,e,h1,h2,h3,h4,h⟩
    refine ⟨OrderEmbedding.ofStrictMono ![a,b,c,d,e] ?_, h⟩
    rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i <;> simpa

theorem avoidsX_iff {n : ℕ} (π : Perm n) : AvoidsX π ↔ ¬ BadX π := by
  unfold AvoidsX
  rw [cont4, cont5, cont5, ← not_or, ← not_or, not_iff_not]
  constructor
  · rintro (⟨a,b,c,d,h1,h2,h3,h⟩|⟨a,b,c,d,e,h1,h2,h3,h4,h⟩|⟨a,b,c,d,e,h1,h2,h3,h4,h⟩)
    · exact ⟨d, Or.inl ⟨a,b,c,h1,h2,h3, by simpa using h 1 0, by simpa using h 0 2, by simpa using h 2 3⟩⟩
    · exact ⟨e, Or.inr ⟨a,b,c,d,h1.trans h2,h2,h3,h4, by simpa using h 2 1, by simpa using h 1 4, by simpa using h 4 0, by simpa using h 0 3⟩⟩
    · exact ⟨e, Or.inr ⟨b,a,c,d,h2,h1.trans h2,h3,h4, by simpa using h 2 0, by simpa using h 0 4, by simpa using h 4 1, by simpa using h 1 3⟩⟩
  · rintro ⟨l, ⟨i,j,k,h1,h2,h3,h4,h5,h6⟩|⟨h,i,j,k,h1,h2,h3,h4,h5,h6,h7,h8⟩⟩
    · refine Or.inl ⟨i,j,k,l,h1,h2,h3,?_⟩
      intro a b; fin_cases a <;> fin_cases b <;> simp [-Fin.val_fin_lt, Fin.lt_def] <;> omega
    · rcases lt_trichotomy h i with q|q|q
      · refine Or.inr (Or.inl ⟨h,i,j,k,l,q,h2,h3,h4,?_⟩)
        intro a b; fin_cases a <;> fin_cases b <;> simp [-Fin.val_fin_lt, Fin.lt_def] <;> omega
      · subst q; omega
      · refine Or.inr (Or.inr ⟨i,h,j,k,l,q,h1,h3,h4,?_⟩)
        intro a b; fin_cases a <;> fin_cases b <;> simp [-Fin.val_fin_lt, Fin.lt_def] <;> omega

theorem avoidsY_iff {n : ℕ} (π : Perm n) : AvoidsY π ↔ ¬ BadY π := by
  unfold AvoidsY
  rw [cont4, cont5, cont5, ← not_or, ← not_or, not_iff_not]
  constructor
  · rintro (⟨a,b,c,d,h1,h2,h3,h⟩|⟨a,b,c,d,e,h1,h2,h3,h4,h⟩|⟨a,b,c,d,e,h1,h2,h3,h4,h⟩)
    · exact ⟨d, Or.inl ⟨a,b,c,h1,h2,h3, by simpa using h 1 0, by simpa using h 0 3, by simpa using h 3 2⟩⟩
    · exact ⟨e, Or.inr ⟨a,b,c,d,h1.trans h2,h2,h3,h4, by simpa using h 2 1, by simpa using h 1 3, by simpa using h 3 0, by simpa using h 0 4⟩⟩
    · exact ⟨e, Or.inr ⟨b,a,c,d,h2,h1.trans h2,h3,h4, by simpa using h 2 0, by simpa using h 0 3, by simpa using h 3 1, by simpa using h 1 4⟩⟩
  · rintro ⟨l, ⟨i,j,k,h1,h2,h3,h4,h5,h6⟩|⟨h,i,j,k,h1,h2,h3,h4,h5,h6,h7,h8⟩⟩
    · refine Or.inl ⟨i,j,k,l,h1,h2,h3,?_⟩
      intro a b; fin_cases a <;> fin_cases b <;> simp [-Fin.val_fin_lt, Fin.lt_def] <;> omega
    · rcases lt_trichotomy h i with q|q|q
      · refine Or.inr (Or.inl ⟨h,i,j,k,l,q,h2,h3,h4,?_⟩)
        intro a b; fin_cases a <;> fin_cases b <;> simp [-Fin.val_fin_lt, Fin.lt_def] <;> omega
      · subst q; omega
      · refine Or.inr (Or.inr ⟨i,h,j,k,l,q,h1,h3,h4,?_⟩)
        intro a b; fin_cases a <;> fin_cases b <;> simp [-Fin.val_fin_lt, Fin.lt_def] <;> omega

/-- order facts for the inserted permutation -/
theorem badX_ins {n : ℕ} (π : Perm n) (v : Fin (n+1)) : BadX (insL π v) ↔ BadX π ∨ NewX π v := by
  constructor
  · rintro ⟨l, H⟩
    induction l using Fin.lastCases with
    | last =>
      right
      rcases H with ⟨i,j,k,h1,h2,h3,h4,h5,h6⟩|⟨h,i,j,k,h1,h2,h3,h4,h5,h6,h7,h8⟩
      · obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last h3.ne
        obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last (h2.trans h3).ne
        obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (h1.trans (h2.trans h3)).ne
        rw [insL_last] at h6
        simp only [insL_cast] at h4 h5 h6
        exact Or.inl ⟨i,j,k,h1,h2, by split_ifs at * <;> omega, by split_ifs at * <;> omega, by split_ifs at * <;> omega⟩
      · obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last h4.ne
        obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last (h3.trans h4).ne
        obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (h2.trans (h3.trans h4)).ne
        obtain ⟨h, rfl⟩ := Fin.eq_castSucc_of_ne_last (h1.trans (h3.trans h4)).ne
        rw [insL_last] at h6 h7
        simp only [insL_cast] at h5 h6 h7 h8
        exact Or.inr ⟨h,i,j,k,h1,h2,h3, by split_ifs at * <;> omega, by split_ifs at * <;> omega, by split_ifs at * <;> omega, by split_ifs at * <;> omega⟩
    | cast l =>
      left
      have hl := Fin.castSucc_lt_last l
      rcases H with ⟨i,j,k,h1,h2,h3,h4,h5,h6⟩|⟨h,i,j,k,h1,h2,h3,h4,h5,h6,h7,h8⟩
      · obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last (h3.trans hl).ne
        obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last (h2.trans (h3.trans hl)).ne
        obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (h1.trans (h2.trans (h3.trans hl))).ne
        simp only [insL_cast] at h4 h5 h6
        exact ⟨l, Or.inl ⟨i,j,k,h1,h2,h3, by split_ifs at * <;> omega, by split_ifs at * <;> omega, by split_ifs at * <;> omega⟩⟩
      · obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last (h4.trans hl).ne
        obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last (h3.trans (h4.trans hl)).ne
        obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (h2.trans (h3.trans (h4.trans hl))).ne
        obtain ⟨h, rfl⟩ := Fin.eq_castSucc_of_ne_last (h1.trans (h3.trans (h4.trans hl))).ne
        simp only [insL_cast] at h5 h6 h7 h8
        exact ⟨l, Or.inr ⟨h,i,j,k,h1,h2,h3,h4, by split_ifs at * <;> omega, by split_ifs at * <;> omega, by split_ifs at * <;> omega, by split_ifs at * <;> omega⟩⟩
  · rintro (⟨l, ⟨i,j,k,h1,h2,h3,h4,h5,h6⟩|⟨h,i,j,k,h1,h2,h3,h4,h5,h6,h7,h8⟩⟩|⟨i,j,k,h1,h2,h3,h4,h5⟩|⟨h,i,j,k,h1,h2,h3,h4,h5,h6,h7⟩)
    · refine ⟨l.castSucc, Or.inl ⟨i.castSucc,j.castSucc,k.castSucc,h1,h2,h3,?_,?_,?_⟩⟩ <;> simp only [insL_cast] <;> split_ifs <;> omega
    · refine ⟨l.castSucc, Or.inr ⟨h.castSucc,i.castSucc,j.castSucc,k.castSucc,h1,h2,h3,h4,?_,?_,?_,?_⟩⟩ <;> simp only [insL_cast] <;> split_ifs <;> omega
    · refine ⟨Fin.last n, Or.inl ⟨i.castSucc,j.castSucc,k.castSucc,h1,h2,Fin.castSucc_lt_last k,?_,?_,?_⟩⟩ <;> simp only [insL_cast, insL_last] <;> (try split_ifs) <;> omega
    · refine ⟨Fin.last n, Or.inr ⟨h.castSucc,i.castSucc,j.castSucc,k.castSucc,h1,h2,h3,Fin.castSucc_lt_last k,?_,?_,?_,?_⟩⟩ <;> simp only [insL_cast, insL_last] <;> (try split_ifs) <;> omega

theorem badY_ins {n : ℕ} (π : Perm n) (v : Fin (n+1)) : BadY (insL π v) ↔ BadY π ∨ NewY π v := by
  constructor
  · rintro ⟨l, H⟩
    induction l using Fin.lastCases with
    | last =>
      right
      rcases H with ⟨i,j,k,h1,h2,h3,h4,h5,h6⟩|⟨h,i,j,k,h1,h2,h3,h4,h5,h6,h7,h8⟩
      · obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last h3.ne
        obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last (h2.trans h3).ne
        obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (h1.trans (h2.trans h3)).ne
        rw [insL_last] at h5 h6
        simp only [insL_cast] at h4 h5 h6
        exact Or.inl ⟨i,j,k,h1,h2, by split_ifs at * <;> omega, by split_ifs at * <;> omega, by split_ifs at * <;> omega⟩
      · obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last h4.ne
        obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last (h3.trans h4).ne
        obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (h2.trans (h3.trans h4)).ne
        obtain ⟨h, rfl⟩ := Fin.eq_castSucc_of_ne_last (h1.trans (h3.trans h4)).ne
        rw [insL_last] at h8
        simp only [insL_cast] at h5 h6 h7 h8
        exact Or.inr ⟨h,i,j,k,h1,h2,h3, by split_ifs at * <;> omega, by split_ifs at * <;> omega, by split_ifs at * <;> omega, by split_ifs at * <;> omega⟩
    | cast l =>
      left
      have hl := Fin.castSucc_lt_last l
      rcases H with ⟨i,j,k,h1,h2,h3,h4,h5,h6⟩|⟨h,i,j,k,h1,h2,h3,h4,h5,h6,h7,h8⟩
      · obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last (h3.trans hl).ne
        obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last (h2.trans (h3.trans hl)).ne
        obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (h1.trans (h2.trans (h3.trans hl))).ne
        simp only [insL_cast] at h4 h5 h6
        exact ⟨l, Or.inl ⟨i,j,k,h1,h2,h3, by split_ifs at * <;> omega, by split_ifs at * <;> omega, by split_ifs at * <;> omega⟩⟩
      · obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last (h4.trans hl).ne
        obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last (h3.trans (h4.trans hl)).ne
        obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (h2.trans (h3.trans (h4.trans hl))).ne
        obtain ⟨h, rfl⟩ := Fin.eq_castSucc_of_ne_last (h1.trans (h3.trans (h4.trans hl))).ne
        simp only [insL_cast] at h5 h6 h7 h8
        exact ⟨l, Or.inr ⟨h,i,j,k,h1,h2,h3,h4, by split_ifs at * <;> omega, by split_ifs at * <;> omega, by split_ifs at * <;> omega, by split_ifs at * <;> omega⟩⟩
  · rintro (⟨l, ⟨i,j,k,h1,h2,h3,h4,h5,h6⟩|⟨h,i,j,k,h1,h2,h3,h4,h5,h6,h7,h8⟩⟩|⟨i,j,k,h1,h2,h3,h4,h5⟩|⟨h,i,j,k,h1,h2,h3,h4,h5,h6,h7⟩)
    · refine ⟨l.castSucc, Or.inl ⟨i.castSucc,j.castSucc,k.castSucc,h1,h2,h3,?_,?_,?_⟩⟩ <;> simp only [insL_cast] <;> split_ifs <;> omega
    · refine ⟨l.castSucc, Or.inr ⟨h.castSucc,i.castSucc,j.castSucc,k.castSucc,h1,h2,h3,h4,?_,?_,?_,?_⟩⟩ <;> simp only [insL_cast] <;> split_ifs <;> omega
    · refine ⟨Fin.last n, Or.inl ⟨i.castSucc,j.castSucc,k.castSucc,h1,h2,Fin.castSucc_lt_last k,?_,?_,?_⟩⟩ <;> simp only [insL_cast, insL_last] <;> (try split_ifs) <;> omega
    · refine ⟨Fin.last n, Or.inr ⟨h.castSucc,i.castSucc,j.castSucc,k.castSucc,h1,h2,h3,Fin.castSucc_lt_last k,?_,?_,?_,?_⟩⟩ <;> simp only [insL_cast, insL_last] <;> (try split_ifs) <;> omega

def Dsc {n : ℕ} (π : Perm n) (v : ℕ) : Prop := ∃ i j : Fin n, i<j ∧ (π i:ℕ)=v ∧ (π j:ℕ)+1=v

theorem dsc_ins {n : ℕ} (π : Perm n) (v : Fin (n+1)) (w : ℕ) :
    Dsc (insL π v) w ↔ (w < v ∧ Dsc π w) ∨ (w = v+1 ∧ (v:ℕ) < n) ∨ ((v:ℕ)+1 < w ∧ Dsc π (w-1)) := by
  constructor
  · rintro ⟨i,j,h1,h2,h3⟩
    obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (h1.trans_le (Fin.le_last j)).ne
    induction j using Fin.lastCases with
    | last =>
      rw [insL_last] at h3
      rw [insL_cast] at h2
      have := (π i).2
      split_ifs at h2 <;> omega
    | cast j =>
      rw [insL_cast] at h2 h3
      by_cases a : (π i:ℕ) < v
      · rw [if_pos a] at h2
        rw [if_pos (by split_ifs at h3 <;> omega)] at h3
        exact Or.inl ⟨by omega, i,j,h1,h2,h3⟩
      · rw [if_neg a] at h2
        by_cases b : (π j:ℕ) < v
        · rw [if_pos b] at h3; omega
        · rw [if_neg b] at h3
          exact Or.inr (Or.inr ⟨by omega, i,j,h1,by omega,by omega⟩)
  · rintro (⟨a,i,j,h1,h2,h3⟩|⟨a,b⟩|⟨a,i,j,h1,h2,h3⟩)
    · exact ⟨i.castSucc,j.castSucc,h1, by rw [insL_cast]; split_ifs <;> omega, by rw [insL_cast]; split_ifs <;> omega⟩
    · refine ⟨(π.symm ⟨v,b⟩).castSucc, Fin.last n, Fin.castSucc_lt_last _, ?_, ?_⟩
      · rw [insL_cast]; simp; omega
      · rw [insL_last]; omega
    · exact ⟨i.castSucc,j.castSucc,h1, by rw [insL_cast]; split_ifs <;> omega, by rw [insL_cast]; split_ifs <;> omega⟩

theorem inv_dsc {n : ℕ} (π : Perm n) (v : ℕ) (H : ∀ w < v, ¬ Dsc π w) :
    ¬ ∃ i j : Fin n, i<j ∧ (π j:ℕ)<π i ∧ (π i:ℕ)<v := by
  have key : ∀ d (i j : Fin n), i<j → (π j:ℕ)+d+1 = π i → (π i:ℕ)<v → False := by
    intro d
    induction d with
    | zero => intro i j h1 h2 h3; exact H _ h3 ⟨i,j,h1,rfl,by omega⟩
    | succ d ih =>
      intro i j h1 h2 h3
      have hlt : (π j:ℕ)+1 < n := by have := (π i).2; omega
      set k := π.symm ⟨(π j:ℕ)+1, hlt⟩ with hk
      have hk' : (π k:ℕ) = (π j:ℕ)+1 := by simp [hk]
      rcases lt_trichotomy k j with q|q|q
      · exact H (π k) (by omega) ⟨k,j,q,rfl,by omega⟩
      · rw [q] at hk'; omega
      · exact ih i k (h1.trans q) (by omega) h3
  rintro ⟨i,j,h1,h2,h3⟩
  exact key ((π i:ℕ)-π j-1) i j h1 (by omega) h3

theorem newX_le {n : ℕ} (π : Perm n) (v : Fin (n+1)) (w : ℕ) (hw : w ≤ v) :
    NewX (insL π v) w ↔ NewX π w ∨ ∃ h i j : Fin n, h<j ∧ i<j ∧ (π j:ℕ)<π i ∧ (π i:ℕ)<w ∧ w ≤ (π h:ℕ) ∧ (π h:ℕ)<v := by
  constructor
  · rintro (⟨i,j,k,h1,h2,h3,h4,h5⟩|⟨h,i,j,k,h1,h2,h3,h4,h5,h6,h7⟩)
    · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last (h2.trans_le (Fin.le_last k)).ne
      obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (h1.trans_le (Fin.le_last _)).ne
      induction k using Fin.lastCases with
      | last => rw [insL_last] at h5; omega
      | cast k =>
        simp only [insL_cast] at h3 h4 h5
        exact Or.inl (Or.inl ⟨i,j,k,h1,h2,by split_ifs at * <;> omega,by split_ifs at * <;> omega,by split_ifs at * <;> omega⟩)
    · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last (h3.trans_le (Fin.le_last k)).ne
      obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (h2.trans_le (Fin.le_last _)).ne
      obtain ⟨h, rfl⟩ := Fin.eq_castSucc_of_ne_last (h1.trans_le (Fin.le_last _)).ne
      induction k using Fin.lastCases with
      | last =>
        rw [insL_last] at h7
        simp only [insL_cast] at h4 h5 h6 h7
        exact Or.inr ⟨h,i,j,h1,h2,by split_ifs at * <;> omega,by split_ifs at * <;> omega,by split_ifs at * <;> omega,by split_ifs at * <;> omega⟩
      | cast k =>
        simp only [insL_cast] at h4 h5 h6 h7
        exact Or.inl (Or.inr ⟨h,i,j,k,h1,h2,h3,by split_ifs at * <;> omega,by split_ifs at * <;> omega,by split_ifs at * <;> omega,by split_ifs at * <;> omega⟩)
  · rintro ((⟨i,j,k,h1,h2,h3,h4,h5⟩|⟨h,i,j,k,h1,h2,h3,h4,h5,h6,h7⟩)|⟨h,i,j,h1,h2,h4,h5,h6,h7⟩)
    · refine Or.inl ⟨i.castSucc,j.castSucc,k.castSucc,h1,h2,?_,?_,?_⟩ <;> simp only [insL_cast] <;> split_ifs <;> omega
    · refine Or.inr ⟨h.castSucc,i.castSucc,j.castSucc,k.castSucc,h1,h2,h3,?_,?_,?_,?_⟩ <;> simp only [insL_cast] <;> split_ifs <;> omega
    · refine Or.inr ⟨h.castSucc,i.castSucc,j.castSucc,Fin.last n,h1,h2,Fin.castSucc_lt_last j,?_,?_,?_,?_⟩ <;> simp only [insL_cast, insL_last] <;> (try split_ifs) <;> omega

theorem newX_gt {n : ℕ} (π : Perm n) (v : Fin (n+1)) (w : ℕ) (hw : (v:ℕ) ≤ w) :
    NewX (insL π v) (w+1) ↔ NewX π w ∨ ∃ i j : Fin n, i<j ∧ (π j:ℕ)<π i ∧ (π i:ℕ)<v := by
  constructor
  · rintro (⟨i,j,k,h1,h2,h3,h4,h5⟩|⟨h,i,j,k,h1,h2,h3,h4,h5,h6,h7⟩)
    · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last (h2.trans_le (Fin.le_last k)).ne
      obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (h1.trans_le (Fin.le_last _)).ne
      induction k using Fin.lastCases with
      | last =>
        rw [insL_last] at h4 h5
        simp only [insL_cast] at h3 h4 h5
        exact Or.inr ⟨i,j,h1,by split_ifs at * <;> omega,by split_ifs at * <;> omega⟩
      | cast k =>
        simp only [insL_cast] at h3 h4 h5
        exact Or.inl (Or.inl ⟨i,j,k,h1,h2,by split_ifs at * <;> omega,by split_ifs at * <;> omega,by split_ifs at * <;> omega⟩)
    · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last (h3.trans_le (Fin.le_last k)).ne
      obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (h2.trans_le (Fin.le_last _)).ne
      obtain ⟨h, rfl⟩ := Fin.eq_castSucc_of_ne_last (h1.trans_le (Fin.le_last _)).ne
      induction k using Fin.lastCases with
      | last => rw [insL_last] at h7; omega
      | cast k =>
        simp only [insL_cast] at h4 h5 h6 h7
        exact Or.inl (Or.inr ⟨h,i,j,k,h1,h2,h3,by split_ifs at * <;> omega,by split_ifs at * <;> omega,by split_ifs at * <;> omega,by split_ifs at * <;> omega⟩)
  · rintro ((⟨i,j,k,h1,h2,h3,h4,h5⟩|⟨h,i,j,k,h1,h2,h3,h4,h5,h6,h7⟩)|⟨i,j,h1,h4,h5⟩)
    · refine Or.inl ⟨i.castSucc,j.castSucc,k.castSucc,h1,h2,?_,?_,?_⟩ <;> simp only [insL_cast] <;> split_ifs <;> omega
    · refine Or.inr ⟨h.castSucc,i.castSucc,j.castSucc,k.castSucc,h1,h2,h3,?_,?_,?_,?_⟩ <;> simp only [insL_cast] <;> split_ifs <;> omega
    · refine Or.inl ⟨i.castSucc,j.castSucc,Fin.last n,h1,Fin.castSucc_lt_last j,?_,?_,?_⟩ <;> simp only [insL_cast, insL_last] <;> (try split_ifs) <;> omega

theorem newY_le {n : ℕ} (π : Perm n) (v : Fin (n+1)) (w : ℕ) (hw : w ≤ v) :
    NewY (insL π v) w ↔ NewY π w ∨ ∃ i j : Fin n, i<j ∧ (π j:ℕ)<π i ∧ (π i:ℕ)<w := by
  constructor
  · rintro (⟨i,j,k,h1,h2,h3,h4,h5⟩|⟨h,i,j,k,h1,h2,h3,h4,h5,h6,h7⟩)
    · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last (h2.trans_le (Fin.le_last k)).ne
      obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (h1.trans_le (Fin.le_last _)).ne
      induction k using Fin.lastCases with
      | last =>
        simp only [insL_cast] at h3 h4
        exact Or.inr ⟨i,j,h1,by split_ifs at * <;> omega,by split_ifs at * <;> omega⟩
      | cast k =>
        simp only [insL_cast] at h3 h4 h5
        exact Or.inl (Or.inl ⟨i,j,k,h1,h2,by split_ifs at * <;> omega,by split_ifs at * <;> omega,by split_ifs at * <;> omega⟩)
    · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last (h3.trans_le (Fin.le_last k)).ne
      obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (h2.trans_le (Fin.le_last _)).ne
      obtain ⟨h, rfl⟩ := Fin.eq_castSucc_of_ne_last (h1.trans_le (Fin.le_last _)).ne
      induction k using Fin.lastCases with
      | last => rw [insL_last] at h6; omega
      | cast k =>
        simp only [insL_cast] at h4 h5 h6 h7
        exact Or.inl (Or.inr ⟨h,i,j,k,h1,h2,h3,by split_ifs at * <;> omega,by split_ifs at * <;> omega,by split_ifs at * <;> omega,by split_ifs at * <;> omega⟩)
  · rintro ((⟨i,j,k,h1,h2,h3,h4,h5⟩|⟨h,i,j,k,h1,h2,h3,h4,h5,h6,h7⟩)|⟨i,j,h1,h4,h5⟩)
    · refine Or.inl ⟨i.castSucc,j.castSucc,k.castSucc,h1,h2,?_,?_,?_⟩ <;> simp only [insL_cast] <;> split_ifs <;> omega
    · refine Or.inr ⟨h.castSucc,i.castSucc,j.castSucc,k.castSucc,h1,h2,h3,?_,?_,?_,?_⟩ <;> simp only [insL_cast] <;> split_ifs <;> omega
    · refine Or.inl ⟨i.castSucc,j.castSucc,Fin.last n,h1,Fin.castSucc_lt_last j,?_,?_,?_⟩ <;> simp only [insL_cast, insL_last] <;> (try split_ifs) <;> omega

theorem newY_gt {n : ℕ} (π : Perm n) (v : Fin (n+1)) (w : ℕ) (hw : (v:ℕ) ≤ w) :
    NewY (insL π v) (w+1) ↔ NewY π w ∨ ∃ h i j : Fin n, h<j ∧ i<j ∧ (π j:ℕ)<π i ∧ (π i:ℕ)<v ∧ v ≤ (π h:ℕ) ∧ (π h:ℕ)<w := by
  constructor
  · rintro (⟨i,j,k,h1,h2,h3,h4,h5⟩|⟨h,i,j,k,h1,h2,h3,h4,h5,h6,h7⟩)
    · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last (h2.trans_le (Fin.le_last k)).ne
      obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (h1.trans_le (Fin.le_last _)).ne
      induction k using Fin.lastCases with
      | last => rw [insL_last] at h5; omega
      | cast k =>
        simp only [insL_cast] at h3 h4 h5
        exact Or.inl (Or.inl ⟨i,j,k,h1,h2,by split_ifs at * <;> omega,by split_ifs at * <;> omega,by split_ifs at * <;> omega⟩)
    · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last (h3.trans_le (Fin.le_last k)).ne
      obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (h2.trans_le (Fin.le_last _)).ne
      obtain ⟨h, rfl⟩ := Fin.eq_castSucc_of_ne_last (h1.trans_le (Fin.le_last _)).ne
      induction k using Fin.lastCases with
      | last =>
        rw [insL_last] at h5 h6
        simp only [insL_cast] at h4 h5 h6 h7
        exact Or.inr ⟨h,i,j,h1,h2,by split_ifs at * <;> omega,by split_ifs at * <;> omega,by split_ifs at * <;> omega,by split_ifs at * <;> omega⟩
      | cast k =>
        simp only [insL_cast] at h4 h5 h6 h7
        exact Or.inl (Or.inr ⟨h,i,j,k,h1,h2,h3,by split_ifs at * <;> omega,by split_ifs at * <;> omega,by split_ifs at * <;> omega,by split_ifs at * <;> omega⟩)
  · rintro ((⟨i,j,k,h1,h2,h3,h4,h5⟩|⟨h,i,j,k,h1,h2,h3,h4,h5,h6,h7⟩)|⟨h,i,j,h1,h2,h4,h5,h6,h7⟩)
    · refine Or.inl ⟨i.castSucc,j.castSucc,k.castSucc,h1,h2,?_,?_,?_⟩ <;> simp only [insL_cast] <;> split_ifs <;> omega
    · refine Or.inr ⟨h.castSucc,i.castSucc,j.castSucc,k.castSucc,h1,h2,h3,?_,?_,?_,?_⟩ <;> simp only [insL_cast] <;> split_ifs <;> omega
    · refine Or.inr ⟨h.castSucc,i.castSucc,j.castSucc,Fin.last n,h1,h2,Fin.castSucc_lt_last j,?_,?_,?_,?_⟩ <;> simp only [insL_cast, insL_last] <;> (try split_ifs) <;> omega

open Classical in
noncomputable def bt (New : ∀ {n : ℕ}, Perm n → ℕ → Prop) {n : ℕ} (π : Perm n) (v : ℕ) : ℝ :=
  if ¬ New π v ∧ ¬ (v < n ∧ ¬ Dsc π v) then 1 else 0

open Classical in
noncomputable def dl (New : ∀ {n : ℕ}, Perm n → ℕ → Prop) {n : ℕ} (π : Perm n) (v : ℕ) : ℝ :=
  if ¬ New π v ∧ (v < n ∧ ¬ Dsc π v) then 1 else 0

def StP (New : ∀ {n : ℕ}, Perm n → ℕ → Prop) {N : ℕ} (π : Perm (N+1)) (l : ℕ) (b d : ℝ) : Prop :=
  (π (Fin.last N) : ℕ) = l ∧ (∀ v ≤ l, ¬ New π v ∧ ¬ Dsc π v) ∧ ¬ New π (l+1) ∧
  ∑ v ∈ Finset.Ico (l+2) (N+2), bt New π v = b ∧ ∑ v ∈ Finset.Ico (l+2) (N+2), dl New π v = d

theorem dsc_last {N : ℕ} (π : Perm (N+1)) (h : (π (Fin.last N) : ℕ) + 1 < N+1) : Dsc π ((π (Fin.last N) : ℕ) + 1) := by
  refine ⟨π.symm ⟨_, h⟩, Fin.last N, ?_, by simp, rfl⟩
  refine lt_of_le_of_ne (Fin.le_last _) ?_
  intro e
  have := congrArg π e
  simp [Fin.ext_iff] at this

theorem shift_sum (New : ∀ {n : ℕ}, Perm n → ℕ → Prop) {N : ℕ} (π : Perm (N+1)) (v : Fin (N+1+1))
    (H : ∀ w, (v:ℕ) ≤ w → (New (insL π v) (w+1) ↔ New π w)) :
    ∑ w ∈ Finset.Ico ((v:ℕ)+2) (N+1+2), bt New (insL π v) w = ∑ w ∈ Finset.Ico ((v:ℕ)+1) (N+2), bt New π w ∧
    ∑ w ∈ Finset.Ico ((v:ℕ)+2) (N+1+2), dl New (insL π v) w = ∑ w ∈ Finset.Ico ((v:ℕ)+1) (N+2), dl New π w := by
  classical
  have hd : ∀ w, (v:ℕ)+1 ≤ w → (Dsc (insL π v) (w+1) ↔ Dsc π w) := by
    intro w hw
    rw [dsc_ins]
    constructor
    · rintro (⟨h,_⟩|⟨h,_⟩|⟨_,h⟩)
      · omega
      · omega
      · simpa using h
    · intro h; exact Or.inr (Or.inr ⟨by omega, by simpa using h⟩)
  constructor
  · rw [show (v:ℕ)+2 = (v+1)+1 by omega, show N+1+2 = (N+2)+1 by omega, ← Finset.sum_Ico_add']
    apply Finset.sum_congr rfl; intro w hw
    have := (Finset.mem_Ico.1 hw).1
    unfold bt
    beta_reduce
    rw [H w (by omega), hd w this]
    exact if_congr (by rw [Nat.add_lt_add_iff_right]) rfl rfl
  · rw [show (v:ℕ)+2 = (v+1)+1 by omega, show N+1+2 = (N+2)+1 by omega, ← Finset.sum_Ico_add']
    apply Finset.sum_congr rfl; intro w hw
    have := (Finset.mem_Ico.1 hw).1
    unfold dl
    beta_reduce
    rw [H w (by omega), hd w this]
    exact if_congr (by rw [Nat.add_lt_add_iff_right]) rfl rfl

/-- insertion at a site with no inversion below gives a P state -/
theorem toP (New : ∀ {n : ℕ}, Perm n → ℕ → Prop) {N : ℕ} (π : Perm (N+1)) (v : Fin (N+1+1))
    (H1 : ∀ w, (w:ℕ) ≤ v → (New (insL π v) w ↔ New π w))
    (H : ∀ w, (v:ℕ) ≤ w → (New (insL π v) (w+1) ↔ New π w))
    (h1 : ∀ w < (v:ℕ), ¬ New π w ∧ ¬ Dsc π w) (h2 : ¬ New π v) :
    StP New (insL π v) v (∑ w ∈ Finset.Ico ((v:ℕ)+1) (N+2), bt New π w) (∑ w ∈ Finset.Ico ((v:ℕ)+1) (N+2), dl New π w) := by
  refine ⟨by rw [insL_last], ?_, ?_, (shift_sum New π v H).1, (shift_sum New π v H).2⟩
  · intro w hw
    beta_reduce
    rw [H1 w hw, dsc_ins]
    rcases lt_or_eq_of_le hw with q|q
    · refine ⟨(h1 w q).1, ?_⟩
      rintro (⟨_,h⟩|⟨h,_⟩|⟨h,_⟩)
      · exact (h1 w q).2 h
      · omega
      · omega
    · rw [q]
      refine ⟨h2, ?_⟩
      rintro (⟨h,_⟩|⟨h,_⟩|⟨h,_⟩) <;> omega
  · beta_reduce; rw [H v le_rfl]; exact h2

theorem noinv {N : ℕ} (π : Perm (N+1)) (v w : ℕ) (h1 : ∀ w < v, ¬ Dsc π w) (hw : w ≤ v) :
    ¬ ∃ i j : Fin (N+1), i<j ∧ (π j:ℕ)<π i ∧ (π i:ℕ)<w := by
  rintro ⟨i,j,a,b,c⟩; exact inv_dsc π v h1 ⟨i,j,a,b,by omega⟩

theorem HX {N : ℕ} (π : Perm (N+1)) (v : Fin (N+1+1)) (h1 : ∀ w < (v:ℕ), ¬ Dsc π w) :
    (∀ w, (w:ℕ) ≤ v → (NewX (insL π v) w ↔ NewX π w)) ∧ (∀ w, (v:ℕ) ≤ w → (NewX (insL π v) (w+1) ↔ NewX π w)) := by
  constructor
  · intro w hw
    rw [newX_le π v w hw, or_iff_left]
    rintro ⟨h,i,j,_,a,b,c,_⟩; exact noinv π v w h1 hw ⟨i,j,a,b,c⟩
  · intro w hw
    rw [newX_gt π v w hw, or_iff_left]
    exact noinv π v v h1 le_rfl

theorem HY {N : ℕ} (π : Perm (N+1)) (v : Fin (N+1+1)) (h1 : ∀ w < (v:ℕ), ¬ Dsc π w) :
    (∀ w, (w:ℕ) ≤ v → (NewY (insL π v) w ↔ NewY π w)) ∧ (∀ w, (v:ℕ) ≤ w → (NewY (insL π v) (w+1) ↔ NewY π w)) := by
  constructor
  · intro w hw
    rw [newY_le π v w hw, or_iff_left]
    exact noinv π v w h1 hw
  · intro w hw
    rw [newY_gt π v w hw, or_iff_left]
    rintro ⟨h,i,j,_,a,b,c,_⟩; exact noinv π v v h1 le_rfl ⟨i,j,a,b,c⟩

/-- sums over low sites -/
theorem low_sum (New : ∀ {n : ℕ}, Perm n → ℕ → Prop) {N : ℕ} (π : Perm (N+1)) (v l : ℕ) (hv : v ≤ l) (hl : l ≤ N)
    (h1 : ∀ w ≤ l, ¬ New π w ∧ ¬ Dsc π w) (h2 : ¬ New π (l+1)) (h3 : l+1 < N+1 → Dsc π (l+1)) :
    ∑ w ∈ Finset.Ico (v+1) (N+2), bt New π w = (∑ w ∈ Finset.Ico (l+2) (N+2), bt New π w) + 1 ∧
    ∑ w ∈ Finset.Ico (v+1) (N+2), dl New π w = (∑ w ∈ Finset.Ico (l+2) (N+2), dl New π w) + ((l:ℝ)-v) := by
  have a1 : ∀ w ∈ Finset.Ico (v+1) (l+1), bt New π w = 0 := by
    intro w hw; rw [Finset.mem_Ico] at hw
    unfold bt; rw [if_neg]; intro h; exact h.2 ⟨by omega, (h1 w (by omega)).2⟩
  have a2 : ∀ w ∈ Finset.Ico (v+1) (l+1), dl New π w = 1 := by
    intro w hw; rw [Finset.mem_Ico] at hw
    unfold dl; rw [if_pos]; exact ⟨(h1 w (by omega)).1, by omega, (h1 w (by omega)).2⟩
  have a3 : bt New π (l+1) = 1 := by
    unfold bt; rw [if_pos]; exact ⟨h2, fun h => h.2 (h3 h.1)⟩
  have a4 : dl New π (l+1) = 0 := by
    unfold dl; rw [if_neg]; exact fun h => h.2.2 (h3 h.2.1)
  constructor
  · rw [← Finset.sum_Ico_consecutive _ (show v+1 ≤ l+1 by omega) (show l+1 ≤ N+2 by omega),
      Finset.sum_eq_zero a1, Finset.sum_eq_sum_Ico_succ_bot (show l+1 < N+2 by omega), a3]; ring
  · rw [← Finset.sum_Ico_consecutive _ (show v+1 ≤ l+1 by omega) (show l+1 ≤ N+2 by omega),
      Finset.sum_congr rfl a2, Finset.sum_eq_sum_Ico_succ_bot (show l+1 < N+2 by omega), a4]
    simp [Nat.cast_sub hv]; ring

def StQX {N : ℕ} (π : Perm (N+1)) (q : ℕ) : Prop := ∃ L : ℕ, (π (Fin.last N) : ℕ) = L ∧ q+1 < L ∧
  (∀ v ≤ q, ¬ NewX π v ∧ ¬ Dsc π v) ∧ ¬ NewX π (q+1) ∧ Dsc π (q+1) ∧ ¬ NewX π L ∧ ¬ Dsc π L ∧
  ∀ w, q+1 < w → w ≠ L → NewX π w

def StQY {N : ℕ} (π : Perm (N+1)) (q : ℕ) : Prop := ∃ L : ℕ, (π (Fin.last N) : ℕ) = L ∧ q+1 < L ∧
  (∀ v ≤ q, ¬ NewY π v ∧ ¬ Dsc π v) ∧ ¬ NewY π (q+1) ∧ Dsc π (q+1) ∧ ¬ NewY π (L+1) ∧
  ∀ w, w ≤ N+1 → q+1 < w → w ≠ L+1 → NewY π w

theorem dsc_inv {N : ℕ} (π : Perm (N+1)) (q v : ℕ) (h : Dsc π q) (hv : q < v) :
    ∃ i j : Fin (N+1), i<j ∧ (π j:ℕ)<π i ∧ (π i:ℕ)<v := by
  obtain ⟨i,j,a,b,c⟩ := h; exact ⟨i,j,a,by omega,by omega⟩

/-- common facts when inserting above a descent q+1 -/
theorem hiD {N : ℕ} (π : Perm (N+1)) (v : Fin (N+1+1)) (q : ℕ) (hq : q+1 < v)
    (h1 : ∀ w ≤ q, ¬ Dsc π w) (h3 : Dsc π (q+1)) :
    (∀ w ≤ q, ¬ Dsc (insL π v) w) ∧ Dsc (insL π v) (q+1) ∧ ¬ Dsc (insL π v) v := by
  refine ⟨?_, ?_, ?_⟩
  · intro w hw; rw [dsc_ins]
    rintro (⟨_,h⟩|⟨h,_⟩|⟨h,_⟩)
    · exact h1 w hw h
    · omega
    · omega
  · rw [dsc_ins]; exact Or.inl ⟨hq, h3⟩
  · rw [dsc_ins]; rintro (⟨h,_⟩|⟨h,_⟩|⟨h,_⟩) <;> omega

theorem hiX {N : ℕ} (π : Perm (N+1)) (v : Fin (N+1+1)) (q : ℕ) (hq : q+1 < v)
    (h1 : ∀ w ≤ q, ¬ NewX π w ∧ ¬ Dsc π w) (h2 : ¬ NewX π (q+1)) (h3 : Dsc π (q+1)) (h4 : ¬ NewX π v)
    (h5 : ∀ w, q+1 < w → w < v → NewX (insL π v) w) : StQX (insL π v) q := by
  obtain ⟨d1, d2, d3⟩ := hiD π v q hq (fun w hw => (h1 w hw).2) h3
  have hle : ∀ w ≤ q+1, NewX (insL π v) w ↔ NewX π w := by
    intro w hw
    rw [newX_le π v w (by omega), or_iff_left]
    rintro ⟨h,i,j,_,a,b,c,_⟩; exact noinv π (q+1) w (fun w hw => (h1 w (by omega)).2) hw ⟨i,j,a,b,c⟩
  refine ⟨v, by rw [insL_last], hq, fun w hw => ⟨?_, d1 w hw⟩, ?_, d2, ?_, d3, ?_⟩
  · rw [hle w (by omega)]; exact (h1 w hw).1
  · rw [hle _ le_rfl]; exact h2
  · rw [newX_le π v v le_rfl]
    rintro (h|⟨h,i,j,_,_,_,_,a,b⟩)
    · exact h4 h
    · omega
  · intro w a b
    rcases lt_or_gt_of_ne b with c|c
    · exact h5 w a c
    · obtain ⟨w, rfl⟩ : ∃ u, w = u+1 := ⟨w-1, by omega⟩
      rw [newX_gt π v w (by omega)]
      exact Or.inr (dsc_inv π (q+1) v h3 hq)

theorem hiY {N : ℕ} (π : Perm (N+1)) (v : Fin (N+1+1)) (q : ℕ) (hq : q+1 < v)
    (h1 : ∀ w ≤ q, ¬ NewY π w ∧ ¬ Dsc π w) (h2 : ¬ NewY π (q+1)) (h3 : Dsc π (q+1)) (h4 : ¬ NewY π v)
    (h5 : ∀ w, (v:ℕ) < w → w ≤ N+1 → NewY (insL π v) (w+1)) : StQY (insL π v) q := by
  obtain ⟨d1, d2, d3⟩ := hiD π v q hq (fun w hw => (h1 w hw).2) h3
  have hle : ∀ w ≤ q+1, NewY (insL π v) w ↔ NewY π w := by
    intro w hw
    rw [newY_le π v w (by omega), or_iff_left]
    exact noinv π (q+1) w (fun w hw => (h1 w (by omega)).2) hw
  refine ⟨v, by rw [insL_last], hq, fun w hw => ⟨?_, d1 w hw⟩, ?_, d2, ?_, ?_⟩
  · rw [hle w (by omega)]; exact (h1 w hw).1
  · rw [hle _ le_rfl]; exact h2
  · rw [newY_gt π v v le_rfl]
    rintro (h|⟨h,i,j,_,_,_,_,a,b⟩)
    · exact h4 h
    · omega
  · intro w a b c
    by_cases e : w ≤ v
    · rw [newY_le π v w e]; exact Or.inr (dsc_inv π (q+1) w h3 b)
    · obtain ⟨w, rfl⟩ : ∃ u, w = u+1 := ⟨w-1, by omega⟩
      exact h5 w (by omega) (by omega)

/-- the inversion (l+1, l) at the end, with any other value before -/
theorem last_inv {N : ℕ} (π : Perm (N+1)) (l w : ℕ) (hl : (π (Fin.last N) : ℕ) = l) (h1 : l+1 < w) (h2 : w < N+1) :
    ∃ h i j : Fin (N+1), h<j ∧ i<j ∧ (π j:ℕ)<π i ∧ (π i:ℕ)=l+1 ∧ (π h:ℕ)=w := by
  have g : ∀ u (hu : u < N+1), u ≠ l → π.symm ⟨u,hu⟩ < Fin.last N := by
    intro u hu ne
    refine lt_of_le_of_ne (Fin.le_last _) ?_
    intro e; have := congrArg (fun z => (π z:ℕ)) e
    simp only [Equiv.apply_symm_apply] at this; omega
  exact ⟨π.symm ⟨w,h2⟩, π.symm ⟨l+1,by omega⟩, Fin.last N, g _ _ (by omega), g _ _ (by omega), by simp [hl], by simp, by simp⟩

open Classical in
noncomputable def wX (x y : ℝ) {N : ℕ} (π : Perm (N+1)) (v : ℕ) : ℝ :=
  (if v ≤ (π (Fin.last N) : ℕ) then x else 1) * (if v < N+1 ∧ ¬ Dsc π v then y else 1)
open Classical in
noncomputable def wY (x y : ℝ) {N : ℕ} (π : Perm (N+1)) (v : ℕ) : ℝ :=
  (if v ≤ (π (Fin.last N) : ℕ) then 1 else x) * (if v < N+1 ∧ ¬ Dsc π v then 1 else y)

open Classical in
noncomputable def ExtX (x y : ℝ) : ℕ → ∀ {N : ℕ}, Perm (N+1) → ℝ
  | 0, _, _ => 1
  | m+1, N, π => ∑ v : Fin (N+1+1), if NewX π v then 0 else wX x y π v * ExtX x y m (insL π v)
open Classical in
noncomputable def ExtY (x y : ℝ) : ℕ → ∀ {N : ℕ}, Perm (N+1) → ℝ
  | 0, _, _ => 1
  | m+1, N, π => ∑ v : Fin (N+1+1), if NewY π v then 0 else wY x y π v * ExtY x y m (insL π v)

noncomputable def SX (x y : ℝ) : ℕ → (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)
  | 0 => (fun _ => 1, fun _ => 0, fun _ => 1)
  | m+1 => let A := (SX x y m).1; let B := (SX x y m).2.1; let Q := (SX x y m).2.2
    (fun k => x*y*(∑ i ∈ Finset.range (k+1), A i) + x*y*(∑ i ∈ Finset.range (k+1), B i)
      + x*y*y*(∑ i ∈ Finset.range (k+1), ((k:ℝ)-i)*B i) + A (k+1),
     fun k => x*y*(∑ i ∈ Finset.range (k+1), B i) + B (k+1) + Q (k+1),
     fun k => x*y*(∑ i ∈ Finset.range k, A i) + x*y*(∑ i ∈ Finset.range k, B i)
      + x*y*y*(∑ i ∈ Finset.range k, ((k:ℝ)-i)*B i) + x * A k + x*y*B k + x*y*Q k)

noncomputable def SY (x y : ℝ) : ℕ → (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)
  | 0 => (fun _ => 1, fun _ => 0, fun _ => 1)
  | m+1 => let A := (SY x y m).1; let B := (SY x y m).2.1; let Q := (SY x y m).2.2
    (fun k => (∑ i ∈ Finset.range (k+1), A i) + y*(∑ i ∈ Finset.range (k+1), B i)
      + (∑ i ∈ Finset.range (k+1), ((k:ℝ)-i)*B i) + x*y*A (k+1),
     fun k => (∑ i ∈ Finset.range (k+1), B i) + x*y*B (k+1) + x*Q (k+1),
     fun k => (∑ i ∈ Finset.range k, A i) + (2*y-1)*(∑ i ∈ Finset.range k, B i)
      + (∑ i ∈ Finset.range k, ((k:ℝ)-i)*B i) + y * A k + y*y*B k + x*y*Q k)

theorem split3 (g : ℕ → ℝ) (N l : ℕ) (hl : l ≤ N) : ∑ v : Fin (N+1+1), g v =
    ∑ v ∈ Finset.range (l+1), g v + (g (l+1) + ∑ v ∈ Finset.Ico (l+2) (N+2), g v) := by
  rw [Fin.sum_univ_eq_sum_range g (N+1+1), ← Finset.sum_range_add_sum_Ico g (show l+1 ≤ N+1+1 by omega),
    Finset.sum_eq_sum_Ico_succ_bot (show l+1 < N+1+1 by omega)]

theorem stX (x y : ℝ) (m : ℕ) :
    (∀ N (π : Perm (N+1)) l b d, StP NewX π l b d → ExtX x y m π = (SX x y m).1 l + b*(SX x y m).2.1 l + d*(y*(SX x y m).2.1 l)) ∧
    (∀ N (π : Perm (N+1)) q, StQX π q → ExtX x y m π = (SX x y m).2.2 (q+1)) := by
  classical
  induction m with
  | zero => constructor <;> intros <;> simp [ExtX, SX]
  | succ m ih =>
    obtain ⟨ihP, ihQ⟩ := ih
    constructor
    · rintro N π l b d ⟨hl, h1, h2, hb, hd⟩
      have hlN : l ≤ N := by have := (π (Fin.last N)).2; omega
      have h3 : l+1 < N+1 → Dsc π (l+1) := by intro h; subst hl; exact dsc_last π h
      let A := (SX x y m).1
      let B := (SX x y m).2.1
      let Q := (SX x y m).2.2
      let g : ℕ → ℝ := fun v => if v ≤ l then x*y*(A v + (b+1)*B v + (d+((l:ℝ)-v))*(y*B v)) else
        if v = l+1 then A (l+1) + b*B (l+1) + d*(y*B (l+1)) else (bt NewX π v + y*dl NewX π v) * Q (l+1)
      have key : ∀ v : Fin (N+1+1), (if NewX π v then 0 else wX x y π v * ExtX x y m (insL π v)) = g v := by
        intro v
        have hvN := v.2
        rcases lt_trichotomy (v:ℕ) (l+1) with c|c|c
        · have hv : (v:ℕ) ≤ l := by omega
          have hi := HX π v (fun w hw => (h1 w (by omega)).2)
          have hs := toP NewX π v hi.1 hi.2 (fun w hw => h1 w (by omega)) (h1 v hv).1
          have hls := low_sum NewX π v l hv hlN h1 h2 h3
          rw [hls.1, hls.2, hb, hd] at hs
          simp only [g, if_pos hv]
          rw [if_neg (h1 v hv).1, ihP _ _ _ _ _ hs, wX, if_pos (by omega), if_pos ⟨by omega, (h1 v hv).2⟩]
        · have hi := HX π v (fun w hw => (h1 w (by omega)).2)
          have hs := toP NewX π v hi.1 hi.2 (fun w hw => h1 w (by omega)) (by rw [c]; exact h2)
          rw [c, hb, hd] at hs
          simp only [g]
          rw [if_neg (by rw [c]; exact h2), ihP _ _ _ _ _ hs, wX, if_neg (by omega), if_neg (by rw [c]; exact fun h => h.2 (h3 h.1)), if_neg (by omega), if_pos c]
          try ring
        · simp only [g]
          rw [if_neg (show ¬ (v:ℕ) ≤ l by omega), if_neg (show ¬ (v:ℕ) = l+1 by omega)]
          by_cases hn : NewX π v
          · simp [bt, dl, hn]
          · have hs := hiX π v l c h1 h2 (h3 (by omega)) hn (by
              intro w a a'
              rw [newX_le π v w a'.le]
              obtain ⟨h,i,j,e1,e2,e3,e4,e5⟩ := last_inv π l w hl a (by omega)
              exact Or.inr ⟨h,i,j,e1,e2,e3,by omega,by omega,by omega⟩)
            rw [if_neg hn, ihQ _ _ _ hs, wX, if_neg (by omega)]
            by_cases hh : (v:ℕ) < N+1 ∧ ¬ Dsc π v
            · simp [bt, dl, hn, hh, Q]
            · rw [if_neg hh, bt, dl, if_pos ⟨hn, hh⟩, if_neg (fun h => hh h.2)]; simp [Q]
      rw [ExtX, Finset.sum_congr rfl (fun v _ => key v), split3 g N l hlN]
      have s1 : ∑ v ∈ Finset.range (l+1), g v = x*y*(∑ i ∈ Finset.range (l+1), A i) + x*y*(b+1+d*y)*(∑ i ∈ Finset.range (l+1), B i)
         + x*y*y*(∑ i ∈ Finset.range (l+1), ((l:ℝ)-i)*B i) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro v hv; rw [Finset.mem_range] at hv
        simp only [g, if_pos (show v ≤ l by omega)]; try ring
      have s2 : ∑ v ∈ Finset.Ico (l+2) (N+2), g v = (b + y*d) * Q (l+1) := by
        rw [← hb, ← hd, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro v hv; rw [Finset.mem_Ico] at hv
        simp only [g]; rw [if_neg (by omega), if_neg (by omega)]
      have s3 : g (l+1) = A (l+1) + b*B (l+1) + d*(y*B (l+1)) := by simp [g]
      rw [s1, s2, s3]
      simp only [SX, A, B, Q]; try ring
    · rintro N π q ⟨L, hl, hq, h1, h2, h3, h4, h5, h6⟩
      have hlN : L ≤ N := by have := (π (Fin.last N)).2; omega
      let A := (SX x y m).1
      let B := (SX x y m).2.1
      let Q := (SX x y m).2.2
      let g : ℕ → ℝ := fun v => if v ≤ q then x*y*(A v + (0+1)*B v + (1+((q:ℝ)-v))*(y*B v)) else
        if v = q+1 then x*(A (q+1) + 0*B (q+1) + 1*(y*B (q+1))) else if v = L then x*y*Q (q+1) else 0
      have hb : ∑ v ∈ Finset.Ico (q+2) (N+2), bt NewX π v = 0 := by
        apply Finset.sum_eq_zero; intro v hv; rw [Finset.mem_Ico] at hv
        rw [bt, if_neg]; rintro ⟨a, a'⟩
        by_cases e : v = L
        · subst e; exact a' ⟨by omega, h5⟩
        · exact a (h6 v (by omega) e)
      have hd : ∑ v ∈ Finset.Ico (q+2) (N+2), dl NewX π v = 1 := by
        rw [Finset.sum_eq_single L]
        · rw [dl, if_pos ⟨h4, by omega, h5⟩]
        · intro v hv e; rw [Finset.mem_Ico] at hv
          rw [dl, if_neg]; exact fun a => a.1 (h6 v (by omega) e)
        · intro h; exact absurd (Finset.mem_Ico.2 ⟨by omega, by omega⟩) h
      have key : ∀ v : Fin (N+1+1), (if NewX π v then 0 else wX x y π v * ExtX x y m (insL π v)) = g v := by
        intro v
        have hvN := v.2
        rcases lt_trichotomy (v:ℕ) (q+1) with c|c|c
        · have hv : (v:ℕ) ≤ q := by omega
          have hi := HX π v (fun w hw => (h1 w (by omega)).2)
          have hs := toP NewX π v hi.1 hi.2 (fun w hw => h1 w (by omega)) (h1 v hv).1
          have hls := low_sum NewX π v q hv (by omega) h1 h2 (fun _ => h3)
          rw [hls.1, hls.2, hb, hd] at hs
          simp only [g, if_pos hv]
          rw [if_neg (h1 v hv).1, ihP _ _ _ _ _ hs, wX, if_pos (by omega), if_pos ⟨by omega, (h1 v hv).2⟩]
        · have hi := HX π v (fun w hw => (h1 w (by omega)).2)
          have hs := toP NewX π v hi.1 hi.2 (fun w hw => h1 w (by omega)) (by rw [c]; exact h2)
          rw [c, hb, hd] at hs
          simp only [g]
          rw [if_neg (by rw [c]; exact h2), ihP _ _ _ _ _ hs, wX, if_pos (by omega), if_neg (by rw [c]; exact fun h => h.2 h3), if_neg (by omega), if_pos c]
          try ring
        · simp only [g]
          rw [if_neg (show ¬ (v:ℕ) ≤ q by omega), if_neg (show ¬ (v:ℕ) = q+1 by omega)]
          by_cases e : (v:ℕ) = L
          · have hs := hiX π v q c h1 h2 h3 (by rw [e]; exact h4) (by
              intro w a a'
              rw [newX_le π v w a'.le]
              exact Or.inl (h6 w a (by omega)))
            rw [if_neg (by rw [e]; exact h4), ihQ _ _ _ hs, wX, if_pos (by omega), if_pos ⟨by omega, by rw [e]; exact h5⟩, if_pos e]
          · rw [if_pos (h6 v c e), if_neg e]
      rw [ExtX, Finset.sum_congr rfl (fun v _ => key v), split3 g N q (by omega)]
      have s1 : ∑ v ∈ Finset.range (q+1), g v = x*y*(∑ i ∈ Finset.range (q+1), A i) + x*y*(∑ i ∈ Finset.range (q+1), B i)
         + x*y*y*(∑ i ∈ Finset.range (q+1), (((q+1:ℕ):ℝ)-i)*B i) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro v hv; rw [Finset.mem_range] at hv
        simp only [g, if_pos (show v ≤ q by omega)]; push_cast; ring
      have s2 : ∑ v ∈ Finset.Ico (q+2) (N+2), g v = x*y*Q (q+1) := by
        rw [Finset.sum_eq_single L]
        · simp only [g]; rw [if_neg (by omega), if_neg (by omega), if_pos trivial]
        · intro v hv e; rw [Finset.mem_Ico] at hv
          simp only [g]; rw [if_neg (by omega), if_neg (by omega), if_neg e]
        · intro h; exact absurd (Finset.mem_Ico.2 ⟨by omega, by omega⟩) h
      have s3 : g (q+1) = x*(A (q+1) + 0*B (q+1) + 1*(y*B (q+1))) := by simp [g]
      rw [s1, s2, s3]
      simp only [SX, A, B, Q]; try ring

theorem stY (x y : ℝ) (m : ℕ) :
    (∀ N (π : Perm (N+1)) l b d, StP NewY π l b d → ExtY x y m π = (SY x y m).1 l + b*(y*(SY x y m).2.1 l) + d*(SY x y m).2.1 l) ∧
    (∀ N (π : Perm (N+1)) q, StQY π q → ExtY x y m π = (SY x y m).2.2 (q+1)) := by
  classical
  induction m with
  | zero => constructor <;> intros <;> simp [ExtY, SY]
  | succ m ih =>
    obtain ⟨ihP, ihQ⟩ := ih
    constructor
    · rintro N π l b d ⟨hl, h1, h2, hb, hd⟩
      have hlN : l ≤ N := by have := (π (Fin.last N)).2; omega
      have h3 : l+1 < N+1 → Dsc π (l+1) := by intro h; subst hl; exact dsc_last π h
      let A := (SY x y m).1
      let B := (SY x y m).2.1
      let Q := (SY x y m).2.2
      let g : ℕ → ℝ := fun v => if v ≤ l then (A v + (b+1)*(y*B v) + (d+((l:ℝ)-v))*B v) else
        if v = l+1 then x*y*(A (l+1) + b*(y*B (l+1)) + d*B (l+1)) else (x*y*bt NewY π v + x*dl NewY π v) * Q (l+1)
      have key : ∀ v : Fin (N+1+1), (if NewY π v then 0 else wY x y π v * ExtY x y m (insL π v)) = g v := by
        intro v
        have hvN := v.2
        rcases lt_trichotomy (v:ℕ) (l+1) with c|c|c
        · have hv : (v:ℕ) ≤ l := by omega
          have hi := HY π v (fun w hw => (h1 w (by omega)).2)
          have hs := toP NewY π v hi.1 hi.2 (fun w hw => h1 w (by omega)) (h1 v hv).1
          have hls := low_sum NewY π v l hv hlN h1 h2 h3
          rw [hls.1, hls.2, hb, hd] at hs
          simp only [g, if_pos hv]
          rw [if_neg (h1 v hv).1, ihP _ _ _ _ _ hs, wY, if_pos (by omega), if_pos ⟨by omega, (h1 v hv).2⟩]; try ring
        · have hi := HY π v (fun w hw => (h1 w (by omega)).2)
          have hs := toP NewY π v hi.1 hi.2 (fun w hw => h1 w (by omega)) (by rw [c]; exact h2)
          rw [c, hb, hd] at hs
          simp only [g]
          rw [if_neg (by rw [c]; exact h2), ihP _ _ _ _ _ hs, wY, if_neg (by omega), if_neg (by rw [c]; exact fun h => h.2 (h3 h.1)), if_neg (by omega), if_pos c]
          try ring
        · simp only [g]
          rw [if_neg (show ¬ (v:ℕ) ≤ l by omega), if_neg (show ¬ (v:ℕ) = l+1 by omega)]
          by_cases hn : NewY π v
          · simp [bt, dl, hn]
          · have hs := hiY π v l c h1 h2 (h3 (by omega)) hn (by
              intro w a a'
              rw [newY_gt π v w a.le]
              obtain ⟨h,i,j,e1,e2,e3,e4,e5⟩ := last_inv π l v hl c (by omega)
              exact Or.inr ⟨h,i,j,e1,e2,e3,by omega,by omega,by omega⟩)
            rw [if_neg hn, ihQ _ _ _ hs, wY, if_neg (by omega)]
            by_cases hh : (v:ℕ) < N+1 ∧ ¬ Dsc π v
            · simp [bt, dl, hn, hh, Q]
            · rw [if_neg hh, bt, dl, if_pos ⟨hn, hh⟩, if_neg (fun h => hh h.2)]; simp [Q]
      rw [ExtY, Finset.sum_congr rfl (fun v _ => key v), split3 g N l hlN]
      have s1 : ∑ v ∈ Finset.range (l+1), g v = (∑ i ∈ Finset.range (l+1), A i) + ((b+1)*y+d)*(∑ i ∈ Finset.range (l+1), B i)
         + (∑ i ∈ Finset.range (l+1), ((l:ℝ)-i)*B i) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro v hv; rw [Finset.mem_range] at hv
        simp only [g, if_pos (show v ≤ l by omega)]; try ring
      have s2 : ∑ v ∈ Finset.Ico (l+2) (N+2), g v = (x*y*b + x*d) * Q (l+1) := by
        rw [← hb, ← hd, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro v hv; rw [Finset.mem_Ico] at hv
        simp only [g]; rw [if_neg (by omega), if_neg (by omega)]
      have s3 : g (l+1) = x*y*(A (l+1) + b*(y*B (l+1)) + d*B (l+1)) := by simp [g]
      rw [s1, s2, s3]
      simp only [SY, A, B, Q]; try ring
    · rintro N π q ⟨L, hl, hq, h1, h2, h3, h4, h6⟩
      have hlN : L ≤ N := by have := (π (Fin.last N)).2; omega
      have h5 : ¬ (L+1 < N+1 ∧ ¬ Dsc π (L+1)) := by rintro ⟨a, a'⟩; subst hl; exact a' (dsc_last π a)
      let A := (SY x y m).1
      let B := (SY x y m).2.1
      let Q := (SY x y m).2.2
      let g : ℕ → ℝ := fun v => if v ≤ q then (A v + (1+1)*(y*B v) + (0+((q:ℝ)-v))*B v) else
        if v = q+1 then y*(A (q+1) + 1*(y*B (q+1)) + 0*B (q+1)) else if v = L+1 then x*y*Q (q+1) else 0
      have hb : ∑ v ∈ Finset.Ico (q+2) (N+2), bt NewY π v = 1 := by
        rw [Finset.sum_eq_single (L+1)]
        · rw [bt, if_pos ⟨h4, h5⟩]
        · intro v hv e; rw [Finset.mem_Ico] at hv
          rw [bt, if_neg]; exact fun a => a.1 (h6 v (by omega) (by omega) e)
        · intro h; exact absurd (Finset.mem_Ico.2 ⟨by omega, by omega⟩) h
      have hd : ∑ v ∈ Finset.Ico (q+2) (N+2), dl NewY π v = 0 := by
        apply Finset.sum_eq_zero; intro v hv; rw [Finset.mem_Ico] at hv
        rw [dl, if_neg]; rintro ⟨a, a'⟩
        by_cases e : v = L+1
        · subst e; exact h5 a'
        · exact a (h6 v (by omega) (by omega) e)
      have key : ∀ v : Fin (N+1+1), (if NewY π v then 0 else wY x y π v * ExtY x y m (insL π v)) = g v := by
        intro v
        have hvN := v.2
        rcases lt_trichotomy (v:ℕ) (q+1) with c|c|c
        · have hv : (v:ℕ) ≤ q := by omega
          have hi := HY π v (fun w hw => (h1 w (by omega)).2)
          have hs := toP NewY π v hi.1 hi.2 (fun w hw => h1 w (by omega)) (h1 v hv).1
          have hls := low_sum NewY π v q hv (by omega) h1 h2 (fun _ => h3)
          rw [hls.1, hls.2, hb, hd] at hs
          simp only [g, if_pos hv]
          rw [if_neg (h1 v hv).1, ihP _ _ _ _ _ hs, wY, if_pos (by omega), if_pos ⟨by omega, (h1 v hv).2⟩]; try ring
        · have hi := HY π v (fun w hw => (h1 w (by omega)).2)
          have hs := toP NewY π v hi.1 hi.2 (fun w hw => h1 w (by omega)) (by rw [c]; exact h2)
          rw [c, hb, hd] at hs
          simp only [g]
          rw [if_neg (by rw [c]; exact h2), ihP _ _ _ _ _ hs, wY, if_pos (by omega), if_neg (by rw [c]; exact fun h => h.2 h3), if_neg (by omega), if_pos c]
          try ring
        · simp only [g]
          rw [if_neg (show ¬ (v:ℕ) ≤ q by omega), if_neg (show ¬ (v:ℕ) = q+1 by omega)]
          by_cases e : (v:ℕ) = L+1
          · have hs := hiY π v q c h1 h2 h3 (by rw [e]; exact h4) (by
              intro w a a'
              rw [newY_gt π v w a.le]
              exact Or.inl (h6 w (by omega) (by omega) (by omega)))
            rw [if_neg (by rw [e]; exact h4), ihQ _ _ _ hs, wY, if_neg (by omega), if_neg (by rw [e]; exact h5), if_pos e]
          · rw [if_pos (h6 v (by omega) c e), if_neg e]
      rw [ExtY, Finset.sum_congr rfl (fun v _ => key v), split3 g N q (by omega)]
      have s1 : ∑ v ∈ Finset.range (q+1), g v = (∑ i ∈ Finset.range (q+1), A i) + (2*y-1)*(∑ i ∈ Finset.range (q+1), B i)
         + (∑ i ∈ Finset.range (q+1), (((q+1:ℕ):ℝ)-i)*B i) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro v hv; rw [Finset.mem_range] at hv
        simp only [g, if_pos (show v ≤ q by omega)]; push_cast; ring
      have s2 : ∑ v ∈ Finset.Ico (q+2) (N+2), g v = x*y*Q (q+1) := by
        rw [Finset.sum_eq_single (L+1)]
        · simp only [g]; rw [if_neg (by omega), if_neg (by omega), if_pos trivial]
        · intro v hv e; rw [Finset.mem_Ico] at hv
          simp only [g]; rw [if_neg (by omega), if_neg (by omega), if_neg e]
        · intro h; exact absurd (Finset.mem_Ico.2 ⟨by omega, by omega⟩) h
      have s3 : g (q+1) = y*(A (q+1) + 1*(y*B (q+1)) + 0*B (q+1)) := by simp [g]
      rw [s1, s2, s3]
      simp only [SY, A, B, Q]; try ring

open Classical in
noncomputable def ind (P : Prop) : ℕ := if P then 1 else 0

theorem ind_pos {P : Prop} (h : P) : ind P = 1 := by unfold ind; rw [if_pos h]
theorem ind_neg {P : Prop} (h : ¬ P) : ind P = 0 := by unfold ind; rw [if_neg h]
theorem ind_true : ind True = 1 := ind_pos trivial
theorem ind_false : ind False = 0 := ind_neg id
theorem ind_abs (a : ℕ) (r : Prop) : ind (a = a+1 ∧ r) = 0 := ind_neg (by omega)
theorem ind_congr {P Q : Prop} (h : P ↔ Q) : ind P = ind Q := by rw [propext h]

theorem sum_uniq {α : Type*} [Fintype α] (P : α → Prop) (hu : ∀ a b, P a → P b → a = b) :
    ∑ a, ind (P a) = ind (∃ a, P a) := by
  by_cases h : ∃ a, P a
  · rw [ind_pos h]
    obtain ⟨a, ha⟩ := h
    rw [Finset.sum_eq_single a, ind_pos ha]
    · intro b _ hb; rw [ind_neg]; exact fun h => hb (hu _ _ h ha)
    · simp
  · rw [ind_neg h]
    apply Finset.sum_eq_zero; intro a _; rw [ind_neg]; exact fun ha => h ⟨a, ha⟩

theorem steps_sum {n : ℕ} (π : Perm n) (r : Fin n → Fin n → Prop) :
    steps π r = ∑ a : Fin n, ∑ b : Fin n, ind ((b:ℕ) = a+1 ∧ r (π a) (π b)) := by
  classical
  unfold steps ind
  rw [Finset.card_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
  congr

theorem symm_v {n : ℕ} (π : Perm n) (v : Fin (n+1)) : (insL π v).symm v = Fin.last n := by
  rw [Equiv.symm_apply_eq, insL_last]

theorem sA_val {n : ℕ} (v : Fin (n+1)) (a : Fin n) : ((v.succAbove a : Fin (n+1)) : ℕ) = if (a:ℕ) < v then (a:ℕ) else a+1 := by
  rw [Fin.succAbove]; simp only [Fin.lt_def, Fin.val_castSucc]; split_ifs <;> simp

theorem symm_sA {n : ℕ} (π : Perm n) (v : Fin (n+1)) (a : Fin n) :
    (insL π v).symm (v.succAbove a) = (π.symm a).castSucc := by
  rw [Equiv.symm_apply_eq]; apply Fin.ext; rw [insL_cast, sA_val]; simp

theorem steps_gt {N : ℕ} (π : Perm (N+1)) (v : Fin (N+1+1)) :
    steps (insL π v) (· > ·) = steps π (· > ·) + ind ((v:ℕ) ≤ (π (Fin.last N) : ℕ)) := by
  rw [steps_sum, steps_sum, Fin.sum_univ_castSucc]
  simp_rw [Fin.sum_univ_castSucc (n := N+1)]
  rw [Finset.sum_add_distrib]
  have z : ∀ b : Fin (N+1), (ind (((b.castSucc : Fin (N+1+1)):ℕ) = (Fin.last (N+1):ℕ)+1 ∧ insL π v (Fin.last (N+1)) > insL π v b.castSucc) : ℕ) = 0 := by
    intro b; rw [ind_neg]; have := b.2; simp; omega
  simp_rw [z]
  rw [sum_uniq _ (by rintro a b ⟨h1, _⟩ ⟨h2, _⟩; ext; simp at h1 h2; omega)]
  simp only [Finset.sum_const_zero, zero_add]
  rw [ind_neg (show ¬ ((Fin.last (N+1):ℕ) = (Fin.last (N+1):ℕ)+1 ∧ _) by simp), add_zero]
  congr 1
  · apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
    apply ind_congr
    simp only [gt_iff_lt, Fin.lt_def, insL_cast, Fin.val_castSucc]
    refine and_congr_right fun _ => ?_
    split_ifs <;> omega
  · apply ind_congr
    constructor
    · rintro ⟨a, h1, h2⟩
      have : a = Fin.last N := by ext; simp at h1 ⊢; omega
      subst this
      rw [insL_last, gt_iff_lt, Fin.lt_def, insL_cast] at h2
      split_ifs at h2 <;> omega
    · intro h
      refine ⟨Fin.last N, by simp, ?_⟩
      rw [insL_last, gt_iff_lt, Fin.lt_def, insL_cast]
      split_ifs <;> omega

theorem steps_lt {N : ℕ} (π : Perm (N+1)) (v : Fin (N+1+1)) :
    steps (insL π v) (· < ·) = steps π (· < ·) + ind (¬ ((v:ℕ) ≤ (π (Fin.last N) : ℕ))) := by
  rw [steps_sum, steps_sum, Fin.sum_univ_castSucc]
  simp_rw [Fin.sum_univ_castSucc (n := N+1)]
  rw [Finset.sum_add_distrib]
  have z : ∀ b : Fin (N+1), (ind (((b.castSucc : Fin (N+1+1)):ℕ) = (Fin.last (N+1):ℕ)+1 ∧ insL π v (Fin.last (N+1)) < insL π v b.castSucc) : ℕ) = 0 := by
    intro b; rw [ind_neg]; have := b.2; simp; omega
  simp_rw [z]
  rw [sum_uniq _ (by rintro a b ⟨h1, _⟩ ⟨h2, _⟩; ext; simp at h1 h2; omega)]
  simp only [Finset.sum_const_zero, zero_add]
  rw [ind_neg (show ¬ ((Fin.last (N+1):ℕ) = (Fin.last (N+1):ℕ)+1 ∧ _) by simp), add_zero]
  congr 1
  · apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
    apply ind_congr
    simp only [Fin.lt_def, insL_cast, Fin.val_castSucc]
    refine and_congr_right fun _ => ?_
    split_ifs <;> omega
  · apply ind_congr
    constructor
    · rintro ⟨a, h1, h2⟩
      have : a = Fin.last N := by ext; simp at h1 ⊢; omega
      subst this
      rw [insL_last, Fin.lt_def, insL_cast] at h2
      split_ifs at h2 <;> omega
    · intro h
      refine ⟨Fin.last N, by simp, ?_⟩
      rw [insL_last, Fin.lt_def, insL_cast]
      split_ifs <;> omega

theorem pair_split {n : ℕ} (π : Perm n) (v : Fin (n+1)) (r : ∀ {m : ℕ}, Fin m → Fin m → Prop)
    (hr : ∀ a b : Fin n, r a.castSucc b.castSucc ↔ r a b) :
    (∑ a : Fin n, ∑ b : Fin n, ind (((v.succAbove b : Fin (n+1)):ℕ) = (v.succAbove a : Fin (n+1))+1 ∧ r (π.symm a).castSucc (π.symm b).castSucc))
     + (ind (∃ p : Fin n × Fin n, (p.1:ℕ)+1 = v ∧ (p.2:ℕ) = v ∧ r (π.symm p.1) (π.symm p.2))) = steps π.symm r := by
  rw [← sum_uniq (fun p : Fin n × Fin n => (p.1:ℕ)+1 = v ∧ (p.2:ℕ) = v ∧ r (π.symm p.1) (π.symm p.2))
    (by rintro ⟨a,b⟩ ⟨c,d⟩ ⟨h1,h2,_⟩ ⟨h3,h4,_⟩; simp only at *; ext <;> simp only <;> omega),
    Fintype.sum_prod_type, steps_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro a _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro b _
  simp only [hr, sA_val]
  by_cases h : r (π.symm a) (π.symm b)
  · simp only [h, and_true, ind]; split_ifs <;> omega
  · simp [h, ind]

theorem steps_symm_gt {n : ℕ} (π : Perm n) (v : Fin (n+1)) :
    steps (insL π v).symm (· > ·) = steps π.symm (· > ·) + ind ((v:ℕ) < n ∧ ¬ Dsc π v) := by
  rw [← pair_split π v (fun a b => a > b) (by intro a b; simp), steps_sum, Fin.sum_univ_succAbove _ v]
  simp_rw [Fin.sum_univ_succAbove _ v, symm_v, symm_sA]
  rw [Finset.sum_add_distrib]
  rw [sum_uniq (fun b : Fin n => ((v.succAbove b : Fin (n+1)):ℕ) = v+1 ∧ Fin.last n > (π.symm b).castSucc)
    (by rintro a b ⟨h1,_⟩ ⟨h2,_⟩; rw [sA_val] at h1 h2; ext; split_ifs at * <;> omega)]
  have z : ∀ a : Fin n, (ind ((v:ℕ) = (v.succAbove a : Fin (n+1))+1 ∧ (π.symm a).castSucc > Fin.last n) : ℕ) = 0 := by
    intro a; rw [ind_neg]; rintro ⟨_, h⟩; exact absurd h (not_lt.2 (Fin.le_last _))
  simp_rw [z]
  have e1 : (∃ b : Fin n, ((v.succAbove b : Fin (n+1)):ℕ) = v+1 ∧ Fin.last n > (π.symm b).castSucc) ↔ (v:ℕ) < n := by
    constructor
    · rintro ⟨b, h, _⟩; rw [sA_val] at h; have := b.2; split_ifs at h <;> omega
    · intro h; exact ⟨⟨v,h⟩, by rw [sA_val]; simp, Fin.castSucc_lt_last _⟩
  have e2 : (∃ p : Fin n × Fin n, (p.1:ℕ)+1 = v ∧ (p.2:ℕ) = v ∧ π.symm p.1 > π.symm p.2) ↔ Dsc π v := by
    constructor
    · rintro ⟨⟨a,b⟩,h1,h2,h3⟩; exact ⟨π.symm b, π.symm a, h3, by simpa using h2, by simpa using h1⟩
    · rintro ⟨i,j,h1,h2,h3⟩; exact ⟨⟨π j, π i⟩, h3, h2, by simpa using h1⟩
  have e3 : Dsc π v → (v:ℕ) < n := by rintro ⟨i,j,h1,h2,h3⟩; have := (π i).2; omega
  simp only [e1, e2, Finset.sum_const_zero]
  clear e1 e2
  have := v.2
  by_cases h1 : Dsc π v <;> by_cases h2 : (v:ℕ) < n <;> by_cases h3 : 0 < (v:ℕ) <;>
    simp only [h1, h2, h3, not_true_eq_false, not_false_eq_true, and_true, and_false, true_and, false_and, true_implies, false_implies, forall_const, ind_true, ind_false, ind_abs] at * <;> omega

theorem steps_symm_lt {n : ℕ} (hn : 0 < n) (π : Perm n) (v : Fin (n+1)) :
    steps (insL π v).symm (· < ·) = steps π.symm (· < ·) + ind (¬ ((v:ℕ) < n ∧ ¬ Dsc π v)) := by
  rw [← pair_split π v (fun a b => a < b) (by intro a b; simp), steps_sum, Fin.sum_univ_succAbove _ v]
  simp_rw [Fin.sum_univ_succAbove _ v, symm_v, symm_sA]
  rw [Finset.sum_add_distrib]
  rw [sum_uniq (fun a : Fin n => (v:ℕ) = (v.succAbove a : Fin (n+1))+1 ∧ (π.symm a).castSucc < Fin.last n)
    (by rintro a b ⟨h1,_⟩ ⟨h2,_⟩; rw [sA_val] at h1 h2; ext; split_ifs at * <;> omega)]
  have z : ∀ a : Fin n, (ind (((v.succAbove a : Fin (n+1)):ℕ) = v+1 ∧ Fin.last n < (π.symm a).castSucc) : ℕ) = 0 := by
    intro a; rw [ind_neg]; rintro ⟨_, h⟩; exact absurd h (not_lt.2 (Fin.le_last _))
  simp_rw [z]
  have e1 : (∃ a : Fin n, (v:ℕ) = (v.succAbove a : Fin (n+1))+1 ∧ (π.symm a).castSucc < Fin.last n) ↔ 0 < (v:ℕ) := by
    constructor
    · rintro ⟨b, h, _⟩; omega
    · intro h; have := v.2; exact ⟨⟨v-1,by omega⟩, by rw [sA_val, if_pos (by simp only; omega)]; simp only; omega, Fin.castSucc_lt_last _⟩
  have e2 : (∃ p : Fin n × Fin n, (p.1:ℕ)+1 = v ∧ (p.2:ℕ) = v ∧ π.symm p.1 < π.symm p.2) ↔ (0 < (v:ℕ) ∧ (v:ℕ) < n ∧ ¬ Dsc π v) := by
    constructor
    · rintro ⟨⟨a,b⟩,h1,h2,h3⟩
      refine ⟨by simp only at h1; omega, by have := b.2; simp only at h2; omega, ?_⟩
      rintro ⟨i,j,h4,h5,h6⟩
      have hb : b = π i := by ext; simp only at h2; omega
      have ha : a = π j := by ext; simp only at h1; omega
      subst hb ha
      simp at h3; exact absurd h3 (not_lt.2 h4.le)
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨⟨v-1, by omega⟩, ⟨v, h2⟩⟩, by simp only; omega, rfl, ?_⟩
      by_contra h
      rcases lt_or_eq_of_le (not_lt.1 h) with q|q
      · exact h3 ⟨_, _, q, by simp, by simp; omega⟩
      · have := congrArg Fin.val (π.symm.injective q); simp at this; omega
  have e3 : Dsc π v → 0 < (v:ℕ) := by rintro ⟨i,j,h1,h2,h3⟩; omega
  simp only [e1, e2, Finset.sum_const_zero]
  clear e1 e2
  have := v.2
  have f2 : ¬ 0 < (v:ℕ) → (v:ℕ) < n := by omega
  by_cases h1 : Dsc π v <;> by_cases h2 : (v:ℕ) < n <;> by_cases h3 : 0 < (v:ℕ) <;>
    simp only [h1, h2, h3, not_true_eq_false, not_false_eq_true, and_true, and_false, true_and, false_and, true_implies, false_implies, forall_const, ind_true, ind_false, ind_abs] at * <;> omega



theorem pow_ind (x : ℝ) (P : Prop) [Decidable P] : x ^ ind P = if P then x else 1 := by
  by_cases h : P
  · rw [ind_pos h, if_pos h, pow_one]
  · rw [ind_neg h, if_neg h, pow_zero]

theorem pow_ind' (x : ℝ) (P : Prop) [Decidable P] : x ^ ind (¬ P) = if P then 1 else x := by
  by_cases h : P
  · rw [ind_neg (not_not.2 h), if_pos h, pow_zero]
  · rw [ind_pos h, if_neg h, pow_one]

open Classical in
theorem totX (x y : ℝ) (m : ℕ) : ∀ N K : ℕ, K = N + m →
    ∑ s : Perm (K+1), (if BadX s then 0 else x^steps s (· > ·) * y^steps s.symm (· > ·)) =
    ∑ s : Perm (N+1), (if BadX s then 0 else x^steps s (· > ·) * y^steps s.symm (· > ·) * ExtX x y m s) := by
  induction m with
  | zero => rintro N K rfl; simp [ExtX]
  | succ m ih =>
    intro N K hK
    rw [ih (N+1) K (by omega), sum_insL]
    apply Finset.sum_congr rfl; intro π _
    by_cases h : BadX π
    · simp [badX_ins, h]
    · rw [if_neg h, ExtX, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro v _
      by_cases hn : NewX π v
      · simp [badX_ins, hn]
      · rw [if_neg (by rw [badX_ins]; tauto), if_neg hn, steps_gt, steps_symm_gt, pow_add, pow_add, wX, pow_ind, pow_ind]
        ring

open Classical in
theorem totY (x y : ℝ) (m : ℕ) : ∀ N K : ℕ, K = N + m →
    ∑ s : Perm (K+1), (if BadY s then 0 else x^steps s (· < ·) * y^steps s.symm (· < ·)) =
    ∑ s : Perm (N+1), (if BadY s then 0 else x^steps s (· < ·) * y^steps s.symm (· < ·) * ExtY x y m s) := by
  induction m with
  | zero => rintro N K rfl; simp [ExtY]
  | succ m ih =>
    intro N K hK
    rw [ih (N+1) K (by omega), sum_insL]
    apply Finset.sum_congr rfl; intro π _
    by_cases h : BadY π
    · simp [badY_ins, h]
    · rw [if_neg h, ExtY, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro v _
      by_cases hn : NewY π v
      · simp [badY_ins, hn]
      · rw [if_neg (by rw [badY_ins]; tauto), if_neg hn, steps_lt, steps_symm_lt (Nat.succ_pos N), pow_add, pow_add, wY, pow_ind', pow_ind']
        ring

theorem one_facts (π : Perm (0+1)) : ¬ BadX π ∧ ¬ BadY π ∧ (∀ r, steps π r = 0) ∧ StP NewX π 0 0 0 ∧ StP NewY π 0 0 0 := by
  have f : ∀ i j : Fin (0+1), ¬ i < j := by intro i j; omega
  refine ⟨?_, ?_, ?_, ⟨by omega, ?_, ?_, by simp, by simp⟩, ⟨by omega, ?_, ?_, by simp, by simp⟩⟩
  · rintro ⟨l, ⟨i,j,k,h,_⟩|⟨h,i,j,k,h1,_⟩⟩ <;> exact f _ _ ‹_›
  · rintro ⟨l, ⟨i,j,k,h,_⟩|⟨h,i,j,k,h1,_⟩⟩ <;> exact f _ _ ‹_›
  · intro r; rw [steps_sum]; apply Finset.sum_eq_zero; intro a _; apply Finset.sum_eq_zero; intro b _
    rw [ind_neg]; rintro ⟨h, _⟩; omega
  · intro v _; constructor
    · rintro (⟨i,j,k,h,_⟩|⟨h,i,j,k,h1,_⟩) <;> exact f _ _ ‹_›
    · rintro ⟨i,j,h,_⟩; exact f _ _ h
  · rintro (⟨i,j,k,h,_⟩|⟨h,i,j,k,h1,_⟩) <;> exact f _ _ ‹_›
  · intro v _; constructor
    · rintro (⟨i,j,k,h,_⟩|⟨h,i,j,k,h1,_⟩) <;> exact f _ _ ‹_›
    · rintro ⟨i,j,h,_⟩; exact f _ _ h
  · rintro (⟨i,j,k,h,_⟩|⟨h,i,j,k,h1,_⟩) <;> exact f _ _ ‹_›

theorem sysX_S (x y : ℝ) : SysX PowerSeries.X (PowerSeries.C x) (PowerSeries.C y) (fun _ => 1) 0 (fun _ => 1)
    (fun k => PowerSeries.mk fun m => (SX x y m).1 k) (fun k => PowerSeries.mk fun m => (SX x y m).2.1 k)
    (fun k => PowerSeries.mk fun m => (SX x y m).2.2 k) := by
  have h0 : ∀ f : PowerSeries ℝ, PowerSeries.constantCoeff (PowerSeries.X * f) = 0 := by intro f; rw [map_mul]; simp
  have hc : ∀ k i : ℕ, ((k:PowerSeries ℝ) - (i:PowerSeries ℝ)) = PowerSeries.C ((k:ℝ)-i) := by intro k i; simp
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩ <;> ext m <;> cases m <;>
    simp [SX, h0, hc, PowerSeries.coeff_succ_X_mul, ← map_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_one, map_sum, -map_sub]

theorem sysY_S (x y : ℝ) : SysY PowerSeries.X (PowerSeries.C x) (PowerSeries.C y) (fun _ => 1) 0 (fun _ => 1)
    (fun k => PowerSeries.mk fun m => (SY x y m).1 k) (fun k => PowerSeries.mk fun m => (SY x y m).2.1 k)
    (fun k => PowerSeries.mk fun m => (SY x y m).2.2 k) := by
  have h0 : ∀ f : PowerSeries ℝ, PowerSeries.constantCoeff (PowerSeries.X * f) = 0 := by intro f; rw [map_mul]; simp
  have hc : ∀ k i : ℕ, ((k:PowerSeries ℝ) - (i:PowerSeries ℝ)) = PowerSeries.C ((k:ℝ)-i) := by intro k i; simp
  have h2 : (2 * PowerSeries.C y - 1 : PowerSeries ℝ) = PowerSeries.C (2*y-1) := by
    rw [map_sub, map_mul, map_one, map_ofNat]
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩ <;> ext m <;> cases m <;>
    simp [SY, h0, hc, h2, PowerSeries.coeff_succ_X_mul, ← map_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_one, map_sum, -map_sub]

theorem poly_ext {α : Type*} [Fintype α] (f g : α → ℝ) (a b : α → ℕ)
    (h : ∀ t : ℝ, 1 < t → ∑ s, f s * t^a s = ∑ s, g s * t^b s) (d : ℕ) :
    ∑ s, (if a s = d then f s else 0) = ∑ s, (if b s = d then g s else 0) := by
  have e : (∑ s, Polynomial.C (f s) * Polynomial.X^a s : Polynomial ℝ) = ∑ s, Polynomial.C (g s) * Polynomial.X^b s := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.Ioi_infinite (1:ℝ)).mono ?_
    intro t ht
    simpa [Polynomial.eval_finset_sum] using h t ht
  have := congrArg (fun p => Polynomial.coeff p d) e
  simpa [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, eq_comm] using this

open Classical in
theorem gf_eq (n : ℕ) (c y : ℝ) (hc : 1 < c) (hy : y ≠ 0) :
    ∑ s : Perm (n+1), (if BadX s then 0 else (c^2)^steps s (· > ·) * y^steps s.symm (· > ·)) =
    ∑ s : Perm (n+1), (if BadY s then 0 else (c^2)^steps s (· < ·) * y^steps s.symm (· < ·)) := by
  rw [totX _ _ n 0 n (by omega), totY _ _ n 0 n (by omega)]
  apply Finset.sum_congr rfl; intro π _
  obtain ⟨h1, h2, h3, h4, h5⟩ := one_facts π
  have h3' := (one_facts π.symm).2.2.1
  rw [if_neg h1, if_neg h2, h3, h3, h3', h3', (stX _ _ n).1 _ _ _ _ _ h4, (stY _ _ n).1 _ _ _ _ _ h5]
  have := alg_main c y hc hy _ _ _ _ _ _ (sysX_S (c^2) y) (sysY_S (c^2) y)
  have := congrArg (PowerSeries.coeff n) this
  simp only [PowerSeries.coeff_mk] at this
  rw [this]; ring

end Prove2MeJointEulerian.Proof_joint_equidistribution

open Prove2MeJointEulerian.Proof_joint_equidistribution

theorem Prove2MeJointEulerian.joint_equidistribution (n d e : ℕ) :
    countX n d e = countY n d e := by
  classical
  cases n with
  | zero =>
    have hs : ∀ (π : Perm 0) r, steps π r = 0 := by
      intro π r; unfold steps; simp
    have hx : ∀ π : Perm 0, AvoidsX π := by
      intro π; rw [avoidsX_iff]; rintro ⟨l, _⟩; exact l.elim0
    have hy : ∀ π : Perm 0, AvoidsY π := by
      intro π; rw [avoidsY_iff]; rintro ⟨l, _⟩; exact l.elim0
    unfold countX countY
    simp only [hs, hx, hy]
  | succ n =>
    have k1 : ∀ y : ℝ, 1 < y → _ := fun y hy => poly_ext
      (fun s : Perm (n+1) => if BadX s then 0 else y^steps s.symm (· > ·))
      (fun s : Perm (n+1) => if BadY s then 0 else y^steps s.symm (· < ·))
      (fun s => steps s (· > ·)) (fun s => steps s (· < ·)) (by
        intro t ht
        have h := gf_eq n (Real.sqrt t) y (Real.lt_sqrt_of_sq_lt (by simpa using ht)) (by linarith)
        rw [Real.sq_sqrt (by linarith)] at h
        convert h using 2 <;> split_ifs <;> ring) d
    have k2 := poly_ext
      (fun s : Perm (n+1) => if ¬ BadX s ∧ steps s (· > ·) = d then (1:ℝ) else 0)
      (fun s : Perm (n+1) => if ¬ BadY s ∧ steps s (· < ·) = d then (1:ℝ) else 0)
      (fun s => steps s.symm (· > ·)) (fun s => steps s.symm (· < ·)) (by
        intro t ht
        have h := k1 t ht
        convert h using 2
        · rename_i s _; by_cases h1 : BadX s <;> by_cases h2 : steps s (· > ·) = d <;> simp [h1, h2]
        · rename_i s _; by_cases h1 : BadY s <;> by_cases h2 : steps s (· < ·) = d <;> simp [h1, h2]) e
    have cx : (countX (n+1) d e : ℝ) = ∑ s : Perm (n+1), (if steps s.symm (· > ·) = e then (if ¬ BadX s ∧ steps s (· > ·) = d then (1:ℝ) else 0) else 0) := by
      unfold countX
      rw [Finset.card_filter]; push_cast
      apply Finset.sum_congr rfl; intro s _
      rw [avoidsX_iff]
      by_cases h1 : BadX s <;> by_cases h2 : steps s (· > ·) = d <;> by_cases h3 : steps s.symm (· > ·) = e <;> simp [h1, h2, h3]
    have cy : (countY (n+1) d e : ℝ) = ∑ s : Perm (n+1), (if steps s.symm (· < ·) = e then (if ¬ BadY s ∧ steps s (· < ·) = d then (1:ℝ) else 0) else 0) := by
      unfold countY
      rw [Finset.card_filter]; push_cast
      apply Finset.sum_congr rfl; intro s _
      rw [avoidsY_iff]
      by_cases h1 : BadY s <;> by_cases h2 : steps s (· < ·) = d <;> by_cases h3 : steps s.symm (· < ·) = e <;> simp [h1, h2, h3]
    have : (countX (n+1) d e : ℝ) = countY (n+1) d e := by rw [cx, cy]; exact k2
    exact_mod_cast this
