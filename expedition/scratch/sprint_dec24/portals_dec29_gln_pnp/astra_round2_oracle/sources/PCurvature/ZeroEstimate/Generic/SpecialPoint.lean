import PCurvature.Basic.GaugeTransformation
import PCurvature.ZeroEstimate.Generic.ApparentSingularities
import PCurvature.ZeroEstimate.Jets.Main

namespace PCurvatureTheory.Zero.Generic
open Polynomial Filter
open scoped PowerSeries

variable {κ R ι τ : Type} [Field κ] [CommRing R] [Algebra κ R] [Fintype ι] [DecidableEq ι] [Fintype τ] {C : ℕ} {V : Frame κ R ι C}

theorem solves_bot {i : ℕ} (h : V.Solves i ⊥) : ∃ A : Matrix ι ι R[X], (∀ a b, (A a b).natDegree ≤ C * (i + 1)) ∧
    (V.Δ : R⟦X⟧) • V.Z.map (theta (V.q.map (algebraMap κ R)))^[i] = up A * V.Z :=
  h.imp fun _ h => ⟨fun a b => (h a b).1, Matrix.ext fun a b => sub_eq_zero.1 (h a b).2⟩

theorem eventually_le (f : Matrix ι ι κ[X]) : ∀ᶠ D in atTop, ∀ a b, (f a b).natDegree ≤ D := by
  simp only [eventually_all, eventually_ge_atTop, implies_true]

variable [CharZero κ]
attribute [local instance high] Semiring.toNatAlgebra Ring.toIntAlgebra

theorem exists_trivial {S : Sys κ ι} {B f : Matrix ι ι κ[X]} {g : κ[X]} {Y : Matrix ι ι κ⟦X⟧} (hg : g ≠ 0)
    (h : g ^ 2 • B = S.q • (g • f.map derivative - derivative g • f) + g • (f * S.A - S.A * f))
    (hY : (S.q : κ⟦X⟧) • Y.map (PowerSeries.derivative (R := κ)) = up S.A * Y + up B * S.fund) :
    ∃ c : Matrix ι ι κ, (g : κ⟦X⟧) • (Y - S.fund * c.map (PowerSeries.C (R := κ))) = up f * S.fund := by
  obtain ⟨M, hM⟩ : S.fund ∣ (g : κ⟦X⟧) • Y - up f * S.fund := S.isUnit_fund.dvd
  have hS : _ = up S.A * _ := S.solves_fund
  have : (g : κ⟦X⟧) • M.map (PowerSeries.derivative (R := κ)) = PowerSeries.derivative (g : κ⟦X⟧) • M := by
    refine S.isUnit_fund.mul_left_cancel (S.isUnit_coe_q.smul_left_cancel.1 ?_)
    have h1 := congr(Matrix.map $hM (PowerSeries.derivative (R := κ)))
    rw [Matrix.map_sub _ (map_sub _), Fund.deriv_mul, Fund.deriv_mul, Fund.deriv_smul] at h1
    have h2 := congrArg (up · * S.fund) h
    have h3 := congr(up f * $hS)
    have h4 := congrArg (· * M) hS
    have h5 := congr(up S.A * $hM)
    simp only [up_smul, map_add, map_sub, map_mul, up_derivative, add_mul, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, mul_assoc,
      coe_pow, ← PowerSeries.derivative_coe] at h2 h3 h4 h5 ⊢
    linear_combination (norm := module) (g : κ⟦X⟧) ^ 2 • hY + h2 + (g : κ⟦X⟧) • (h5 - h3 - h4 - (S.q : κ⟦X⟧) • h1) +
      (S.q * PowerSeries.derivative (g : κ⟦X⟧) : κ⟦X⟧) • hM
  choose c hc using fun a b => Tameness.exists_const (a := (g : κ⟦X⟧)) (b := M a b) (by simpa) congr($this a b)
  have : M = (g : κ⟦X⟧) • (Matrix.of c).map (PowerSeries.C (R := κ)) := Matrix.ext hc
  exact ⟨.of c, by rw [smul_sub, ← Matrix.mul_smul, ← this, ← hM, sub_sub_cancel]⟩

theorem special (sol : V.Solves 1 ⊥) (good : ∀ D, ∃ W, V.Good D W) {t : τ → R →ₗ[κ] κ} (li : LinearIndependent κ t)
    (ht : ∀ i x y, t i (x * y) = V.point x * t i y + t i x * V.point y) : Indep V.Z V.point (t ·) := by
  choose W good using good
  obtain ⟨A, -, hA⟩ := solves_bot sol
  let z : R →+* κ := V.point
  let Δ := V.Δ.map z
  let Y (i) := V.Z.map (termwise (t i))
  have hq : (V.q.map (algebraMap κ R)).map z = V.q := by ext; simp [z]
  have h0 := solves_map z hA
  rw [hq] at h0
  let S : Sys κ ι := ⟨Δ ^ 2 * V.q, Δ • A.map (map z), by simp [Δ, sq, V.q_zero, V.Δ_zero]⟩
  have th (U : Matrix ι ι κ⟦X⟧) : U.map (theta V.q)^[1] = (V.q : κ⟦X⟧) • U.map (PowerSeries.derivative (R := κ)) := rfl
  rw [th] at h0
  have hZ : V.Z.map (PowerSeries.map z) = S.fund := by
    refine Sys.Solves.eq_fund (?_ : _ = up S.A * _) ((congrArg z.mapMatrix V.Z_zero).trans (map_one _))
    simp only [S, up_smul, Matrix.smul_mul, ← h0, coe_mul, coe_pow, Δ]
    module
  have hZ' : V.Z.map (termwise V.point) = S.fund := by rw [← hZ, ← termwise_map]; rfl
  have deform (i) : ∃ B, (S.q : κ⟦X⟧) • (Y i).map (PowerSeries.derivative (R := κ)) = up S.A * Y i + up B * S.fund := by
    let s : R →+ κ := (t i).toAddMonoidHom
    have hs : ∀ x y, s (x * y) = z x * s y + s x * z y := ht i
    obtain ⟨B, hB⟩ := termwise_up_mul hs A V.Z
    obtain ⟨δ, hδ⟩ := termwise_coe s V.Δ
    have e (y) : termwise s (theta (V.q.map (algebraMap κ R)) y) = theta V.q (termwise s y) := by
      ext
      simp only [theta, coeff_termwise, PowerSeries.coeff_mul, PowerSeries.coeff_derivative, coeff_coe, coeff_map, map_sum,
        ← Nat.cast_succ, ← nsmul_eq_mul', ← Algebra.smul_def, s, LinearMap.toAddMonoidHom_coe, map_smul, map_nsmul, smul_eq_mul]
    have h1 : (up A * V.Z).map (termwise s) = (Δ : κ⟦X⟧) • (Y i).map (theta V.q)^[1] + (δ : κ⟦X⟧) • S.fund.map (theta V.q)^[1] := by
      rw [← hA, ← hZ]
      refine Matrix.ext fun a b => (termwise_mul hs _ (theta _ _)).trans ?_
      rw [hδ, e, theta_map, hq, ← polynomial_map_coe]; rfl
    rw [h1, th, th, hZ] at hB
    rw [hZ] at h0
    change _ = _ * Y i + _ at hB
    refine ⟨Δ • B - δ • A.map (map z), ?_⟩
    simp only [S, map_sub, sub_mul, up_smul, Matrix.smul_mul, coe_mul, coe_pow]
    linear_combination (norm := module) (Δ : κ⟦X⟧) • hB - (δ : κ⟦X⟧) • h0
  choose B hB using deform
  have irred : S.Irred := fun h e => by
    obtain ⟨D, hD⟩ := (eventually_le h).exists
    exact (good D).1 h hD (by rw [hZ', e]; simp)
  have eff : Effective S B := fun c f g hg e => by
    obtain ⟨m, hm⟩ := exists_trivial (Y := ∑ i, c i • Y i) hg e <| by
      have h1 : (∑ i, c i • Y i).map (PowerSeries.derivative (R := κ)) = ∑ i, c i • (Y i).map (PowerSeries.derivative (R := κ)) := by
        ext : 1; simp [Matrix.sum_apply]
      have h2 (i) : up (c i • B i) = c i • up (B i) := by ext; simp
      simp only [h1, map_sum, h2, Finset.smul_sum, Finset.mul_sum, Finset.sum_mul, smul_comm (S.q : κ⟦X⟧), hB, smul_add,
        Finset.sum_add_distrib, Matrix.smul_mul, Matrix.mul_smul]
    obtain ⟨D, hD, hf⟩ := ((eventually_ge_atTop g.natDegree).and (eventually_le f)).exists
    refine funext (Fintype.linearIndependent_iff.1 li c (by_contra fun ne => hg ((good D).2 _ ne (fun x y => ?_) g f m hD hf fun a b => ?_)))
    · simp [ht, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_left_comm]
    · have : V.Z.map (termwise ⇑(∑ i, c i • t i)) = ∑ i, c i • Y i := by ext; simp [Matrix.sum_apply, Y]
      rw [this, hZ']
      exact (dvd_zero _).trans (sub_eq_zero.2 congr($hm a b)).symm.dvd
  convert eff.independent irred hB using 0
  rw [← hZ', Indep]
  congr! 2 with x
  cases x.1 <;> rfl

end PCurvatureTheory.Zero.Generic
