import PCurvature.ZeroEstimate.DifferentialEquation.Main
import PCurvature.ZeroEstimate.Generic.GenericPoint
import PCurvature.ZeroEstimate.Heights.Main

namespace PCurvatureTheory.Zero
open Polynomial Filter Module IsLocalRing
open scoped PowerSeries
variable (ι : Type) [Fintype ι] [DecidableEq ι]

theorem Generic.jetRank_map_le {κ R K : Type} [Field κ] [CommRing R] [CommRing K] [Algebra κ R] [Algebra κ K] (φ : R →ₐ[κ] K) (n u : ℕ)
    (Z : Matrix ι ι R⟦X⟧) : jetRank κ n u (Z.map (PowerSeries.map φ.toRingHom)) ≤ jetRank κ n u Z := by
  let v (β : Fin n → Fin u) (a b : Fin n → ι) := ∏ i, PowerSeries.coeff (β i) (Z (a i) (b i))
  have := Module.Finite.span_of_finite κ (Set.finite_range v)
  have := Submodule.finrank_map_le ((φ.toLinearMap.compLeft _).compLeft _) (.span κ (Set.range v))
  rw [Submodule.map_span, ← Set.range_comp] at this
  refine (congrArg (fun v => (Set.range v).finrank κ) ?_).trans_le this
  ext; simp [v]

open Generic in
theorem formal_estimate (C : ℕ) {n : ℕ} (hn : 0 < n) :
    ∃ c > (0 : ℝ), ∀ᶠ u : ℕ in atTop,
      ∀ (κ R : Type) [Field κ] [CharZero κ] [CommRing R] [Algebra κ R] (V : Frame κ R ι C) (e : ℕ) (π : MvPowerSeries (Fin e) κ →ₐ[κ] R),
        Function.Surjective π → (∀ f, V.point (π f) = f.constantCoeff) → (∀ f, π f = 0 → ∀ i, f.coeff (.single i 1) = 0) →
        (∀ i, V.Solves i ⊥ ∧ (∃ W, V.Good i W) ∧ V.Thick (2 * n - 1) i) → c * u ^ n ≤ jetRank κ n u V.Z := by
  obtain ⟨c, hc, fill⟩ := exists_equation ι C hn
  refine ⟨c, hc, fill.mono fun u fill κ R _ _ _ _ V e π onto h0 h1 h => le_of_not_gt fun small => ?_⟩
  obtain ⟨_, K, _, _, φ, D, ind⟩ := exists_generic (by omega : 0 < 2 * n - 1) onto h0 h1 (h 1).1 (fun i => (h i).2.1) fun i => (h i).2.2
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap κ K).injective
  choose A deg sol using fun i => solves_bot (h i).1
  replace sol (i) := solves_map φ.toRingHom (sol i)
  rw [show (V.q.map (algebraMap κ R)).map φ.toRingHom = V.q.map (algebraMap κ K) by ext; simp] at sol
  have hΔ : V.Δ.map φ.toRingHom ≠ 0 := fun e => by simpa [V.Δ_zero] using congr(coeff $e 0)
  obtain ⟨S, G, hq, hG, hZ⟩ := exists_frame (Z := V.Z.map (PowerSeries.map φ.toRingHom)) (q := V.q.map (algebraMap κ K)) (by simp [V.q_zero]) hΔ
    ((congrArg φ.toRingHom.mapMatrix V.Z_zero).trans (map_one _)) fun i => ⟨_, sol i⟩
  have eq : Equation V.q S.A G n := by
    refine fill κ K V.q S G _ hq hG hΔ (fun i => ⟨(A i).map (map φ.toRingHom), fun a b => natDegree_map_le.trans (deg i a b), ?_⟩) ?_
    · have := sol i
      rw [hZ, ← hq, theta_fund, ← Matrix.smul_mul, ← mul_assoc, ← up_smul, ← map_mul] at this
      exact Matrix.map_injective (Polynomial.coe_injective K) (S.isUnit_fund.mul_right_cancel this)
    · exact (Nat.cast_le.2 (hZ ▸ jetRank_map_le ι φ n u V.Z :)).trans_lt small
  obtain ⟨a, upper⟩ := eq.wronskians_le fun e => by
    simpa [e] using ((constantCoeff (R := K)).map_det G).trans (congrArg Matrix.det hG :)
  rw [hZ] at ind
  obtain ⟨b, lower⟩ := le_wronskians S D (by simp [hq]) <| by
    have := Indep.of_mul (D := fun i => (D i : K →+ K)) ind fun i x y => by simp [mul_comm y]
    rw [Indep] at this
    convert this using 2 with x
    ext
    cases x.1 <;> simp
  suffices 2 * n - 1 ≤ 2 * (n - 1) by omega
  refine le_of_growth (C := a * ((2 * n - 1) * b + 1) ^ (n - 1)) fun N hN => ?_
  grw [lower, hq, upper, pow_mul, mul_assoc a, ← mul_pow]
  gcongr
  nlinarith

end PCurvatureTheory.Zero
