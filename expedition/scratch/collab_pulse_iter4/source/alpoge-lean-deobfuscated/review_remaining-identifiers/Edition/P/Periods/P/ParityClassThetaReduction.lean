/- Reading edition
Shows that proportional algebraic coordinates preserve p-adic maxima and reformulates
parity bounds to establish the theta reduction criterion.
-/

import P.Periods.I.InertiaCriterionForPrimeToPTorsion
import P.Periods.T.ThetaCertificateSearchCriteria
import P.AdditionalResults.A.AbelianModelPeriodPresentation

namespace PeriodLatticeRealization

open AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 Matrix diagonalEqualizer diagonalEqualizer.stepFiber

theorem dominant_of_proportional {I : Type} {p : ℕ} [Fact p.Prime] (ι : AlgNumbers →+* PadicAlgCl p) {e : AlgNumbers →+* ℂ} {c c' : ℂ}
    {y y' : I → AlgNumbers} (z : c ≠ 0) (h : ∀ a, c * e (y a) = c' * e (y' a)) {b} (k : y b ≠ 0 ∧ ∀ a, ‖ι (y a)‖ ≤ ‖ι (y b)‖) :
    y' b ≠ 0 ∧ ∀ a, ‖ι (y' a)‖ ≤ ‖ι (y' b)‖ := by
  refine ⟨fun o => k.1 (by simpa [o, z] using h b), fun a => ?_⟩
  have : y b * y' a = y a * y' b := e.injective (mul_left_cancel₀ z (by
    rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, h, h]
    ring))
  refine le_of_mul_le_mul_left ?_ (norm_pos_iff.2 ((map_ne_zero ι).2 k.1))
  rw [← norm_mul, ← map_mul, this, map_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (k.2 a) (norm_nonneg _)

theorem iff_dominant_above {n g : ℕ} {y : LayeredIndex (Fin g) 8 → AlgNumbers} : HasParityClassPadicBounds n y ↔ ∀ (p : ℕ) [Fact p.Prime]
    (ι : AlgNumbers →+* PadicAlgCl p), n < p → ∀ b : LayeredIndex (Fin g) 8, ∃ b', (∃ l, 4 • (point2 b' - point2 b) = localShiftPoint l) ∧ y b' ≠ 0 ∧
      ∀ a, ‖ι (y a)‖ ≤ ‖ι (y b')‖ := by
  have one (u v : ℕ) (t : ℤ) : (u : ℤ) = v + 2 • t ↔ 4 • ((u : ℝ) / (8 : ℕ) - v / (8 : ℕ)) = t := by
    rw [← Int.cast_inj (α := ℝ)]
    simp only [nsmul_eq_mul]
    push_cast
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have controlled_approx_of_same_point (b b' : LayeredIndex (Fin g) 8) (t) : PiIExponential.up b' = PiIExponential.up b + 2 • t ↔ 4 • (point2 b' - point2 b) = localShiftPoint t := by
    simp only [Prod.ext_iff, funext_iff]
    exact and_congr (forall_congr' fun i => one _ _ _) (forall_congr' fun i => one _ _ _)
  refine ⟨fun h p _ ι lt b => ?_, fun h a b p _ ι lt => ?_⟩
  · obtain ⟨a, ha⟩ := Finite.exists_max fun a => ‖ι (y a)‖
    obtain ⟨_, ⟨c, ⟨t, q⟩, rfl⟩, z, le⟩ := h a b p ι lt
    exact ⟨c, ⟨t, (controlled_approx_of_same_point b c t).1 q⟩, z, fun a' => (ha a').trans le⟩
  · obtain ⟨c, ⟨t, q⟩, z, le⟩ := h p ι lt b
    exact ⟨_, ⟨c, ⟨t, (controlled_approx_of_same_point b c t).2 q⟩, rfl⟩, z, le a⟩

theorem theta_reduction_criterion : ThetaReductionCriterion := by
  rintro K _ A e g F Ω k n y n₂ k₀ ⟨s, N, N₀, low, up⟩ ⟨κ, hKappa, hy⟩
  rw [iff_dominant_above]
  obtain ⟨ε, hε⟩ := diagonalEqualizer.K.exists_rational_exponential_lift e
  obtain ⟨P, hP⟩ := s.exists_differential_equiv_rat
  let j : V (Fin g) →+ KernelTestBounds (model5 A) e := (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N *ᵥ remaining_condition Ω a) := by rw [← hP]; rfl
  obtain ⟨M, _, X, π, b, rfl, -⟩ := exists_ab_presentation_eq_period (A := model5 A) (j := j) ⟨F.dim_eq, s, ⟨fun a z => by
      obtain ⟨l, q⟩ := low _ ((hj a).symm.trans z)
      exact mem_lattice_iff_eq_integral_shift.2 ⟨_, P.injective (by rw [hP]; exact q.symm.trans (period_map_int_eq_fromCols_mulVec _ l).symm)⟩, k, k₀, fun l hl => by
      obtain ⟨a, rfl⟩ := mem_lattice_iff_eq_integral_shift.1 hl
      rw [map_nsmul, hj]
      exact (F.exp.map_nsmul _ _).symm.trans (up _ ⟨Sum.elim a.1 a.2, (period_map_int_eq_fromCols_mulVec _ _).symm⟩)⟩,
    _, F.parameter, F.exp, N, ⟨F.uniformization2.1, F.uniformization2.2, F.uniformization2.3, F.uniformization2.4⟩, N₀, hj⟩ hε
  have point (c : LayeredIndex (Fin g) 8) : withTensor (hpq2 c) = point2 c := by ext <;> simp [point2, withTensor, hpq2]
  have value (c) : κ * e (y c) = X.c * e (X.θ (hpq2 c)) := (congrFun hy c).symm.trans (point c ▸ X.hFinMod.exceptionRateNNReal (hpq2 c) :)
  have c₀ : X.c ≠ 0 := (exists_nonzero_half_translate X.hFinMod 0).elim fun _ => left_ne_zero_of_mul
  have controlled_approx_of_same_point (c c' : LayeredIndex (Fin g) 8) : 4 • (hpq2 c' - hpq2 c) ∈ Torsion5.intLattice _ ↔ ∃ l, 4 • (point2 c' - point2 c) = localShiftPoint l := by
    rw [RationalLattice.mem_lattice_iff_eq_shift_point, show withTensor (4 • (hpq2 c' - hpq2 c)) = 4 • (point2 c' - point2 c) by ext <;> simp [point2, withTensor, hpq2]]
  refine ⟨fun h => ?_, fun h => ⟨F.dim_eq.le, fun w E lt γ ⟨E', f⟩ m R o => ?_⟩⟩
  · have key (p : ℕ) [Fact p.Prime] (ι : AlgNumbers →+* PadicAlgCl p) (lt : n < p) :=
      (fixes_torsion_iff (ι := ι) b (by omega) (by decide) dvd_rfl).1 fun γ f m R o =>
        let E : CoordinateRankEmbedding (ArithmeticAuxiliaries.embeddingPrime (ι.comp (algebraMap K AlgNumbers))) := ⟨p, ι, fun _ => Iff.rfl⟩
        h.2 _ ⟨p, ι, E.above⟩ lt γ ⟨⟨p, ι, E.above⟩, f⟩ m R fun d => o (Int.natCast_dvd_natCast.1 ((E.place_divides_iff_prime_dvd _).1 d))
    exact ⟨fun p _ ι lt c => ((key p ι lt).2 c).imp fun c' q => ⟨(controlled_approx_of_same_point c c').1 q.1, dominant_of_proportional ι c₀
      (fun a => (value a).symm) q.2⟩, fun w E γ R lt f => (key E.p E.e lt).1 γ f R⟩
  let D : CoordinateRankEmbedding w := ⟨E'.p, E'.e, E'.above⟩
  have eq : E'.p = E.p := (Nat.prime_dvd_prime_iff_eq E'.prime.out E.prime.out).1 (Int.natCast_dvd_natCast.1
    ((D.place_divides_iff_prime_dvd _).1 ((CoordinateRankEmbedding.place_divides_iff_prime_dvd ⟨E.p, E.e, E.above⟩ _).2 dvd_rfl)))
  replace lt : n < E'.p := lt.trans_eq eq.symm
  exact (fixes_torsion_iff (ι := E'.e) b (by omega) (by decide) dvd_rfl).2 ⟨fun γ f R => h.2 w E' γ R lt f, fun c =>
    (h.1 _ E'.e lt c).imp fun c' q => ⟨(controlled_approx_of_same_point c c').2 q.1, dominant_of_proportional _ hKappa value q.2⟩⟩ γ f m R
      fun d => o ((D.place_divides_iff_prime_dvd _).2 (Int.natCast_dvd_natCast.2 d))

end PeriodLatticeRealization
