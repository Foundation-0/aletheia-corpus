/- Reading edition
Characterizes good reduction away from two by maximal p-adic theta coordinates in
prescribed classes and trivial inertia action on four-torsion.
-/

import P.Periods.P.ParityClassThetaReduction

namespace PeriodLatticeRealization

open AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 Matrix diagonalEqualizer diagonalEqualizer.stepFiber

def HasDominantRepresentative {p g : ℕ} [Fact p.Prime] (ι : AlgNumbers →+* PadicAlgCl p) (y : LayeredIndex (Fin g) 8 → AlgNumbers) : Prop :=
  ∀ a b : LayeredIndex (Fin g) 8, ∃ b' t, PiIExponential.up b' = PiIExponential.up b + 2 • t ∧ y b' ≠ 0 ∧ ‖ι (y a)‖ ≤ ‖ι (y b')‖

theorem dominant_iff_exists_shift {p g : ℕ} [Fact p.Prime] {ι : AlgNumbers →+* PadicAlgCl p} {y : LayeredIndex (Fin g) 8 → AlgNumbers} : HasDominantRepresentative ι y ↔
    ∀ b : LayeredIndex (Fin g) 8, ∃ b', (∃ l, 4 • (point2 b' - point2 b) = localShiftPoint l) ∧ y b' ≠ 0 ∧ ∀ a, ‖ι (y a)‖ ≤ ‖ι (y b')‖ := by
  have one (u v : ℕ) (t : ℤ) : (u : ℤ) = v + 2 • t ↔ 4 • ((u : ℝ) / (8 : ℕ) - v / (8 : ℕ)) = t := by
    rw [← Int.cast_inj (α := ℝ)]
    simp only [nsmul_eq_mul]
    push_cast
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have controlled_approx_of_same_point (b b' : LayeredIndex (Fin g) 8) (t) : PiIExponential.up b' = PiIExponential.up b + 2 • t ↔ 4 • (point2 b' - point2 b) = localShiftPoint t := by
    simp only [Prod.ext_iff, funext_iff]
    exact and_congr (forall_congr' fun i => one _ _ _) (forall_congr' fun i => one _ _ _)
  refine ⟨fun h b => ?_, fun h a b => ?_⟩
  · obtain ⟨a, ha⟩ := Finite.exists_max fun a => ‖ι (y a)‖
    obtain ⟨c, t, q, z, le⟩ := h a b
    exact ⟨c, ⟨t, (controlled_approx_of_same_point b c t).1 q⟩, z, fun a' => (ha a').trans le⟩
  · obtain ⟨c, ⟨t, q⟩, z, le⟩ := h b
    exact ⟨c, t, (controlled_approx_of_same_point b c t).2 q, z, le a⟩

theorem UniformizationData.good_reduction_iff_enumeration {K : ComplexSubfield} [NumberField K] {A : AbelianVarietyGalois.AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {g k : ℕ}
    (F : UniformizationData A e g) {Ω} {y : LayeredIndex (Fin g) 8 → AlgNumbers} (k₀ : k ≠ 0) (cover : IsPeriodLatticeCommensurable F.exp.ker Ω k)
    (rep : LatticeDescription e y (thetaNullValue 8 Ω)) {w : AbelianVarietyGalois.FinitePlace6 K} (odd : ¬ AbelianVarietyGalois.placeDividesInt w 2) :
    AbelianVarietyGalois.GoodReduction3 A w ↔ ∀ E : AbelianVarietyGalois.CoordinateRankEmbedding w, HasDominantRepresentative E.e y ∧ ∀ s : AbelianVarietyGalois.absoluteGaloisGroup K, AbelianVarietyGalois.ActsByResiduePower E.e 1 s.1 →
      ∀ P : AbelianVarietyGalois.GeometricPoint2 A, 4 • P = 0 → s • P = P := by
  obtain ⟨s, N, N₀, low, up⟩ := cover
  obtain ⟨κ, hKappa, hy⟩ := rep
  simp only [dominant_iff_exists_shift]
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
  have hDvdIff (E : AbelianVarietyGalois.CoordinateRankEmbedding w) (m : ℕ) : AbelianVarietyGalois.placeDividesInt w m ↔ E.p ∣ m :=
    (CoordinateRankEmbedding.place_divides_iff_prime_dvd ⟨E.p, E.e, E.above⟩ _).trans Int.natCast_dvd_natCast
  have key (E : AbelianVarietyGalois.CoordinateRankEmbedding w) := fixes_torsion_iff (ι := E.e) b (fun q => odd ((hDvdIff E 2).2 q.dvd)) (r := 8)
    (by decide) dvd_rfl
  refine ⟨fun h E => ?_, fun h γ ⟨E, f⟩ m R o => (key E).2 ⟨(h E).2, fun c => ((h E).1 c).imp fun c' q =>
    ⟨(controlled_approx_of_same_point c c').2 q.1, dominant_of_proportional _ hKappa value q.2⟩⟩ γ f m R fun d => o ((hDvdIff E m).2 d)⟩
  obtain ⟨four, hKey⟩ := (key E).1 fun γ f m R o => h γ ⟨E, f⟩ m R fun d => o ((hDvdIff E m).1 d)
  exact ⟨fun c => (hKey c).imp fun c' q =>
    ⟨(controlled_approx_of_same_point c c').1 q.1, dominant_of_proportional E.e c₀ (fun a => (value a).symm) q.2⟩, four⟩

end PeriodLatticeRealization
