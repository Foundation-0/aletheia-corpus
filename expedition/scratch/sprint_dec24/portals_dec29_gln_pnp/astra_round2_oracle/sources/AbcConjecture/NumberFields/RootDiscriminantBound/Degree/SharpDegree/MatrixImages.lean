import AbcConjecture.NumberFields.RootDiscriminantBound.Degree.SharpDegree.PlanePairs

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations NumberField Module UniformInequality

namespace SharpDegreeProof

variable {A : Arith} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : ArithOver A F} (built : IsBuiltOn (ω := ω) B) (e : Basis (Plane F) ℤ (𝓞 F × 𝓞 F)) {ι κ : Type} [Fintype ι]
  [Fintype κ]

omit built in
theorem log_supNorm_planeMatrix_le (he : IsPlaneBasis e) [Nonempty ι] [Nonempty κ] (g : Matrix κ ι (𝓞 F)) (c : ℝ)
    (hc : ∀ k i, lh (g k i) ≤ c) :
    Real.log (supNorm (planeMatrix e g)) ≤ c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2 := by
  have hne : Nonempty (Fin (finrank ℚ F)) := ⟨⟨0, Module.finrank_pos⟩⟩
  have hc0 : 0 ≤ c := (DegreeOverProof.zero_le_logHouse₃ _).trans (hc (Classical.arbitrary κ) (Classical.arbitrary ι))
  have hb : 0 ≤ c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2 := by positivity
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun p : (κ × Plane F) × (ι × Plane F) => (planeMatrix e g p.1 p.2).natAbs)
  rw [supNorm, hp]
  rcases Nat.eq_zero_or_pos (planeMatrix e g p.1 p.2).natAbs with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact hb
  rw [Real.log_le_iff_le_exp (by exact_mod_cast hpos), Nat.cast_natAbs, Int.cast_abs]
  refine (abs_planeMatrix_le e he g p.1 p.2).trans ?_
  have h3 : house ((g p.1.1 p.2.1 : 𝓞 F) : F) ≤ Real.exp (lh (g p.1.1 p.2.1)) := by
    rw [lh, Real.exp_log (by positivity)]
    exact le_max_right _ _
  rw [Real.exp_add, mul_comm (Real.exp c)]
  exact mul_le_mul_of_nonneg_left (h3.trans (Real.exp_le_exp.2 (hc _ _))) (Real.exp_pos _).le

theorem sharp_img_over_le (d : Degree A) (he : IsPlaneBasis e) (g : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (c : ℝ)
    (hS : B.Word S) (hg : Function.Injective g.mulVec) (hc : ∀ k i, lh (g k i) ≤ c) :
    d.deg (planePart built e S) / (2 * finrank ℚ F) -
        Fintype.card ι * (c + fieldLoss F + Real.log (1 + Fintype.card ι)) ≤
      d.deg (planePart built e (S.map (toField g) : B.M.Sub ι)) / (2 * finrank ℚ F) := by
  have hD := DegreeOverProof.finrank_pos' (𝔽 := F)
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h : (S.map (toField g) : B.M.Sub ι) = S := PP.Sub.ext_mem fun x => by
      rw [Subsingleton.elim x 0]
      exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
    simp [h]
  set Y := planePart built e S
  set D : ℝ := (finrank ℚ F : ℝ)
  set m : ℝ := (Fintype.card ι : ℝ)
  set s : ℝ := (1 + Real.log (finrank ℚ F)) ^ 2
  have hY := word_planePart built e hS
  have h := d.img (planeMatrix e g) Y hY (planeMatrix_injective e hg)
  rw [← planePart_map_toField built e g S] at h
  have htau := InvariantDegree.tau_nonneg (planeMatrix e g) hY
  have hlg : FiniteLengthSystem.lg Y ≤ m * (D + D) := by
    refine (FiniteLengthSystem.length_strictMono.monotone le_top).trans_eq ?_
    rw [FiniteLengthSystem.length_top_eq, A.mass, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    push_cast
    ring
  have hc0 : 0 ≤ c := (DegreeOverProof.zero_le_logHouse₃ _).trans (hc (Classical.arbitrary ι) (Classical.arbitrary ι))
  have hlog0 : 0 ≤ Real.log (supNorm (planeMatrix e g)) := Real.log_natCast_nonneg _
  have hlog := log_supNorm_planeMatrix_le e he g c hc
  have hmg := DegreeOverProof.sumLogRowSupport_le (planeMatrix e g)
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Nat.cast_mul, Nat.cast_add] at hmg
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hD1 : 1 ≤ D := Nat.one_le_cast.2 (Module.finrank_pos (R := ℚ) (M := F))
  have hsplit : Real.log (1 + m * (D + D)) ≤ Real.log (1 + m) + Real.log (2 * D) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hlD : 0 ≤ Real.log D := Real.log_nonneg hD1
  have h2D : Real.log (2 * D) ≤ s := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    have := Real.log_two_lt_d9
    nlinarith [sq_nonneg (Real.log D)]
  have hs0 : 0 ≤ s := by positivity
  have hprod : FiniteLengthSystem.lg Y * Real.log (supNorm (planeMatrix e g)) ≤ m * (D + D) * (c + 8 * s) :=
    mul_le_mul hlg hlog hlog0 (by positivity)
  have hmD : 0 ≤ m * (D + D) := by positivity
  have hmg' : sumLogRowSupport (planeMatrix e g) ≤ m * (D + D) * (Real.log (1 + m) + s) :=
    hmg.trans (mul_le_mul_of_nonneg_left (hsplit.trans (by linarith)) hmD)
  have hr := DegreeOverProof.logRootDisc_nonneg' F
  have hr' : 0 ≤ m * (D + D) * logRootDisc F := mul_nonneg hmD hr
  have h2 : (0 : ℝ) < 2 * D := by positivity
  rw [div_sub' h2.ne', div_le_div_iff_of_pos_right h2]
  unfold fieldLoss
  nlinarith

end SharpDegreeProof

end AbcNumberFields.DegreeFree
