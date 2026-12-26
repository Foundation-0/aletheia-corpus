/- Reading edition
Builds an algebraic model from algebraic theta null ratios, reduces it modulo an odd prime
p to a characteristic p field, and deduces that residue congruent Galois actions force
lattice congruence.
-/

import P.Periods.A.ArithmeticThetaSystemHomomorphisms
import P.Periods.C.ConcreteEstimateInterfaces
import P.Periods.F.FrobeniusReductionOfThetaCoordinates
import P.Periods.T.TorsionSamplingForPeriodModels
import P.Periods.T.ThetaJetSeriesConvergence

namespace PeriodLatticeRealization.ConcreteEstimates

namespace ResidueCongruenceRigidity

open Transcendence.K Torsion5 Jacobian2 AbelianVarietyArithmetic diagonalEqualizer diagonalEqualizer.K diagonalEqualizer.K.Injectivity Matrix Polynomial

theorem exists_preimage_of_isAlgebraic3 (e : AlgNumbers →+* ℂ) {x : ℂ} (h : IsAlgebraic ℚ x) : ∃ z, e z = x := by
  have q₀ : minpoly ℚ x ≠ 0 := minpoly.ne_zero h.isIntegral
  set P := (minpoly ℚ x).map (algebraMap ℚ AlgNumbers)
  have sp : P.Splits := IsAlgClosed.splits P
  have he : e.comp (algebraMap ℚ AlgNumbers) = algebraMap ℚ ℂ := RingHom.ext_rat _ _
  have ne : P.map e ≠ 0 := by
    rw [Polynomial.map_map, he]
    exact Polynomial.map_ne_zero q₀
  have hx : x ∈ (P.map e).roots := by
    rw [mem_roots ne, Polynomial.map_map, he, IsRoot, eval_map, ← aeval_def, minpoly.aeval]
  rw [sp.roots_map_of_ne_zero ne, Multiset.mem_map] at hx
  obtain ⟨z, -, hz⟩ := hx
  exact ⟨z, hz⟩

theorem exists_torsion_representation {g : ℕ} (a : RatCharSpace (Fin g)) : ∃ (M : ℕ) (l : (Fin g → ℤ) × (Fin g → ℤ)), M ≠ 0 ∧ 2 ∣ M ∧
    withTensor a = PeriodLatticeRealization.scaledShiftPoint M l := by
  obtain ⟨m, m₀, hm⟩ := RationalLattice.exists_int_matrix_multiple a
  obtain ⟨z, hz⟩ := TwistedTheta.mem_int_lattice_iff.1 hm
  refine ⟨2 * m, 2 • z, by positivity, dvd_mul_right 2 m, ?_⟩
  have m₁ : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m₀
  have h1 (i) : (m : ℚ) * a.1 i = z.1 i := by simpa [TwistedTheta.hApprox13] using congrFun (congrArg Prod.fst hz) i
  have h2 (i) : (m : ℚ) * a.2 i = z.2 i := by simpa [TwistedTheta.hApprox13] using congrFun (congrArg Prod.snd hz) i
  ext i
  · have := congrArg (fun q : ℚ => (q : ℝ)) (h1 i)
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this
    simp only [withTensor, PeriodLatticeRealization.scaledShiftPoint, localShiftPoint, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
    push_cast [nsmul_eq_mul]
    rw [← this]
    field_simp
  · have := congrArg (fun q : ℚ => (q : ℝ)) (h2 i)
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this
    simp only [withTensor, PeriodLatticeRealization.scaledShiftPoint, localShiftPoint, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    push_cast [nsmul_eq_mul]
    rw [← this]
    field_simp

theorem exists_term_model_of_algebraic {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : CellAssignment Ω) (e : AlgNumbers →+* ℂ) {κ : ℂ} (hKappaNe6 : κ ≠ 0)
    (alg : ∀ b, IsAlgebraic ℚ (thetaNullValue 8 Ω b / κ)) : ∃ (E : ℚ → AlgNumbers) (θ : RatCharSpace (Fin g) → AlgNumbers), ArithmeticThetaValues e Ω κ E θ := by
  choose E hE using fun t : ℚ => exists_preimage_of_isAlgebraic3 e (PiIExponential.isAlgebraic_ex_rat t)
  have (a : RatCharSpace (Fin g)) : ∃ z, e z = thetaChar Ω (withTensor a) / κ := by
    refine exists_preimage_of_isAlgebraic3 e ?_
    obtain ⟨M, l, M₀, two, hl⟩ := exists_torsion_representation a
    have := isAlgebraic_theta_torsion_ratio (N := 1) h hKappaNe6 alg M₀ two (one_dvd M) l 0
    have e0 : point2 (0 : LayeredIndex (Fin g) 1) = 0 := by ext <;> simp [point2]
    rw [trivialAbelianVariety_eq_translate h.1, translateWitt, e0, add_zero, ← hl] at this
    simpa [sym, Transcendence.K.ex] using this
  choose θ hθ using this
  exact ⟨E, θ, ⟨h, hE, fun a => by rw [hθ, mul_div_cancel₀ _ hKappaNe6]⟩⟩

section Reduction

variable {g : ℕ} {e : AlgNumbers →+* ℂ} {Ω : Matrix (Fin g) (Fin g) ℂ} {c : ℂ} {E : ℚ → AlgNumbers} {θ : RatCharSpace (Fin g) → AlgNumbers}
  {p : ℕ} [Fact p.Prime] {ε : AlgNumbers →+* PadicAlgCl p}

theorem exists_char_p_reduction (hFinMod : ArithmeticThetaValues e Ω c E θ) (t : p ≠ 2) {r : ℕ} (r₀ : r ≠ 0) (hDvdEight : 8 ∣ r)
    (u : IsNondegenerateTheta ε fun b : LayeredIndex (Fin g) r => θ (hpq2 b)) :
    ∃ (F : Type) (_ : Field F) (_ : CharP F p) (E' : ℚ → F) (θ' : RatCharSpace (Fin g) → F), RiemannThetaRelations E' θ' ∧ NonvanishingOnTorsionCosets 2 θ' ∧
      HasPrimitiveRootValues E' ∧ ∀ (γ : RingAut AlgNumbers) (w : AlgNumbers) (a a' : RatCharSpace (Fin g)), ActsByResiduePower ε 1 γ →
        (∀ b, γ (levelThetaCoord 4 E θ a b) = w * levelThetaCoord 4 E θ a' b) → ∃ c, ∀ b, levelThetaCoord 4 E' θ' a b = c * levelThetaCoord 4 E' θ' a' b := by
  have h := satisfiesRiemannRelations_of_model hFinMod
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := RationalLattice.exists_residue_field_reduction ε
  obtain ⟨m, ϑ, m0, hθ, hBound⟩ := exists_rescale_nonvanishing_reduction hR hρ t h hDvdEight r₀ u
  let w (s : ℚ) : R := ⟨E s, (hR _).2 (norm_embed_exp_eq_one h s).le⟩
  have k := reduced_theta_structure ρ h (e := w) m0 (fun _ => rfl) hθ
  have t' := two_ne_zero_of_char_ne_two (F := F) t
  have s := k.specMapOfRingHom t' hDvdEight r₀ hBound
  have un {x : R} : ρ x ≠ 0 ↔ ‖ε x‖ = 1 := by
    rw [Ne, hρ, not_lt, ((hR _).1 x.2).ge_iff_eq]
  have k' : RiemannThetaRelations (fun s => ε (E s)) fun a => ε (ϑ a) := reduced_theta_structure (ε.comp R.subtype) h (e := w) m0 (fun _ => rfl) hθ
  have two : ‖(2 : PadicAlgCl p)‖ = 1 := by
    rw [← map_ofNat (ε.comp R.subtype) 2]
    exact (un (x := 2)).1 ((map_ofNat ρ 2).trans_ne t')
  have ne (a) : ∃ b : LayeredIndex (Fin g) 4, ε (ϑ (a + hpq2 b)) ≠ 0 := by
    obtain ⟨b, o⟩ := Function.ne_iff.1 (hFinMod.sg.thetaTorsion_ne_zero (m := 4) (by decide) four_ne_zero (withTensor ((4 : ℚ)⁻¹ • a)))
    rw [RowIndex.level_four_coord_eq_embedded_value hFinMod, levelThetaCoord, show 4 • (4 : ℚ)⁻¹ • a = a by module, hθ] at o
    exact ⟨b, fun z => o (by simp [(map_eq_zero ε).1 z])⟩
  have s' := partition_path_of_char_ne_two k t' s fun a => by
    obtain ⟨b, o⟩ := exists_unit_norm_shift k' two (norm_embed_exp_eq_one h) (fun a => (hR _).1 (ϑ a).2)
      (fun a d => (s a d).imp fun b o => ⟨o.1, un.1 o.2⟩) ne a
    exact ⟨b, un.2 o⟩
  refine ⟨F, _, inferInstance, _, _, k, s', fun n hn => ?_, fun γ y a a' f hy => ?_⟩
  · have n0 : n ≠ 0 := by
      rintro rfl
      simp at hn
    have : NeZero (n : F) := ⟨hn⟩
    have p1 : IsPrimitiveRoot (w (2 / n)) n := by
      refine IsPrimitiveRoot.of_map_of_injective (f := e.comp R.subtype) ?_ (e.injective.comp Subtype.val_injective)
      convert Complex.isPrimitiveRoot_exp n n0 using 1
      change e (E _) = _
      rw [hFinMod.ex, Transcendence.K.ex]
      congr 1
      push_cast
      ring
    rw [← isRoot_cyclotomic_iff, ← map_cyclotomic n ρ]
    exact (p1.isRoot_cyclotomic (Nat.pos_of_ne_zero n0)).map
  obtain ⟨x, v, v'⟩ : ∃ x : RatCharSpace (Fin g) → LayeredIndex (Fin g) 4 → R,
      (∀ a b, levelThetaCoord 4 (fun s => ρ (w s)) (fun a => ρ (ϑ a)) a b = ρ (x a b)) ∧ ∀ a b, levelThetaCoord 4 E θ a b = m * x a b :=
    ⟨fun a b => w (hyPolar (hpq2 b) (4 • a)) * ϑ (4 • a + hpq2 b), fun a b => (map_mul ρ _ _).symm, fun a b => by
      rw [levelThetaCoord, hθ, mul_left_comm, MulMemClass.coe_mul]⟩
  let τ : absoluteGaloisGroup (⊥ : ComplexSubfield) := ⟨γ, fun z hz => by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hz
    exact RingHom.congr_fun (RingHom.ext_rat ((γ : AlgNumbers →+* AlgNumbers).comp (algebraMap ℚ AlgNumbers)) (algebraMap ℚ AlgNumbers)) q⟩
  simp only [v]
  refine (reduction_pow_proportional hR hρ one_ne_zero (τ := τ) f (κ := y * m / γ m) (fun b => ?_)
    (by simpa only [v] using exists_levelCoord_ne_zero k s' a) (by simpa only [v] using exists_levelCoord_ne_zero k s' a')).imp
    fun _ o b => (pow_one _).symm.trans (o.2 b)
  have := hy b
  rw [v', v', map_mul] at this
  change γ _ = _
  rw [div_mul_eq_mul_div, eq_div_iff ((_root_.map_ne_zero γ).2 m0), mul_comm, this, mul_assoc]

end Reduction

end ResidueCongruenceRigidity

open Transcendence.K Torsion5 Jacobian2 AbelianVarietyArithmetic diagonalEqualizer diagonalEqualizer.K ResidueCongruenceRigidity in
theorem residue_congruence_rigidity : ResidueCongruenceRigidity := by
  intro g p _ Ω e ι y σ γ a a' n κ h t hy hl hσ f hn hna hκ
  obtain ⟨c, c₀, hc⟩ := hy
  have hcb (b : LayeredIndex (Fin g) 8) : thetaNullValue 8 Ω b = c * e (y b) := congrFun hc b
  have alg (b) : IsAlgebraic ℚ (thetaNullValue 8 Ω b / c) := by
    rw [hcb, mul_div_cancel_left₀ _ c₀]
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y b)).algHom e.toRatAlgHom
  obtain ⟨E, θ, hFinMod⟩ := ResidueCongruenceRigidity.exists_term_model_of_algebraic h e c₀ alg
  have hModel := satisfiesRiemannRelations_of_model hFinMod
  have withTensor_ratTorsionRep (b : LayeredIndex (Fin g) 8) : withTensor (hpq2 b) = point2 b := by
    ext i <;> simp [withTensor, hpq2, point2]
  have hThetaEq (b : LayeredIndex (Fin g) 8) : θ (hpq2 b) = y b := by
    refine e.injective (mul_left_cancel₀ c₀ ?_)
    rw [← hFinMod.exceptionRateNNReal, withTensor_ratTorsionRep, ← hcb, thetaNullValue]
  have hTheta : IsNondegenerateTheta ι fun b : LayeredIndex (Fin g) 8 => θ (hpq2 b) := fun b => by
    obtain ⟨b₄, o⟩ := Function.ne_iff.1
      (hFinMod.sg.thetaTorsion_ne_zero (m := 4) (by decide) four_ne_zero (withTensor ((4 : ℚ)⁻¹ • hpq2 b)))
    rw [RowIndex.level_four_coord_eq_embedded_value hFinMod, levelThetaCoord, show 4 • (4 : ℚ)⁻¹ • hpq2 b = hpq2 b by module] at o
    have o' : θ (hpq2 b + hpq2 b₄) ≠ 0 := fun z => o (by rw [z, mul_zero, map_zero, mul_zero]; rfl)
    obtain ⟨d, hd⟩ := LatticeResidues.exists_residue_mod_lattice (by norm_num : (8 : ℕ) ≠ 0) (c := hpq2 b + hpq2 b₄) (by
      rw [smul_add]
      refine add_mem (TwistedTheta.nsmul_torsion_rep_mem (by norm_num) b) ?_
      rw [show (8 : ℕ) = 2 * 4 from rfl, mul_smul]
      exact nsmul_mem (TwistedTheta.nsmul_torsion_rep_mem four_ne_zero b₄) 2)
    have hper := hModel.thetaRel.remaining_condition (hpq2 d) _ hd
    rw [add_sub_cancel] at hper
    have d₀ : θ (hpq2 d) ≠ 0 := fun z => o' (by rw [hper, z, mul_zero])
    refine ⟨d, ?_, d₀, fun b' => ?_⟩
    · have : 4 • (hpq2 d - hpq2 b) = 4 • hpq2 b₄ - 4 • (hpq2 b + hpq2 b₄ - hpq2 d) := by module
      rw [this]
      exact sub_mem (TwistedTheta.nsmul_torsion_rep_mem four_ne_zero b₄) (nsmul_mem hd 4)
    · show ‖ι (θ (hpq2 b'))‖ ≤ ‖ι (θ (hpq2 d))‖
      rw [hThetaEq, hThetaEq]
      by_cases z : y b' = 0
      · simp [z]
      · exact (hl b' d z (hThetaEq d ▸ d₀)).le
  obtain ⟨F, _, _, E', θ', hThetaE, hEmb, prim', red⟩ := ResidueCongruenceRigidity.exists_char_p_reduction hFinMod t (r := 8) (by norm_num) dvd_rfl hTheta
  have hEval (x : RatCharSpace (Fin g)) (b : LayeredIndex (Fin g) 4) : scaledThetaCoordinate 4 Ω b (withTensor x) = c * e (levelThetaCoord 4 E θ x b) := by
    rw [← RowIndex.level_four_coord_eq_embedded_value hFinMod]
    rw [scaledThetaCoordinate, trivialAbelianVariety_eq_translate h.1]
    rfl
  have key (b) : σ c * e (γ (levelThetaCoord 4 E θ a b)) = κ * c * e (levelThetaCoord 4 E θ a' b) := by
    have := congrFun hκ b
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, hEval] at this
    rw [map_mul, hσ] at this
    rw [this, mul_assoc]
  have hSigmaC : σ c ≠ 0 := (map_ne_zero σ).2 c₀
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, levelThetaCoord 4 E θ a' b₀ ≠ 0 := by
    obtain ⟨b, o⟩ := Function.ne_iff.1 (hFinMod.sg.thetaTorsion_ne_zero (m := 4) (by decide) four_ne_zero (withTensor a'))
    refine ⟨b, fun z => o ?_⟩
    rw [RowIndex.level_four_coord_eq_embedded_value hFinMod, z, map_zero, mul_zero, Pi.zero_apply]
  have e₀ : e (levelThetaCoord 4 E θ a' b₀) ≠ 0 := (map_ne_zero e).2 hb₀
  have hw (b) : γ (levelThetaCoord 4 E θ a b) = γ (levelThetaCoord 4 E θ a b₀) / levelThetaCoord 4 E θ a' b₀ * levelThetaCoord 4 E θ a' b := by
    refine e.injective ?_
    rw [map_mul, map_div₀, div_mul_eq_mul_div, eq_div_iff e₀]
    refine mul_left_cancel₀ hSigmaC ?_
    linear_combination e (levelThetaCoord 4 E θ a' b₀) * key b - e (levelThetaCoord 4 E θ a' b) * key b₀
  obtain ⟨c', hc'⟩ := red γ _ a a' f hw
  have z : (n : F) ≠ 0 := fun h0 => hn ((CharP.cast_eq_zero_iff F p n).1 h0)
  have o : n • ((a : RatCharSpace (Fin g) ⧸ intLattice (Fin g)) - a') = 0 := by
    rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact hna
  exact QuotientAddGroup.eq_iff_sub_mem.1
    (Injectivity.inj hThetaE (two_ne_zero_of_char_ne_two (F := F) t) hEmb prim' z o (c := c') (funext fun b => hc' b))

end PeriodLatticeRealization.ConcreteEstimates
