/- Reading edition
Builds an algebraic model of complex theta null values over a number field. Shows Galois
automorphisms permute torsion characteristics compatibly with level-four coordinates,
giving a computable level with a consistent action.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.I.IntegerMatrixPairAction
import P.AdditionalResults.P.PadicUnitPredicate
import P.AdditionalResults.A.AlmostAllPrimesIntegral
import P.AdditionalResults.F.FiniteOrbitImpliesAlgebraic
import P.AdditionalResults.R.ResidueMapsOfAlgebraicNumbers
import P.AdditionalResults.L.LevelSquareThetaAdditionLaw
import P.AdditionalResults.A.AlgebraicNumberValuedFamily
import P.AdditionalResults.A.AlgebraicLiftsOfRationalExponentials
import P.AdditionalResults.R.RationalConjugateThetaCoordinates
import P.AdditionalResults.T.ThetaRelationsUnderFieldEmbeddings
import P.AdditionalResults.E.EffectiveThetaGaloisTorsionAction
import P.AdditionalResults.D.DyadicTorsionFrobeniusReduction
import P.AdditionalResults.A.AlgebraicClosureOfRationals
import P.AdditionalResults.C.ComplexAlgebraicElementsInEmbeddingRange
import P.AdditionalResults.E.ExponentialNaturalMultiples

set_option linter.unusedSectionVars false
open Module Matrix Transcendence.K Torsion5 Jacobian2 AbelianVarietyArithmetic
noncomputable section
namespace diagonalEqualizer.K

section
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r N : ℕ} {E : ℚ → k} {θ : RatCharSpace n → k}
  {U : RatCharSpace n →ₗ[ℚ] RatCharSpace n}

theorem nsmul_mem_of_dvd3 {a : RatCharSpace n} {m : ℕ} (d : m ∣ N) (h : m • a ∈ intLattice n) : N • a ∈ intLattice n := by
  obtain ⟨t, rfl⟩ := d
  rw [mul_comm, mul_smul]
  exact nsmul_mem h _

theorem galois_levelCoord_eq_of_torsion (h : AbstractTheta r E θ) (τ : RingAut k) (A : ThetaArithmetic.IsCompatibleTorsionAction E θ τ N U)
    (u : ∀ l ∈ intLattice n, ∃ l' ∈ intLattice n, U l = l + 32 • l') (d : 4 ∣ N) {a : RatCharSpace n} (ha : N • a ∈ intLattice n)
    (b : LayeredIndex n 4) : τ (levelThetaCoord 4 E θ a b) = levelThetaCoord 4 E θ (U a) b := by
  have m := TwistedTheta.nsmul_torsion_rep_mem four_ne_zero b
  have m₁ : N • (4 • a) ∈ intLattice n := by
    rw [smul_comm]
    exact nsmul_mem ha 4
  have m₂ := nsmul_mem_of_dvd3 d m
  obtain ⟨l, hl, e⟩ := u _ m
  have e' : U (hpq2 b) = hpq2 b + 8 • l := nsmul_right_injective four_ne_zero (by
    simp only [← map_nsmul, e, smul_add, smul_smul, Nat.reduceMul])
  obtain ⟨s, t, hs, ht⟩ := RationalLattice.lattice_pairing_and_dot_integral m hl
  rw [levelThetaCoord, levelThetaCoord, map_mul, (A.2 _ m₂).2 _ m₁, (A.2 _ (by rw [smul_add]; exact add_mem m₁ m₂)).1, map_add,
    e', ← add_assoc, map_nsmul, h.remaining_condition _ _ (nsmul_mem hl 8), ← mul_assoc, ← h.add,
    ← mul_one (E (hyPolar (hpq2 b) (4 • U a))), ← TwistedTheta.char_two_mul_int h (32 * t + s), ← h.add]
  congr 2
  generalize U a = x, hpq2 b = y at hs ⊢
  push_cast
  rw [← hs, ← ht]
  simp only [hyPolar, ← Nat.cast_smul_eq_nsmul ℚ, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm l.1 x.2, dotProduct_comm l.2 x.1]
  push_cast
  ring

theorem exists_torsion_pow_eq (h : AbstractTheta r E θ) (z : N ≠ 0) {a : RatCharSpace n} (ha : N • a ∈ intLattice n) :
    ∃ b : LayeredIndex n N, θ a ^ (2 * N) = θ (hpq2 b) ^ (2 * N) := by
  obtain ⟨b, hb⟩ := LatticeResidues.exists_residue_mod_lattice z ha
  obtain ⟨s, t, hs, ht⟩ := RationalLattice.lattice_pairing_and_dot_integral (TwistedTheta.nsmul_torsion_rep_mem z b) hb
  refine ⟨b, ?_⟩
  have := TwistedTheta.prod_char_eq_char_sum h (Finset.range (2 * N)) fun _ => (a - hpq2 b).1 ⬝ᵥ (a - hpq2 b).2 + hyPolar (hpq2 b) (a - hpq2 b)
  rw [Finset.prod_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  conv_lhs => rw [← add_sub_cancel (hpq2 b) a, h.remaining_condition _ _ hb]
  rw [mul_pow, this]
  refine (congrArg (· * _) ((congrArg E ?_).trans (TwistedTheta.char_two_mul_int h (N * t + s)))).trans (one_mul _)
  push_cast
  rw [← hs, ← ht, TwistedTheta.rat_symp_eq_bilin (N • hpq2 b), map_nsmul, LinearMap.smul_apply, ← TwistedTheta.rat_symp_eq_bilin, nsmul_eq_mul]
  ring

end

section
variable {g : ℕ} {e : AlgNumbers →+* ℂ} {E : ℚ → AlgNumbers} {L : ComplexSubfield} {Ω : Matrix (Fin g) (Fin g) ℂ} {c : ℂ}
  {θ : RatCharSpace (Fin g) → AlgNumbers}

theorem model_levelCoord_eq (h : ArithmeticThetaValues e Ω c E θ) (a : RatCharSpace (Fin g)) (b : LayeredIndex (Fin g) 4) :
    Transcendence.K.scaledTranslatedThetaChar 4 Ω (withTensor a) b = c * e (levelThetaCoord 4 E θ a b) := by
  rw [← ThetaArithmetic.T.LevelFourTheta.rational_theta_coords_eq_complex, levelThetaCoord, levelThetaCoord, map_mul, h.ex, h.exceptionRateNNReal, mul_left_comm]

theorem class_eq_of_levelCoord_proportional (h : ArithmeticThetaValues e Ω c E θ) {a a' : RatCharSpace (Fin g)} {x : AlgNumbers}
    (p : levelThetaCoord 4 E θ a = x • levelThetaCoord 4 E θ a') : (a : RatCharSpace (Fin g) ⧸ intLattice (Fin g)) = a' := by
  obtain ⟨l, hl⟩ := ThetaArithmetic.T.LevelFourTheta.inj h.sg (a := withTensor a) (a' := withTensor a') (c := e x) (funext fun b => by
    rw [Pi.smul_apply, model_levelCoord_eq h, model_levelCoord_eq h, p, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul,
      mul_left_comm])
  refine QuotientAddGroup.eq_iff_sub_mem.2 (RationalLattice.mem_lattice_iff_eq_shift_point.2 ⟨l, ?_⟩)
  rw [← sub_eq_iff_eq_add'.2 hl]
  ext <;> simp [withTensor]

theorem exists_compatible_galois_action (h : ArithmeticThetaValues e Ω c E θ) (k : ∀ (τ : absoluteGaloisGroup L) (N : ℕ), N ≠ 0 → ∃ U, ThetaArithmetic.IsCompatibleTorsionAction E θ τ.1 N U ∧
    ∀ l ∈ intLattice (Fin g), ∃ l' ∈ intLattice (Fin g), U l = l + 32 • l') :
    ∃ Φ : GaloisTorsionAction L (Fin g), J.ContinuousTorsionAction E θ Φ ∧ IsThetaCompatibleAction E θ Φ := by
  have slotIndex := satisfiesRiemannRelations_of_model h
  let P : absoluteGaloisGroup L → RatCharSpace (Fin g) → RatCharSpace (Fin g) → Prop := fun τ a a' =>
    ∃ c : AlgNumbers, c ≠ 0 ∧ (fun b => τ.1 (levelThetaCoord 4 E θ a b)) = c • levelThetaCoord 4 E θ a'
  have one : ∀ τ a a' a'', P τ a a' → (P τ a a'' ↔ (a' : RatCharSpace (Fin g) ⧸ intLattice (Fin g)) = a'') := by
    rintro τ a a' a'' ⟨x, x0, p⟩
    refine ⟨fun ⟨y, _, q⟩ => class_eq_of_levelCoord_proportional h (x := x⁻¹ * y) (by
      rw [mul_smul, ← q, p, inv_smul_smul₀ x0]), fun q => ?_⟩
    obtain ⟨y, hyNeZero6, q'⟩ := ThetaCompatible.remaining_condition slotIndex slotIndex (a := a') (a' := a') (b := a') (b' := a'')
      ⟨1, one_ne_zero, (one_smul _ _).symm⟩ (by simp) (QuotientAddGroup.eq_iff_sub_mem.1 q.symm)
    exact ⟨x * y, mul_ne_zero x0 hyNeZero6, by rw [p, q', mul_smul]⟩
  have level2 : ∀ (τ : absoluteGaloisGroup L) (N : ℕ), N ≠ 0 → ∃ U, ThetaArithmetic.IsCompatibleTorsionAction E θ τ.1 N U ∧
      ∀ a, N • a ∈ intLattice _ → P τ a (U a) := fun τ N z => by
    obtain ⟨U, A, u⟩ := k τ (4 * N) (by omega)
    have up : ∀ {a : RatCharSpace (Fin g)}, N • a ∈ intLattice _ → (4 * N) • a ∈ intLattice _ := nsmul_mem_of_dvd3 (dvd_mul_left N 4)
    exact ⟨U, ⟨A.1, fun a ha => ⟨(A.2 a (up ha)).1, fun b hb => (A.2 a (up ha)).2 b (up hb)⟩⟩,
      fun a ha => ⟨1, one_ne_zero, funext fun b => by
        rw [one_smul]
        exact galois_levelCoord_eq_of_torsion slotIndex.thetaRel τ.1 A u (dvd_mul_right 4 N) (up ha) b⟩⟩
  choose f hf using fun (τ : absoluteGaloisGroup L) (a : RatCharSpace (Fin g)) => show ∃ a', P τ a a' by
    obtain ⟨m, m0, hm⟩ := RationalLattice.exists_int_matrix_multiple a
    obtain ⟨U, -, u⟩ := level2 τ m m0
    exact ⟨_, u a hm⟩
  have ex : ∀ τ : absoluteGaloisGroup L, ∃ ψ : AddMonoid.End (RatCharSpace (Fin g) ⧸ intLattice (Fin g)), ∀ a : RatCharSpace (Fin g),
      ψ a = f τ a := fun τ => by
    refine ⟨QuotientAddGroup.lift (intLattice _) (AddMonoidHom.mk' (fun a => (f τ a : RatCharSpace (Fin g) ⧸ intLattice (Fin g)))
      fun a b => ?_) fun l hl => ?_, fun a => rfl⟩
    · obtain ⟨m, m0, hm⟩ := RationalLattice.exists_int_matrix_multiple a
      obtain ⟨m', m1, hm'⟩ := RationalLattice.exists_int_matrix_multiple b
      obtain ⟨U, -, u⟩ := level2 τ (m * m') (mul_ne_zero m0 m1)
      have ha := nsmul_mem_of_dvd3 (dvd_mul_right m m') hm
      have hb := nsmul_mem_of_dvd3 (dvd_mul_left m' m) hm'
      rw [(one _ _ _ _ (hf τ a)).1 (u a ha), (one _ _ _ _ (hf τ b)).1 (u b hb),
        (one _ _ _ _ (hf τ _)).1 (u (a + b) (by rw [smul_add]; exact add_mem ha hb)), map_add]
      rfl
    · obtain ⟨U, A, u⟩ := level2 τ 1 one_ne_zero
      exact ((one _ _ _ _ (hf τ l)).1 (u l (by rwa [one_smul]))).trans
        ((QuotientAddGroup.eq_zero_iff _).2 (A.1 l hl))
  choose ψ hψ using ex
  have key : ∀ τ (a b : RatCharSpace (Fin g)), ψ τ a = b ↔ P τ a b := fun τ a b => by
    rw [hψ, one _ _ _ _ (hf τ a)]
  let Φ : GaloisTorsionAction L (Fin g) :=
    { toFun := ψ
      map_one' := AddMonoidHom.ext fun x => by
        obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
        exact (key 1 a a).2 ⟨1, one_ne_zero, (one_smul _ _).symm⟩
      map_mul' := fun g g' => AddMonoidHom.ext fun x => by
        obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
        obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (ψ g' a)
        obtain ⟨d, hd⟩ := QuotientAddGroup.mk_surjective (ψ g b)
        obtain ⟨μ, hMuPos2, p⟩ := (key g' a b).1 hb.symm
        obtain ⟨ν, hNeTwo, q⟩ := (key g b d).1 hd.symm
        refine ((key (g * g') a d).2 ⟨g.1 μ * ν, mul_ne_zero ((map_ne_zero g.1).2 hMuPos2) hNeTwo,
          funext fun i => ?_⟩).trans (hd.trans (congrArg (ψ g) hb))
        change g.1 (g'.1 _) = _
        have p' := congrFun p i
        have q' := congrFun q i
        simp only [Pi.smul_apply, smul_eq_mul] at p' q' ⊢
        rw [p', map_mul, q', mul_assoc] }
  refine ⟨Φ, ⟨fun τ N z => (level2 τ N z).imp fun U u => ⟨u.1, fun a ha => (key τ _ _).2 (u.2 a ha)⟩,
    fun N z => ?_⟩, fun τ a a' p => (key τ a a').1 p⟩
  classical
  refine ⟨Finset.univ.image fun p : LayeredIndex (Fin g) N × LayeredIndex (Fin g) 4 => levelThetaCoord 4 E θ (hpq2 p.1) p.2,
    fun τ t y hy => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨b, hb⟩ := LatticeResidues.exists_residue_mod_lattice z (c := a) ((QuotientAddGroup.eq_zero_iff _).1 hy)
  rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
  exact (key τ _ _).2 ⟨1, one_ne_zero, funext fun i => by
    rw [one_smul]
    exact t _ (Finset.mem_image.2 ⟨(b, i), Finset.mem_univ _, rfl⟩)⟩

end

theorem exists_computable_level_model : ∃ R : ℕ → ℕ, Computable R ∧ ∀ g, R g ≠ 0 ∧ 8 ∣ R g ∧
    ∀ (e : AlgNumbers →+* ℂ) (E : ℚ → AlgNumbers) (L : ComplexSubfield) [NumberField L] (Ω : Matrix (Fin g) (Fin g) ℂ) (c : ℂ)
    (y : LayeredIndex (Fin g) (R g) → AlgNumbers), (∀ t, e (E t) = ex t) → E (1 / R g ^ 2) ∈ L → (∀ b, y b ∈ L) →
    CellAssignment Ω → (∀ b, thetaChar Ω (withTensor (hpq2 b)) = c * e (y b)) → ∃ (θ : RatCharSpace (Fin g) → AlgNumbers) (Φ : GaloisTorsionAction L (Fin g)),
      ThetaGaloisData E θ Φ ∧ ArithmeticThetaValues e Ω c E θ ∧ IsThetaCompatibleAction E θ Φ ∧ ∀ b, θ (hpq2 b) = y b := by
  obtain ⟨R, hSqTermNonneg, hR⟩ := extendedGroupLaw
  refine ⟨R, hSqTermNonneg, fun g => ⟨(hR g).1, (hR g).2.1, fun e E L _ Ω c y hE l₁ l₂ s hy => ?_⟩⟩
  obtain ⟨z, d, k⟩ := hR g
  have c0 : c ≠ 0 := fun c0 => s.thetaTorsion_ne_zero (m := R g) (even_iff_two_dvd.2 ((by decide : 2 ∣ 8).trans d)) z
    (withTensor 0) (funext fun b => by
      rw [← ThetaArithmetic.T.LevelFourTheta.rational_theta_coords_eq_complex, levelThetaCoord, smul_zero, zero_add, hy, c0, zero_mul, mul_zero, Pi.zero_apply])
  have hy' : ∀ b, thetaChar Ω (withTensor (hpq2 b)) / c = e (y b) := fun b => by rw [hy, mul_div_cancel_left₀ _ c0]
  have h₁ : e (E (1 / R g ^ 2)) = ex (1 / R g ^ 2) := by rw [hE]; simp
  have tt := complex_theta_system s one_ne_zero
  choose θ hθ using fun a : RatCharSpace (Fin g) => show ∃ w, e w = thetaChar Ω (withTensor a) / c by
    obtain ⟨m, m0, hm⟩ := RationalLattice.exists_int_matrix_multiple a
    obtain ⟨w, hw⟩ : (thetaChar Ω (withTensor a) / c) ^ (2 * m) ∈ e.range := by
      refine mem_range_of_finite_orbit2 ((Set.finite_range
        fun b : LayeredIndex (Fin g) m => (thetaChar Ω (withTensor (hpq2 b)) / c) ^ (2 * m)).subset ?_)
      rintro _ ⟨σ, hσ, rfl⟩
      obtain ⟨U, A, -⟩ := k Ω c σ s c0 (by rw [← h₁, hσ]) (fun b => by rw [hy', hσ]) m m0
      obtain ⟨b, hb⟩ := exists_torsion_pow_eq tt m0 (a := U a) (by rw [← map_nsmul]; exact A.1 _ hm)
      refine ⟨b, ?_⟩
      rw [map_pow, (A.2 a hm).1]
      simp only [div_pow, hb]
    refine exists_preimage_of_algebraic e (IsAlgebraic.of_pow (n := 2 * m) (by omega) ?_)
    rw [← hw]
    exact ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic w).algHom e.toRatAlgHom
  have hFinMod : ArithmeticThetaValues e Ω c E θ := ⟨s, hE, fun a => by rw [hθ, mul_div_cancel₀ _ c0]⟩
  have hScale8 : ∀ b, θ (hpq2 b) = y b := fun b => e.injective (by rw [hθ, hy'])
  have : Countable AlgNumbers := Set.countable_univ_iff.1 ((Algebraic.countable ℚ AlgNumbers).mono fun x _ =>
    (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x)
  obtain ⟨Φ, lc, co⟩ := exists_compatible_galois_action (L := L) hFinMod fun τ N hPos13 => by
    obtain ⟨σ, hσ⟩ := Transcendence.K.exists_complex_aut_of_embeddings e (e.comp τ.1.toRingHom)
    replace hσ : ∀ x, σ (e x) = e (τ.1 x) := hσ
    obtain ⟨U, A, u⟩ := k Ω c σ s c0 (by rw [← h₁, hσ, τ.2 _ l₁])
      (fun b => by rw [hy', hσ, τ.2 _ (l₂ b)]) N hPos13
    exact ⟨U, ⟨A.1, fun a ha => ⟨e.injective (by rw [← hσ, hθ, hθ]; exact (A.2 a ha).1),
      fun b hb => e.injective (by rw [← hσ, hE, hE]; exact (A.2 a ha).2 b hb)⟩⟩, u⟩
  choose m hm using fun b => show ∃ m, ∀ (p : ℕ) [Fact p.Prime] (ε : AlgNumbers →+* PadicAlgCl p), m < p →
      y b ≠ 0 → ‖ε (y b)‖ = 1 by
    by_cases hyNeZero6 : y b = 0
    · exact ⟨0, fun _ _ _ _ n => absurd hyNeZero6 n⟩
    obtain ⟨m, hm⟩ := FiniteGaloisRestriction.exists_bound_isPadicUnit (M := L) (z := ⟨y b, l₂ b⟩) fun q => hyNeZero6 (congrArg Subtype.val q)
    exact ⟨m, fun p _ ε l _ => hm p l (ε.comp (algebraMap L AlgNumbers))⟩
  refine ⟨θ, Φ, J.absolute_value_of_two_power_inertia hFinMod c0 lc ⟨2 + ∑ b, m b, ?_⟩, hFinMod, co, hScale8⟩
  rintro τ ⟨p, _, ε, l, f⟩ j x hx
  have u : ∀ b, y b ≠ 0 → ‖ε (y b)‖ = 1 := fun b => hm b p ε (by
    have := Finset.single_le_sum (fun b _ => Nat.zero_le (m b)) (Finset.mem_univ b)
    omega)
  refine fixes_two_power_torsion (satisfiesRiemannRelations_of_model hFinMod) co (by omega) d z (fun b => ?_) f j x hx
  obtain ⟨b', q, n⟩ := (IsThetaNullValues.nonvanishing_and_satisfiesRelations h₁ d z ⟨c, Ω, c0, s, hy⟩ 0).1 b
  refine ⟨b', q, ?_⟩
  simp only [hScale8]
  refine ⟨n, fun b'' => ?_⟩
  rw [u _ n]
  by_cases hyNeZero6 : y b'' = 0
  · simp [hyNeZero6]
  · exact (u _ hyNeZero6).le

end diagonalEqualizer.K

end
