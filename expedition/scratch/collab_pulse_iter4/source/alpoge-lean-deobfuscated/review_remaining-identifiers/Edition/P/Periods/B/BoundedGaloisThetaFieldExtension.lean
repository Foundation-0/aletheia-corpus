/- Reading edition
Builds a Galois number field of bounded degree containing K over which conjugation acts on
rational theta values by scalar multiples matching the Galois action on torsion points.
-/

import P.Periods.G.GaloisActionOnThetaValues

namespace PeriodLatticeRealization

open Transcendence.K AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Torsion5 Jacobian2 diagonalEqualizer diagonalEqualizer.stepFiber Matrix Module

open Polynomial IntermediateField in
private theorem exists_galois_closure_degree_le (F : ComplexSubfield) [NumberField F] :
    ∃ (L : ComplexSubfield) (_ : NumberField L) (_ : IsGalois ℚ L), F ≤ L ∧ finrank ℚ L ≤ (finrank ℚ F).factorial := by
  classical
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ F
  have int : IsIntegral ℚ α := .of_finite ℚ α
  have sep := (minpoly.irreducible int).separable
  have := adjoin_rootSet_isSplittingField (IsAlgClosed.splits ((minpoly ℚ α).map (algebraMap ℚ AlgNumbers)))
  have := IsSplittingField.finiteDimensional (adjoin ℚ ((minpoly ℚ α).rootSet AlgNumbers)) (minpoly ℚ α)
  have : Fact ((minpoly ℚ α).map (algebraMap ℚ AlgNumbers)).Splits := ⟨IsAlgClosed.splits _⟩
  refine ⟨adjoin ℚ ((minpoly ℚ α).rootSet AlgNumbers), {}, .of_separable_splitting_field sep, ?_, ?_⟩
  · refine (lift_top ℚ F).ge.trans ?_
    rw [← hα, lift_adjoin_simple, adjoin_simple_le_iff]
    exact subset_adjoin _ _ ((mem_rootSet_of_ne (minpoly.ne_zero int)).2 (minpoly.aeval_algHom _ F.val α))
  · rw [(IsSplittingField.algEquiv _ (minpoly ℚ α)).toLinearEquiv.finrank_eq, ← Polynomial.Gal.card_of_separable sep]
    refine (Nat.card_le_card_of_injective _ (Polynomial.Gal.galActionHom_injective _ AlgNumbers)).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, card_rootSet_eq_natDegree sep this.1]
    exact Nat.factorial_le (minpoly.natDegree_le α)

variable {K : ComplexSubfield} [NumberField K] {A : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {g k N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}
  {j : V (Fin g) →+ KernelTestBounds A e}

theorem exists_galois_field_theta_proportional (t : ExplicitRepresentation A Ω j) (k₀ : k ≠ 0) (exponent : ∀ l, j (k • localShiftPoint l) = 0) (N₀ : N ≠ 0) (hNormOne10 : 8 ∣ N) :
    ∃ (L : ComplexSubfield) (_ : NumberField L) (_ : IsGalois ℚ L), K ≤ L ∧
      finrank ℚ L ≤ (((4 * N ^ 2 * k) ^ (2 * g)).factorial * finrank ℚ K * 16).factorial ∧
      ∀ (σ : RingAut ℂ) (hσ : ∀ z ∈ K, σ (e z) = e z), (∀ z ∈ L, σ (e z) = e z) → ∀ a a', IsRat a →
        conjugateMap A hσ (j a) = j a' → ∃ t : ℂ, σ ∘ trivialAbelianVariety N Ω ((N : ℝ) • a) = t • trivialAbelianVariety N Ω ((N : ℝ) • a') := by
  have s := t.sg
  obtain ⟨ε, hε⟩ := diagonalEqualizer.K.exists_rational_exponential_lift e
  obtain ⟨_, _, X, π, hXProp, rfl, hπ⟩ := exists_ab_presentation_eq_period t hε
  have T₀ : 4 * N ^ 2 * k ≠ 0 := by positivity
  have fin := GeometricPointStabilizers.finite_geometric_torsion Torsion5.geometric_divisibility_and_torsion A T₀
  obtain ⟨L₁, _, le₁, firstMinorLogDefect, hRest⟩ := FieldOfDefinitionBounds.exists_torsion_field_degree_bound
    (DistribMulAction.toAddMonoidEnd (absoluteGaloisGroup K) (Hypotheses.GeometricPoint2 A)) fin (Torsion5.geometric_divisibility_and_torsion _ A _ T₀).2.le (GeometricPointStabilizers.exists_common_finite_support fin)
  obtain ⟨L₂, _, le₂, root, hRootSpec, -⟩ := FieldOfDefinitionBounds.exists_root_of_unity_field (K := L₁) (ζ := ε (1 / 8)) (N := 16) (by decide)
    (e.injective (by rw [map_pow, hε, map_one, ← zpow_natCast, ← ex_int_mul,
      PiIExponential.ex_eq_of_sub_even (t := 0) 1 (by push_cast; ring), PiIExponential.ex_zero]))
  obtain ⟨L, _, _, hEmbed, hProp⟩ := exists_galois_closure_degree_le L₂
  rw [t.dim] at firstMinorLogDefect
  refine ⟨L, ‹_›, ‹_›, le₁.trans (le₂.trans hEmbed), hProp.trans (Nat.factorial_le
    (hRootSpec.trans (Nat.mul_le_mul_right _ firstMinorLogDefect))), fun σ hσ hL a a' r p => ?_⟩
  obtain ⟨γ, hγ⟩ := exists_restriction_to_algebraic e hσ
  replace hL (z) (m : z ∈ L₂) : γ.1 z = z := e.injective ((hγ z).symm.trans (hL z (hEmbed m)))
  have inj := Hypotheses.map_injective_of_field A (i := algebraMap K AlgNumbers) e rfl
  have act (Q : Hypotheses.GeometricPoint2 A) : conjugateMap A hσ (Hypotheses.CoordinateFamily.map A e rfl Q) = Hypotheses.CoordinateFamily.map A e rfl (γ • Q) :=
    (FixingAutomorphisms.map_map_of_comp_eq2 rfl _ _ (comp_embedding_eq_of_fixes hσ) Q).trans (FixingAutomorphisms.map_map_of_comp_eq2 (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm
  have fix {n : ℕ} (d : n ∣ 4 * N ^ 2 * k) (Q : Hypotheses.GeometricPoint2 A) (h : n • Q = 0) : γ • Q = Q :=
    (hRest γ).1 (fun z m => hL z (le₂ m)) Q (d.elim fun c q => by rw [q, mul_nsmul, h, nsmul_zero])
  have zero (a) (h : a ∈ Torsion5.intLattice _) : π (k • a) = 0 := inj ((mem_lattice_iff_eq_integral_shift.1 (cast_mem_lattice_iff.2 h)).elim fun l q => by
    rw [map_nsmul, map_nsmul, hπ, q, ← map_nsmul, exponent, map_zero])
  obtain ⟨c, θ, hTheta, law⟩ := (hXProp.toLevelStructure k₀ zero).extendedGroupLaw
  obtain ⟨a, rfl⟩ := RationalLattice.exists_rational_preimage r
  obtain ⟨n, n₀, q⟩ := RationalLattice.exists_int_matrix_multiple a
  obtain ⟨U, ⟨-, u₁⟩, hLaw⟩ := law γ (hXProp.hasCompatibleGaloisLift k₀ zero (hL _ root) (fix (Nat.mul_dvd_mul_right
    ((hNormOne10.trans (dvd_pow_self N two_ne_zero)).mul_left 4) k))) (4 * N ^ 2 * n) (by positivity)
  replace hLaw : ∀ a, (4 * N ^ 2 * n) • a ∈ Torsion5.intLattice _ → γ • π a = π (U a) := fun a h => hLaw a h ()
  have thetaRel := X.mollify.thetaRel 2 le_rfl
  have up {m n : ℕ} {a : RatCharSpace (Fin g)} (d : m ∣ n) (h : m • a ∈ Torsion5.intLattice _) : n • a ∈ Torsion5.intLattice _ :=
    d.elim fun c q => by rw [q, mul_nsmul]; exact nsmul_mem h c
  have one (a) (h : (4 * N ^ 2) • a ∈ Torsion5.intLattice _) : U a - a ∈ Torsion5.intLattice _ := hXProp.ker.1 (by
    rw [AddMonoidHom.mem_ker, map_sub, ← hLaw a (up (dvd_mul_right _ _) h),
      fix dvd_rfl _ (by rw [← map_nsmul, mul_nsmul, zero _ h]), sub_self])
  have c₀ : c ≠ 0 := (exists_nonzero_half_translate hTheta 0).elim fun _ => left_ne_zero_of_mul
  have val (m a b) : scaledTranslatedThetaChar m X.Ω (withTensor a) b = c * e (levelThetaCoord m ε θ a b) := by
    rw [← LevelFourTheta.rational_theta_coords_eq_complex, Torsion5.levelThetaCoord, Torsion5.levelThetaCoord, map_mul, hTheta.ex, hTheta.exceptionRateNNReal, mul_left_comm]
  replace q := up (dvd_mul_left n (4 * N ^ 2)) q
  have key (b) : σ (scaledTranslatedThetaChar N X.Ω (withTensor a) b) = σ c / c * scaledTranslatedThetaChar N X.Ω (withTensor (U a)) b := by
    obtain ⟨y, y₁, y₂, y₃⟩ := exists_lattice_shift_trivial_phase thetaRel N₀ (fun x h => one x (up ⟨2, by ring⟩ h)) (LatticeResidues.nsmul_torsion_rep_mem N₀ b)
    have hUp := up (n := 4 * N ^ 2 * n) ⟨4 * N * n, by ring⟩ (LatticeResidues.nsmul_torsion_rep_mem N₀ b)
    have hSmulMem : (4 * N ^ 2 * n) • N • a ∈ Torsion5.intLattice _ := by rw [smul_comm]; exact nsmul_mem q N
    have hEstimate := (complex_theta_system s one_ne_zero).remaining_condition (N • U a + hpq2 b) y y₁
    beta_reduce at hEstimate
    rw [hTheta.exceptionRateNNReal, hTheta.exceptionRateNNReal, mul_left_comm, mul_right_inj' c₀, ← hε, ← map_mul, e.injective.eq_iff] at hEstimate
    rw [val, val, map_mul, hγ, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ c₀, levelThetaCoord, levelThetaCoord, map_mul γ.1,
      (u₁ _ hUp).2 _ hSmulMem, (u₁ _ (by rw [smul_add]; exact add_mem hSmulMem hUp)).1, map_add, map_nsmul, y₂, ← add_assoc, hEstimate,
      ← mul_assoc, ← thetaRel.add, ← mul_one (ε (hyPolar (hpq2 b) _)), ← y₃, ← thetaRel.add]
    congr 4
    simp only [hyPolar, Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_comm (N • U a).1,
      dotProduct_comm (N • U a).2]
    ring
  obtain ⟨l, hl⟩ := mem_lattice_iff_eq_integral_shift.1 (t.ker.1 (show j (withTensor (U a) - a') = 0 by
    rw [map_sub, ← p, ← hπ, ← hπ, act, hLaw a q, sub_self]))
  rw [sub_eq_iff_eq_add'.1 hl, s.thetaTorsion_add_lattice (even_iff_two_dvd.2 (.trans (by decide) hNormOne10))] at key
  refine ⟨σ c / c * ex (N ^ 2 * sym a' (localShiftPoint l)), funext fun b => ?_⟩
  rw [Function.comp_apply, Pi.smul_apply, theta_const_eq_translate s, theta_const_eq_translate s, smul_eq_mul, mul_assoc]
  exact key b

end PeriodLatticeRealization
