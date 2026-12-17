/- Reading edition
Shows that the standard lattice has integral symplectic pairings, that vectors with
nonzero multiples in the lattice have rational coordinates, and that the pairing is
nondegenerate.
-/

import P.Heights.C.CanonicalHeightReductionStatements
import P.Heights.H.HermitianFormsFromImaginaryParts
import P.AdditionalResults.L.LevelTwoThetaNondegeneracy
import P.AdditionalResults.T.ThetaGrowthAndHermitianPositivity
set_option autoImplicit false

open AbelianVarietyArithmetic ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 diagonalEqualizer diagonalEqualizer.stepFiber Matrix
namespace CanonicalHeights2.P.WittMultiIndex
variable {g : ℕ}

theorem exists_shift_point_of_mem_lattice {a : V (Fin g)} (h : a ∈ standardLattice2 g) : ∃ l, localShiftPoint l = a := by
  induction h using AddSubgroup.closure_induction with
  | mem _ h => exact h
  | zero => exact ⟨0, by ext <;> simp [localShiftPoint]⟩
  | add _ _ _ _ a b =>
    obtain ⟨l, rfl⟩ := a
    obtain ⟨l', rfl⟩ := b
    exact ⟨l + l', by ext <;> simp [localShiftPoint]⟩
  | neg _ _ a =>
    obtain ⟨l, rfl⟩ := a
    exact ⟨-l, by ext <;> simp [localShiftPoint]⟩

theorem int {a b : V (Fin g)} (h : a ∈ standardLattice2 g) (k : b ∈ standardLattice2 g) : ∃ n : ℤ, sym a b = n := by
  obtain ⟨l, rfl⟩ := exists_shift_point_of_mem_lattice h
  obtain ⟨l', rfl⟩ := exists_shift_point_of_mem_lattice k
  exact ⟨l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1, by simp [sym, localShiftPoint, dotProduct]⟩

theorem embed2 {b : V (Fin g)} {n : ℕ} (z : n ≠ 0) (h : n • b ∈ standardLattice2 g) : ∃ a, Torsion5.withTensor a = b := by
  obtain ⟨l, e⟩ := exists_shift_point_of_mem_lattice h
  have z' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 z
  refine ⟨(fun i => l.1 i / n, fun i => l.2 i / n), Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
  · have : (l.1 i : ℝ) = n • b.1 i := congrFun (congrArg Prod.fst e) i
    simp [Torsion5.withTensor, this, z']
  · have : (l.2 i : ℝ) = n • b.2 i := congrFun (congrArg Prod.snd e) i
    simp [Torsion5.withTensor, this, z']

theorem eq_zero_of_sym_eq_zero {a : V (Fin g)} (h : ∀ b, sym a b = 0) : a = 0 :=
  Prod.ext (dotProduct_self_eq_zero.1 (by simpa [sym] using h (0, a.1))) (dotProduct_self_eq_zero.1 (by simpa [sym] using h (a.2, 0)))

end CanonicalHeights2.P.WittMultiIndex

open CanonicalHeights2 CanonicalHeights2.P.WittMultiIndex in
theorem CanonicalHeights2.P.degree_le_of_bounded_shear (period_matrices_of_integral_pairing : CanonicalHeights2.IntegralPolarizationPeriodReduction) (exists_model_with_given_periods : CanonicalHeights2.ArithmeticPeriodModelExists) (theta_data_of_period_lattice_map : CanonicalHeights2.LevelFourThetaPullback) (alg : CanonicalHeights2.ThetaAlgebraicityFromTorsion) (canonical_height_le_of_form_relation : CanonicalHeights2.CanonicalHeightComparisonOfForms) (periodPoints2 : CanonicalHeights2.MainStatement2) : CanonicalHeights2.CanonicalHeightBoundForInducedHom := by
  intro K _ A m c s T _ x τ ρ p ψ _ f C ind ⟨N, hN, hNSpec⟩ P
  obtain ⟨H, ϑ, hThetaSpec, hs, ne, val, inj, -⟩ := s.emb.exceptionRateNNReal
  have hBase := s.emb.base
  have hSurjective : ∀ {h : ℕ} {Ω : Matrix (Fin h) (Fin h) ℂ}, CellAssignment Ω → Function.Surjective (remaining_condition Ω) := fun q => q.exists_differential_equiv_rat.elim fun E e => e ▸ E.surjective
  have hThetaProp : ∀ {h : ℕ} {Ω : Matrix (Fin h) (Fin h) ℂ} {N : Matrix (Fin h) (Fin A.dim) ℂ} {ϑ : (Fin A.dim → ℂ) → LayeredIndex (Fin h) 4 → ℂ}, CellAssignment Ω →
      (∀ z b, remaining_condition Ω b = N *ᵥ z → ∃ κ : ℂ, κ ≠ 0 ∧ ϑ z = κ • scaledTranslatedThetaChar 4 Ω b) → ∀ z, ϑ z ≠ 0 := fun q v z => by
    obtain ⟨b, r⟩ := hSurjective q _
    obtain ⟨κ, k, t⟩ := v z b r
    rw [t]
    exact smul_ne_zero k (q.thetaTorsion_ne_zero ⟨2, rfl⟩ (by norm_num) b)
  obtain ⟨E, hE⟩ := s.emb.tr.sg.exists_differential_equiv_rat
  have hInvApply : ∀ z, remaining_condition s.X.Ω (E.symm z) = z := fun z => (congrFun hE _).symm.trans (E.apply_symm_apply z)
  have hb : ∀ l ∈ s.Λ, ∃ b ∈ standardLattice2 _, remaining_condition s.W b = N *ᵥ l := fun l m => (hSurjective s.hFinMod.sg (N *ᵥ l)).imp fun b q =>
    ⟨(QuotientAddGroup.eq_zero_iff b).1 ((ind N hN l 0 b ((hBase.ker.1 l).2 m) q).symm.trans (by rw [map_zero, map_zero])), q⟩
  obtain ⟨H', hHNewSpec, hHPrimeAux, hs', v'⟩ := theta_data_of_period_lattice_map _ _ s.Λ s.W N s.hFinMod.sg hb
  have hz : ∀ z w, (star w ⬝ᵥ H *ᵥ z).im = sym (E.symm z) (E.symm w) := fun z w => by rw [← hs, hInvApply, hInvApply, hermitianForm]
  obtain ⟨Ω, N', n, sg, dt, n0, hAdjointPairs, hkAddTwo, h2⟩ := period_matrices_of_integral_pairing _ s.Λ ((16 * C + 1) • H - H') hBase.localShiftPoint (posDef_succ_smul_sub_of_form_le (16 * C) (hThetaSpec.scaled_adjoint_product_nonneg hBase.localShiftPoint fun e => ne 0 (congrFun e 0)).1 (fun z q =>
      E.symm.map_eq_zero_iff.1 (eq_zero_of_sym_eq_zero fun b => by rw [← E.symm_apply_apply b, ← hz, q, dotProduct_zero, Complex.zero_im])) hHPrimeAux.hHerm2 fun z => by
      obtain ⟨b, r⟩ := hSurjective s.hFinMod.sg (N *ᵥ z)
      obtain ⟨b', r'⟩ := hSurjective s.hFinMod.sg (N *ᵥ (Complex.I • z))
      have t := hNSpec (E.symm z) (E.symm (Complex.I • z)) b b' (by rw [hInvApply, hInvApply]) (by rw [hInvApply, r]) (by rw [hInvApply, r'])
      refine (hs' _ _ _ _ r' r).trans_le ?_
      rw [hz]
      push_cast
      linarith) fun l q l' q' => by
    obtain ⟨b, o, r⟩ := hb l q
    obtain ⟨b', o', r'⟩ := hb l' q'
    obtain ⟨i, e⟩ := int o o'
    obtain ⟨i', e'⟩ := int (s.emb.tr.ker.1 ((s.emb.inducedMap.1 (E.symm l)).1 ((hInvApply l).symm ▸ q))) (s.emb.tr.ker.1 ((s.emb.inducedMap.1 (E.symm l')).1 ((hInvApply l').symm ▸ q')))
    have t := hs' _ _ _ _ r r'
    rw [hermitianForm] at t
    refine ⟨(16 * C + 1) * i' - 16 * i, ?_⟩
    rw [hermitianForm, (ratio_scalar_descends _ _ _ _ _).2, t, hz, e, e']
    push_cast
    ring
  obtain ⟨E', hEquiv⟩ := sg.exists_differential_equiv_rat
  obtain ⟨j, hj⟩ : ∃ j : V (Fin A.dim) →+ KernelTestBounds (mollify A) s.e, ∀ a, j a = s.j (E.symm (N' *ᵥ remaining_condition Ω a)) :=
    ⟨AddMonoidHom.mk' (fun a => s.j (E.symm (N' *ᵥ remaining_condition Ω a))) fun a b => by rw [← hEquiv, map_add, mulVec_add, map_add, map_add], fun _ => rfl⟩
  have hjZeroIff : ∀ a, j a = 0 ↔ N' *ᵥ remaining_condition Ω a ∈ s.Λ := fun a => by rw [hj, ← s.emb.inducedMap.1, hInvApply]
  obtain ⟨U, t, w, N₀, ex, d₀, h₀⟩ := s.emb.tr.exp
  obtain ⟨M, _, X, π, e, -⟩ := exists_model_with_given_periods K (mollify A) s.e s.ε _ Ω j s.hFinMod.ex ⟨s.emb.tr.dim, sg, ⟨fun a h => hAdjointPairs a ((hjZeroIff a).1 h), n, n0, fun l h => (hjZeroIff _).2 (hkAddTwo l h)⟩,
    U, t, w, N₀ * N', ex, (det_mul N₀ N').trans_ne (mul_ne_zero d₀ dt), fun a => by rw [hj, h₀, hInvApply, mulVec_mulVec]⟩
  obtain ⟨-, T', _, x', τ', ρ', p'⟩ := periodPoints2 _ s.e Ω X.c s.ε X.θ (e ▸ X.hFinMod)
  have hMulVecInv : ∀ z, N' *ᵥ (N'⁻¹ *ᵥ z) = z := fun z => by rw [mulVec_mulVec, mul_nonsing_inv _ dt.isUnit, one_mulVec]
  obtain ⟨H₂, hH2Spec, hAlgAux2, hs₂, v₂⟩ := theta_data_of_period_lattice_map _ _ s.Λ Ω N'⁻¹ sg fun l m => (hSurjective sg _).imp fun b q => ⟨hAdjointPairs b (by rwa [q, hMulVecInv]), q⟩
  have al := alg _ _ s.e s.Λ s.u hBase _ _ H H₂ ϑ hH2Spec s.y hThetaSpec hAlgAux2 (fun z => ⟨ne z, hThetaProp sg v₂ z⟩) val inj fun z i i0 q => by
    obtain ⟨b, r⟩ := hSurjective sg (N'⁻¹ *ᵥ z)
    obtain ⟨κ, -, k⟩ := v₂ z b r
    obtain ⟨a, rfl⟩ := embed2 (b := b) i0 (hAdjointPairs _ (by rwa [← hEquiv, map_nsmul, hEquiv, r, mulVec_smul, hMulVecInv]))
    obtain ⟨c', k'⟩ := p'.val _ _ (p'.tor a)
    exact ⟨κ * c', x' (τ' a), by rw [k, k', smul_smul]⟩
  choose z hz' using hBase.jet_block_map_eq_top
  choose c' y hy using fun a => al _ a (hz' a)
  have q := canonical_height_le_of_form_relation _ _ s.e s.Λ s.u hBase _ _ _ H' H₂ H (x ∘ f) y s.y 16 (16 * (16 * C + 1)) ⟨hHNewSpec, hHPrimeAux, hThetaProp s.hFinMod.sg v', fun z a o => by
      obtain ⟨b, r⟩ := hSurjective s.hFinMod.sg (N *ᵥ z)
      obtain ⟨κ, -, k⟩ := v' z b r
      obtain ⟨c', k'⟩ := p.val _ _ (ind N hN z a b o r)
      exact ⟨κ * c', by rw [k, k', smul_smul]; rfl⟩⟩ ⟨hH2Spec, hAlgAux2, hThetaProp sg v₂, fun w a o => by
      obtain ⟨χ, -, k⟩ := hAlgAux2.remaining_condition (w - z a) ((hBase.ker.1 _).1 (by simpa using s.u.sub_mem o (hz' a)))
      have := k (z a)
      rw [add_sub_cancel, hy, smul_smul] at this
      exact ⟨_, this⟩⟩ ⟨ϑ, hThetaSpec, ne, val⟩ (by
      have : H₂ = 16 • ((16 * C + 1) • H - H') := CanonicalHeights2.P.WittMultiIndex.ext fun z w => by
        obtain ⟨b, r⟩ := hSurjective sg (N'⁻¹ *ᵥ z)
        obtain ⟨b', r'⟩ := hSurjective sg (N'⁻¹ *ᵥ w)
        refine (hs₂ _ _ _ _ r r').trans ?_
        rw [(ratio_scalar_descends _ _ 0 _ _).1, h2, r, r', hMulVecInv, hMulVecInv, hermitianForm, Nat.cast_ofNat]
      rw [this, smul_sub, mul_smul, add_sub_cancel]) P
  have r : canonicalHeight3 (ht ∘ x ∘ f) P = canonicalHeight3 (ht ∘ x) (f P) := by simp only [canonicalHeight3, Function.comp_apply, map_nsmul]
  rw [r] at q
  push_cast at q
  linarith
