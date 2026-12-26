/- Reading edition
Shows that for an abelian presentation and eightfold symplectic lattice equivalence, any
rational linear map realizing a suitable Galois automorphism on sufficiently divisible
torsion preserves 8-division vectors modulo the integer lattice after conjugation.
-/

import P.AdditionalResults.A.AbstractThetaCharacterAndTorsionPhase
import P.AdditionalResults.P.PeriodCompatibleBlockLinearMaps
import P.AdditionalResults.T.ThetaTransportUnderEightTorsionFixers
import P.AdditionalResults.E.EightfoldSelfDualLatticeConstruction

open AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 Matrix Module
noncomputable section
namespace diagonalEqualizer.stepFiber

variable {K M : ComplexSubfield} {A B C : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {ε : ℚ → AlgNumbers} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : RatCharSpace (Fin g) →+ Hypotheses.GeometricPoint2 A}
variable {T : RatCharSpace (EightCopies (Fin g)) ≃ₗ[ℚ] RatCharSpace (EightCopies (Fin g))} {l : ℕ}

theorem EightfoldSymplecticData.lift (h : TorsionUniformization A X π) (z : EightfoldSymplecticData π.ker T l) {γ : absoluteGaloisGroup K} (f : FixingAutomorphisms A ε γ) :
    ∃ c : ℕ, c ≠ 0 ∧ ∀ (N : ℕ) (U : RatCharSpace (Fin g) →ₗ[ℚ] RatCharSpace (Fin g)), c ∣ N →
      (∀ a, π (N • a) = 0 → γ • π a = π (U a) ∧
        ∀ b, π (N • b) = 0 → γ.1 (ε (hyPolar a b)) = ε (hyPolar (U a) (U b))) →
      ∀ a, 8 • a ∈ Torsion5.intLattice _ → T.symm (blockEndomorphism (fun _ : Fin 8 => U) (T a)) - a ∈ Torsion5.intLattice _ := by
  obtain ⟨k₁, m, m0, k₂⟩ := h.ker
  have t := X.mollify.thetaRel 2 le_rfl
  obtain ⟨c, hc⟩ : ∃ c, c = m * (m * 8) := ⟨_, rfl⟩
  have c0 : c ≠ 0 := by rw [hc]; positivity
  refine ⟨c, c0, fun N U ⟨d, hd⟩ u a ha => ?_⟩
  have lv : ∀ {j : ℕ} {a}, j ∣ c → π (j • a) = 0 → π (N • a) = 0 := fun ⟨i, p⟩ q => by
    rw [hd, p, mul_assoc, mul_comm, mul_smul, map_nsmul, q, smul_zero]
  have l1 : ∀ {a}, π a = 0 → π (N • a) = 0 := fun q => by rw [map_nsmul, q, smul_zero]
  have u1 : ∀ {a}, π a = 0 → π (U a) = 0 := fun q => by rw [← (u _ (l1 q)).1, q, smul_zero]
  have hEightKill : ∀ a, π (8 • a) = 0 → π (U a - a) = 0 := fun a q => by
    rw [map_sub, ← (u _ (lv ⟨m * m, by rw [hc]; ring⟩ q)).1, f.1 _ (map_nsmul π 8 a ▸ q), sub_self]
  obtain ⟨y, hy⟩ : ∃ y : RatCharSpace (Fin g) →ₗ[ℚ] RatCharSpace (Fin g), ∀ a, y (8 • a) = U a - a :=
    ⟨(8 : ℚ)⁻¹ • (U - LinearMap.id), fun a => by
      rw [map_nsmul, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      norm_num⟩
  convert z.keep y (fun x q => ?_) (fun x q b hb => ?_) _ ha using 1
  · refine T.injective (eq_of_blocks_eq fun i => ?_)
    rw [map_sub, T.apply_symm_apply, T.apply_symm_apply, map_sub, proj_block_map, proj_block_map, map_nsmul T,
      map_nsmul (blockProj i), hy]
  · obtain ⟨x, rfl⟩ := exists_nsmul_preimage (m := 8) (by decide) x
    exact hy x ▸ hEightKill x q
  obtain ⟨x, rfl⟩ := exists_nsmul_preimage (m := 8) (by decide) x
  have x1 : π (c • x) = 0 := by
    rw [hc, mul_smul, mul_smul]
    exact k₂ _ (mem_intLattice_of_integral_pairings fun w p => by
      simpa only [ratSymp_eq_bilinear, map_nsmul, LinearMap.smul_apply, smul_comm m 8] using q _ (k₂ w p))
  obtain ⟨b, rfl⟩ := exists_nsmul_preimage c0 b
  have hSmulZero : c • γ⁻¹ • π b = 0 := by rw [← smul_comm, ← map_nsmul, hb, smul_zero]
  obtain ⟨s, hs⟩ := h.jet_block_map_eq_top _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨c, Nat.pos_of_ne_zero c0, hSmulZero⟩)
  rw [← hs, ← map_nsmul] at hSmulZero
  have hSubZero : π (b - U s) = 0 := by
    rw [map_sub, ← (u _ (lv dvd_rfl hSmulZero)).1, hs, smul_inv_smul, sub_self]
  obtain ⟨v, hv⟩ := exists_nsmul_preimage (m := 8) (by decide) (c • s)
  obtain ⟨z₁, e₁⟩ := LatticeResidues.symplectic_pairing_integral (k₁ (u1 x1)) (k₁ hSubZero)
  obtain ⟨z₂, e₂⟩ := LatticeResidues.symplectic_pairing_integral (k₁ x1) (k₁ hSubZero)
  obtain ⟨z₃, e₃⟩ := q _ (hEightKill v (hv ▸ hSmulZero))
  obtain ⟨hQ, e₄⟩ := q _ hSmulZero
  have e₅ := (u x (lv dvd_rfl x1)).2 _ (l1 hSmulZero)
  have e₆ : hyPolar x (c • s) = hQ * (1 / 8) := by
    rw [← e₄, ratSymp_eq_bilinear (8 • x), map_nsmul (ratSympBilinear _), LinearMap.smul_apply, nsmul_eq_mul, ratSymp_eq_bilinear]
    ring
  rw [e₆, (LatticeResidues.character_int_mul_and_ne_zero t _ _).1, map_zpow₀, f.2, ← (LatticeResidues.character_int_mul_and_ne_zero t _ _).1, ← e₆] at e₅
  have e₇ : ε (hyPolar (U x) (U (c • s)) - hyPolar x (c • s)) = 1 := mul_right_cancel₀ (LatticeResidues.character_int_mul_and_ne_zero t 0 _).2
    (by rw [← t.add, sub_add_cancel, one_mul, e₅])
  obtain ⟨hEq, e₈⟩ := (ex_two_mul_eq_one_iff_integral _).1 ((X.hFinMod.ex _).symm.trans (by
    rw [two_mul, t.add, e₇, one_mul, map_one]))
  have hCongr := congrArg (fun w => hyPolar x (U w - w)) hv
  refine ⟨z₁ - z₂ - z₃ + hEq, ?_⟩
  simp only [hy]
  simp only [ratSymp_eq_bilinear, map_sub, map_nsmul, LinearMap.sub_apply, LinearMap.smul_apply] at e₁ e₂ e₃ e₈ hCongr ⊢
  simp only [nsmul_eq_mul] at e₁ e₂ e₃ e₈ hCongr ⊢
  push_cast at *
  linear_combination e₁ - e₂ - e₃ + e₈ - hCongr

end diagonalEqualizer.stepFiber

end
