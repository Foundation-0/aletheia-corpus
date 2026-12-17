/- Reading edition
Shows that Galois elements fixing four-torsion respect suitable kernel-preserving maps and
establishes projective compatibility of level-four theta coordinates under lattice
translations.
-/

import P.Heights.C.CanonicalHeightReductionStatements
import P.Heights.F.FiniteOrderCongruenceRigidity
import P.AdditionalResults.G.GaloisActionOnPeriodEndomorphisms
import P.AdditionalResults.P.PresentationImageTorsion
import P.AdditionalResults.P.PeriodCompatibleBlockLinearMaps
import P.AdditionalResults.R.RationalLatticeLiftsAndThetaInvariance
import P.AdditionalResults.R.RationalLatticeAndPadicValueGroup
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights2.P.FourTorsionGaloisCompatibility
open AbelianVarietyArithmetic ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 diagonalEqualizer diagonalEqualizer.stepFiber

theorem perm_apply_eq_of_fixes_torsion {K M : ComplexSubfield} {A : AbelianVariety3 K} {e : Q →+* ℂ} {ε : ℚ → Q} {g : ℕ} {X : Ab M e ε (Fin g)} {π : RatCharSpace (Fin g) →+ Hypotheses.GeometricPoint2 A} (h : TorsionUniformization A X π)
    (σ : absoluteGaloisGroup K) (f : ∀ P : Hypotheses.GeometricPoint2 A, 4 • P = 0 → σ • P = P) (u : diagonalEqualizer.stepFiber.endAlgebra X.Ω) (hu : ∀ a, π a = 0 → π (u.1 a) = 0) {a a' : RatCharSpace (Fin g)}
    (r : σ • π a = π a') : σ • π (u.1 a) = π (u.1 a') := by
  obtain ⟨α, fin, act⟩ := h.act2
  let O : AddSubgroup (diagonalEqualizer.stepFiber.endAlgebra X.Ω) :=
    { carrier := {u | ∀ a, π a = 0 → π (u.1 a) = 0}
      add_mem' := fun {x y} p q a z => by
        show π (x.1 a + y.1 a) = 0
        rw [map_add, p a z, q a z, add_zero]
      zero_mem' := fun _ _ => map_zero π
      neg_mem' := fun {x} p a z => by
        show π (-(x.1 a)) = 0
        rw [map_neg, p a z, neg_zero] }
  obtain ⟨n, n0, hn⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite (⟨α σ, σ, rfl⟩ : α.range))
  have hn' : α σ ^ n = 1 := congrArg Subtype.val hn
  have key : α σ u = u := by
    refine finite_order_congruent_four_eq_id (O := O) (fun x p => ?_) (fun x p => ?_) n n0.ne' (AddMonoidHom.mk' (α σ) (map_add _)) (fun x p => ?_) (fun x => ?_) u hu
    · have : (2 : ℚ) • x = 0 := by
        rw [← p, two_smul, two_nsmul]
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    · have k : ∀ b, π b = 0 → x.1 b = 0 := fun b z => by
        have q : ∀ k : ℕ, ∃ l : (Fin g → ℤ) × (Fin g → ℤ), x.1 b = 2 ^ k • ((fun i => (l.1 i : ℚ), fun i => (l.2 i : ℚ)) : RatCharSpace (Fin g)) := fun k => by
          obtain ⟨y, m, rfl⟩ := p k
          obtain ⟨l, e⟩ := Torsion5.RationalLattice.mem_int_lattice_iff.1 (h.ker.1 (m b z))
          exact ⟨l, by rw [← e]; rfl⟩
        exact Prod.ext (funext fun i => rat_eq_zero_of_all_two_pow_multiples fun k => (q k).elim fun l e => ⟨l.1 i, congrArg (·.1 i) e⟩)
          (funext fun i => rat_eq_zero_of_all_two_pow_multiples fun k => (q k).elim fun l e => ⟨l.2 i, congrArg (·.2 i) e⟩)
      refine Subtype.ext (LinearMap.ext fun b => ?_)
      obtain ⟨m, m0, z⟩ := exists_ne_zero_smul_map_eq_zero h b
      have := k (m • b) ((map_nsmul _ _ _).trans z)
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ] at this
      exact (smul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 m0)
    · refine ⟨(4 : ℚ)⁻¹ • (α σ x - x), fun b z => ?_, ?_⟩
      · have hSmulInv : 4 • (4 : ℚ)⁻¹ • b = b := by
          rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
          norm_num
        have q := act σ x p _ _ (f (π ((4 : ℚ)⁻¹ • b)) (by rw [← map_nsmul, hSmulInv, z]))
        rw [f _ (by rw [← map_nsmul, ← map_nsmul, hSmulInv, p b z])] at q
        show π ((4 : ℚ)⁻¹ • ((α σ x).1 b - x.1 b)) = 0
        rw [smul_sub, ← map_smul, ← map_smul, map_sub, ← q, sub_self]
      · show α σ x = _
        rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
        norm_num
    · show (α σ)^[n] x = x
      rw [← AlgEquiv.coe_pow, hn']
      rfl
  have := act σ u hu a a' r
  rwa [key] at this

theorem remaining_condition (periodPoints2 : MainStatement2) (projective_coordinates_of_three_term : ThetaCoordinateModelProperties) {h : ℕ} {e : Q →+* ℂ} {W : Matrix (Fin h) (Fin h) ℂ} {c : ℂ} {ε : ℚ → Q} {θ : RatCharSpace (Fin h) → Q} (hFinMod : ArithmeticThetaValues e W c ε θ)
    {a b : RatCharSpace (Fin h)} (l : a - b ∈ intLattice _) : NonzeroScalarProportional (levelThetaCoord 4 ε θ a) (levelThetaCoord 4 ε θ b) := by
  obtain ⟨-, T, _, x, τ, ρ, p⟩ := periodPoints2 h e W c ε θ hFinMod
  obtain ⟨-, q, -⟩ := projective_coordinates_of_three_term h e W c ε θ hFinMod T x τ ρ p
  have t : τ a = τ b := sub_eq_zero.1 ((map_sub τ a b).symm.trans (p.inj (((p.tor _).trans
    ((QuotientAddGroup.eq_zero_iff _).2 (cast_mem_lattice_iff.2 l))).trans (map_zero ρ).symm)))
  obtain ⟨s, s0, u⟩ := q a
  obtain ⟨s', s1, v⟩ := q b
  refine ⟨s / s', div_ne_zero s0 s1, ?_⟩
  rw [u, v, t, smul_smul, div_mul_cancel₀ _ s1]

end CanonicalHeights2.P.FourTorsionGaloisCompatibility

open AbelianVarietyArithmetic ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 diagonalEqualizer diagonalEqualizer.stepFiber CanonicalHeights2.P.FourTorsionGaloisCompatibility in
theorem CanonicalHeights2.P.preserves_pairing_of_additivity (periodPoints2 : CanonicalHeights2.MainStatement2) (projective_coordinates_of_three_term : CanonicalHeights2.ThetaCoordinateModelProperties) (level_four_theta_of_hermitian_lifts : CanonicalHeights2.ThetaGaloisLawOnTorsion) : CanonicalHeights2.GaloisCompatibleHomCoordinates := by
  intro K _ A m c s ψ hψ γ a a' r
  have hLCastNe : (s.l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 s.un.iso.ne
  obtain ⟨b, rfl⟩ : ∃ b, a = s.l • b := ⟨(s.l : ℚ)⁻¹ • a, by rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ hLCastNe]⟩
  obtain ⟨b', r'⟩ := s.un.exists_model_with_given_periods.exists_galois_image_lift (CanonicalHeights2.toAbsoluteGaloisGroup s.le γ) b
  have hDiffMem : ψ (a' - s.l • b') ∈ intLattice _ := hψ.2 _ (by rw [map_sub, map_nsmul, ← r, ← r', map_nsmul, smul_comm, sub_self])
  obtain ⟨N, hNPos, z⟩ := exists_ne_zero_smul_map_eq_zero s.un.exists_model_with_given_periods (s.l • b)
  have hNsmulMem : N • ψ (s.l • b) ∈ intLattice _ := map_nsmul ψ N _ ▸ hψ.2 _ ((map_nsmul _ _ _).trans z)
  obtain ⟨U, u1, hUSpec, hUBound⟩ := s.law γ N hNPos
  rw [(level_four_theta_of_hermitian_lifts _ _ _ _ _ _ s.hFinMod s.k fun t n n0 => (s.law t n n0).imp fun _ q => ⟨q.1, q.2.1, trivial⟩).2 γ N U _ hNPos u1 hUSpec hNsmulMem]
  refine remaining_condition periodPoints2 projective_coordinates_of_three_term s.hFinMod ?_
  have hLowMem : ψ (s.l • b') - U (ψ (s.l • b)) ∈ intLattice _ := s.un.low _ fun i => by
    have q := perm_apply_eq_of_fixes_torsion s.un.exists_model_with_given_periods (CanonicalHeights2.toAbsoluteGaloisGroup s.le γ) (fun P p => s.fix γ P (by rw [show 8 = 4 * 2 from rfl, mul_nsmul, p, smul_zero]))
      ⟨s.l • (s.φ i ∘ₗ ψ), nsmul_mem ((mem_centralizer_iff_period_compatible s.X.hFinMod.sg).2 (period_compatible_comp hψ.1 (s.un.iso.lin i))) _⟩ (fun x p => s.un.up _ (hψ.2 x p) i) r'
    rw [map_sub, map_sub, ← hUBound _ hNsmulMem i, map_nsmul ψ, map_nsmul ψ, map_nsmul (s.φ i), map_nsmul (s.φ i)]
    exact sub_eq_zero.2 q.symm
  have := add_mem hDiffMem hLowMem
  rwa [map_sub, sub_add_sub_cancel] at this
