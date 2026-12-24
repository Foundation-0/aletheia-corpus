/- Reading edition
Proves that torsion of bounded order is fixed by automorphisms fixing a finite set, and
assembles a Galois representation on rational points modulo the lattice compatible with
the theta structure.
-/

import P.AdditionalResults.G.GroupActionOnAdditiveQuotient
import P.AdditionalResults.R.RationalLatticeLiftsAndThetaInvariance
import P.AdditionalResults.A.AlgebraicThetaRealizationData
import P.AdditionalResults.G.GaloisActionOnThetaTorsionPoints

namespace Jacobian2.J

open Matrix AbelianVarietyArithmetic ThetaArithmetic ThetaArithmetic.T Torsion5 Transcendence.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ} {M : ComplexSubfield}
  {e : AlgNumbers →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (V (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))}

theorem exists_finset_fixing_torsion {j : V (Fin g) →+ A} {φ : AbelianVarietyArithmetic.Invariant2 (e '' M) →* Module.End ℤ A} (h : GaloisUniformization Ω j φ)
    {n : ℕ} (hn : n ≠ 0) : ∃ S : Finset AlgNumbers, ∀ σ : AbelianVarietyArithmetic.Invariant2 (e '' M), (∀ z ∈ S, σ.1 (e z) = e z) →
      ∀ a : RatCharSpace (Fin g), n • a ∈ intLattice _ → φ σ (j (withTensor a)) = j (withTensor a) := by
  classical
  obtain ⟨-, m, m0, k₂⟩ := h.ker
  have n0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  let f : ((Fin g → ℤ) × (Fin g → ℤ)) →+ A := AddMonoidHom.mk' (fun l => j ((n : ℝ)⁻¹ • localShiftPoint l))
    fun a b => by
      rw [← map_add, ← smul_add]
      congr 2
      ext <;> simp [localShiftPoint]
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := (Fin g → ℤ) × (Fin g → ℤ))
  choose S hS using fun l => h.tor (m * n) (f l) (mul_ne_zero m0 hn) (by
    change (m * n) • j _ = 0
    rw [← map_nsmul, mul_smul, ← Nat.cast_smul_eq_nsmul ℝ n, smul_inv_smul₀ n0]
    exact k₂ _ (mem_lattice_iff_eq_integral_shift.2 ⟨l, rfl⟩))
  refine ⟨s.biUnion S, fun σ hσ a ha => ?_⟩
  obtain ⟨l, hl⟩ := mem_lattice_iff_eq_integral_shift.1 (nsmul_cast_mem_lattice_iff.2 ha)
  have e₁ : (φ σ).comp f.toIntLinearMap = f.toIntLinearMap := LinearMap.ext_on hs fun x hx =>
    hS x σ fun z hz => hσ z (Finset.mem_biUnion.2 ⟨x, hx, hz⟩)
  have e₂ : f l = j (withTensor a) := by
    change j _ = _
    rw [← hl, ← Nat.cast_smul_eq_nsmul ℝ n, inv_smul_smul₀ n0]
  rw [← e₂]
  exact LinearMap.congr_fun e₁ l

theorem GaloisUniformization.exists_arithmetic_theta_model [NumberField M] {j : V (Fin g) →+ A} {φ : AbelianVarietyArithmetic.Invariant2 (e '' M) →* Module.End ℤ A}
    (h : GaloisUniformization Ω j φ) : ∃ (c : ℂ) (E θ : _) (M' : ComplexSubfield) (_ : NumberField M')
      (Φ : absoluteGaloisGroup M' →* AddMonoid.End (RatCharSpace (Fin g) ⧸ intLattice (Fin g))), M ≤ M' ∧ c ≠ 0 ∧ ArithmeticThetaValues e Ω c E θ ∧
      ContinuousTorsionAction E θ Φ ∧ ∀ (γ : absoluteGaloisGroup M') (σ : AbelianVarietyArithmetic.Invariant2 (e '' M)), (∀ z, σ.1 (e z) = e (γ.1 z)) →
        ∀ a a' : RatCharSpace (Fin g), φ σ (j (withTensor a)) = j (withTensor a') → Φ γ a = a' := by
  classical
  have : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨S₀, law⟩ := h.extendedGroupLaw
  have k₁ := h.ker.1
  let π : RatCharSpace (Fin g) →+ A := j.comp (rationalToRealAddHom g)
  have hπ : ∀ a, π a = j (withTensor a) := fun _ => rfl
  have hSymEq : ∀ a b : RatCharSpace (Fin g), (sym (withTensor a) (withTensor b) : ℂ) = (hyPolar a b : ℚ) := fun a b => by
    simp [sym, hyPolar, withTensor, dotProduct]
  have key : ∀ σ : AbelianVarietyArithmetic.Invariant2 (e '' M), (∀ z ∈ S₀, σ.1 (e z) = e z) →
      ∀ K n : ℕ, K ≠ 0 → n ≠ 0 → (∀ b, (2 * K ^ 2) • b ∈ intLattice _ → φ σ (π b) = π b) →
      ∃ (U : RatCharSpace (Fin g) →ₗ[ℚ] RatCharSpace (Fin g)) (d : ℂ), (∀ l ∈ intLattice _, U l ∈ intLattice _) ∧
        (∀ a, K • a ∈ intLattice _ → σ.1 (thetaChar Ω (withTensor a)) = d * thetaChar Ω (withTensor a)) ∧ ∀ a, n • a ∈ intLattice _ →
          φ σ (π a) = π (U a) ∧ σ.1 (thetaChar Ω (withTensor a)) = d * thetaChar Ω (withTensor (U a)) ∧
            ∀ b, n • b ∈ intLattice _ → σ.1 (ex (hyPolar a b)) = ex (hyPolar (U a) (U b)) := fun σ h₁ K n K0 n0 h₃ => by
    obtain ⟨U, d, u₁, hMaxAtTriple⟩ := law σ h₁ (n * (2 * K ^ 2)) (by positivity)
    obtain ⟨U', v₁, v₂⟩ := exists_rational_lattice_map u₁
    have u₃ : ∀ a, (n * (2 * K ^ 2)) • a ∈ intLattice _ → φ σ (π a) = π (U' a) := fun a ha => by
      rw [hπ, hπ, v₁, (hMaxAtTriple _ (nsmul_cast_mem_lattice_iff.2 ha)).1]
    have up : ∀ {c : ℕ} {a : RatCharSpace (Fin g)}, c ∣ n * (2 * K ^ 2) → c • a ∈ intLattice _ →
        (n * (2 * K ^ 2)) • a ∈ intLattice _ := fun ⟨x, hx⟩ ha => by
      rw [hx, mul_comm, mul_smul]
      exact nsmul_mem ha _
    refine ⟨U', d, v₂, fun a ha => ?_, fun a ha => ⟨u₃ a (up (dvd_mul_right _ _) ha),
      v₁ a ▸ (hMaxAtTriple _ (nsmul_cast_mem_lattice_iff.2 (up (dvd_mul_right _ _) ha))).2.1, fun b hb => ?_⟩⟩
    · rw [(hMaxAtTriple _ (nsmul_cast_mem_lattice_iff.2 (up ⟨n * 2 * K, by ring⟩ ha))).2.1, ← v₁,
        theta_eq_of_torsion_congruence h.sg K0 (fun b hb => ?_) ha]
      refine cast_mem_lattice_iff.1 (k₁ (AddMonoidHom.mem_ker.2 ?_))
      rw [← hπ, map_sub, ← u₃ b (up (dvd_mul_left _ _) hb), h₃ b hb, sub_self]
    · rw [← hSymEq, ← hSymEq, v₁, v₁]
      exact (hMaxAtTriple _ (nsmul_cast_mem_lattice_iff.2 (up (dvd_mul_right _ _) ha))).2.2 _
        (nsmul_cast_mem_lattice_iff.2 (up (dvd_mul_right _ _) hb))
  have triv : ∀ σ : AbelianVarietyArithmetic.Invariant2 (e '' M), (∀ z, σ.1 (e z) = e z) → ∀ a, φ σ (π a) = π a :=
    fun σ hσ a => by
      obtain ⟨n, n0, hn⟩ := RationalLattice.exists_int_matrix_multiple a
      obtain ⟨S, hS⟩ := exists_finset_fixing_torsion h n0
      exact hS σ (fun z _ => hσ z) a hn
  obtain ⟨x₀, x1, hNeAt⟩ := dense_isRat.exists_mem_open (isOpen_ne_fun h.sg.holomorphic.continuous2
    continuous_const) (Function.ne_iff.1 h.sg.thetaChar_ne_zero)
  obtain ⟨a₀, rfl⟩ := RationalLattice.exists_rational_preimage x1
  replace hNeAt : thetaChar Ω (withTensor a₀) ≠ 0 := hNeAt
  obtain ⟨n₀, n0, hn⟩ := RationalLattice.exists_int_matrix_multiple a₀
  choose θ hθ using fun a : RatCharSpace (Fin g) => mem_range_of_fixed_by_all_aut e (x := thetaChar Ω (withTensor a) / thetaChar Ω (withTensor a₀)) fun σ hσ => by
    obtain ⟨k, hkMem, hk⟩ := RationalLattice.exists_int_matrix_multiple a
    let σ' : AbelianVarietyArithmetic.Invariant2 (e '' M) := ⟨σ, by rintro _ ⟨z, -, rfl⟩; exact hσ z⟩
    obtain ⟨U, d, -, u, -⟩ := key σ' (fun z _ => hσ z) (k * n₀) 1 (mul_ne_zero hkMem n0) one_ne_zero
      fun b _ => triv σ' hσ b
    have hSigmaK : σ _ = _ := u a (by rw [mul_comm, mul_smul]; exact nsmul_mem hk _)
    have hSigmaN : σ _ = _ := u a₀ (by rw [mul_smul]; exact nsmul_mem hn _)
    have d0 : d ≠ 0 := fun c => (map_ne_zero σ).2 hNeAt (by rw [hSigmaN, c, zero_mul])
    rw [map_div₀, hSigmaK, hSigmaN, mul_div_mul_left _ _ d0]
  choose E hE using fun t : ℚ => mem_range_of_is_algebraic e (x := ex t)
    (let _ := e.toAlgebra; (PiIExponential.isAlgebraic_ex_rat t).tower_top AlgNumbers)
  obtain ⟨S, hS⟩ := exists_finset_fixing_torsion h (n := 2 * n₀ ^ 2) (by positivity)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ((S₀ ∪ S : Finset AlgNumbers) : Set AlgNumbers)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨M', _, le, hM⟩ : ∃ (M' : ComplexSubfield) (_ : NumberField M'), M ≤ M' ∧ ∀ z ∈ S₀ ∪ S, z ∈ M' :=
    ⟨M ⊔ IntermediateField.adjoin ℚ ((S₀ ∪ S : Finset AlgNumbers) : Set AlgNumbers), ⟨⟩, le_sup_left, fun z hz =>
      (le_sup_right : _ ≤ M ⊔ _) (IntermediateField.subset_adjoin _ _ hz)⟩
  choose s hs using fun γ : absoluteGaloisGroup M' => show ∃ σ : AbelianVarietyArithmetic.Invariant2 (e '' M), ∀ z, σ.1 (e z) = e (γ.1 z) by
    obtain ⟨σ, hσ⟩ := extend_field_aut_to_complex e γ.1
    exact ⟨⟨σ, by rintro _ ⟨z, hz, rfl⟩; rw [hσ, γ.2 z (le hz)]⟩, hσ⟩
  have ind : ∀ (σ σ' : AbelianVarietyArithmetic.Invariant2 (e '' M)), (∀ z, σ.1 (e z) = σ'.1 (e z)) →
      ∀ a, φ σ (π a) = φ σ' (π a) := fun σ σ' q a => by
    have := triv (σ'⁻¹ * σ) (fun z => by
      change σ'.1.symm (σ.1 (e z)) = _
      rw [q, RingEquiv.symm_apply_apply]) a
    conv_rhs => rw [← this, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  have lw : ∀ (γ : absoluteGaloisGroup M') (N : ℕ), N ≠ 0 → ∃ U, IsCompatibleTorsionAction E θ γ.1 N U ∧
      ∀ a : RatCharSpace (Fin g), N • a ∈ intLattice _ → φ (s γ) (π a) = π (U a) := fun γ N hNNeZero7 => by
    obtain ⟨U, d, u₁, hMaxAtTriple, u₃⟩ := key (s γ)
      (fun z hz => by rw [hs, γ.2 z (hM z (Finset.mem_union_left _ hz))]) n₀ N n0 hNNeZero7
      fun b hb => hS _ (fun z hz => by rw [hs, γ.2 z (hM z (Finset.mem_union_right _ hz))]) b hb
    have d0 : d ≠ 0 := fun c => (map_ne_zero (s γ).1).2 hNeAt (by rw [hMaxAtTriple a₀ hn, c, zero_mul])
    refine ⟨U, ⟨u₁, fun a ha => ⟨e.injective ?_, fun b hb => e.injective ?_⟩⟩,
      fun a ha => (u₃ a ha).1⟩
    · rw [← hs, hθ, hθ, map_div₀, (u₃ a ha).2.1, hMaxAtTriple a₀ hn, mul_div_mul_left _ _ d0]
    · rw [← hs, hE, hE]
      exact (u₃ a ha).2.2 b hb
  have ex' : ∀ (γ : absoluteGaloisGroup M') a, ∃ a', φ (s γ) (π a) = π a' ∧ (a ∈ intLattice _ → a' ∈ intLattice _) := fun γ a => by
    obtain ⟨N, hNNeZero7, hN⟩ := RationalLattice.exists_int_matrix_multiple a
    obtain ⟨U, u1, hUProp⟩ := lw γ N hNNeZero7
    exact ⟨U a, hUProp a hN, u1.1 a⟩
  let α : absoluteGaloisGroup M' → π.range →+ π.range := fun γ =>
    ((φ (s γ)).toAddMonoidHom.comp π.range.subtype).codRestrict _ (by
      rintro ⟨_, a, rfl⟩
      obtain ⟨a', q, -⟩ := ex' γ a
      exact ⟨a', q.symm⟩)
  obtain ⟨Φ, hΦ⟩ := exists_quotient_action_of_lifts (L := intLattice (Fin g)) π.rangeRestrict
    (fun a ha => cast_mem_lattice_iff.1 (k₁ (congrArg Subtype.val ha :))) α
    (by
      rintro ⟨_, a, rfl⟩
      exact Subtype.ext (triv _ (hs 1) a))
    (by
      rintro γ γ' ⟨_, a, rfl⟩
      refine Subtype.ext ((ind _ (s γ * s γ') (fun z => ?_) a).trans (by rw [map_mul]; rfl))
      change _ = (s γ).1 ((s γ').1 _)
      rw [hs, hs, hs]
      rfl)
    fun γ a => (ex' γ a).imp fun a' q => ⟨Subtype.ext q.1, q.2⟩
  replace hΦ : ∀ γ (a a' : RatCharSpace (Fin g)), φ (s γ) (π a) = π a' → Φ γ a = a' :=
    fun γ a a' q => hΦ γ a a' (Subtype.ext q)
  refine ⟨_, E, θ, M', inferInstance, Φ, le, hNeAt, ⟨h.sg, hE, fun a => by
    rw [hθ, mul_div_cancel₀ _ hNeAt]⟩, ⟨fun γ N hNNeZero7 => (lw γ N hNNeZero7).imp fun U u =>
      ⟨u.1, fun a ha => hΦ γ a _ (u.2 a ha)⟩, fun N hNNeZero7 => ?_⟩, fun γ σ q a a' c =>
      hΦ γ a a' ((ind _ σ (fun z => by rw [hs, q]) a).trans c)⟩
  obtain ⟨Z, hZProp⟩ := exists_finset_fixing_torsion h hNNeZero7
  refine ⟨Z, fun γ q y hy => ?_⟩
  induction y using QuotientAddGroup.induction_on with | H a => ?_
  exact hΦ γ a a (hZProp _ (fun z hz => by rw [hs, q z hz]) a
    ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy))

end Jacobian2.J
