/- Reading edition
Constructs Hermitian theta data compatible with Galois conjugation and uses theta
transformation laws to prove preservation of a period form up to a character.
-/

import P.Periods.P.ProjectiveCoordinatesAndTorsionIndices
import P.Periods.G.GaloisCompatiblePeriodRepresentations
import P.Periods.T.ThetaProportionalityAndPeriodMatrices

namespace PeriodLatticeRealization

open private exp_multiplier_increments_commute continuous_of_smul_eq_nonzero from P.Periods.T.ThetaProportionalityAndPeriodMatrices
open private cyclotomic_compat_of_lift_congruences from P.Periods.C.CyclotomicCompatibilityOfPeriodForms

section
open Matrix AbelianVarietyArithmetic ThetaArithmetic ThetaArithmetic.T Torsion5 Transcendence.K Jacobian2 Jacobian2.J Jacobian2.J.GaloisTorsion diagonalEqualizer diagonalEqualizer.stepFiber
open IntegralBilinearForms (standardProductBasis standard_product_basis_mem_lattice hbStep bilin_eq_of_nsmul_basis_eq)

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : ComplexSubfield} {e : AlgNumbers →+* ℂ} {C : Type} [AddCommGroup C]
  {j : V (Fin g) →+ C} {σ : RingAut ℂ} {φ : AbelianVarietyArithmetic.Invariant2 (e '' K) →* Module.End ℤ C}

private theorem exists_hermitian_pair_consistency (h : GaloisUniformization Ω j φ) (hσ : ∀ z ∈ K, σ (e z) = e z) :
    ∃ (H : Matrix (Fin g) (Fin g) ℂ) (B : LinearMap.BilinForm ℝ (V (Fin g))) (u : V (Fin g) → LayeredIndex (Fin g) 4 → ℂ),
      H.IsHermitian ∧ (∀ a b, B a b = (hermitianForm H (remaining_condition Ω a) (remaining_condition Ω b)).im) ∧ Continuous u ∧
      (∀ l, j l = 0 → ∀ a, u (a + l) =
        Complex.exp (Real.pi * (hermitianForm H (remaining_condition Ω a) (remaining_condition Ω l) + hermitianForm H (remaining_condition Ω l) (remaining_condition Ω l) / 2)) • u a) ∧
      (∀ a a', φ ⟨σ, smul_up_eq_self hσ⟩ (j a) = j a' → ∃ c : ℂ, (fun b => σ (scaledTranslatedThetaChar 4 Ω a b)) = c • u a') ∧ ThetaCompatible j φ B σ := by
  classical
  obtain ⟨P, hP⟩ := h.sg.exists_differential_equiv_rat
  obtain ⟨m, m0, hm⟩ := h.ker.2
  let Λ : AddSubgroup (Fin g → ℂ) := j.ker.map P.toLinearEquiv.toLinearMap.toAddMonoidHom
  have lt : IsFullLattice2 Λ := by
    refine ⟨discreteTopology_iff_isOpen_singleton_zero.2 ?_, eq_top_iff.2 fun z _ => ?_⟩
    · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
        (P.symm.continuous.comp (continuous_subtype_val (p := (· ∈ Λ)))) using 1
      ext ⟨_, a, ha, rfl⟩
      obtain ⟨l, rfl⟩ := ThetaMultiplierCorrection.mem_lattice_iff_exists_shift (h.ker.1 ha)
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Function.comp_apply, mem_ball_zero_iff,
        Subtype.ext_iff]
      change P (localShiftPoint l) = 0 ↔ ‖P.symm (P (localShiftPoint l))‖ < 1
      rw [P.symm_apply_apply, map_eq_zero_iff P P.injective]
      refine ⟨fun e => by simp [e], fun e => ?_⟩
      have k : ∀ x : ℤ, ‖(x : ℝ)‖ < 1 → (x : ℝ) = 0 := fun x hx => by
        rw [Real.norm_eq_abs] at hx
        exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast hx)
      exact Prod.ext (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e))
        (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e))
    · obtain ⟨a, rfl⟩ := P.surjective z
      rw [← (standardProductBasis g).sum_repr a, map_sum]
      refine sum_mem fun i _ => ?_
      rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 m0 : (m : ℝ) ≠ 0) (standardProductBasis g i), map_smul, map_smul,
        Nat.cast_smul_eq_nsmul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, hm _ (standard_product_basis_mem_lattice i), rfl⟩))
  let G : AddSubgroup ((Fin g → ℂ) × V (Fin g)) :=
    ((φ ⟨σ, smul_up_eq_self hσ⟩).toAddMonoidHom.comp (j.comp (AddMonoidHom.snd _ _))).eqLocus
      (j.comp (P.symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.fst _ _)))
  have hMemG {z a} : (z, a) ∈ G ↔ φ ⟨σ, smul_up_eq_self hσ⟩ (j a) = j (P.symm z) := Iff.rfl
  have cg : ConjugateThetaData Ω σ Λ j.ker G := ⟨h.sg, lt, h.ker,
    fun z => (exists_related_image_and_preimage h hσ (P.symm z)).2.imp fun _ k => k.2,
    fun a => (exists_related_image_and_preimage h hσ a).1.elim fun a' k => ⟨P a', hMemG.2 (by rw [P.symm_apply_apply, k.2])⟩,
    fun z => by
      rw [hMemG, map_zero, map_zero]
      exact ⟨fun k => ⟨_, k.symm, P.apply_symm_apply z⟩, by
        rintro ⟨l, hl, rfl⟩
        exact (hl.symm.trans (congrArg j (P.symm_apply_apply l).symm))⟩,
    fun a => by rw [hMemG, map_zero, map_zero, map_eq_zero_iff _ (inj _)]; rfl,
    fun x => (h.holomorphic ⟨σ, smul_up_eq_self hσ⟩ x).imp fun q k => k.mono fun z k => ⟨k.1, fun a c =>
      k.2 a _ c (hP ▸ P.apply_symm_apply z)⟩⟩
  obtain ⟨H, ϑ, hComparison, hBoundedDef, hScalarsFormula, hEvalNeg⟩ := cg.normalize_to_quadric
  let A : LinearMap.BilinForm ℝ (V (Fin g)) := LinearMap.mk₂ ℝ (fun a b => (hermitianForm H (P a) (P b)).im)
    (fun _ _ _ => by simp [hermitianForm, mulVec_add]) (fun _ _ _ => by simp [hermitianForm, mulVec_smul])
    (fun _ _ _ => by simp [hermitianForm]) fun _ _ _ => by simp [hermitianForm]
  have t0 : ϑ ≠ 0 := fun z => by
    obtain ⟨c, hc⟩ := hScalarsFormula 0 0 G.zero_mem
    exact (level_four_addition_law h.sg).ne 0 (funext fun b => by simpa [z] using congrFun hc b)
  have int : GaloisTorsion.Int j A := fun a ha b hb => (AuxIndex2.scaled_adjoint_product_nonneg hComparison lt t0).2.1 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  refine ⟨H, A, ϑ ∘ P, hComparison.hHerm2, fun a b => hP ▸ rfl, hComparison.diff.continuous.comp P.continuous,
    fun l hl a => (congrArg ϑ (map_add P a l)).trans (hP ▸ hBoundedDef (P l) ⟨l, hl, rfl⟩ (P a)),
    fun a a' k => hScalarsFormula _ a (hMemG.2 (by rw [P.symm_apply_apply, k])), pairing_consistent_of_linear_lift hσ int fun n n0 => ?_⟩
  obtain ⟨U, d, hU⟩ := hEvalNeg n n0
  have p (x) : P ((P.symm.toLinearEquiv.toLinearMap ∘ₗ U) x) = U x := P.apply_symm_apply _
  exact ⟨P.symm.toLinearEquiv.toLinearMap ∘ₗ U, fun a ha => ⟨⟨smul_up_eq_self hσ, (hU a ha).1⟩, fun b hb =>
    ((hU a ha).2.2 b hb).trans (by rw [← p a, ← p b]; rfl)⟩⟩

private theorem pair_consistency_of_continuous (h : GaloisUniformization Ω j φ) (hσ : ∀ z ∈ K, σ (e z) = e z) {w : V (Fin g) → LayeredIndex (Fin g) 4 → ℂ}
    (hw : Continuous w) (period : ∀ l, j l = 0 → ∀ a, w (a + 4 • l) = ex (16 * sym a (4 • l)) • w a)
    (k : ∀ a a', φ ⟨σ, smul_up_eq_self hσ⟩ (j a) = j a' → ∃ c : ℂ, (fun b => σ (scaledTranslatedThetaChar 4 Ω (4 • a) b)) = c • w (4 • a')) :
    ThetaCompatible j φ (hbStep g) σ := by
  obtain ⟨H, B, u, hHerm2, hB, hu, q₁, q₂, pair⟩ := exists_hermitian_pair_consistency h hσ
  obtain ⟨P, hP⟩ := h.sg.exists_differential_equiv_rat
  obtain ⟨m, m₀, hm⟩ := h.ker.2
  have factor (a') : w a' ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ u a' = c • w a' := by
    obtain ⟨a', rfl⟩ : ∃ x, 4 • x = a' := ⟨_, nsmul_inv_cast_smul four_ne_zero a'⟩
    obtain ⟨a, _, ha⟩ := (exists_related_image_and_preimage h hσ a').2
    obtain ⟨c, hc⟩ := k a a' ha
    obtain ⟨d, hd⟩ := q₂ (4 • a) (4 • a') (by rw [map_nsmul, map_nsmul, map_nsmul, ha])
    generalize 4 • a = a at hc hd
    have ne : (fun b => σ (scaledTranslatedThetaChar 4 Ω a b)) ≠ 0 := fun z =>
      h.sg.thetaTorsion_ne_zero (by decide) four_ne_zero a (funext fun b => by simpa using congrFun z b)
    have d₀ := left_ne_zero_of_smul (hd ▸ ne)
    exact ⟨right_ne_zero_of_smul (hc ▸ ne), d⁻¹ * c, mul_ne_zero (inv_ne_zero d₀) (left_ne_zero_of_smul (hc ▸ ne)),
      by rw [mul_smul, ← hc, hd, inv_smul_smul₀ d₀]⟩
  choose ne c c₀ hc using factor
  let β (l a : V (Fin g)) : ℂ := Real.pi * (hermitianForm H (remaining_condition Ω a) (remaining_condition Ω l) + hermitianForm H (remaining_condition Ω l) (remaining_condition Ω l) / 2) -
    Real.pi * Complex.I * (16 * sym a l)
  have hβ (l) : Continuous (β l) := by
    simp only [β, sym, hermitianForm, ← hP]
    fun_prop
  have mult {l} (hl : j l = 0) (a) : c (a + 4 • l) = Complex.exp (β (4 • l) a) * c a := by
    have e := hc (a + 4 • l)
    rw [q₁ _ (by rw [map_nsmul, hl, smul_zero]), period l hl, hc, smul_smul, smul_smul] at e
    rw [Complex.exp_sub, div_mul_eq_mul_div, eq_div_iff (Complex.exp_ne_zero _)]
    exact (smul_left_injective ℂ (ne _) e).symm
  refine bilin_eq_of_nsmul_basis_eq (A := B) (A' := hbStep g) (mul_ne_zero four_ne_zero m₀) (fun i i' => ?_) ▸ pair
  have key := exp_multiplier_increments_commute (continuous_of_smul_eq_nonzero hu hw ne hc) c₀ (hβ _) (hβ _) (mult (hm _ (standard_product_basis_mem_lattice i')))
    (mult (hm _ (standard_product_basis_mem_lattice i)))
  rw [mul_smul, mul_smul, hB]
  generalize 4 • m • standardProductBasis g i = x at key
  generalize 4 • m • standardProductBasis g i' = y at key
  have zero (a : V (Fin g)) : sym 0 a = 0 ∧ hermitianForm H (remaining_condition Ω 0) (remaining_condition Ω a) = 0 := ⟨by simp [sym], by simp [← hP, hermitianForm]⟩
  simp only [β, zero, PiIExponential.sym_antisymm (a := y) (b := x), ThetaMultiplierCorrection.hermitian_pair_swap hHerm2 (remaining_condition Ω x) (remaining_condition Ω y)] at key
  replace key := congrArg Complex.im key
  refine mul_left_cancel₀ Real.pi_ne_zero ?_
  change _ = Real.pi * (16 * sym x y)
  simp at key
  linarith

end

open Transcendence.K Matrix AbelianVarietyGalois

variable {K : ComplexSubfield} [NumberField K] {A B : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {g q k m m' : ℕ} {F : UniformizationData A e g}
  {F' : UniformizationData B e g} {Y : ThetaEmbeddedCover g q m (CoordinateFamily A (e.comp (algebraMap K AlgNumbers))) (Invariant2 (e '' K))}
  {Y' : ThetaEmbeddedCover g q m' (CoordinateFamily B (e.comp (algebraMap K AlgNumbers))) (Invariant2 (e '' K))}

theorem UniformizationData.IsAdapted5.law_preserves_form (h : F.IsAdapted5 Y) {N T E χ}
    (map : ∀ a, Y.cover.map a = F.exp (N *ᵥ remaining_condition Y.cover.Ω a)) (form : F.IsPeriodNormalization Y.cover.Ω N T E) (hχ : IsCyclotomicCharacter χ)
    (s : absoluteGaloisGroup K) : ScalesPolarization (F.law s) (χ s) E E := by
  obtain ⟨⟨N', hN', map'⟩, mor⟩ := h
  have t : diagonalEqualizer.stepFiber.ExplicitRepresentation (diagonalEqualizer.stepFiber.model5 A) Y.cover.Ω Y.cover.map := ⟨F.dim_eq, Y.cover.siegelProof,
    ⟨fun a z => ThetaArithmetic.T.mem_lattice_iff_eq_integral_shift.2 (Y.cover.integral a z), q, Y.cover.ne_zero, fun l hl =>
      (ThetaArithmetic.T.mem_lattice_iff_eq_integral_shift.1 hl).elim fun l' k => k ▸ Y.cover.exponent l'⟩, _, F.parameter, F.exp, N',
    ⟨F.uniformization2.1, F.uniformization2.2, F.uniformization2.3, F.uniformization2.4⟩, hN', map'⟩
  obtain ⟨φ, ga, hPhiSpec, key⟩ := exists_galois_action t
  obtain ⟨σ, hσ⟩ := ThetaArithmetic.T.extend_field_aut_to_complex e s.1
  have fix : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, s.2 z hz]
  choose L hL using fun b : LayeredIndex (Fin g) 4 => Y.coverSpec.exists_theta_translate_coefficients (t := point2 b) fun y hy => by
    obtain ⟨l, rfl⟩ := Y.cover.integral y hy
    rw [PiIExponential.torsionPoint_eq_inv_smul, smul_smul, PiIExponential.sym_smul_left, PiIExponential.sym_latticePoint]
    generalize (PiIExponential.up b).1 ⬝ᵥ l.2 - (PiIExponential.up b).2 ⬝ᵥ l.1 = n
    exact ⟨4 * n, by push_cast; ring⟩
  have pair := pair_consistency_of_continuous ga fix (w := fun a b => ∑ i, σ (L b i) * Y.ψ i (4 • a))
    (continuous_pi fun b => continuous_finsetSum _ fun i _ => continuous_const.mul
      ((Y.coverSpec.isTheta i).1.continuous2.comp (continuous_nsmul 4)))
    (fun l hl a => funext fun b => by
      rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_left_comm, ← congrFun ((Y.coverSpec.isTheta i).2 l hl) (4 • a), translateWitt, ← mul_assoc (ex _), ← PiIExponential.ex_add,
        smul_add, smul_smul, sym_nsmul_left, sym_nsmul_right, sym_nsmul_right, PiIExponential.sym_antisymm (a := l),
        PiIExponential.ex_eq_of_sub_even (t := 0) 0 (by push_cast; ring), PiIExponential.ex_zero, one_mul]
      rfl)
    fun a a' ha => by
      obtain ⟨c, hc⟩ := Y.conjugate ⟨σ, Jacobian2.J.GaloisTorsion.smul_up_eq_self fix⟩ a a' (.trans (CoordinateFamily.ext ((mor _ _).trans (hPhiSpec _ _).symm)) ha)
      refine ⟨c, funext fun b => ?_⟩
      rw [Transcendence.K.scaledTranslatedThetaChar, hL, Nat.cast_smul_eq_nsmul, smul_smul, smul_smul, dotProduct, map_sum, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_mul, mul_left_comm]
        exact congrArg _ (hc i)
  refine cyclotomic_compat_of_lift_congruences fun n => (pairing_transport_matrix_congruence (T := T.toLinearMap) hχ hσ
    (fun x => (map _).trans (congrArg F.exp (form.linear x))) form.form (fun x y => ?_)
    (key σ ⟨s.1, s.2⟩ _ hσ pair) n).imp fun _ h => h.2
  rw [show (16 • E).map ((↑) : ℤ → ℝ) = (16 : ℝ) • E.map (↑) from ext fun a b => Int.cast_mul 16 (E a b), smul_mulVec,
    dotProduct_smul, ← form.form]
  rfl

end PeriodLatticeRealization
