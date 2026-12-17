/- Reading edition
Shows that conjugating a rational Lie algebra by a rational symplectic matrix carries its
real span, flatness, admissibility, lattice-index data and period dimension along with the
matching Siegel point.
-/

import Mathlib
import P.Siegel.S.SiegelDomainLieStructureInputs
import P.Siegel.C.ComplexStructureOfSiegelPoints
import P.Siegel.R.RationalSymplecticActionOnSiegelSpace
import P.Siegel.R.RealSpanOfRationalSubspaces
import P.Siegel.R.RealSpanUniformizationLemmas
set_option autoImplicit false

noncomputable section
namespace Siegel2
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private def IsConjugateLie (a b : MatrixFamily g ℚ) (𝔩 liePrime : Lie g) : Prop := ∀ A, A ∈ 𝔩 ↔ a * A * b ∈ liePrime

private def conjugateLie (c d : MatrixFamily g ℚ) (hdc : d * c = 1) (𝔩 : Lie g) : Lie g where
  carrier := {A | c * A * d ∈ 𝔩}
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq, mul_add, add_mul] at *
    exact add_mem hx hy
  zero_mem' := by simp
  smul_mem' := by
    intro r x hx
    simp only [Set.mem_ofPred_eq, mul_smul_comm, smul_mul_assoc] at *
    exact 𝔩.smul_mem r hx
  lie_mem' := by
    intro x y hx hy
    have hl := 𝔩.lie_mem hx hy
    simp only [Set.mem_ofPred_eq, Ring.lie_def] at *
    convert hl using 1
    simp only [mul_sub, sub_mul, mul_assoc]
    congr 2 <;> simp only [← mul_assoc d c, hdc, one_mul, ← mul_assoc]

private lemma compatible_conjugateLie (a b : MatrixFamily g ℚ) (hba : b * a = 1) (liePrime : Lie g) :
    IsConjugateLie a b (conjugateLie a b hba liePrime) liePrime := fun _ => Iff.rfl

private lemma compatible_symm {a b : MatrixFamily g ℚ} (hab : a * b = 1) {𝔩 liePrime : Lie g}
    (h : IsConjugateLie a b 𝔩 liePrime) : IsConjugateLie b a liePrime 𝔩 := by
  intro B
  rw [h]
  have : a * (b * B * a) * b = B := by
    simp only [← mul_assoc, hab, one_mul]
    rw [mul_assoc, hab, mul_one]
  rw [this]

private lemma exists_conjugate_lie {a b : MatrixFamily g ℚ} (hab : a * b = 1) (hba : b * a = 1) (𝔩 : Lie g) :
    ∃ liePrime, IsConjugateLie a b 𝔩 liePrime :=
  ⟨conjugateLie b a hab 𝔩, compatible_symm hba (compatible_conjugateLie b a hab 𝔩)⟩

private lemma toReal_mul2 (A B : MatrixFamily g ℚ) : toR (A * B) = toR A * toR B :=
  Matrix.map_mul (f := Rat.castHom ℝ)

private lemma to_real_one : toR (1 : MatrixFamily g ℚ) = 1 :=
  Matrix.map_one _ Rat.cast_zero Rat.cast_one

private lemma to_real_mul_eq_one {a b : MatrixFamily g ℚ} (hab : a * b = 1) : toR a * toR b = 1 := by
  rw [← toReal_mul2, hab, to_real_one]

private lemma conj_mem_realSpan_of_compatible {a b : MatrixFamily g ℚ} {𝔩 liePrime : Lie g} (h : IsConjugateLie a b 𝔩 liePrime) {Y : MatrixFamily g ℝ}
    (hY : Y ∈ project2 𝔩) : toR a * Y * toR b ∈ project2 liePrime := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have hA' : a * A * b ∈ liePrime := (h A).1 hA
    have : toR a * A.map (Rat.cast : ℚ → ℝ) * toR b = toR (a * A * b) := by
      rw [toReal_mul2, toReal_mul2]; rfl
    rw [this]
    exact Submodule.subset_span ⟨_, hA', rfl⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add, add_mul]
    exact add_mem hx hy
  | smul r x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc]
    exact Submodule.smul_mem _ r hx

private lemma mem_realSpan_iff_conj_mem {a b : MatrixFamily g ℚ} (hab : a * b = 1) (hba : b * a = 1) {𝔩 liePrime : Lie g}
    (h : IsConjugateLie a b 𝔩 liePrime) (Y : MatrixFamily g ℝ) : Y ∈ project2 𝔩 ↔ toR a * Y * toR b ∈ project2 liePrime := by
  refine ⟨conj_mem_realSpan_of_compatible h, fun hY => ?_⟩
  have := conj_mem_realSpan_of_compatible (compatible_symm hab h) hY
  have hCastMulEqOne := to_real_mul_eq_one hba
  rwa [← mul_assoc, ← mul_assoc, hCastMulEqOne, one_mul, mul_assoc, hCastMulEqOne, mul_one] at this

private lemma isInfSymplectic_conj {a b : MatrixFamily g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1)
    (hba : b * a = 1) {A : MatrixFamily g ℚ} (hA : IsInfinitesimallySymplectic A) : IsInfinitesimallySymplectic (a * A * b) := by
  have hASymplectic : aᵀ * J (Fin g) ℚ * a = J (Fin g) ℚ := SymplecticGroup.mem_iff'.1 ha
  have hbt : bᵀ * aᵀ = 1 := by rw [← transpose_mul, hab, transpose_one]
  unfold IsInfinitesimallySymplectic at hA ⊢
  have key : aᵀ * ((a * A * b)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * (a * A * b)) * a = 0 := by
    have e1 : aᵀ * (a * A * b)ᵀ = Aᵀ * aᵀ := by
      rw [← transpose_mul, ← transpose_mul, mul_assoc, mul_assoc, hba, mul_one]
    have e2 : (a * A * b) * a = a * A := by rw [mul_assoc, hba, mul_one]
    calc aᵀ * ((a * A * b)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * (a * A * b)) * a
        = (aᵀ * (a * A * b)ᵀ) * J (Fin g) ℚ * a + aᵀ * J (Fin g) ℚ * ((a * A * b) * a) := by
          simp only [mul_add, add_mul, mul_assoc]
      _ = Aᵀ * (aᵀ * J (Fin g) ℚ * a) + (aᵀ * J (Fin g) ℚ * a) * A := by
          rw [e1, e2]; simp only [mul_assoc]
      _ = 0 := by rw [hASymplectic, hA]
  calc (a * A * b)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * (a * A * b)
      = bᵀ * (aᵀ * ((a * A * b)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * (a * A * b)) * a) * b := by
        rw [← mul_assoc bᵀ, ← mul_assoc bᵀ, hbt, one_mul, mul_assoc _ a b, hab, mul_one]
    _ = 0 := by rw [key, mul_zero, zero_mul]

private def conjEquiv {K : Type} [Field K] (a b : MatrixFamily g K) (hab : a * b = 1) (hba : b * a = 1) :
    MatrixFamily g K ≃ₗ[K] MatrixFamily g K where
  toFun Y := a * Y * b
  invFun Y := b * Y * a
  map_add' x y := by simp only [mul_add, add_mul]
  map_smul' r x := by simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]
  left_inv x := by
    simp only [← mul_assoc, hba, one_mul]
    rw [mul_assoc, hba, mul_one]
  right_inv x := by
    simp only [← mul_assoc, hab, one_mul]
    rw [mul_assoc, hab, mul_one]

private lemma finrank_eq_of_equiv_mem_iff {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (e : V ≃ₗ[K] V) (p q : Submodule K V) (h : ∀ x, x ∈ p ↔ e x ∈ q) :
    Module.finrank K q = Module.finrank K p := by
  have : p.map (e : V →ₗ[K] V) = q := by
    ext x
    rw [Submodule.mem_map_equiv, h, LinearEquiv.apply_symm_apply]
  rw [← this]
  exact LinearEquiv.finrank_map_eq e p

private lemma mem_anticommutant_conj_iff {A B : MatrixFamily g ℝ} (hBA : B * A = 1) {τ τ' : CoordinateFamily g}
    (hcx : hcLe2 τ' = A * hcLe2 τ * B) (Y : MatrixFamily g ℝ) : Y ∈ anticommutingSubmodule τ ↔ A * Y * B ∈ anticommutingSubmodule τ' := by
  simp only [anticommutingSubmodule, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, hcx]
  have e : A * hcLe2 τ * B * (A * Y * B) + A * Y * B * (A * hcLe2 τ * B) =
      A * (hcLe2 τ * Y + Y * hcLe2 τ) * B := by
    simp only [mul_add, add_mul, mul_assoc]
    congr 2 <;> simp only [← mul_assoc B A, hBA, one_mul, ← mul_assoc]
  rw [e]
  constructor
  · intro h0; rw [h0, mul_zero, zero_mul]
  · intro h0
    have := congrArg (fun Z => B * Z * A) h0
    simpa only [← mul_assoc, hBA, one_mul, mul_assoc _ B A, mul_zero, zero_mul, mul_one] using this

private lemma conj_mul_conj4 {K : Type} [Field K] {A B : MatrixFamily g K} (hBA : B * A = 1) (X Y : MatrixFamily g K) :
    A * X * B * (A * Y * B) = A * (X * Y) * B := by
  simp only [mul_assoc]
  rw [← mul_assoc B A, hBA, one_mul]

private lemma conj_conj_inv {K : Type} [Field K] {A B : MatrixFamily g K} (hAB : A * B = 1) (X : MatrixFamily g K) :
    A * (B * X * A) * B = X := by
  simp only [← mul_assoc, hAB, one_mul]
  rw [mul_assoc, hAB, mul_one]

private lemma trace_form_conj_invariant {K : Type} [Field K] {A B : MatrixFamily g K} (hBA : B * A = 1) (X : MatrixFamily g K) :
    (A * X * B).trace = X.trace := by
  rw [trace_mul_comm, ← mul_assoc, hBA, one_mul]

private lemma to_real_conj (a b X : MatrixFamily g ℚ) : toR (a * X * b) = toR a * toR X * toR b := by
  rw [toReal_mul2, toReal_mul2]

private lemma periodDim_eq_of_compatible {a b : MatrixFamily g ℚ} (hab : a * b = 1) (hba : b * a = 1) {𝔩 liePrime : Lie g}
    (h : IsConjugateLie a b 𝔩 liePrime) {τ τ' : CoordinateFamily g} (hcx : hcLe2 τ' = toR a * hcLe2 τ * toR b) :
    hFinMod liePrime τ' = hFinMod 𝔩 τ := by
  unfold hFinMod
  rw [finrank_eq_of_equiv_mem_iff (conjEquiv (toR a) (toR b) (to_real_mul_eq_one hab) (to_real_mul_eq_one hba))
    (project2 𝔩 ⊓ anticommutingSubmodule τ) (project2 liePrime ⊓ anticommutingSubmodule τ')]
  intro Y
  rw [Submodule.mem_inf, Submodule.mem_inf, mem_realSpan_iff_conj_mem hab hba h Y, mem_anticommutant_conj_iff (to_real_mul_eq_one hba) hcx Y]
  rfl

private lemma finrank_eq_of_compatible {a b : MatrixFamily g ℚ} (hab : a * b = 1) (hba : b * a = 1) {𝔩 liePrime : Lie g}
    (h : IsConjugateLie a b 𝔩 liePrime) : Module.finrank ℚ liePrime = Module.finrank ℚ 𝔩 :=
  finrank_eq_of_equiv_mem_iff (conjEquiv a b hab hba) 𝔩.toSubmodule liePrime.toSubmodule h

private lemma mem_hull_iff (τ : CoordinateFamily g) (A : MatrixFamily g ℚ) : A ∈ partner τ ↔ ∀ 𝔥 : Lie g, hcLe2 τ ∈ project2 𝔥 → A ∈ 𝔥 := by
  rw [partner, ← SetLike.mem_coe, LieSubalgebra.coe_sInf]
  simp

private lemma compatible_hull_of_action {a b : MatrixFamily g ℚ} (hab : a * b = 1) (hba : b * a = 1) {τ τ' : CoordinateFamily g}
    (hcx : hcLe2 τ' = toR a * hcLe2 τ * toR b) : IsConjugateLie a b (partner τ) (partner τ') := by
  intro A
  rw [mem_hull_iff, mem_hull_iff]
  constructor
  · intro hA hPrime7 hcMem3
    have hc := compatible_conjugateLie a b hba hPrime7
    exact (hc A).1 (hA _ ((mem_realSpan_iff_conj_mem hab hba hc _).2 (hcx ▸ hcMem3)))
  · intro hA 𝔥 hSubalgebraSpec
    obtain ⟨hPrime7, hc⟩ := exists_conjugate_lie hab hba 𝔥
    exact (hc A).2 (hA hPrime7 (hcx ▸ conj_mem_realSpan_of_compatible hc hSubalgebraSpec))

private lemma isSpecialPoint_of_action {a b : MatrixFamily g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ)
    (hb : b ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1) (hba : b * a = 1) {τ τ' : CoordinateFamily g}
    (hτ' : τ' ∈ siegelProof g) (hcx : hcLe2 τ' = toR a * hcLe2 τ * toR b) (hτ : IsSpecialPoint τ) : IsSpecialPoint τ' := by
  obtain ⟨-, t, ht, hTCommutes⟩ := hτ
  refine ⟨hτ', a * t * b, isInfSymplectic_conj ha hab hba ht, fun A hA hACondition => ?_⟩
  have hConjugateSpec : IsInfinitesimallySymplectic (b * A * a) := isInfSymplectic_conj hb hba hab hA
  have hcomm : b * A * a * t = t * (b * A * a) := by
    calc b * A * a * t = b * (A * (a * t * b)) * a := by simp only [mul_assoc, hba, mul_one]
      _ = b * ((a * t * b) * A) * a := by rw [hACondition]
      _ = t * (b * A * a) := by
        simp only [mul_assoc]
        rw [← mul_assoc b a, hba, one_mul]
  have h0 := hTCommutes _ hConjugateSpec hcomm
  have hA : toR A = toR a * toR (b * A * a) * toR b := by
    rw [← to_real_conj, conj_conj_inv hab]
  rw [hcx, hA, conj_mul_conj4 (to_real_mul_eq_one hba), conj_mul_conj4 (to_real_mul_eq_one hba), h0]

private lemma intToRat_mul (A B : MatrixFamily g ℤ) : intToRat (A * B) = intToRat A * intToRat B :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

private lemma intToRat_one : intToRat (1 : MatrixFamily g ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma latticeIndex_of_compatible {a b : MatrixFamily g ℤ} (hab : a * b = 1) (hba : b * a = 1) {𝔩 liePrime : Lie g}
    (h : IsConjugateLie (intToRat a) (intToRat b) 𝔩 liePrime) (N : ℕ) (hN : PrimePowerOrbitLocalSpec (𝔩 : Set (MatrixFamily g ℚ)) N) :
    PrimePowerOrbitLocalSpec (liePrime : Set (MatrixFamily g ℚ)) N := by
  have hMulAB : intToRat a * intToRat b = 1 := by rw [← intToRat_mul, hab, intToRat_one]
  have hMulBA : intToRat b * intToRat a = 1 := by rw [← intToRat_mul, hba, intToRat_one]
  obtain ⟨hN, hD⟩ := hN
  refine ⟨hN, fun A => ?_⟩
  obtain ⟨B₀, hB₀, hY⟩ := hD (b * A * a)
  refine ⟨a * B₀ * b, ?_, fun Y hY' => ?_⟩
  · rw [intToRat_mul, intToRat_mul]
    exact (h _).1 hB₀
  · have hConjugateMem : intToRat b * Y * intToRat a ∈ 𝔩 := (compatible_symm hMulAB h Y).1 hY'
    have e₁ : intToRat a * ((N : ℚ) • intToRat (b * A * a) - intToRat B₀) * intToRat b =
        (N : ℚ) • intToRat A - intToRat (a * B₀ * b) := by
      simp only [intToRat_mul]
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, conj_conj_inv hMulAB]
    have e : ((N : ℚ) • intToRat A - intToRat (a * B₀ * b)) * Y = intToRat a *
        ((((N : ℚ) • intToRat (b * A * a) - intToRat B₀) * (intToRat b * Y * intToRat a))) * intToRat b := by
      rw [← conj_mul_conj4 hMulBA, e₁, conj_conj_inv hMulAB]
    rw [e, trace_form_conj_invariant hMulBA]
    exact hY _ hConjugateMem

private lemma isSymplecticLie_of_compatible {a b : MatrixFamily g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1)
    (hba : b * a = 1) {𝔩 liePrime : Lie g} (h : IsConjugateLie a b 𝔩 liePrime) (hSymplectic4 : IsSymplecticLieSubalgebra 𝔩) : IsSymplecticLieSubalgebra liePrime := by
  intro B hB
  have := isInfSymplectic_conj ha hab hba (hSymplectic4 _ ((compatible_symm hab h B).1 hB))
  rwa [conj_conj_inv hab] at this

private lemma normalPair_of_compatible {a b : MatrixFamily g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1)
    (hba : b * a = 1) {𝔩 liePrime : Lie g} (h : IsConjugateLie a b 𝔩 liePrime) {τ τ' : CoordinateFamily g} (hτ' : τ' ∈ siegelProof g)
    (hcx : hcLe2 τ' = toR a * hcLe2 τ * toR b) (hN : TorsionMatrixCompatibility 𝔩 τ) : TorsionMatrixCompatibility liePrime τ' := by
  obtain ⟨-, hSymplectic4, hn⟩ := hN
  refine ⟨hτ', isSymplecticLie_of_compatible ha hab hba h hSymplectic4, fun B hB => ?_⟩
  have hB₀ := (compatible_symm hab h B).1 hB
  have hB : toR B = toR a * toR (b * B * a) * toR b := by
    rw [← to_real_conj, conj_conj_inv hab]
  have e : hcLe2 τ' * toR B - toR B * hcLe2 τ' =
      toR a * (hcLe2 τ * toR (b * B * a) - toR (b * B * a) * hcLe2 τ) * toR b := by
    rw [hcx, hB, conj_mul_conj4 (to_real_mul_eq_one hba), conj_mul_conj4 (to_real_mul_eq_one hba), mul_sub, sub_mul]
  rw [e]
  exact conj_mem_realSpan_of_compatible h (hn _ hB₀)

private lemma isFlatAt_of_compatible {a b : MatrixFamily g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1)
    (hba : b * a = 1) {𝔩 liePrime : Lie g} (h : IsConjugateLie a b 𝔩 liePrime) {τ τ' : CoordinateFamily g} (hτ' : τ' ∈ siegelProof g)
    (hcx : hcLe2 τ' = toR a * hcLe2 τ * toR b) (hT : IsMinimalLie 𝔩 τ) : IsMinimalLie liePrime τ' := by
  refine ⟨normalPair_of_compatible ha hab hba h hτ' hcx hT.1, fun 𝔪 hSubalgebraSpec2 => ?_⟩
  have hc := compatible_conjugateLie a b hba 𝔪
  have hle : project2 𝔩 ⊓ anticommutingSubmodule τ ≤ project2 (conjugateLie a b hba 𝔪) := by
    intro Y hY
    rw [Submodule.mem_inf] at hY
    exact (mem_realSpan_iff_conj_mem hab hba hc Y).2
      (hSubalgebraSpec2 (Submodule.mem_inf.2 ⟨conj_mem_realSpan_of_compatible h hY.1, (mem_anticommutant_conj_iff (to_real_mul_eq_one hba) hcx Y).1 hY.2⟩))
  intro B hB
  have := (hc _).1 (hT.2 _ hle ((compatible_symm hab h B).1 hB))
  rwa [conj_conj_inv hab] at this

private lemma isAdmissible_of_compatible {a b : MatrixFamily g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1)
    (hba : b * a = 1) {𝔩 liePrime : Lie g} (h : IsConjugateLie a b 𝔩 liePrime) {τ τ' : CoordinateFamily g} (hτ' : τ' ∈ siegelProof g)
    (hcx : hcLe2 τ' = toR a * hcLe2 τ * toR b) (hA : IsAdmissibleExtension 𝔩 τ) : IsAdmissibleExtension liePrime τ' :=
  ⟨hτ', isSymplecticLie_of_compatible ha hab hba h hA.2.1, hcx ▸ conj_mem_realSpan_of_compatible h hA.2.2⟩

theorem lie_domain_transport : LieDomainTransportByIsomorphism := by
  intro g α hα
  have hu : IsUnit α.det := SymplecticGroup.symplectic_det hα
  have hab : α * α⁻¹ = 1 := mul_nonsing_inv α hu
  have hba : α⁻¹ * α = 1 := nonsing_inv_mul α hu
  have hβ : α⁻¹ ∈ symplecticGroup (Fin g) ℚ := by
    have := (⟨α, hα⟩ : symplecticGroup (Fin g) ℚ)⁻¹.2
    rwa [SymplecticGroup.coe_inv'] at this
  obtain ⟨-, -, hRealActionSpec, hact⟩ := gram_bounds g
  have hR : (toR α)⁻¹ = toR α⁻¹ := inv_eq_right_inv (to_real_mul_eq_one hab)
  have hcx : ∀ τ ∈ siegelProof g, rationalSymplecticAction α τ ∈ siegelProof g ∧ hcLe2 (rationalSymplecticAction α τ) = toR α * hcLe2 τ * toR α⁻¹ := by
    intro τ hτ
    obtain ⟨h1, h2, -⟩ := (hact α hα).2 τ hτ
    exact ⟨h1, by rw [h2, hR]⟩
  refine ⟨exists_conjugate_lie hab hba, fun τ hτ => ?_, fun 𝔩 liePrime h => ?_⟩
  · obtain ⟨hs, hc⟩ := hcx τ hτ
    have hm := compatible_hull_of_action hab hba hc
    exact ⟨hm, periodDim_eq_of_compatible hab hba hm hc, isSpecialPoint_of_action hα hβ hab hba hs hc⟩
  refine ⟨finrank_eq_of_compatible hab hba h, fun γ hγ N hN => ?_, fun τ hτ => ?_⟩
  · have h1 : γ.1 * (γ⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
    have h2 : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
    have hq : intToRat (γ⁻¹).1 = α⁻¹ := by
      rw [hγ]
      exact (inv_eq_right_inv (by rw [← intToRat_mul, h1, intToRat_one])).symm
    refine latticeIndex_of_compatible h1 h2 ?_ N hN
    rw [← hγ, hq]
    exact h
  obtain ⟨hs, hc⟩ := hcx τ hτ
  refine ⟨normalPair_of_compatible hα hab hba h hs hc, isFlatAt_of_compatible hα hab hba h hs hc,
    isAdmissible_of_compatible hα hab hba h hs hc, ?_, periodDim_eq_of_compatible hab hba h hc⟩
  ext τ₂
  constructor
  · rintro ⟨τ₁, ⟨hτ₁, hd⟩, rfl⟩
    obtain ⟨hs₁, hc₁⟩ := hcx τ₁ hτ₁
    refine ⟨hs₁, ?_⟩
    rw [hc₁, hc, ← sub_mul, ← mul_sub]
    exact conj_mem_realSpan_of_compatible h hd
  · rintro ⟨hτ₂, hd⟩
    obtain ⟨hs₁, -, hcomp⟩ := (hact α⁻¹ hβ).2 τ₂ hτ₂
    have heq : rationalSymplecticAction α (rationalSymplecticAction α⁻¹ τ₂) = τ₂ := by
      rw [← hcomp α hα, hab, (hRealActionSpec τ₂).1]
    refine ⟨rationalSymplecticAction α⁻¹ τ₂, ⟨hs₁, ?_⟩, heq⟩
    rw [mem_realSpan_iff_conj_mem hab hba h, mul_sub, sub_mul, ← (hcx _ hs₁).2, heq, ← hc]
    exact hd

end Siegel2
