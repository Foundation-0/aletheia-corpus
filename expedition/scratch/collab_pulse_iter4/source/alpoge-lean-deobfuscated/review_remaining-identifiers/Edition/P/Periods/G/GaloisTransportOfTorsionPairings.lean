/- Reading edition
Extends Galois automorphisms to complex automorphisms and describes transported torsion
pairings using imaginary parts of positive semidefinite Hermitian forms, with a special
case fixing eight-torsion.
-/

import P.AdditionalResults.E.ExtendedProjectImportCollection

namespace PeriodLatticeRealization

open Matrix AbelianVarietyArithmetic ThetaArithmetic ThetaArithmetic.T Torsion5 Transcendence.K Jacobian2 Jacobian2.J Jacobian2.J.GaloisTorsion diagonalEqualizer diagonalEqualizer.stepFiber
open IntegralBilinearForms (standardProductBasis standard_product_basis_mem_lattice hbStep)
open scoped ComplexOrder

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : ComplexSubfield} {e : AlgNumbers →+* ℂ}

private theorem exists_semidefinite_pairing_form {A : Type} [AddCommGroup A] {j : V (Fin g) →+ A} {σ : RingAut ℂ}
    {φ : AbelianVarietyArithmetic.Invariant2 (e '' K) →* Module.End ℤ A} (h : GaloisUniformization Ω j φ) (hσ : ∀ z ∈ K, σ (e z) = e z) :
    ∃ (H : Matrix (Fin g) (Fin g) ℂ) (B : LinearMap.BilinForm ℝ (V (Fin g))), H.PosSemidef ∧
      (∀ a b, B a b = (hermitianForm H (remaining_condition Ω a) (remaining_condition Ω b)).im) ∧ GaloisTorsion.Int j B ∧ ThetaCompatible j φ B σ := by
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
  obtain ⟨H, ϑ, hComparison, -, hQuadricSpec, hFinalSpec⟩ := cg.normalize_to_quadric
  let A : LinearMap.BilinForm ℝ (V (Fin g)) := LinearMap.mk₂ ℝ (fun a b => (hermitianForm H (P a) (P b)).im)
    (fun _ _ _ => by simp [hermitianForm, mulVec_add]) (fun _ _ _ => by simp [hermitianForm, mulVec_smul])
    (fun _ _ _ => by simp [hermitianForm]) fun _ _ _ => by simp [hermitianForm]
  have t0 : ϑ ≠ 0 := fun z => by
    obtain ⟨c, hc⟩ := hQuadricSpec 0 0 G.zero_mem
    exact (level_four_addition_law h.sg).ne 0 (funext fun b => by simpa [z] using congrFun hc b)
  have int : GaloisTorsion.Int j A := fun a ha b hb => (AuxIndex2.scaled_adjoint_product_nonneg hComparison lt t0).2.1 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  refine ⟨H, A, (AuxIndex2.scaled_adjoint_product_nonneg hComparison lt t0).1, fun a b => hP ▸ rfl, int, pairing_consistent_of_linear_lift hσ int fun n n0 => ?_⟩
  obtain ⟨U, d, hU⟩ := hFinalSpec n n0
  have p (x) : P ((P.symm.toLinearEquiv.toLinearMap ∘ₗ U) x) = U x := P.apply_symm_apply _
  exact ⟨P.symm.toLinearEquiv.toLinearMap ∘ₗ U, fun a ha => ⟨⟨smul_up_eq_self hσ, (hU a ha).1⟩, fun b hb =>
    ((hU a ha).2.2 b hb).trans (by rw [← p a, ← p b]; rfl)⟩⟩

def TransportsTorsionPairing {A : AbelianVariety3 K} (j : V (Fin g) →+ KernelTestBounds A e) (γ : absoluteGaloisGroup K) (σ : RingAut ℂ)
    (B : V (Fin g) → V (Fin g) → ℝ) : Prop :=
  ∀ (n : ℕ) (P Q : Hypotheses.GeometricPoint2 A) a b a' b', n ≠ 0 → n • P = 0 → n • Q = 0 → Hypotheses.CoordinateFamily.map A e rfl P = j a →
    Hypotheses.CoordinateFamily.map A e rfl Q = j b → Hypotheses.CoordinateFamily.map A e rfl (γ • P) = j a' → Hypotheses.CoordinateFamily.map A e rfl (γ • Q) = j b' →
      σ (ex (16 * sym a b) ^ (2 * n)) = ex (B a' b') ^ (2 * n)

open CategoryTheory in
theorem exists_galois_pairing_transport [NumberField K] {A : AbelianVariety3 K} {j : V (Fin g) →+ KernelTestBounds A e} (t : ExplicitRepresentation A Ω j) (γ : absoluteGaloisGroup K) :
    ∃ σ : RingAut ℂ, (∀ z, σ (e z) = e (γ.1 z)) ∧
      (∃ (H : Matrix (Fin g) (Fin g) ℂ) (B : LinearMap.BilinForm ℝ (V (Fin g))), H.PosSemidef ∧
        (∀ a b, B a b = (hermitianForm H (remaining_condition Ω a) (remaining_condition Ω b)).im) ∧ GaloisTorsion.Int j B ∧ TransportsTorsionPairing j γ σ fun a b => B a b) ∧
      ((∀ P : Hypotheses.GeometricPoint2 A, 8 • P = 0 → γ • P = P) → σ Complex.I = Complex.I →
        TransportsTorsionPairing j γ σ fun a b => 16 * sym a b) := by
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := Hypotheses.CoordinateFamily.map A (i := algebraMap K AlgNumbers) e rfl
  have inj : Function.Injective io := Hypotheses.map_injective_of_field A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : KernelTestBounds A e} (q : n • y = 0) : ∃ P, io P = y :=
    Hypotheses.exists_geometric_torsion_lift (Hypotheses.torsion_card_of_geometric_torsion geometric_divisibility_and_torsion) rfl z q
  have fx (σ : AbelianVarietyArithmetic.Invariant2 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : AbelianVarietyArithmetic.Invariant2 (e '' K) →* Module.End ℤ (KernelTestBounds A e) :=
    { toFun σ := (conjugateMap A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => Hypotheses.CoordinateFamily.ext (by
        change Hypotheses.specMap2 (RingHom.id ℂ) ≫ P.schemeHom = _
        simp [Hypotheses.specMap2])
      map_mul' σ τ := LinearMap.ext fun P => Hypotheses.CoordinateFamily.ext (by
        change Hypotheses.specMap2 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.schemeHom =
          Hypotheses.specMap2 (σ.1 : ℂ →+* ℂ) ≫ Hypotheses.specMap2 (τ.1 : ℂ →+* ℂ) ≫ P.schemeHom
        simp [Hypotheses.specMap2]) }
  have hGaloisAct (σ : AbelianVarietyArithmetic.Invariant2 (e '' K)) (ν : absoluteGaloisGroup K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := Hypotheses.CoordinateFamily.ext (by
    change Hypotheses.specMap2 (σ.1 : ℂ →+* ℂ) ≫ Hypotheses.specMap2 e ≫ _ =
      Hypotheses.specMap2 e ≫ Hypotheses.specMap2 (ν.1 : AlgNumbers →+* AlgNumbers) ≫ _
    rw [← Category.assoc, ← Category.assoc, Hypotheses.PointMorphisms.specMap_comp, Hypotheses.PointMorphisms.specMap_comp]
    congr 2
    exact RingHom.ext q)
  have ga : J.GaloisUniformization Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.jet_block_map_eq_top _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := Hypotheses.exists_finite_support_of_point P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := exists_restriction_to_algebraic e (fx σ)
      rw [hGaloisAct σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.conjugate_compatible (fx σ)⟩
  obtain ⟨σ, hσ⟩ := extend_field_aut_to_complex e γ.1
  have hSigmaFix : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  have key {B} (h : ThetaCompatible j φ B σ) : TransportsTorsionPairing j γ σ fun a b => B a b :=
    fun n P Q a b a' b' n0 hP hQ ha hb ha' hb' => h n a b a' b' n0
      (by rw [map_nsmul, ← ha, ← map_nsmul, hP, map_zero]) (by rw [map_nsmul, ← hb, ← map_nsmul, hQ, map_zero])
      ⟨GaloisTorsion.smul_up_eq_self hSigmaFix, by rw [← ha, ← ha']; exact hGaloisAct _ γ hσ P⟩ ⟨GaloisTorsion.smul_up_eq_self hSigmaFix, by rw [← hb, ← hb']; exact hGaloisAct _ γ hσ Q⟩
  obtain ⟨H, B, h₁, h₂, h₃, h₄⟩ := exists_semidefinite_pairing_form ga hSigmaFix
  refine ⟨σ, hσ, ⟨H, B, h₁, h₂, h₃, key h₄⟩, fun f i => key (symplectic_consistency_of_fix_eight ga ⟨σ, GaloisTorsion.smul_up_eq_self hSigmaFix⟩ (fun a ha => ?_) i)⟩
  rw [map_nsmul] at ha
  obtain ⟨P, hP⟩ := alg (by decide) ha
  rw [← hP, hGaloisAct _ γ hσ, f P (inj (by rw [map_nsmul, hP, ha, map_zero]))]

end PeriodLatticeRealization
