/- Reading edition
Uses divisibility by local equations and lifts of independent residue classes to bound the
sum of local quotient dimensions by the function field extension degree.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace local_equation_degree_bound

open Module IntermediateField IsLocalRing

variable {M : ImportedModel}

def poleVanishingSubgroup (ψ : M.K) (A : Subalgebra M.O M.K) : AddSubgroup M.K where
  carrier := {x | VanishesAtPoles ψ A x}
  add_mem' {x y} hx hy := by
    have hx' : VanishesAtPoles ψ A x := hx
    have hy' : VanishesAtPoles ψ A y := hy
    intro P hP hA hψ
    rw [mul_add]
    exact add_mem (hx' P hP hA hψ) (hy' P hP hA hψ)
  zero_mem' := by
    intro P _ _ _
    rw [mul_zero]
    exact P.zero_mem
  neg_mem' {x} hx := by
    have hx' : VanishesAtPoles ψ A x := hx
    intro P hP hA hψ
    rw [mul_neg]
    exact neg_mem (hx' P hP hA hψ)

lemma pole_vanishing_mul_of_mem {ψ : M.K} {A : Subalgebra M.O M.K} {a x : M.K} (ha : a ∈ A)
    (hx : VanishesAtPoles ψ A x) : VanishesAtPoles ψ A (a * x) := by
  intro P hP hA hψ
  rw [mul_left_comm]
  exact mul_mem (hA ha) (hx P hP hA hψ)

lemma dvd_of_pole_vanishing {Γ : ComponentValuation M} {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K}
    {ψ t x : M.K} (hA : IsComponentGerm Γ Q A) (ht : GeneratesPoleIdeal ψ A t) (hx : x ∈ A)
    (hWitness : VanishesAtPoles ψ A x) : ∃ a' ∈ A, x = t * a' := by
  refine (ht.2 x hx).1 ?_
  refine hA.normal (x * ψ) ?_
  intro P hP hPSpec
  by_cases hψ : ψ ∈ P
  · exact mul_mem (hPSpec hx) hψ
  · rw [mul_comm]
    exact hWitness P hP hPSpec hψ

lemma transcendental_inv {F K : Type} [Field F] [Field K] [Algebra F K] {ψ : K}
    (hψ : Transcendental F ψ) : Transcendental F ψ⁻¹ :=
  fun h => hψ (IsAlgebraic.inv_iff.mp h)

lemma pole_vanishing_inv_mul_of_integral (hClosure33 : IntegralClosureChartProperties) {ψ : M.K} (hψ : Transcendental M.F ψ)
    (A : Subalgebra M.O M.K) {r : M.K} (hr : r ∈ integralClosureAdjoin M.F ψ⁻¹) :
    VanishesAtPoles ψ A (ψ⁻¹ * r) := by
  intro P hP _ hPsiNotMem
  have hinv : ψ⁻¹ ∈ P := (P.mem_or_inv_mem ψ).resolve_left hPsiNotMem
  have hsub := ((hClosure33 M.F M.K M.function.1 ψ⁻¹ (transcendental_inv hψ)).2.1 P hP).2 hinv
  rw [← mul_assoc, mul_inv_cancel₀ hψ.ne_zero, one_mul]
  exact hsub hr

lemma adjoin_inv_eq_adjoin {F K : Type} [Field F] [Field K] [Algebra F K] (ψ : K) : F⟮ψ⁻¹⟯ = F⟮ψ⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]
    exact inv_mem (mem_adjoin_simple_self F ψ)
  · rw [adjoin_simple_le_iff]
    simpa using inv_mem (mem_adjoin_simple_self F ψ⁻¹)

lemma exists_scale_valuationRing_isUnit {O F ι : Type} [CommRing O] [IsDomain O] [ValuationRing O] [Field F] [Algebra O F]
    [IsFractionRing O F] [Fintype ι] (g : ι → F) (hg : ∃ i, g i ≠ 0) :
    ∃ c : F, c ≠ 0 ∧ ∃ d : ι → O, (∀ i, algebraMap O F (d i) = c * g i) ∧ ∃ i, IsUnit (d i) := by
  classical
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ
    (fun i => ValuationRing.valuation O F (g i)) ⟨hg.choose, Finset.mem_univ _⟩
  have hNonzero : g i₀ ≠ 0 := by
    intro h
    obtain ⟨i, hi⟩ := hg
    have h1 := hi₀ i (Finset.mem_univ _)
    rw [h, map_zero] at h1
    exact hi ((Valuation.zero_iff _).mp (le_antisymm h1 zero_le))
  have hint : ∀ i, ∃ d : O, algebraMap O F d = (g i₀)⁻¹ * g i := by
    intro i
    rw [← ValuationRing.mem_integer_iff, Valuation.mem_integer_iff, map_mul, map_inv₀]
    rw [inv_mul_le_one₀]
    · exact hi₀ i (Finset.mem_univ _)
    · exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hNonzero)
  choose d hd using hint
  refine ⟨(g i₀)⁻¹, inv_ne_zero hNonzero, d, hd, i₀, ?_⟩
  have h1 : algebraMap O F (d i₀) = algebraMap O F 1 := by
    rw [hd, inv_mul_cancel₀ hNonzero, map_one]
  rw [IsFractionRing.injective O F h1]
  exact isUnit_one

lemma coeffs_mem_maximalIdeal_of_vanishesAtPoles (hPl : FieldProperties) (hLift62 : ModelValuationProperties) {Γ : ComponentValuation M} {Q : ValuationSubring Γ.L}
    {A : Subalgebra M.O M.K} {ψ : M.K} (hA : IsComponentGerm Γ Q A) (t : Γ.V) (ht : GeneratesPoleIdeal ψ A t.1)
    (π : M.O) (hπ : π ∈ maximalIdeal M.O) :
    ∃ α : Fin (valuationQuotientDimension M.residueField4 Q (Γ.ρ t)) → Γ.V, (∀ j, (α j).1 ∈ A) ∧
      ∀ (d : Fin (valuationQuotientDimension M.residueField4 Q (Γ.ρ t)) → M.O) (y : M.K), y ∈ A →
        VanishesAtPoles ψ A (∑ j, algebraMap M.O M.K (d j) * (α j).1 + algebraMap M.O M.K π * y) →
          ∀ j, d j ∈ maximalIdeal M.O := by
  classical
  obtain ⟨-, -, -, hW⟩ := hPl M.residueField4 Γ.L (hLift62 M Γ).2.1
  have hball : ∀ σ f, f ∈ valuationBallSubmodule M.residueField4 Q σ ↔ Q.valuation f ≤ Q.valuation σ :=
    fun σ => ((hW Q hA.base).2 σ).1
  obtain ⟨v, hWitness⟩ : ∃ v : Fin (valuationQuotientDimension M.residueField4 Q (Γ.ρ t)) → Quot (valuationBallSubmodule M.residueField4 Q 1) (valuationBallSubmodule M.residueField4 Q (Γ.ρ t)),
      LinearIndependent M.residueField4 v := by
    by_cases hfin : FiniteDimensional M.residueField4 (Quot (valuationBallSubmodule M.residueField4 Q 1) (valuationBallSubmodule M.residueField4 Q (Γ.ρ t)))
    · exact ⟨_, (Module.finBasis M.residueField4 _).linearIndependent⟩
    · have h0 : valuationQuotientDimension M.residueField4 Q (Γ.ρ t) = 0 := Module.finrank_of_not_finite hfin
      have : IsEmpty (Fin (valuationQuotientDimension M.residueField4 Q (Γ.ρ t))) := by
        rw [h0]
        infer_instance
      exact ⟨fun j => (IsEmpty.false j).elim, linearIndependent_empty_type⟩
  have hlift : ∀ j, ∃ a : Γ.V, a.1 ∈ A ∧ ∃ h : Γ.ρ a ∈ valuationBallSubmodule M.residueField4 Q 1,
      Submodule.Quotient.mk ⟨Γ.ρ a, h⟩ = v j := by
    intro j
    obtain ⟨⟨f, hf⟩, hfv⟩ := Submodule.Quotient.mk_surjective _ (v j)
    have hfMemQ : f ∈ (Q : Set Γ.L) := by
      have h1 := (hball 1 f).1 hf
      rw [map_one] at h1
      exact (Q.valuation_le_one_iff f).1 h1
    rw [← hA.image] at hfMemQ
    obtain ⟨a, haMem, rfl⟩ := hfMemQ
    exact ⟨a, haMem, hf, hfv⟩
  choose α hAlphaMem15 hRootBound hValAlpha using hlift
  refine ⟨α, hAlphaMem15, fun d y hy hRes => ?_⟩
  have hxA : ∑ j, algebraMap M.O M.K (d j) * (α j).1 + algebraMap M.O M.K π * y ∈ A :=
    A.add_mem (A.sum_mem fun j _ => A.mul_mem (A.algebraMap_mem _) (hAlphaMem15 j))
      (A.mul_mem (A.algebraMap_mem _) hy)
  obtain ⟨a', haMem2, hxa⟩ := dvd_of_pole_vanishing hA ht hxA hRes
  have hx1 : (∑ j, ⟨_, Γ.base (d j)⟩ * α j + ⟨_, Γ.base π⟩ * ⟨y, hA.le hy⟩ : Γ.V) =
      t * ⟨a', hA.le haMem2⟩ := by
    apply Γ.V.subtype_injective
    simp only [map_add, map_sum, map_mul, ValuationSubring.subtype_apply]
    exact hxa
  have hx2 := congrArg Γ.ρ hx1
  simp only [map_add, map_sum, map_mul, Γ.const, (residue_eq_zero_iff π).mpr hπ, map_zero,
    zero_mul, add_zero] at hx2
  have hRhoMem10 : Γ.ρ ⟨a', hA.le haMem2⟩ ∈ Q := by
    have : Γ.ρ ⟨a', hA.le haMem2⟩ ∈ (Q : Set Γ.L) := by
      rw [← hA.image]
      exact ⟨_, haMem2, rfl⟩
    exact this
  have hmem : ∑ j, residue M.O (d j) • Γ.ρ (α j) ∈ valuationBallSubmodule M.residueField4 Q (Γ.ρ t) := by
    rw [hball]
    simp only [Algebra.smul_def]
    rw [hx2, map_mul]
    exact mul_le_of_le_one_right' ((Q.valuation_le_one_iff _).2 hRhoMem10)
  have hResSum : ∑ j, residue M.O (d j) • v j = 0 := by
    have h1 : ∑ j, residue M.O (d j) • v j = (((valuationBallSubmodule M.residueField4 Q (Γ.ρ t)).submoduleOf
        (valuationBallSubmodule M.residueField4 Q 1)).mkQ (∑ j, residue M.O (d j) • (⟨Γ.ρ (α j), hRootBound j⟩ : valuationBallSubmodule M.residueField4 Q 1))) := by
      simp only [map_sum, map_smul, Submodule.mkQ_apply, hValAlpha]
    rw [h1, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    show ((∑ j, residue M.O (d j) • (⟨Γ.ρ (α j), hRootBound j⟩ : valuationBallSubmodule M.residueField4 Q 1) : valuationBallSubmodule M.residueField4 Q 1) : Γ.L)
      ∈ valuationBallSubmodule M.residueField4 Q (Γ.ρ t)
    rw [Submodule.coe_sum]
    exact hmem
  intro j
  exact (residue_eq_zero_iff _).mp (Fintype.linearIndependent_iff.mp hWitness _ hResSum j)

end local_equation_degree_bound

theorem local_equation_degree_bound : DegreeTheoryOfSimultaneousPoles := by
  intro hSetup hClosure33 hPl hLift62 _ hRegular M ι _ Γ Q A ψ hA hinj hψ t ht
  classical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
  have hPiMaxIdeal : π ∈ IsLocalRing.maximalIdeal M.O := (IsLocalRing.mem_maximalIdeal _).mpr hπ.not_isUnit
  have hPiNe : π ≠ 0 := hπ.ne_zero
  have hPiImageNe : algebraMap M.O M.K π ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
    exact (map_ne_zero _).mpr ((map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).mpr hPiNe)
  have hl := fun i => local_equation_degree_bound.coeffs_mem_maximalIdeal_of_vanishesAtPoles hPl hLift62 (hA i) (t i) (ht i) π hPiMaxIdeal
  choose α hAlphaMem15 hMaximal19 using hl
  have happ : ∀ p : (Σ i, Fin (valuationQuotientDimension M.residueField4 (Q i) ((Γ i).ρ (t i)))), ∃ b ∈ integralClosureAdjoin M.F ψ⁻¹,
      ∀ k, ∃ a' ∈ A k, VanishesAtPoles ψ (A k) (b - (if k = p.1 then
        (algebraMap M.O M.K π)⁻¹ * (α p.1 p.2).1 else 0) - a') := by
    intro p
    refine hRegular M ι Γ Q A ψ hA hinj hψ _ (fun k => ⟨π, hPiNe, ?_⟩)
    split_ifs with h
    · subst h
      rw [Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ hPiImageNe, one_mul]
      exact hAlphaMem15 _ _
    · rw [smul_zero]
      exact (A k).zero_mem
  choose b hbMem38 w hCoeffMem60 hw using happ
  have hPiMemClosure : algebraMap M.O M.K π ∈ integralClosureAdjoin M.F ψ⁻¹ := by
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
    exact (integralClosureAdjoin M.F ψ⁻¹).algebraMap_mem _
  have hPiMulMem : ∀ p, algebraMap M.O M.K π * b p ∈ (integralClosureAdjoin M.F ψ⁻¹).toSubmodule :=
    fun p => (integralClosureAdjoin M.F ψ⁻¹).mul_mem hPiMemClosure (hbMem38 p)
  have hInvMem := local_equation_degree_bound.transcendental_inv hψ
  have hRedInput := hClosure33 M.F M.K M.function.1 ψ⁻¹ hInvMem
  have hrank := hRedInput.2.2.2.2
  rw [local_equation_degree_bound.adjoin_inv_eq_adjoin] at hrank
  have hind : LinearIndependent M.F (fun p => (Submodule.Quotient.mk
      (⟨algebraMap M.O M.K π * b p, hPiMulMem p⟩ : (integralClosureAdjoin M.F ψ⁻¹).toSubmodule) :
      Quot (integralClosureAdjoin M.F ψ⁻¹).toSubmodule
        ((integralClosureAdjoin M.F ψ⁻¹).toSubmodule.map (LinearMap.mulLeft M.F ψ⁻¹)))) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hNonzero
    push Not at hNonzero
    obtain ⟨c, -, d, hd, ⟨k₀, j₀⟩, hu⟩ := local_equation_degree_bound.exists_scale_valuationRing_isUnit (O := M.O) g hNonzero
    have hg' : ((∑ p, g p • (⟨algebraMap M.O M.K π * b p, hPiMulMem p⟩ :
        (integralClosureAdjoin M.F ψ⁻¹).toSubmodule) : (integralClosureAdjoin M.F ψ⁻¹).toSubmodule) : M.K) ∈
        (integralClosureAdjoin M.F ψ⁻¹).toSubmodule.map (LinearMap.mulLeft M.F ψ⁻¹) := by
      have h1 : Submodule.mkQ (((integralClosureAdjoin M.F ψ⁻¹).toSubmodule.map
          (LinearMap.mulLeft M.F ψ⁻¹)).submoduleOf
          (integralClosureAdjoin M.F ψ⁻¹).toSubmodule) (∑ p, g p • (⟨algebraMap M.O M.K π * b p, hPiMulMem p⟩ :
          (integralClosureAdjoin M.F ψ⁻¹).toSubmodule)) = 0 := by
        rw [map_sum]
        simpa only [map_smul, Submodule.mkQ_apply] using hg
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
      exact h1
    rw [Submodule.coe_sum] at hg'
    obtain ⟨r, hr, hr'⟩ := Submodule.mem_map.mp hg'
    rw [LinearMap.mulLeft_apply] at hr'
    have hy : ∑ p, algebraMap M.O M.K (d p) * (algebraMap M.O M.K π * b p) =
        ψ⁻¹ * (algebraMap M.F M.K c * r) := by
      rw [mul_left_comm, hr', Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [IsScalarTower.algebraMap_apply M.O M.F M.K, hd p, Submodule.coe_smul, Algebra.smul_def,
        map_mul, mul_assoc]
    have hScalarMem : algebraMap M.F M.K c * r ∈ integralClosureAdjoin M.F ψ⁻¹ :=
      (integralClosureAdjoin M.F ψ⁻¹).mul_mem ((integralClosureAdjoin M.F ψ⁻¹).algebraMap_mem c) hr
    have hvy := local_equation_degree_bound.pole_vanishing_inv_mul_of_integral hClosure33 hψ (A k₀) hScalarMem
    rw [← hy] at hvy
    have hSumMem : VanishesAtPoles ψ (A k₀) (∑ p, algebraMap M.O M.K (d p) * (algebraMap M.O M.K π * b p
        - (if k₀ = p.1 then (α p.1 p.2).1 else 0) - algebraMap M.O M.K π * w p k₀)) := by
      refine (local_equation_degree_bound.poleVanishingSubgroup ψ (A k₀)).sum_mem fun p _ => ?_
      refine local_equation_degree_bound.pole_vanishing_mul_of_mem ((A k₀).algebraMap_mem _) ?_
      have h1 := local_equation_degree_bound.pole_vanishing_mul_of_mem ((A k₀).algebraMap_mem π) (hw p k₀)
      have he : algebraMap M.O M.K π * b p - (if k₀ = p.1 then (α p.1 p.2).1 else 0) -
          algebraMap M.O M.K π * w p k₀ = algebraMap M.O M.K π * (b p - (if k₀ = p.1 then
          (algebraMap M.O M.K π)⁻¹ * (α p.1 p.2).1 else 0) - w p k₀) := by
        split_ifs
        · rw [mul_sub, mul_sub, ← mul_assoc, mul_inv_cancel₀ hPiImageNe, one_mul]
        · ring
      rw [he]
      exact h1
    have hsplit : ∑ p : (Σ i, Fin (valuationQuotientDimension M.residueField4 (Q i) ((Γ i).ρ (t i)))),
        algebraMap M.O M.K (d p) * (if k₀ = p.1 then (α p.1 p.2).1 else 0) =
        ∑ j, algebraMap M.O M.K (d ⟨k₀, j⟩) * (α k₀ j).1 := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single k₀]
      · simp
      · intro i _ hi
        simp [Ne.symm hi]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hx : VanishesAtPoles ψ (A k₀) (∑ j, algebraMap M.O M.K (d ⟨k₀, j⟩) * (α k₀ j).1 +
        algebraMap M.O M.K π * ∑ p, algebraMap M.O M.K (d p) * w p k₀) := by
      have h1 : VanishesAtPoles ψ (A k₀) (_ - _) := (local_equation_degree_bound.poleVanishingSubgroup ψ (A k₀)).sub_mem hvy hSumMem
      have he : ∑ j, algebraMap M.O M.K (d ⟨k₀, j⟩) * (α k₀ j).1 +
          algebraMap M.O M.K π * ∑ p, algebraMap M.O M.K (d p) * w p k₀ =
          ∑ p, algebraMap M.O M.K (d p) * (algebraMap M.O M.K π * b p) -
          ∑ p, algebraMap M.O M.K (d p) * (algebraMap M.O M.K π * b p
            - (if k₀ = p.1 then (α p.1 p.2).1 else 0) - algebraMap M.O M.K π * w p k₀) := by
        rw [← hsplit, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        ring
      rw [he]
      exact h1
    have hyA : ∑ p, algebraMap M.O M.K (d p) * w p k₀ ∈ A k₀ :=
      (A k₀).sum_mem fun p _ => (A k₀).mul_mem ((A k₀).algebraMap_mem _) (hCoeffMem60 p k₀)
    have hmax := hMaximal19 k₀ (fun j => d ⟨k₀, j⟩) _ hyA hx j₀
    exact ((IsLocalRing.mem_maximalIdeal _).mp hmax) hu
  have hfd : FiniteDimensional (IntermediateField.adjoin M.F {ψ}) M.K :=
    (hSetup M.F M.K M.function.1).1 ψ hψ
  have hpos : 0 < Module.finrank (IntermediateField.adjoin M.F {ψ}) M.K := Module.finrank_pos
  have : Module.Finite M.F (Quot (integralClosureAdjoin M.F ψ⁻¹).toSubmodule
      ((integralClosureAdjoin M.F ψ⁻¹).toSubmodule.map (LinearMap.mulLeft M.F ψ⁻¹))) :=
    Module.finite_of_finrank_pos (hrank ▸ hpos)
  have hcard := hind.fintype_card_le_finrank
  rw [Fintype.card_sigma, hrank] at hcard
  simpa only [Fintype.card_fin] using hcard

end ArithmeticCore.SmoothCurveData
