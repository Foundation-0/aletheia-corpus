/- Reading edition
Shows stage slot functions are lattice sections spanning the section space, expands
sections in twisted bases, and derives existence of packed mask images from the theta span
embedding.
-/

import P.Periods.P.PackedMaskImageExistence

namespace PeriodLatticeRealization.ConcreteEstimates

open Transcendence.K Torsion5 Matrix ArithmeticThetaSystem

namespace ExistsPackedMaskImage

variable {g k r m : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : ArithmeticThetaSystem g k Γ}

noncomputable def thetaExpressionValue2 (X : ArithmeticThetaSystem g k Γ) (r : ℕ) (b : LayeredIndex (Fin g) (r * k)) : V (Fin g) → ℂ :=
  open Classical in if IsScaledDualVector X.lattice r (hpq2 b) then scaledTranslatedTheta X.Ω r (hpq2 b) else 0

theorem stageSlot_lattice_section (hr : Even r) (b : LayeredIndex (Fin g) (r * k)) :
    IsLatticeSection X.Ω X.lattice (r ^ 2) (thetaExpressionValue2 X r b) := by
  unfold thetaExpressionValue2
  split_ifs with h
  · exact scaled_theta_is_lattice_section hr h
  · exact (latticeSectionSpace X.Ω X.lattice (r ^ 2)).zero_mem

theorem exists_stage_basis_expansion (r₀ : r ≠ 0) (hr : Even r) (F : latticeSectionSpace X.Ω X.lattice (r ^ 2)) :
    ∃ c : LayeredIndex (Fin g) (r * k) → ℂ, F = ∑ b, c b • (⟨thetaExpressionValue2 X r b, stageSlot_lattice_section hr b⟩ : latticeSectionSpace _ _ _) := by
  obtain ⟨c, hc, sum, -⟩ := exists_coord_expansion r₀ hr F.2
  refine ⟨c, Subtype.ext (sum.trans ?_)⟩
  rw [Submodule.coe_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Submodule.coe_smul]
  show _ = c b • thetaExpressionValue2 X r b
  unfold thetaExpressionValue2
  split_ifs with d
  · rfl
  · rw [hc b d, zero_smul, zero_smul]

theorem exists_ne_zero3 (r₀ : r ≠ 0) (hr : Even r) (x : V (Fin g)) :
    ∃ F, IsLatticeSection X.Ω X.lattice (r ^ 2) F ∧ F x ≠ 0 := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (trivialAbelianVariety_ne_zero X.siegelProof hr r₀ ((r : ℝ) • x))
  let w : (Fin g → ℤ) × (Fin g → ℤ) := (fun i => (b.1 i : ℤ), fun i => (b.2 i : ℤ))
  let t : RatCharSpace (Fin g) := (r : ℚ)⁻¹ • ofIntPair2 w
  have ht : IsScaledDualVector X.lattice r t := fun l hl => by
    obtain ⟨z, hz⟩ := exists_int_symp (ofIntPair_mem_intLattice w) (X.le hl)
    refine ⟨z, ?_⟩
    rw [← hz, ← ratSymp_nsmul_left, nsmul_inv_smul r₀]
  have hTensorEqModel : withTensor t = point2 b := by
    ext i <;> simp [t, w, withTensor, point2, ofIntPair2, div_eq_inv_mul]
  refine ⟨scaledTranslatedTheta X.Ω r t, scaled_theta_is_lattice_section hr ht, ?_⟩
  rw [scaledTranslatedTheta, hTensorEqModel]
  rwa [theta_const_eq_translate X.siegelProof] at hb

theorem exists_twisted_expansion {ρ : Γ →* AddMonoid.End (latticeSectionSpace X.Ω X.lattice (r ^ 2))}
    (hρ : ∀ σ (c : ℂ) F, ρ σ (c • F) = σ.1 c • ρ σ F) {ι : Type} [Fintype ι]
    {G : ι → latticeSectionSpace X.Ω X.lattice (r ^ 2)} (hG : ∀ F, ∃ c : ι → ℂ, F = ∑ i, c i • G i) (σ : Γ)
    (F : latticeSectionSpace X.Ω X.lattice (r ^ 2)) : ∃ c : ι → ℂ, F = ∑ i, c i • ρ σ (G i) := by
  obtain ⟨c, hc⟩ := hG (ρ σ⁻¹ F)
  refine ⟨fun i => σ.1 (c i), ?_⟩
  have e : F = ρ σ (ρ σ⁻¹ F) := by
    change F = (ρ σ * ρ σ⁻¹) F
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [e, hc, map_sum]
  simp only [hρ]

variable {σ : Γ} {ψ ψ' : Fin m → V (Fin g) → ℂ} {f : (Fin g → ℂ) → Fin m → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
  {D C : Matrix (Fin m) (Fin m) ℂ}

theorem exists_conjugate_point_scalar (E : IsProjectiveLatticeEmbedding f Λ) (hΛ : ∀ a, remaining_condition X.Ω a ∈ Λ ↔ a ∈ X.periodLattice3)
    (hκ : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (remaining_condition X.Ω a))
    (hD : ∀ x, (ψ' · x) = D *ᵥ (ψ · x)) (hC : ∀ x, (ψ · x) = C *ᵥ (ψ' · x))
    (hψ : ∀ j, IsLatticeSection X.Ω X.lattice (16 ^ 2) (ψ j)) (hψ' : ∀ j, IsLatticeSection X.Ω X.lattice (16 ^ 2) (ψ' j))
    (hConjPsi : ∀ j, ConjugateOnRationalClasses σ.1 (X.action σ) (ψ j) (ψ' j)) (r₀ : r ≠ 0) (hr : Even r) (a : V (Fin g)) :
    ∃ u, (∃ c : ℂ, (fun j => σ.1 (ψ j a)) = c • (ψ' · u)) ∧ ∃ κ : ℂ, κ ≠ 0 ∧ ∀ F F',
      IsLatticeSection X.Ω X.lattice (r ^ 2) F → IsLatticeSection X.Ω X.lattice (r ^ 2) F' →
        ConjugateOnRationalClasses σ.1 (X.action σ) F F' → σ.1 (F a) = κ * F' u := by
  obtain ⟨ρ, hLocalSpec5, hρ⟩ := X.exists_galois_action r₀ hr
  let G : LayeredIndex (Fin g) (r * k) → latticeSectionSpace X.Ω X.lattice (r ^ 2) := fun b => ⟨thetaExpressionValue2 X r b, stageSlot_lattice_section hr b⟩
  have span : ∀ F, ∃ c : LayeredIndex (Fin g) (r * k) → ℂ, F = ∑ b, c b • G b := exists_stage_basis_expansion r₀ hr
  have hSpanSigma := exists_twisted_expansion hρ span σ
  have val {ι : Type} [Fintype ι] {H : latticeSectionSpace X.Ω X.lattice (r ^ 2)} {c : ι → ℂ}
      {K : ι → latticeSectionSpace X.Ω X.lattice (r ^ 2)} (h : H = ∑ i, c i • K i) (x : V (Fin g)) :
      H.1 x = ∑ i, c i * (K i).1 x := by
    rw [h, Submodule.coe_sum]
    simp [Finset.sum_apply]
  have ne' : ∀ x, ∃ b, (ρ σ (G b)).1 x ≠ 0 := fun x => by
    obtain ⟨F, hF, FixingAutomorphisms⟩ := exists_ne_zero3 r₀ hr x
    obtain ⟨c, hc⟩ := hSpanSigma ⟨F, hF⟩
    by_contra! h
    exact FixingAutomorphisms (by simpa [h] using val hc x)
  obtain ⟨b₀, hb₀⟩ : ∃ b, (G b).1 a ≠ 0 := by
    obtain ⟨F, hF, FixingAutomorphisms⟩ := exists_ne_zero3 r₀ hr a
    obtain ⟨c, hc⟩ := span ⟨F, hF⟩
    by_contra! h
    exact FixingAutomorphisms (by simpa [h] using val hc a)
  obtain ⟨u, c, hc⟩ := exists_nonvanishing_point (Φ := fun b => (G b).1) (Φ' := fun b => (ρ σ (G b)).1) E hΛ hκ hD hC hψ hψ' hConjPsi
    (fun b => (G b).2) (fun b => (ρ σ (G b)).2) (fun b => hLocalSpec5 σ (G b)) ne' a
  obtain ⟨j₀, hj0Ne⟩ : ∃ j, ψ j a ≠ 0 := by
    obtain ⟨κ, hKappaNe6, e⟩ := hκ a
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (E.ne_zero (remaining_condition X.Ω a))
    refine ⟨j, ?_⟩
    rw [show ψ j a = (κ • f (remaining_condition X.Ω a)) j from congrFun e j, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero hKappaNe6 hj
  have hSigmaPsiNeZero : σ.1 (ψ j₀ a) ≠ 0 := by simpa using hj0Ne
  have hSigmaNe : σ.1 ((G b₀).1 a) ≠ 0 := by simpa using hb₀
  refine ⟨u, ⟨c * (ρ σ (G b₀)).1 u / σ.1 ((G b₀).1 a), funext fun j => ?_⟩, c * ψ' j₀ u / σ.1 (ψ j₀ a), ?_,
    fun F F' hF hF' cF => ?_⟩
  · have := hc j b₀
    rw [map_mul] at this
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination this
  · intro o
    have := hc j₀ b₀
    rw [map_mul] at this
    rcases div_eq_zero_iff.1 o with o | o
    · exact mul_ne_zero hSigmaPsiNeZero hSigmaNe (by rw [this, ← mul_assoc, o, zero_mul])
    · exact hSigmaPsiNeZero o
  · obtain ⟨d, hd⟩ := span ⟨F, hF⟩
    have e₁ : F' = (ρ σ ⟨F, hF⟩).1 := conjugate_unique_of_section hF' (ρ σ ⟨F, hF⟩).2 cF (hLocalSpec5 σ ⟨F, hF⟩)
    have e₂ : ρ σ ⟨F, hF⟩ = ∑ b, σ.1 (d b) • ρ σ (G b) := by
      rw [hd, map_sum]
      simp only [hρ]
    rw [e₁, val e₂ u, show F a = _ from val hd a, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have := hc j₀ b
    rw [map_mul] at this
    rw [map_mul]
    field_simp
    linear_combination σ.1 (d b) * this

end ExistsPackedMaskImage

open ExistsPackedMaskImage in
theorem packed_mask_image_of_span : ThetaSpanEmbedding → ExistsPackedMaskImage := by
  intro hE g k Γ X σ a
  obtain ⟨m, ψ, f, Λ, span, E, hΛ, hκ⟩ := hE g k Γ X
  obtain ⟨ρ, hLocalSpec5, hρ⟩ := X.exists_galois_action (r := 16) (by norm_num) (by decide)
  have mem (j) : ψ j ∈ latticeSectionSpace X.Ω X.lattice (16 ^ 2) := by
    rw [← span]
    exact Submodule.subset_span ⟨j, rfl⟩
  let Ψ : Fin m → latticeSectionSpace X.Ω X.lattice (16 ^ 2) := fun j => ⟨ψ j, mem j⟩
  have hPsiSpans : ∀ F, ∃ c : Fin m → ℂ, F = ∑ j, c j • Ψ j := fun F => by
    have : F.1 ∈ Submodule.span ℂ (Set.range ψ) := by
      rw [span]
      exact F.2
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 this
    exact ⟨c, Subtype.ext (by rw [Submodule.coe_sum]; simpa [Ψ] using hc.symm)⟩
  obtain ⟨D, hD⟩ : ∃ D : Matrix (Fin m) (Fin m) ℂ, ∀ x, (fun j => (ρ σ (Ψ j)).1 x) = D *ᵥ (ψ · x) := by
    choose D hD using fun j => hPsiSpans (ρ σ (Ψ j))
    refine ⟨Matrix.of D, fun x => funext fun j => ?_⟩
    have := congrArg (fun F : latticeSectionSpace X.Ω X.lattice (16 ^ 2) => F.1 x) (hD j)
    simpa [mulVec, dotProduct, Finset.sum_apply, Ψ] using this
  obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin m) (Fin m) ℂ, ∀ x, (ψ · x) = C *ᵥ (fun j => (ρ σ (Ψ j)).1 x) := by
    choose C hC using fun j => exists_twisted_expansion hρ hPsiSpans σ (Ψ j)
    refine ⟨Matrix.of C, fun x => funext fun j => ?_⟩
    have := congrArg (fun F : latticeSectionSpace X.Ω X.lattice (16 ^ 2) => F.1 x) (hC j)
    simpa [mulVec, dotProduct, Finset.sum_apply, Ψ] using this
  have step (r : ℕ) (r₀ : r ≠ 0) (hr : Even r) := exists_conjugate_point_scalar (ψ' := fun j => (ρ σ (Ψ j)).1) E hΛ hκ hD hC
    mem (fun j => (ρ σ (Ψ j)).2) (fun j => hLocalSpec5 σ (Ψ j)) r₀ hr a
  obtain ⟨u₀, ⟨c₀, hc₀⟩, -⟩ := step 2 two_ne_zero even_two
  refine ⟨u₀, fun r r₀ hr => ?_⟩
  obtain ⟨u, ⟨c, hc⟩, κ, hKappaNe6, hKappaSpec⟩ := step r r₀ hr
  have hcNeZero : c ≠ 0 := by
    rintro rfl
    obtain ⟨κ', hKappaMem3, e⟩ := hκ a
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (E.ne_zero (remaining_condition X.Ω a))
    have h₁ := congrFun hc j
    have h₂ := congrFun e j
    simp only [Pi.smul_apply, smul_eq_mul, zero_mul] at h₁ h₂
    have h₃ : ψ j a = 0 := by simpa using h₁
    rw [h₂] at h₃
    exact mul_ne_zero hKappaMem3 hj h₃
  have hSubMem6 : u - u₀ ∈ X.periodLattice3 := sub_mem_period_of_proportional E hΛ hκ hD hC hcNeZero (hc.symm.trans hc₀)
  obtain ⟨l, hl, el⟩ := ArithmeticThetaSystem.mem_periodLattice_iff5.1 hSubMem6
  obtain ⟨e, e₀, he⟩ := ExistsPackedMaskImage.lattice_translate_factor (X := X) (r ^ 2) hl u₀
  refine ⟨κ * e, mul_ne_zero hKappaNe6 e₀, fun F F' hF hF' cF => ?_⟩
  rw [hKappaSpec F F' hF hF' cF, show u = u₀ + withTensor l by rw [el]; abel, he F' hF', mul_assoc]

end PeriodLatticeRealization.ConcreteEstimates
