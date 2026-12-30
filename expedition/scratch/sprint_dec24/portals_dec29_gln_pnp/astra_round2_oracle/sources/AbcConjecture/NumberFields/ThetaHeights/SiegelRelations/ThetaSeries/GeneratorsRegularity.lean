module
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.Statements.ThetaSeries

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

private lemma isHermitian_map_im_add_transpose (τ : Matrix (Fin g) (Fin g) ℂ) :
    ((τ + τᵀ).map Complex.im).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by simp [add_comm]

private lemma eventually_mem_siegelDomain {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ siegelDomain g) (D : Matrix (Fin g) (Fin g) ℂ) :
    ∀ᶠ t : ℂ in 𝓝 0, τ + t • D ∈ siegelDomain g := by
  set A : ℂ → Matrix (Fin g) (Fin g) ℝ := fun t => ((τ + t • D) + (τ + t • D)ᵀ).map Complex.im
    with hA
  have hAc : Continuous A := by
    refine Continuous.matrix_map ?_ Complex.continuous_im
    fun_prop
  have hQ : Continuous fun p : ℂ × (Fin g → ℝ) => p.2 ⬝ᵥ (A p.1 *ᵥ p.2) :=
    continuous_snd.dotProduct ((hAc.comp continuous_fst).matrix_mulVec continuous_snd)
  have hpos : ∀ x ∈ Metric.sphere (0 : Fin g → ℝ) 1,
      ∀ᶠ p : ℂ × (Fin g → ℝ) in 𝓝 ((0 : ℂ), x), 0 < p.2 ⬝ᵥ (A p.1 *ᵥ p.2) := by
    intro x hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    have h0 : 0 < x ⬝ᵥ (A 0 *ᵥ x) := by
      have := (show ((τ + τᵀ).map Complex.im).PosDef from hτ).dotProduct_mulVec_pos hx0
      simpa [hA] using this
    exact (isOpen_lt continuous_const hQ).mem_nhds h0
  have hall := (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun t x => 0 < x ⬝ᵥ (A t *ᵥ x)) hpos
  filter_upwards [hall] with t ht
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_map_im_add_transpose _)
    fun x hx => ?_
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy := ht (‖x‖⁻¹ • x) (by simp [norm_smul, hn.ne'])
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hy
  have hinv : 0 < ‖x‖⁻¹ := inv_pos.mpr hn
  show 0 < star x ⬝ᵥ (A t *ᵥ x)
  rw [star_trivial]
  exact (mul_pos_iff_of_pos_left hinv).mp ((mul_pos_iff_of_pos_left hinv).mp hy)

theorem generatorsRegularOf_holds : GeneratorsRegularOf := by
  intro hReg hDeriv hPoly g M
  refine ⟨fun c => ?_, fun f => ?_⟩
  · have hconst : (fun τ => thetaConstant M τ c) = fun τ => weightedThetaSeries M 1 τ c :=
      funext fun τ => (hDeriv g M τ c).1
    rw [hconst]
    exact ⟨(hReg g M 1 c).1, (hReg g M 1 c).2.1⟩
  · let F : Option (SiegelIndex g) × Option (SiegelIndex g) → Matrix (Fin g) (Fin g) ℂ → ℂ :=
      fun st τ => st.2.elim (weightedThetaSeries M 1 τ (f st.1))
        fun p => weightedThetaSeries M (X p.1.1 * X p.1.2) τ (f st.1)
    have hFreg : ∀ st, SiegelHolomorphic (F st) ∧ ContinuousOn (F st) (siegelDomain g) := by
      rintro ⟨s, _ | p⟩
      · exact ⟨(hReg g M 1 (f s)).1, (hReg g M 1 (f s)).2.1⟩
      · exact ⟨(hReg g M _ (f s)).1, (hReg g M _ (f s)).2.1⟩
    obtain ⟨hH, hC⟩ := hPoly g _ F hFreg (mvPolynomialX _ _ ℂ).det
    have heq : ∀ τ ∈ siegelDomain g,
        frameJacobian M τ f = aeval (fun st => F st τ) (mvPolynomialX _ _ ℂ).det := by
      intro τ hτ
      rw [AlgHom.map_det, frameJacobian]
      congr 1
      ext s (_ | p)
      · simp [F, mvPolynomialX, (hDeriv g M τ (f s)).1]
      · simp [F, mvPolynomialX, (hDeriv g M τ (f s)).2 hτ p]
    refine ⟨fun τ hτ D => ?_, hC.congr heq⟩
    refine (hH τ hτ D).congr_of_eventuallyEq ?_
    filter_upwards [eventually_mem_siegelDomain hτ D] with t ht using heq _ ht

end AbcNumberFields.ThetaHeights
