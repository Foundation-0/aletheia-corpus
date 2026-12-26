/- Reading edition
Assembles the lifted log-form data on the enlarged coordinate system, and shows
homogeneity of the new equations and that embedded points satisfy them and stay in the
interior.
-/

module
public import P.Consequences.U.UnitEmbeddingFormAxioms

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.heightBoundTransfer
open MvPolynomial
variable {S : Type} [Fintype S] [DecidableEq S] {r : ℕ} {k : Type} [Field k] {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k}

variable (S) in
def liftedForms (ω : importedLogForms ρ) : importedLogForms (eqns (S := S) ρ) where
  M := ω.M + 1
  g := ω.g + Fintype.card (S × Fin 2)
  c := coeff ω
  Λ := liftedLambda ω.Λ
  homogeneous := coeff_isHomogeneous ω
  unit := coord_ne_zero_of_mem_liftedLambda ω
  linearRelation2 := logValue_self_eq_zero ω
  glue := logValue_glue ω

theorem aeval_smul_of_homogeneous {R A σ : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : A) (x : σ → A) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hDegSum : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hDegSum]
  ring

theorem isHomogeneous_eqns (hρ : Homogeneous2 ρ) : Homogeneous2 (eqns (S := S) ρ) := by
  rintro (⟨p, q⟩ | ⟨i, κ⟩ | ⟨l, s, t⟩)
  · exact ⟨2, ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).sub ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _))⟩
  · obtain ⟨e, he⟩ := hρ i
    exact ⟨e, he.rename_isHomogeneous⟩
  · fin_cases t
    · exact ⟨2, ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).sub ((isHomogeneous_X _ _).pow 2)⟩
    · exact ⟨1, ((isHomogeneous_X _ _).add (isHomogeneous_X _ _)).sub (isHomogeneous_X _ _)⟩
    · exact ⟨2, ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).sub ((isHomogeneous_X _ _).pow 2)⟩

@[simp] theorem aeval_Y_embedding {F : Type} [Field F] [Algebra k F] (z : Fin (r + 1) → F) (c : S → F)
    (p : Fin (r + 1) × ExtendedCoeffIndex S) : aeval (extendedCoordinates2 z c) (Y p : MvPolynomial _ k) = z p.1 * extendedCoeffFactor c p.2 := by
  simp [Y, extendedCoordinates2]

theorem aeval_eqns_embedding {F : Type} [Field F] [Algebra k F] (hρ : Homogeneous2 ρ) {z : Fin (r + 1) → F}
    (hz : ∀ i, aeval z (ρ i) = 0) {c : S → F} (hc0 : ∀ s, c s ≠ 0) (hc1 : ∀ s, c s ≠ 1) (i : WittCoeffAgreement S r ι) :
    aeval (extendedCoordinates2 z c) (eqns ρ i) = 0 := by
  rcases i with (⟨p, q⟩ | ⟨i, κ⟩ | ⟨l, s, t⟩)
  · simp only [eqns, map_sub, map_mul, aeval_Y_embedding]
    ring
  · obtain ⟨e, he⟩ := hρ i
    simp only [eqns, aeval_rename]
    have hf : extendedCoordinates2 z c ∘ (fun m => leadingCoefficientSpace S r (m, κ)) = extendedCoeffFactor c κ • z := by
      funext m
      simp [extendedCoordinates2, mul_comm]
    rw [hf, aeval_smul_of_homogeneous he, hz i, mul_zero]
  · have h1 : (1 : F) - c s ≠ 0 := sub_ne_zero.2 (hc1 s).symm
    have h0 := hc0 s
    fin_cases t
    · simp [eqns, inverseComplementRelation, extendedCoeffFactor]
      linear_combination (z l ^ 2) * mul_inv_cancel₀ h0
    · simp [eqns, inverseComplementRelation, extendedCoeffFactor]
      ring
    · simp [eqns, inverseComplementRelation, extendedCoeffFactor]
      linear_combination (z l ^ 2) * mul_inv_cancel₀ h1

theorem interior_embedding {F : Type} [Field F] {Λ : Fin (r + 1) → Finset (Fin (r + 1))} {z : Fin (r + 1) → F}
    (hz : Interior2 Λ z) (c : S → F) : Interior2 (liftedLambda Λ) (extendedCoordinates2 z c) := by
  obtain ⟨o, hΛ, ho⟩ := hz
  refine ⟨leadingCoefficientSpace S r (o, none), ?_, by simpa [extendedCoordinates2, extendedCoeffFactor] using ho⟩
  ext j
  simp [liftedLambda, hΛ]

end ArithmeticResults.LogCotangent2.heightBoundTransfer
