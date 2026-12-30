module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.NormalizedForm

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial MeasureTheory

variable {g M : ℕ}

private lemma eval₂_sumElim_smul {L : Type} [CommSemiring L] (s : L →+* ℂ)
    (P : MvPolynomial (Characteristic g M ⊕ Characteristic g M) L) {d : ℕ}
    (hP : P.IsWeightedHomogeneous (nullDegreeWeight g M) d) (κ : ℂ)
    (u v : Characteristic g M → ℂ) :
    eval₂ s (Sum.elim (κ • u) v) P = κ ^ d * eval₂ s (Sum.elim u v) P := by
  classical
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [← hP (mem_support_iff.mp hn)]
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fintype.sum_sum_type, nullDegreeWeight]
  ring

private lemma twistedThetaValue_substituteThetaNulls {L : Type} [Field L] (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : Characteristic g M ≃ Characteristic g M)
    (ε : Characteristic g M → ℂ) (y : Characteristic g M → L)
    (P : MvPolynomial (Characteristic g M ⊕ Characteristic g M) L) (z : Fin g → ℂ) :
    twistedThetaValue s τ σ ε (substituteThetaNulls y P) z =
      eval₂ s (Sum.elim (s ∘ y) fun c => ε c * thetaFunction M τ z (σ c)) P := by
  unfold twistedThetaValue substituteThetaNulls
  rw [aeval_def, ← coe_eval₂Hom, eval₂_comp_left]
  congr 1
  · ext a; simp [MvPolynomial.algebraMap_eq]
  · ext (c | c) <;> simp

private lemma differentiableAt_const_mul_theta (hAn : ThetaAnalytic)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (a : ℂ) (c : Characteristic g M)
    (z : Fin g → ℂ) : DifferentiableAt ℂ (fun w => a * thetaFunction M τ w c) z :=
  ((hAn g M τ hτ c z (Set.mem_univ _)).differentiableAt).const_mul a

private lemma wronskian_twisted (hAn : ThetaAnalytic) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) (σ : Characteristic g M ≃ Characteristic g M) (ε : Characteristic g M → ℂ)
    (I : Option (Fin g) → Characteristic g M) (z : Fin g → ℂ) :
    (Matrix.of fun s t : Option (Fin g) =>
        t.elim (ε (I s) * thetaFunction M τ z (σ (I s))) fun k =>
          fderiv ℂ (fun w => ε (I s) * thetaFunction M τ w (σ (I s))) z (Pi.single k 1)).det =
      (∏ t, ε (I t)) * zJacobian M τ z (σ ∘ I) := by
  have hmat : (Matrix.of fun s t : Option (Fin g) =>
        t.elim (ε (I s) * thetaFunction M τ z (σ (I s))) fun k =>
          fderiv ℂ (fun w => ε (I s) * thetaFunction M τ w (σ (I s))) z (Pi.single k 1)) =
      Matrix.diagonal (fun s => ε (I s)) * Matrix.of fun s t : Option (Fin g) =>
        t.elim (thetaFunction M τ z ((σ ∘ I) s)) fun k =>
          fderiv ℂ (fun w => thetaFunction M τ w ((σ ∘ I) s)) z (Pi.single k 1) := by
    ext s t
    rw [Matrix.diagonal_mul]
    cases t with
    | none => simp
    | some k =>
      simp only [Matrix.of_apply, Option.elim_some, Function.comp_apply]
      rw [fderiv_const_mul ((hAn g M τ hτ _ z (Set.mem_univ _)).differentiableAt)]
      simp
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
  rfl

theorem densityOfModelOf_holds : DensityOfModelOf := by
  intro hR hWr hAn g M hM L _ y F _ _ ρ m I b A B d e s τ' σ ε κ hA hB hyb hκ hρA hρX hcoord
    hcoeff hτ hε hker hconst hid
  have hbic : ∀ z, twistedBiconeValue M τ' σ ε z =
      Sum.elim (κ • (s ∘ y)) fun c => ε c * thetaFunction M τ' z (σ c) := by
    intro z
    unfold twistedBiconeValue
    rw [← hconst]
  have hval : ∀ P : MvPolynomial (Characteristic g M ⊕ Characteristic g M) L,
      P.IsWeightedHomogeneous (nullDegreeWeight g M) d → ∀ z,
      eval (twistedBiconeValue M τ' σ ε z) (P.map s) =
        κ ^ d * twistedThetaValue s τ' σ ε (substituteThetaNulls y P) z := by
    intro P hP z
    rw [eval_map, hbic, eval₂_sumElim_smul s P hP, twistedThetaValue_substituteThetaNulls]
  have hb : ε b * thetaConstant M τ' (σ b) = κ * s (y b) := by
    simpa using congrFun hconst b
  have hρQ : ρ (substituteThetaNulls y A * C (y b ^ 2)) =
      ρ (substituteThetaNulls y A) * algebraMap L F (y b ^ 2) := by
    rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  have hρQ0 : ρ (substituteThetaNulls y A * C (y b ^ 2)) ≠ 0 := by
    rw [hρQ]
    exact mul_ne_zero hρA ((map_ne_zero _).mpr (pow_ne_zero 2 hyb))
  obtain ⟨hQne, hQre, -⟩ := hR g M L F ρ s τ' σ ε hτ hε hker (substituteThetaNulls y B)
    (substituteThetaNulls y A * C (y b ^ 2)) hρQ0
  obtain ⟨h0ne, -, -⟩ := hR g M L F ρ s τ' σ ε hτ hε hker (X (I none)) (X (I none)) hρX
  have hder : ∀ᵐ z, ∀ j : Fin g,
      fderiv ℂ (thetaRealize s τ' σ ε ρ (ρ (X (I (some j))) / ρ (X (I none)))) z =
        fderiv ℂ (fun w => twistedThetaValue s τ' σ ε (X (I (some j))) w /
          twistedThetaValue s τ' σ ε (X (I none)) w) z :=
    ae_all_iff.mpr fun j => (hR g M L F ρ s τ' σ ε hτ hε hker _ _ hρX).2.2
  filter_upwards [hQne, hQre, h0ne, hder] with z hQz hre h0z hdz
  have hcoeff' : ((m.coeff : thetaFunctionField hM ρ) : F) =
      ρ (substituteThetaNulls y B) / ρ (substituteThetaNulls y A * C (y b ^ 2)) := by
    rw [hcoeff, hρQ]
  rw [twistedThetaValue, eval₂_X] at h0z
  have hW := hWr g (fun t w => ε (I t) * thetaFunction M τ' w (σ (I t))) z
    (fun t => differentiableAt_const_mul_theta hAn hτ _ _ z) h0z
  rw [wronskian_twisted hAn hτ σ ε I z] at hW
  have hD : (Matrix.of fun j k : Fin g =>
      fderiv ℂ (thetaRealize s τ' σ ε ρ ((m.coord j : thetaFunctionField hM ρ) : F)) z
        (Pi.single k 1)).det =
      (Matrix.of fun j k : Fin g => fderiv ℂ (fun w =>
        ε (I (some j)) * thetaFunction M τ' w (σ (I (some j))) /
          (ε (I none) * thetaFunction M τ' w (σ (I none)))) z (Pi.single k 1)).det := by
    congr 1
    ext j k
    simp only [Matrix.of_apply]
    rw [hcoord j, hdz j]
    simp [twistedThetaValue]
  have hQv : twistedThetaValue s τ' σ ε (substituteThetaNulls y A * C (y b ^ 2)) z =
      twistedThetaValue s τ' σ ε (substituteThetaNulls y A) z * s (y b) ^ 2 := by
    simp [twistedThetaValue, eval₂_mul]
  have hI := hid z
  rw [hval B hB.1 z, hval A hA.1 z, hb] at hI
  unfold formDensity
  rw [hcoeff', hre, hD, hQv]
  rw [hQv] at hQz
  rw [div_mul_eq_mul_div, div_eq_iff hQz]
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero d hκ) (pow_ne_zero (g + 1) h0z))
  linear_combination (κ ^ d * twistedThetaValue s τ' σ ε (substituteThetaNulls y B) z) * hW + hI

end AbcNumberFields.ThetaHeights
