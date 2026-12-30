module
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.Statements.Statement
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.FourierExpansion.ThetaConstants

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex MvPolynomial Filter Topology

namespace SiegelFourier

variable {g : ℕ}

theorem hasExpansion_frameJacobian {M : ℕ} (hM : 0 < M) (f : Frame g M) :
    ∃ e, HasExpansion (2 * M ^ 2) e (fun τ => frameJacobian M τ f) := by
  have hentry : ∀ s t : Option (SiegelIndex g), ∃ e, HasExpansion (2 * M ^ 2) e
      (fun τ => (Matrix.of fun s t : Option (SiegelIndex g) =>
        t.elim (thetaConstant M τ (f s)) fun p => thetaConstantDeriv M τ (f s) p) s t) := by
    intro s t
    cases t with
    | none => simpa using hasExpansion_thetaConstant hM (f s)
    | some p => simpa using hasExpansion_thetaConstantDeriv hM (f s) p
  have h := hasExpansion_sum (L := 2 * M ^ 2)
    (Finset.univ : Finset (Equiv.Perm (Option (SiegelIndex g))))
    (F := fun σ τ => ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∏ i, (Matrix.of fun s t : Option (SiegelIndex g) =>
        t.elim (thetaConstant M τ (f s)) fun p => thetaConstantDeriv M τ (f s) p) (σ i) i)
    (fun σ _ => hasExpansion_const_mul (isAlgebraic_intCast _)
      (hasExpansion_prod Finset.univ (fun i _ => hentry (σ i) i)))
  simpa only [frameJacobian, Matrix.det_apply'] using h

theorem hasExpansion_monomial {M : ℕ} (hM : 0 < M) (m : Characteristic g M ⊕ Frame g M →₀ ℕ) :
    ∃ e, HasExpansion (2 * M ^ 2) e
      (fun τ => aeval (thetaFrameValue M τ) (monomial m (1 : ℂ))) := by
  have hgen : ∀ s : Characteristic g M ⊕ Frame g M,
      ∃ e, HasExpansion (2 * M ^ 2) e (fun τ => thetaFrameValue M τ s) := by
    intro s
    cases s with
    | inl c => exact hasExpansion_thetaConstant hM c
    | inr f => exact hasExpansion_frameJacobian hM f
  have h := hasExpansion_prod (L := 2 * M ^ 2) m.support
    (F := fun s τ => ∏ _k ∈ Finset.range (m s), thetaFrameValue M τ s)
    (fun s _ => hasExpansion_prod _ (fun _ _ => hgen s))
  simpa [aeval_monomial, Finsupp.prod, Finset.prod_const, Finset.card_range] using h

end SiegelFourier

open SiegelFourier

theorem fourierExpansion_holds : FourierExpansion := by
  intro g M hM
  refine ⟨2 * M ^ 2, by positivity, ?_⟩
  choose ψ hψ using fun m => hasExpansion_monomial (g := g) hM m
  let Φ := (basisMonomials (Characteristic g M ⊕ Frame g M) ℂ).constr ℂ ψ
  have hΦm : ∀ u a, Φ (monomial u a) = a • ψ u := by
    intro u a
    have : monomial u a = a • (basisMonomials (Characteristic g M ⊕ Frame g M) ℂ) u := by
      rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
    rw [this, map_smul, Module.Basis.constr_basis]
  have key : ∀ G : MvPolynomial (Characteristic g M ⊕ Frame g M) ℂ,
      (∀ T, Φ G T ≠ 0 → IsPosSemidefExponent T) ∧ ∀ τ, Siegel τ →
        Summable (fun T => ‖Φ G T * fourierTerm (2 * M ^ 2) T τ‖) ∧
        HasSum (fun T => Φ G T * fourierTerm (2 * M ^ 2) T τ)
          (aeval (thetaFrameValue M τ) G) := by
    intro G
    induction G using MvPolynomial.induction_on' with
    | monomial u a =>
      obtain ⟨h1, -, h3⟩ := hψ u
      refine ⟨fun T hT => h1 T ?_, fun τ hτ => ?_⟩
      · intro h0
        apply hT
        rw [hΦm, Pi.smul_apply, h0, smul_zero]
      · obtain ⟨hs, hh⟩ := h3 τ hτ
        have e1 : aeval (thetaFrameValue M τ) (monomial u a) =
            a * aeval (thetaFrameValue M τ) (monomial u (1 : ℂ)) := by
          simp only [aeval_monomial, map_one, one_mul, Algebra.algebraMap_self, RingHom.id_apply]
        rw [hΦm, e1]
        refine ⟨?_, ?_⟩
        · simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc, norm_mul] using hs.mul_left ‖a‖
        · simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using hh.mul_left a
    | add p q hp hq =>
      refine ⟨fun T hT => ?_, fun τ hτ => ?_⟩
      · rw [map_add, Pi.add_apply] at hT
        by_cases h : Φ p T = 0
        · rw [h, zero_add] at hT
          exact hq.1 T hT
        · exact hp.1 T h
      · obtain ⟨hs1, hh1⟩ := hp.2 τ hτ
        obtain ⟨hs2, hh2⟩ := hq.2 τ hτ
        rw [map_add, map_add]
        refine ⟨?_, ?_⟩
        · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun T => ?_) (hs1.add hs2)
          simp only [Pi.add_apply, add_mul]
          exact norm_add_le _ _
        · simpa only [Pi.add_apply, add_mul] using hh1.add hh2
  refine ⟨Φ, fun G T hT => (key G).1 T hT, fun G τ hτ => ((key G).2 τ hτ).2, fun m T => ?_,
    fun G hG => ?_⟩
  · rw [hΦm, one_smul]
    exact (hψ m).2.1 T
  · refine coeff_eq_zero_of_hasSum_zero (L := 2 * M ^ 2) (by positivity) _
      (fun τ hτ => ((key G).2 τ hτ).1) (fun τ hτ => ?_)
    simpa only [hG τ hτ] using ((key G).2 τ hτ).2

end AbcNumberFields.ThetaHeights
