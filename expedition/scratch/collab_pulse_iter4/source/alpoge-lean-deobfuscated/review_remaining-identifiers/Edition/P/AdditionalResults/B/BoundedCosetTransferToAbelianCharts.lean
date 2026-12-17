/- Reading edition
Transfers subgroup size bounds and homogeneous vanishing conditions through a
coordinate-preserving group equivalence to derive a coset bound for abelian varieties.
-/

import P.AdditionalResults.B.BoundedLogFormModelConstruction
import P.AdditionalResults.E.EffectiveAbelianBoundTransfers
import P.Vojta.N.NormalizedBoundsFromFrameEstimates

namespace AbelianSetting2

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial ArithmeticResults.LogCotangent2 ArithmeticCore.V.Vojta

namespace AbelianCosetBoundTransfer

variable {K : Ground2} {A : AbelianVariety2 K} {r m : ℕ} {c : A.importedCharts (r + 1)}
  {ρ : Fin m → MvPolynomial (Fin (r + 1)) K} {ω : importedLogForms ρ} {G₁ : ω.importedGroupLaw}
  {f : Additive (A.RationalPoint2 (algebraMap K Algebraic2)) ≃+ G₁.RationalPoint2 Algebraic2}

theorem algOfSize_mono56 {τ L : Type} [CommRing L] {a a' : ℕ} {y : τ → L} {x : L} (h : a ≤ a')
    (hx : AlgOfSize2 a y x) : AlgOfSize2 a' y x := by
  obtain ⟨H, hH, hb, hBasisProp⟩ := hx
  exact ⟨H, hH, BoundedLogFormModels.bounded_mono238 h hb, hBasisProp⟩

theorem sized_subgroup_comap_of_coordinates (hf : ∀ P x, (f (.ofMul P)).Has2 x ↔ c.RepresentsPoint P x) {a a' : ℕ} (ha : a ≤ a')
    {H : AddSubgroup (G₁.RationalPoint2 Algebraic2)} (hH : G₁.SizedSubgroup2 a H) :
    c.SizedSubgroup2 a' (AbelianHeightBoundTransfer.comapAdditiveEquiv f H) := by
  obtain ⟨L, _, _, _, _, δ, o, b, T, hδ, hbo, hind, hsize, hmem⟩ := hH
  refine ⟨L, inferInstance, inferInstance, o, b, T, hbo, hind, fun l => algOfSize_mono56 ha (hsize l),
    fun P y hy => ?_⟩
  rw [AbelianHeightBoundTransfer.mem_pulled_back_subgroup_iff, hmem]
  have hP := (hf P y).2 hy
  refine forall_congr' fun q => forall_congr' fun e => forall_congr' fun hq => ?_
  rw [BoundedLogFormModels.aeval_rep_eq_zero_iff_of_isHomogeneous5 hδ hq, BoundedLogFormModels.aeval_rep_eq_zero_iff_of_isHomogeneous5 hP hq]

theorem isOn_iff_of_chart_coordinates {κ : Type} {σ : κ → MvPolynomial (Fin (r + 1)) K} (hσ : Homogeneous2 σ)
    (hf : ∀ P x, (f (.ofMul P)).Has2 x ↔ c.RepresentsPoint P x) {P : A.RationalPoint2 (algebraMap K Algebraic2)}
    {x : Fin (r + 1) → Algebraic2} (hx : c.RepresentsPoint P x) : (f (.ofMul P)).On2 σ ↔ ∀ i, aeval x (σ i) = 0 :=
  forall_congr' fun i => by
    obtain ⟨e, he⟩ := hσ i
    exact BoundedLogFormModels.aeval_rep_eq_zero_iff_of_isHomogeneous5 ((hf P x).2 hx) he

end AbelianCosetBoundTransfer

open AbelianCosetBoundTransfer BoundedLogFormModels in
theorem coset_bound_of_log_form_bound : AbelianCosetBoundTransfer := by
  intro projModel presentation closedLocus G G' hIteratedLift resize hCosetBound g K _ θ A r c hc κ σ hσ hSigmaAux F _ hLeAux P x n z hPx hSigmaEq
    hn hz
  obtain ⟨m, ρ, ω, G₁, f, L, _, _, o, ζ, hρ, span, closed, hΛ, hOmegaProp, hRhoProp, hgen, hf⟩ :=
    exists_bounded_log_form_model projModel presentation closedLocus resize hc
  letI : Algebra K F := (IntermediateField.inclusion hLeAux).toRingHom.toAlgebra
  haveI : IsScalarTower K F Algebraic2 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F Algebraic2 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  have hFSigma : (f (.ofMul P)).On2 σ := (isOn_iff_of_chart_coordinates hσ hf hPx).2 hSigmaEq
  have hNfEval : (n • f (.ofMul P)).Has2 fun l => algebraMap F Algebraic2 (z l) := by
    rw [← map_nsmul, ← ofMul_pow]
    exact (hf _ _).2 hz
  obtain ⟨H, Q, F'', _, y, hsize, hQ, hPQ, hcos, hQProp, hYProp⟩ :=
    hCosetBound (G g) K θ r (Fin m) κ ρ hρ ω G₁ span closed hΛ hOmegaProp (laws_of_size_mono (le_self_of_iteratedLift hIteratedLift g) hRhoProp) L o ζ
      hgen σ hσ (fun i => sized_mono (le_self_of_iteratedLift hIteratedLift g) (hSigmaAux i)) F Algebraic2 (f (.ofMul P)) n z hFSigma hn hNfEval
  have hrank : finrank ℚ F * finrank F F'' = finrank ℚ (F''.restrictScalars ℚ) := Module.finrank_mul_finrank ℚ F F''
  refine ⟨AbelianHeightBoundTransfer.comapAdditiveEquiv f H, (f.symm Q).toMul, F''.restrictScalars ℚ, ‹NumberField F''›, y,
    sized_subgroup_comap_of_coordinates hf (comp_add_le_of_iteratedLift hIteratedLift g _) hsize, fun t ht => F''.algebraMap_mem ⟨t, ht⟩,
    (hf _ _).1 (by rw [ofMul_toMul, AddEquiv.apply_symm_apply]; exact hQ), ?_, fun b hb w hw => ?_, ?_, ?_⟩
  · rw [AbelianHeightBoundTransfer.mem_pulled_back_subgroup_iff, ofMul_mul, ofMul_inv, map_add, map_neg, ofMul_toMul, AddEquiv.apply_symm_apply,
      neg_add_eq_sub]
    exact hPQ
  · have h1 := hcos _ ((AbelianHeightBoundTransfer.mem_pulled_back_subgroup_iff f H b).1 hb)
    rw [← AddEquiv.apply_symm_apply f Q, ← map_add, ← ofMul_toMul (f.symm Q), ← ofMul_mul] at h1
    exact (isOn_iff_of_chart_coordinates hσ hf hw).1 h1
  · rw [← hrank]
    exact (Nat.mul_le_mul_left _ hQProp).trans (mul_nested_apply_le_lift hIteratedLift g _)
  · refine hYProp.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast comp_add_le_of_iteratedLift hIteratedLift g _) ?_)
    linarith [ArithmeticCore.V.CenteredGaussianCombinations.log_abs_discr_nonneg36 F]

end AbelianSetting2
