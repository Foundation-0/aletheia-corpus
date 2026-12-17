/- Reading edition
Use generic theta evaluations and their Galois action to
construct the pullback by multiplication by M². Every theta
translation fixes the image of this algebra endomorphism.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements
public import P.AbelianHeights.T.ThetaGaloisChainAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
open Filter

theorem theta_generation_assembly : divisibilityTorsionStep := by
  intro hG _ hL hN hV _ g M hM τ he hτ E _ _ x hx Θ hΘ
  obtain ⟨_, gen⟩ := hN g M hM τ he hτ E x hx
  have V := hV g M hM τ he hτ E x hx
  have hMNe : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (M : ℂ) ^ 2 := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := hc ▸ pow_ne_zero _ hMNe
  have hs : Tendsto (fun z : Unit → Fin g → ℂ => c • z) (residual _) (residual _) :=
    tendsto_residual_of_isOpenMap (continuous_const_smul c) (isOpenMap_smul₀ hc0)
  obtain ⟨z, ⟨ev, hEvalProp, -⟩, hGenZ, hScaledEval, -⟩ :=
    (dense_of_mem_residual ((gen Unit).and (hs.eventually (gen Unit)))).nonempty
  replace hEvalProp : IsScaledThetaEvaluation τ x (z ()) (ev ()) := hEvalProp ()
  replace hScaledEval : IsScaledThetaEvaluation τ x (c • z ()) (hGenZ ()) := hScaledEval ()
  have hSmulClosed : ∀ {w : Fin g → ℂ}, IsComplexStructure τ M w → IsComplexStructure τ M (c • w) := by
    rintro w ⟨n, rfl⟩
    refine ⟨fun j => (M : ℤ) ^ 2 * n j, ?_⟩
    rw [remaining_condition, remaining_condition, ← Matrix.mulVec_smul]
    congr 1
    ext j
    simp [hc]
    ring
  obtain ⟨T, hT⟩ : ∃ T : (Unit → Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ), ∀ y, T y = c • y () :=
    ⟨{ toFun := fun y => c • y ()
       map_add' := fun y y' => smul_add _ _ _
       map_smul' := fun a y => by
         simp only [Pi.smul_apply, RingHom.id_apply]
         exact smul_comm _ _ _ }, fun _ => rfl⟩
  have hper : ∀ y : Unit → Fin g → ℂ, (∀ j, IsComplexStructure τ M (y j)) → IsComplexStructure τ M (T y) := fun y hy => by
    rw [hT]
    exact hSmulClosed (hy ())
  have scale : ∀ {σ : ℂ ≃ₐ[AlgebraicNumbers3] ℂ} {w w' : Fin g → ℂ}, HasLabelSymmetry τ M σ w w' → HasLabelSymmetry τ M σ (c • w) (c • w') := by
    intro σ w w' hm
    have key := hL g M hM τ he hτ g M τ Unit T hM he hτ hper σ (fun _ => w) (fun _ => w') fun _ => hm
    rwa [hT, hT] at key
  have hrange : ∀ y, hGenZ () y ∈ Set.range (ev ()) := fun y =>
    ((V _ _ hEvalProp).2.2.2 _).2 fun σ hm => by
      have h1 := ((V _ _ hScaledEval).2.1 σ _).1 (scale hm)
      have h2 := (V _ _ hScaledEval).1 _ h1
      exact congrArg (fun f : E →ₐ[AlgebraicNumbers3] ℂ => f y) h2
  obtain ⟨ν, hν⟩ := exists_factor_of_range_le (ev ()) (hGenZ ()) hrange
  refine ⟨ν, fun a y => ?_⟩
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero _ hM.ne'⟩
  obtain ⟨n, rfl⟩ : ∃ n : Fin g ⊕ Fin g → ℤ, (fun j => (n j : ZMod (M ^ 2))) = a :=
    ⟨fun j => (a j).val, funext fun j => by simp⟩
  have hva := hΘ.value n (z ()) (ev ()) hEvalProp
  obtain ⟨σ, hσ⟩ := (hG E (ev ())).2 ((ev ()).comp (Θ.t fun j => (n j : ZMod (M ^ 2))))
  have hSigmaComp : (σ : ℂ →ₐ[AlgebraicNumbers3] ℂ).comp (ev ()) = (ev ()).comp (Θ.t fun j => (n j : ZMod (M ^ 2))) :=
    AlgHom.ext hσ
  have hm : HasLabelSymmetry τ M σ (z ()) (z () + remaining_condition τ fun j => n j / M) := by
    refine ((V _ _ hEvalProp).2.1 σ _).2 ?_
    rw [hSigmaComp]
    exact hva
  have h1 := ((V _ _ hScaledEval).2.1 σ _).1 (scale hm)
  have h2 : IsScaledThetaEvaluation τ x (c • (z () + remaining_condition τ fun j => n j / M)) (hGenZ ()) := by
    refine ((V _ _ hScaledEval).2.2.1 _).2 ⟨fun j => -n j, ?_⟩
    have hsub : c • z () - c • (z () + remaining_condition τ fun j => n j / M) = -(c • remaining_condition τ fun j => n j / M) := by
      rw [smul_add]
      abel
    rw [hsub, remaining_condition, remaining_condition, ← Matrix.mulVec_smul, ← Matrix.mulVec_neg]
    congr 1
    ext j
    simp [hc]
    field_simp
  have h3 := (V _ _ h2).1 _ h1
  apply (ev ()).injective
  calc (ev ()) (Θ.t _ (ν y)) = σ (ev () (ν y)) := (hσ (ν y)).symm
    _ = σ (hGenZ () y) := by rw [hν]
    _ = hGenZ () y := congrArg (fun f : E →ₐ[AlgebraicNumbers3] ℂ => f y) h3
    _ = ev () (ν y) := (hν y).symm

end ArithmeticCore.AbelianHeights2.Dual
