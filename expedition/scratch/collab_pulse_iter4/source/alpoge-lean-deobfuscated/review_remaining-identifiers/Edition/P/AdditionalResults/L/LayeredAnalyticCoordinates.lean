/- Reading edition
Packages analytic families on the open unit interval as layered coordinates in a fraction
field, transferring derivation, constancy, Möbius and j-relation properties through
algebra homomorphisms into ℂ.
-/

import Mathlib
import P.AdditionalResults.E.EffectiveModularRelationAssembly
import P.AdditionalResults.E.EisensteinAnalyticGenerators

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveModularRelations.B

open Filter Topology MvPolynomial
open ModularFiniteness.Z (EntrywiseAnalyticAt OpenUnitInterval)

noncomputable section

abbrev LayeredIndex (n : ℕ) : Type := (Fin n × Fin 4) ⊕ ((Fin n × Fin 4) ⊕ Unit)

def ramanujanCoordinates {n : ℕ} (z : Fin n → EntrywiseAnalyticAt) (hMapAux4 : ∀ i s, 0 < ((z i : OpenUnitInterval → ℂ) s).im) (i : Fin n) : Fin 4 → EntrywiseAnalyticAt :=
  ![tauScaled (z i) (hMapAux4 i), eisensteinE2Comp (z i) (hMapAux4 i), eisensteinE4Comp (z i) (hMapAux4 i), eisensteinE6Comp (z i) (hMapAux4 i)]

def generatorFamily2 [IsDomain EntrywiseAnalyticAt] {n : ℕ} (z : Fin n → EntrywiseAnalyticAt) (hMapAux4 : ∀ i s, 0 < ((z i : OpenUnitInterval → ℂ) s).im)
    (charVals : Fin n → Fin 4 → ℂ) : LayeredIndex n → FractionRing EntrywiseAnalyticAt :=
  Sum.elim (fun p => algebraMap EntrywiseAnalyticAt _ (ramanujanCoordinates z hMapAux4 p.1 p.2))
    (Sum.elim (fun p => algebraMap ℂ _ (charVals p.1 p.2)) fun _ => algebraMap EntrywiseAnalyticAt _ identityPath)

def optionIndex {n : ℕ} (q : Option (Fin n)) : LayeredIndex n := q.elim (.inr (.inr ())) fun b => .inl (b, 0)

def optionGenerator {n : ℕ} (z : Fin n → EntrywiseAnalyticAt) (hMapAux4 : ∀ i s, 0 < ((z i : OpenUnitInterval → ℂ) s).im) (q : Option (Fin n)) : EntrywiseAnalyticAt :=
  q.elim identityPath fun b => tauScaled (z b) (hMapAux4 b)

theorem filtration_optionIndex [IsDomain EntrywiseAnalyticAt] {n : ℕ} (z : Fin n → EntrywiseAnalyticAt) (hMapAux4 : ∀ i s, 0 < ((z i : OpenUnitInterval → ℂ) s).im)
    (charVals : Fin n → Fin 4 → ℂ) (q : Option (Fin n)) :
    generatorFamily2 z hMapAux4 charVals (optionIndex q) = algebraMap EntrywiseAnalyticAt _ (optionGenerator z hMapAux4 q) := by cases q <;> rfl

theorem eval_optionGenerator {n : ℕ} (z : Fin n → EntrywiseAnalyticAt) (hMapAux4 : ∀ i s, 0 < ((z i : OpenUnitInterval → ℂ) s).im) (s : OpenUnitInterval)
    (q : Option (Fin n)) : evalAlgHom3 s (optionGenerator z hMapAux4 q) = coordinateOrTime z q s := by cases q <;> rfl

theorem eval_algebraMap_const (s : OpenUnitInterval) (c : ℂ) : evalAlgHom3 s (algebraMap ℂ EntrywiseAnalyticAt c) = c := rfl

theorem algHom_ne_zero [IsDomain EntrywiseAnalyticAt] {k : IntermediateField ℚ ℂ} {E : IntermediateField k (FractionRing EntrywiseAnalyticAt)}
    (φ : E →ₐ[k] ℂ) {u : E} (h : (u : FractionRing EntrywiseAnalyticAt) ≠ 0) : φ u ≠ 0 := fun h' =>
  h (by simp [(map_eq_zero φ).1 h'])

variable [IsDomain EntrywiseAnalyticAt] {n : ℕ} {k : IntermediateField ℚ ℂ}

set_option maxHeartbeats 800000 in
theorem ramanujan_system_of_derivation (z : Fin n → EntrywiseAnalyticAt) (hMapAux4 : ∀ i s, 0 < ((z i : OpenUnitInterval → ℂ) s).im) (charVals : Fin n → Fin 4 → ℂ)
    (D_one_pos : Derivation ℂ (FractionRing EntrywiseAnalyticAt) (FractionRing EntrywiseAnalyticAt))
    (hD0 : ∀ f : EntrywiseAnalyticAt, ∃ g : EntrywiseAnalyticAt, (g : OpenUnitInterval → ℂ) = ModularFiniteness.Z.intervalDeriv f ∧
      D_one_pos (algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) f) = algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) g)
    {E : IntermediateField k (FractionRing EntrywiseAnalyticAt)} (φ : E →ₐ[k] ℂ) (D : Derivation k ℂ ℂ) (y' l' : LayeredIndex n → E)
    (hy1 : ∀ j, (y' j : FractionRing EntrywiseAnalyticAt) = generatorFamily2 z hMapAux4 charVals j)
    (hNeZero33 : ∀ j, (l' j : FractionRing EntrywiseAnalyticAt) = D_one_pos (generatorFamily2 z hMapAux4 charVals j)) (hD : ∀ j, D (φ (y' j)) = φ (l' j))
    (s0 : OpenUnitInterval) (i : Fin n) :
    SatisfiesRamanujanSystem D (φ (y' (.inl (i, 0)))) (φ (y' (.inl (i, 1)))) (φ (y' (.inl (i, 2)))) (φ (y' (.inl (i, 3)))) := by
  show _ ∧ _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Ne, ← sub_eq_zero, ← map_pow, ← map_pow, ← map_sub]
    refine algHom_ne_zero φ ?_
    push_cast [hy1]
    exact discriminant_ne_zero5 (z i) (hMapAux4 i) s0
  · rw [hD, hD]
    have := congrArg φ (Subtype.ext (show (l' (.inl (i, 1)) : FractionRing EntrywiseAnalyticAt) =
      ((l' (.inl (i, 0)) * (y' (.inl (i, 1)) ^ 2 - y' (.inl (i, 2))) : E) : FractionRing EntrywiseAnalyticAt) by
        push_cast [hNeZero33, hy1]; exact (ramanujan_derivative_identities D_one_pos hD0 (z i) (hMapAux4 i)).1))
    simpa only [map_mul, map_sub, map_pow] using this
  · rw [hD, hD]
    have := congrArg φ (Subtype.ext (show (l' (.inl (i, 2)) : FractionRing EntrywiseAnalyticAt) =
      ((l' (.inl (i, 0)) * (4 * (y' (.inl (i, 1)) * y' (.inl (i, 2)) - y' (.inl (i, 3)))) : E) :
        FractionRing EntrywiseAnalyticAt) by
        push_cast [hNeZero33, hy1]; exact (ramanujan_derivative_identities D_one_pos hD0 (z i) (hMapAux4 i)).2.1))
    simpa only [map_mul, map_sub, map_ofNat] using this
  · rw [hD, hD]
    have := congrArg φ (Subtype.ext (show (l' (.inl (i, 3)) : FractionRing EntrywiseAnalyticAt) =
      ((l' (.inl (i, 0)) * (6 * (y' (.inl (i, 1)) * y' (.inl (i, 3)) - y' (.inl (i, 2)) ^ 2)) : E) :
        FractionRing EntrywiseAnalyticAt) by
        push_cast [hNeZero33, hy1]; exact (ramanujan_derivative_identities D_one_pos hD0 (z i) (hMapAux4 i)).2.2))
    simpa only [map_mul, map_sub, map_ofNat, map_pow] using this

set_option synthInstance.maxHeartbeats 200000 in
theorem derivation_zero_iff_const (z : Fin n → EntrywiseAnalyticAt) (hMapAux4 : ∀ i s, 0 < ((z i : OpenUnitInterval → ℂ) s).im) (charVals : Fin n → Fin 4 → ℂ)
    (D_one_pos : Derivation ℂ (FractionRing EntrywiseAnalyticAt) (FractionRing EntrywiseAnalyticAt))
    (hKer : ∀ u : FractionRing EntrywiseAnalyticAt, D_one_pos u = 0 → ∃ c : ℂ, algebraMap ℂ (FractionRing EntrywiseAnalyticAt) c = u)
    {E : IntermediateField k (FractionRing EntrywiseAnalyticAt)} (φ : E →ₐ[k] ℂ) (D : Derivation k ℂ ℂ) (y' l' : LayeredIndex n → E)
    (hNeZero33 : ∀ j, (l' j : FractionRing EntrywiseAnalyticAt) = D_one_pos (generatorFamily2 z hMapAux4 charVals j)) (hD : ∀ j, D (φ (y' j)) = φ (l' j))
    (i : Fin n) : D (φ (y' (.inl (i, 0)))) = 0 ↔ ∃ c, ∀ s, (z i : OpenUnitInterval → ℂ) s = c := by
  rw [hD, map_eq_zero, ← ZeroMemClass.coe_eq_zero, hNeZero33]
  show D_one_pos (algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (tauScaled (z i) (hMapAux4 i))) = 0 ↔ _
  have hκ : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
  constructor
  · intro h
    obtain ⟨d, hd⟩ := hKer _ h
    rw [IsScalarTower.algebraMap_apply ℂ EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt)] at hd
    have h2 := IsFractionRing.injective EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) hd
    refine ⟨12 * d / (2 * Real.pi * Complex.I), fun s => ?_⟩
    have h3 := congrArg (evalAlgHom3 s) h2
    rw [eval_algebraMap_const, evalAt_tauScaled] at h3
    rw [eq_div_iff hκ, h3]
    simp only [twoPiIDivTwelveMul]
    ring
  · rintro ⟨c, hc⟩
    have e : tauScaled (z i) (hMapAux4 i) = algebraMap ℂ EntrywiseAnalyticAt (2 * Real.pi * Complex.I * c / 12) := ext_of_evalAt fun s => by
      rw [eval_algebraMap_const, evalAt_tauScaled]
      simp only [twoPiIDivTwelveMul, hc s]
    rw [e, ← IsScalarTower.algebraMap_apply, D_one_pos.map_algebraMap]

theorem derivation_const_coord_eq_zero (z : Fin n → EntrywiseAnalyticAt) (hMapAux4 : ∀ i s, 0 < ((z i : OpenUnitInterval → ℂ) s).im) (charVals : Fin n → Fin 4 → ℂ)
    (D_one_pos : Derivation ℂ (FractionRing EntrywiseAnalyticAt) (FractionRing EntrywiseAnalyticAt))
    {E : IntermediateField k (FractionRing EntrywiseAnalyticAt)} (φ : E →ₐ[k] ℂ) (D : Derivation k ℂ ℂ) (y' l' : LayeredIndex n → E)
    (hNeZero33 : ∀ j, (l' j : FractionRing EntrywiseAnalyticAt) = D_one_pos (generatorFamily2 z hMapAux4 charVals j)) (hD : ∀ j, D (φ (y' j)) = φ (l' j))
    (i : Fin n) (e : Fin 4) : D (φ (y' (.inr (.inl (i, e))))) = 0 := by
  rw [hD]
  have : l' (.inr (.inl (i, e))) = 0 := Subtype.ext (by
    rw [hNeZero33, ZeroMemClass.coe_zero]
    exact D_one_pos.map_algebraMap _)
  rw [this, map_zero]

theorem mobius_relation_transfer (z : Fin n → EntrywiseAnalyticAt) (hMapAux4 : ∀ i s, 0 < ((z i : OpenUnitInterval → ℂ) s).im) (charVals : Fin n → Fin 4 → ℂ)
    {E : IntermediateField k (FractionRing EntrywiseAnalyticAt)} (φ : E →ₐ[k] ℂ) (y' : LayeredIndex n → E)
    (hy1 : ∀ j, (y' j : FractionRing EntrywiseAnalyticAt) = generatorFamily2 z hMapAux4 charVals j) (s0 : OpenUnitInterval) (i : Fin n) (o : Option (Fin n))
    (hmo : ∀ s, charVals i 2 * coordinateOrTime z o s + charVals i 3 ≠ 0 ∧
      twoPiIDivTwelveMul (z i) s * (charVals i 2 * coordinateOrTime z o s + charVals i 3) = charVals i 0 * coordinateOrTime z o s + charVals i 1) :
    φ (y' (.inr (.inl (i, 2)))) * φ (y' (optionIndex o)) + φ (y' (.inr (.inl (i, 3)))) ≠ 0 ∧
      φ (y' (.inl (i, 0))) * (φ (y' (.inr (.inl (i, 2)))) * φ (y' (optionIndex o)) + φ (y' (.inr (.inl (i, 3))))) =
        φ (y' (.inr (.inl (i, 0)))) * φ (y' (optionIndex o)) + φ (y' (.inr (.inl (i, 1)))) := by
  have hAn : tauScaled (z i) (hMapAux4 i) * (algebraMap ℂ EntrywiseAnalyticAt (charVals i 2) * optionGenerator z hMapAux4 o + algebraMap ℂ EntrywiseAnalyticAt (charVals i 3)) =
      algebraMap ℂ EntrywiseAnalyticAt (charVals i 0) * optionGenerator z hMapAux4 o + algebraMap ℂ EntrywiseAnalyticAt (charVals i 1) := ext_of_evalAt fun s => by
    simp only [map_mul, map_add, eval_algebraMap_const, eval_optionGenerator, evalAt_tauScaled]
    exact (hmo s).2
  refine ⟨?_, ?_⟩
  · rw [← map_mul, ← map_add]
    refine algHom_ne_zero φ ?_
    push_cast [hy1]
    rw [filtration_optionIndex]
    show algebraMap ℂ (FractionRing EntrywiseAnalyticAt) (charVals i 2) * _ + algebraMap ℂ (FractionRing EntrywiseAnalyticAt) (charVals i 3) ≠ 0
    rw [IsScalarTower.algebraMap_apply ℂ EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (charVals i 2),
      IsScalarTower.algebraMap_apply ℂ EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (charVals i 3), ← map_mul, ← map_add]
    refine algebraMap_fractionRing_ne_zero_of_eval_ne_zero s0 ?_
    simp only [map_mul, map_add, eval_algebraMap_const, eval_optionGenerator]
    exact (hmo s0).1
  · have := congrArg φ (Subtype.ext (show
      ((y' (.inl (i, 0)) * (y' (.inr (.inl (i, 2))) * y' (optionIndex o) + y' (.inr (.inl (i, 3)))) : E) : FractionRing EntrywiseAnalyticAt) =
      ((y' (.inr (.inl (i, 0))) * y' (optionIndex o) + y' (.inr (.inl (i, 1))) : E) : FractionRing EntrywiseAnalyticAt) by
        push_cast [hy1]
        rw [filtration_optionIndex]
        have h := congrArg (algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt)) hAn
        simp only [map_mul, map_add, ← IsScalarTower.algebraMap_apply ℂ EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt)] at h
        exact h))
    simpa only [map_mul, map_add] using this

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem jRelation_transfer_iff (z : Fin n → EntrywiseAnalyticAt) (hMapAux4 : ∀ i s, 0 < ((z i : OpenUnitInterval → ℂ) s).im) (charVals : Fin n → Fin 4 → ℂ)
    (hj : ∀ i, (fun s => ModularFiniteness.jComplex ((z i : OpenUnitInterval → ℂ) s)) ∈ EntrywiseAnalyticAt)
    {E : IntermediateField k (FractionRing EntrywiseAnalyticAt)} (φ : E →ₐ[k] ℂ) (y' : LayeredIndex n → E)
    (hy1 : ∀ j, (y' j : FractionRing EntrywiseAnalyticAt) = generatorFamily2 z hMapAux4 charVals j) (s0 : OpenUnitInterval) (G : MvPolynomial (Fin n) k) :
    aeval (ModularFiniteness.jInvariantFromQR (fun i => φ (y' (.inl (i, 2)))) (fun i => φ (y' (.inl (i, 3))))) G = 0 ↔
      ∀ s, aeval (fun i => ModularFiniteness.jComplex ((z i : OpenUnitInterval → ℂ) s)) G = 0 := by
  let analyticEntries : Fin n → EntrywiseAnalyticAt := fun i => ⟨_, hj i⟩
  let jInvariant : Fin n → E := fun i => 1728 * y' (.inl (i, 2)) ^ 3 / (y' (.inl (i, 2)) ^ 3 - y' (.inl (i, 3)) ^ 2)
  have e1 : ModularFiniteness.jInvariantFromQR (fun i => φ (y' (.inl (i, 2)))) (fun i => φ (y' (.inl (i, 3)))) = fun i => φ (jInvariant i) := by
    funext i; simp only [ModularFiniteness.jInvariantFromQR, jInvariant, map_div₀, map_mul, map_pow, map_sub, map_ofNat]
  have e2 : (fun i => E.val (jInvariant i)) = fun i => IsScalarTower.toAlgHom k EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (analyticEntries i) := by
    funext i
    show ((jInvariant i : E) : FractionRing EntrywiseAnalyticAt) = algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (analyticEntries i)
    simp only [jInvariant]
    push_cast [hy1]
    exact jInvariantFormula (z i) (hMapAux4 i) s0 (analyticEntries i) fun s => rfl
  rw [e1, ← comp_aeval_apply, map_eq_zero, ← map_eq_zero E.val, comp_aeval_apply, e2, ← comp_aeval_apply,
    map_eq_zero_iff _ (by exact IsFractionRing.injective EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt))]
  exact ⟨fun h s => by
      have := congrArg ((evalAlgHom3 s).restrictScalars k) h
      rwa [map_zero, comp_aeval_apply] at this,
    fun h => ext_of_evalAt fun s => by
      have := comp_aeval_apply analyticEntries ((evalAlgHom3 s).restrictScalars k) G
      rw [AlgHom.restrictScalars_apply] at this
      rw [this, map_zero]
      exact h s⟩

end

end EffectiveModularRelations.B
