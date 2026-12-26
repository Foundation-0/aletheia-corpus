/- Reading edition
Constructs the linear map on top exterior powers of Kähler differentials induced by base
change of fields, and shows it sends the form φ dx1∧…∧dx_g to its image, preserving
relations.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
open KaehlerDifferential

namespace TopFormBaseChange

variable {g : ℕ} {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K']
  [Algebra L L'] [Algebra L' K'] [Algebra K K'] [Algebra L K'] [IsScalarTower L L' K']
  [IsScalarTower L K K']

private lemma smulCommClass_base : SMulCommClass L' K K' :=
  ⟨fun a b x => by simp only [Algebra.smul_def]; ring⟩

attribute [local instance] smulCommClass_base

variable (g L K L' K') in
private def differentialAltMap : Ω[K⁄L] [⋀^Fin g]→ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  { ((exteriorPower.ιMulti K' g).toMultilinearMap.restrictScalars K).compLinearMap
      fun _ => (KaehlerDifferential.map L L' K K').restrictScalars K with
    map_eq_zero_of_eq' := fun v i j hvEq hij =>
      (exteriorPower.ιMulti K' g).map_eq_zero_of_eq
        (fun k => KaehlerDifferential.map L L' K K' (v k)) (by simp only [hvEq]) hij }

variable (g L K L' K') in
private def topFormBaseChangeMap : ⋀[K]^g Ω[K⁄L] →ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  exteriorPower.alternatingMapLinearEquiv (differentialAltMap g L K L' K')

private lemma topFormBaseChangeMap_smul_iMulti (c : K) (x : Fin g → K) :
    topFormBaseChangeMap g L K L' K' (c • exteriorPower.ιMulti K g fun j => D L K (x j)) =
      algebraMap K K' c • exteriorPower.ιMulti K' g fun j => D L' K' (algebraMap K K' (x j)) := by
  rw [LinearMap.map_smul, topFormBaseChangeMap, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    algebraMap_smul]
  simp [differentialAltMap]

private lemma topFormBaseChangeMap_tripleForm (φ : K) (x : Fin g → K) :
    topFormBaseChangeMap g L K L' K' (tripleForm L φ x) = tripleForm L' (algebraMap K K' φ) (algebraMap K K' ∘ x) :=
  topFormBaseChangeMap_smul_iMulti φ x

theorem map_finsum_points {n : ℕ} (φ : Fin n → K) (x : Fin n → Fin g → K) (h : ∑ j, tripleForm L (φ j) (x j) = 0) :
    ∑ j, tripleForm L' (algebraMap K K' (φ j)) (algebraMap K K' ∘ x j) = 0 := by
  have := congrArg (topFormBaseChangeMap g L K L' K') h
  simpa [map_sum, topFormBaseChangeMap_tripleForm] using this

end TopFormBaseChange

public theorem top_form_base_change_spec : topFormBaseChangeStep := by
  intro hB L F L' F' _ _ _ _ _ _ _ a ψ g n φ x hψ
  letI : Algebra L L' := a.toAlgebra
  letI : Algebra F F' := ψ.toAlgebra
  letI : Algebra L F' := ((algebraMap L' F').comp a).toAlgebra
  haveI : IsScalarTower L L' F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L F F' := IsScalarTower.of_algebraMap_eq fun r => (RingHom.congr_fun hψ r).symm
  have fwd : ∀ {n : ℕ} (φ : Fin n → F) (x : Fin n → Fin g → F), ∑ j, tripleForm L (φ j) (x j) = 0 →
      ∑ j, tripleForm L' (ψ (φ j)) (ψ ∘ x j) = 0 := fun φ x h => TopFormBaseChange.map_finsum_points (L := L) (L' := L') φ x h
  refine ⟨fwd φ x, fun _ ⟨T, hT⟩ h => ?_⟩
  obtain ⟨c, hc, -⟩ := ((hB L F g T).2.2 hT).1 (∑ j, tripleForm L (φ j) (x j))
  have h2 : ∑ j : Fin (n + 1), tripleForm L ((Fin.cons (-c) φ : Fin (n + 1) → F) j)
      ((Fin.cons T x : Fin (n + 1) → Fin g → F) j) = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hc]
    simp only [tripleForm, neg_smul, neg_add_cancel]
  have h3 := fwd _ _ h2
  rw [Fin.sum_univ_succ] at h3
  simp only [Fin.cons_zero, Fin.cons_succ] at h3
  rw [h, add_zero] at h3
  haveI : CharZero L' := charZero_of_injective_algebraMap a.injective
  have hind : AlgebraicIndependent L' (ψ ∘ T) :=
    (hT.1.map' (f := IsScalarTower.toAlgHom L F F') ψ.injective).extendScalars L'
  have hTopFormNeZero := ((hB L' F' g (ψ ∘ T)).2.1).mp hind
  have hTripleSmul : tripleForm L' (ψ (-c)) (ψ ∘ T) = ψ (-c) • tripleForm L' 1 (ψ ∘ T) := by simp [tripleForm, smul_smul]
  rw [hTripleSmul] at h3
  have hc0 : c = 0 := by simpa using (smul_eq_zero.mp h3).resolve_right hTopFormNeZero
  rw [hc, hc0]
  simp [tripleForm]

end ArithmeticCore.AbelianHeights2.Dual
