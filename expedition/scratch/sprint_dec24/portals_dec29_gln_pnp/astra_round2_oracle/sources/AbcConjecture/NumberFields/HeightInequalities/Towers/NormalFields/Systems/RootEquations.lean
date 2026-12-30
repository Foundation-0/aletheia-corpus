module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Systems.Statements
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Systems.Equations
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Systems.PolynomialSize
public import AbcConjecture.NumberFields.SuperellipticCurves.ExplicitBounds.Family.SystemSize

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Normal.Systems
open Polynomial AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.Extra.Towers.Normal.ThetaSize

namespace RootEquations

theorem evalRoot_lift {γ ι S : Type} [CommRing S] {s : ℕ} (c : γ → S) (u : ι → S) (t : Fin s → S) (θ : S)
    (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    evalRoot (Sum.elim c u) t θ (W.map (MvPolynomial.rename (Sum.map Sum.inl id)).toRingHom) =
      evalRoot c t θ W := by
  unfold evalRoot
  rw [eval₂_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun n => by simp [evalAt]) (fun i => ?_)
  cases i <;> simp [evalAt]

theorem sized_of_boundedPoly {τ : Type} {b : ℕ} {F : Polynomial (MvPolynomial τ ℤ)} (h : BoundedPoly b F) :
    Sized b b F := h

end RootEquations

open RootEquations in
theorem rootCutOutOf : RootCutOutOf := by
  intro _ γ ι s b W D P hW hWb hDb hPb
  classical
  set W' : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
    W.map (MvPolynomial.rename (Sum.map Sum.inl id)).toRingHom with hW'def
  have hW' : W'.Monic := hW.map _
  have hdeg : W'.natDegree = W.natDegree := hW.natDegree_map _
  set F := (D * P) ^ W'.natDegree %ₘ W' with hF
  have hsW' : Sized b b W' := by
    refine ⟨natDegree_map_le.trans hWb.1, fun k => ?_⟩
    rw [coeff_map]
    have hinj : Function.Injective (Sum.map (Sum.inl : γ → γ ⊕ ι) (id : Fin s → Fin s)) :=
      Sum.map_injective.mpr ⟨Sum.inl_injective, Function.injective_id⟩
    exact AbcNumberFields.CurveCount.SuperellipticExplicitBounds.Family.SystemSize.bounded_rename hinj (hWb.2 k)
  have hsF : Sized b ((b + 2) ^ 4) F := by
    have h1 := sized_mul (sized_of_boundedPoly hDb) (sized_of_boundedPoly hPb)
    have h2 := sized_pow h1 W'.natDegree
    have hd : W'.natDegree ≤ b := hdeg ▸ hWb.1
    have h3 := sized_modByMonic hW' hsW' h2
    refine sized_mono h3 le_rfl ?_
    have e1 : W'.natDegree * (b + b) ≤ b * (2 * b) := by nlinarith
    have e2 : W'.natDegree * (b + b + (b + 1) + (W'.natDegree + 1) * (b + b + 1)) ≤
        b * (3 * b + 1 + (b + 1) * (2 * b + 1)) := by
      apply Nat.mul_le_mul hd
      have : (W'.natDegree + 1) * (b + b + 1) ≤ (b + 1) * (2 * b + 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have e3 : (b + 1) * (W'.natDegree * (b + b)) ≤ (b + 1) * (b * (2 * b)) := Nat.mul_le_mul_left _ e1
    calc _ ≤ b * (3 * b + 1 + (b + 1) * (2 * b + 1)) + (b + 1) * (b * (2 * b)) + (b * (2 * b) + 2) := by
          linarith
      _ ≤ (b + 2) ^ 4 := by
          ring_nf
          nlinarith [Nat.zero_le (b ^ 3), Nat.zero_le (b ^ 4), Nat.zero_le (b ^ 2)]
  obtain ⟨κ, _, E, hE, hiff⟩ := Equations.exists_equations F _ hsF.2
  refine ⟨κ, inferInstance, E, hE, fun S _ c u => ?_⟩
  rw [← hiff S (Sum.elim c u), hF, ← Identity.forall_root_iff (Sum.elim c u) hW']
  refine forall_congr' fun S' => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun t =>
    forall_congr' fun θ => ?_
  have hcomp : algebraMap S S' ∘ Sum.elim c u = Sum.elim (algebraMap S S' ∘ c) (algebraMap S S' ∘ u) := by
    funext x; cases x <;> rfl
  rw [hcomp, evalRoot_lift]
  have hmul : evalRoot (Sum.elim (algebraMap S S' ∘ c) (algebraMap S S' ∘ u)) t θ (D * P) =
      evalRoot (Sum.elim (algebraMap S S' ∘ c) (algebraMap S S' ∘ u)) t θ D *
        evalRoot (Sum.elim (algebraMap S S' ∘ c) (algebraMap S S' ∘ u)) t θ P := by
    simp [evalRoot, eval₂_mul]
  rw [hmul]
  constructor
  · intro h hW0
    by_cases hD : evalRoot (Sum.elim (algebraMap S S' ∘ c) (algebraMap S S' ∘ u)) t θ D = 0
    · rw [hD, zero_mul]
    · rw [h hW0 hD, mul_zero]
  · intro h hW0 hD
    exact (mul_eq_zero.mp (h hW0)).resolve_left hD

end AbcNumberFields.Extra.Towers.Normal.Systems
