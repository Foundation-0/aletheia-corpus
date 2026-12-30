module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Directions

public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Normal
open Polynomial

private theorem dvd_pow_natDegree_of_roots {L : Type*} [Field L] [IsAlgClosed L] {g f : L[X]} (hg : g.Monic)
    (hf : ∀ α, g.eval α = 0 → f.eval α = 0) : g ∣ f ^ g.natDegree :=
  calc g = (g.roots.map fun a => X - C a).prod := (IsAlgClosed.splits g).eq_prod_roots_of_monic hg
    _ ∣ (g.roots.map fun _ => f).prod := Multiset.prod_dvd_prod_of_dvd _ _ fun a ha =>
        dvd_iff_isRoot.mpr (hf a ((mem_roots hg.ne_zero).mp ha))
    _ = f ^ Multiset.card g.roots := by simp
    _ ∣ f ^ g.natDegree := pow_dvd_pow f (card_roots' g)

theorem rootsSpecialise : RootsSpecialise := by
  intro κ _ s W f hW hf S _ _ t ϑ hWϑ
  let φ : MvPolynomial (Fin s) κ →+* AlgebraicClosure (FractionRing (MvPolynomial (Fin s) κ)) := algebraMap _ _
  have hφ : Function.Injective φ := by
    change Function.Injective (algebraMap _ _)
    rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin s) κ) (FractionRing (MvPolynomial (Fin s) κ))]
    exact (algebraMap (FractionRing (MvPolynomial (Fin s) κ)) (AlgebraicClosure (FractionRing (MvPolynomial (Fin s) κ)))).injective.comp
      (IsFractionRing.injective _ _)
  have hdvd : W.map φ ∣ (f ^ (W.map φ).natDegree).map φ := by
    rw [Polynomial.map_pow]
    refine dvd_pow_natDegree_of_roots (hW.map φ) fun α hα => ?_
    rw [eval_map, ← aeval_def] at hα ⊢
    exact hf α hα
  have hmod : f ^ (W.map φ).natDegree %ₘ W = 0 := by
    apply Polynomial.map_injective φ hφ
    rw [Polynomial.map_modByMonic φ hW, Polynomial.map_zero, modByMonic_eq_zero_iff_dvd (hW.map φ)]
    exact hdvd
  obtain ⟨q, hq⟩ := (modByMonic_eq_zero_iff_dvd hW).mp hmod
  have h := congrArg (Polynomial.eval₂ (MvPolynomial.aeval t).toRingHom ϑ) hq
  rw [eval₂_pow, eval₂_mul, hWϑ, zero_mul] at h
  exact eq_zero_of_pow_eq_zero h
