/- Reading edition
Shows definable complex-valued functions are closed under inversion, division, integer
casts and Vandermonde or general determinants, assembling these into the full closure
package.
-/

import P.Hypersurfaces.F.FormulaClosureAndEffectiveFormResults
import P.AdditionalResults.D.DefinabilityRulesForIndexedFamilies
import P.Hypersurfaces.D.DefinableComplexDeterminants
set_option autoImplicit false

namespace SmoothHypersurfaces2.Vojta.DefinableComplexFunctions
open Complexes.FirstOrder3 Complexes.IndexedDefinability
variable (K : GaloisBasis) {Γ : EncodedContext} {p : Γ.α → ℕ}
include K
theorem is_scalar_inv2 {F : Γ.α → ℂ} (h : AdmissibleSubspaceSequence Γ F) : AdmissibleSubspaceSequence Γ fun a => (F a)⁻¹ := by
  have f : AdmissibleSubspaceSequence (Γ.flattenMatrix fun _ => Unit) fun z => F z.1 := hAbsBound4 K (morphism_sigma_fst K Γ fun _ => Unit) h
  have s : AdmissibleSubspaceSequence (Γ.flattenMatrix fun _ => Unit) fun z => z.2 () := (definable_apply K (family_snd2 K Γ fun _ => Unit) (index_const _ ()) :)
  exact isFormula_congr (isFormula_or2 K (eq K (segmentProfile K f s) (definable_one2 K _)) (isFormula_and2 K (eq K f (definable_zero2 K _)) (eq K s (definable_zero2 K _)))) fun z => eq_inv_iff_mul_eq_one_or_both_zero (z.2 ()) (F z.1)
theorem is_scalar_div2 {F G : Γ.α → ℂ} (h : AdmissibleSubspaceSequence Γ F) (h' : AdmissibleSubspaceSequence Γ G) : AdmissibleSubspaceSequence Γ fun a => F a / G a := isScalar_congr (segmentProfile K h (is_scalar_inv2 K h')) fun a => div_eq_mul_inv (F a) (G a)
theorem is_scalar_int_cast_nat_cast {n : Γ.α → ℕ} (h : bigN Γ n) : AdmissibleSubspaceSequence Γ fun a => ((n a : ℤ) : ℂ) := K.termClosure_of_core.2.1 Γ (fun a => (n a : ℤ)) (K.num.1 Γ n n h h).2.2.1
theorem is_scalar_vandermonde_det (hp : bigN Γ p) {u : ∀ a, Fin (p a) → ℂ} (h : Vec2 Γ u) : AdmissibleSubspaceSequence Γ fun a => (Matrix.vandermonde (u a)).det := by
  have w := index_projection_morphism K Γ fun a => Fin (p a) × Fin (p a)
  obtain ⟨d1, d2⟩ := ((K.sort_closure_properties (Γ.finiteIndex fun a => Fin (p a) × Fin (p a)) (fun z => Fin (p z.1)) (fun z => Fin (p z.1)) fun _ => 0).2.2.2.2.1 fun z => z.2).1
    (isIndex_snd K Γ fun a => Fin (p a) × Fin (p a))
  have a1 : AdmissibleSubspaceSequence (Γ.finiteIndex fun a => Fin (p a) × Fin (p a)) fun z => u z.1 z.2.2 - u z.1 z.2.1 := (pathValue K (definable_comp_apply2 K w h d2) (definable_comp_apply2 K w h d1) :)
  have a2 : IsFormula (Γ.finiteIndex fun a => Fin (p a) × Fin (p a)) fun z => (z.2.1 : ℕ) + 1 ≤ z.2.2 := (hLogNorm3 K (isNat_add2 K (hSplitBound K d1) (index_const _ 1)) (hSplitBound K d2) :)
  have a3 : AdmissibleSubspaceSequence (Γ.finiteIndex fun a => Fin (p a) × Fin (p a)) fun z => if (z.2.1 : ℕ) + 1 ≤ z.2.2 then u z.1 z.2.2 - u z.1 z.2.1 else 1 :=
    (K.termClosure_of_core.1 _ _ _ a1 (definable_one2 K _)).2.2.2.2.2 (fun z => (z.2.1 : ℕ) + 1 ≤ z.2.2) a2
  exact isScalar_congr (prob K (lift6 K (sort_fin2 K hp) (sort_fin2 K hp)) a3) fun a => hOpp3 (u a)
theorem det (hp : bigN Γ p) {M : ∀ a, Fin (p a) × Fin (p a) → ℂ} (h : Vec2 Γ M) : AdmissibleSubspaceSequence Γ fun a => (Matrix.of fun i j => M a (i, j)).det := by
  have w := index_projection_morphism K Γ fun a => Fin (p a) → Fin (p a)
  have w' := index_projection_morphism K (Γ.finiteIndex fun a => Fin (p a) → Fin (p a)) fun s => Fin (p s.1)
  have i := isIndex_snd K (Γ.finiteIndex fun a => Fin (p a) → Fin (p a)) fun s => Fin (p s.1)
  have d : Datum2 ((Γ.finiteIndex fun a => Fin (p a) → Fin (p a)).finiteIndex fun s => Fin (p s.1)) (ι := fun r => Fin (p r.1.1)) fun r => r.1.2 r.2 :=
    (K.sort_closure_properties ((Γ.finiteIndex fun a => Fin (p a) → Fin (p a)).finiteIndex fun s => Fin (p s.1)) (fun r => Fin (p r.1.1)) (fun r => Fin (p r.1.1)) fun r => p r.1.1).2.2.2.2.2.1
      (fun r => r.1.2) (fun r => r.2) (hSizeBound17 K w' (isIndex_snd K Γ fun a => Fin (p a) → Fin (p a)) :) i
  have d' : Datum2 ((Γ.finiteIndex fun a => Fin (p a) → Fin (p a)).finiteIndex fun s => Fin (p s.1)) (ι := fun r => Fin (p r.1.1) × Fin (p r.1.1)) fun r => (r.2, r.1.2 r.2) := hCofWeight K i d
  have m : HomogeneousSelfMap Γ ((Γ.finiteIndex fun a => Fin (p a) → Fin (p a)).finiteIndex fun s => Fin (p s.1)) fun r => r.1.1 := morphism_comp K w w'
  have hp' : bigN (Γ.finiteIndex fun a => Fin (p a) → Fin (p a)) fun s => p s.1 := (hSizeBound17 K w hp :)
  have p0 := definable_comp_apply2 K m h (v := fun r => (r.2, r.1.2 r.2)) d'
  have a1 : AdmissibleSubspaceSequence (Γ.finiteIndex fun a => Fin (p a) → Fin (p a)) fun s => ∏ j, M s.1 (j, s.2 j) := (prob K (sort_fin2 K hp') p0 :)
  have a2 : AdmissibleSubspaceSequence (Γ.finiteIndex fun a => Fin (p a) → Fin (p a)) fun s => (Matrix.vandermonde fun j => (((s.2 j : ℕ) : ℤ) : ℂ)).det :=
    is_scalar_vandermonde_det K (Γ := Γ.finiteIndex fun a => Fin (p a) → Fin (p a)) (p := fun s => p s.1) hp' (u := fun s j => (((s.2 j : ℕ) : ℤ) : ℂ)) (is_scalar_int_cast_nat_cast K (hSplitBound K d) :)
  have a3 : AdmissibleSubspaceSequence Γ fun a => (Matrix.vandermonde fun j : Fin (p a) => (((j : ℕ) : ℤ) : ℂ)).det :=
    is_scalar_vandermonde_det K hp (u := fun a j => (((j : ℕ) : ℤ) : ℂ)) (is_scalar_int_cast_nat_cast K (hSplitBound K (isIndex_snd K Γ fun a => Fin (p a))) :)
  have t : IsPrimrecBoundedIndex Γ fun a => Fin (p a) → Fin (p a) := ((K.sort_closure_properties Γ (fun a => Fin (p a)) (fun a => Fin (p a)) p).2.2.1 (sort_fin2 K hp)).2.1 hp
  exact isScalar_congr (is_scalar_div2 K (scaleChain K t (segmentProfile K a1 a2)) a3) fun a => det_eq_sum_vandermonde_div (M a)
end SmoothHypersurfaces2.Vojta.DefinableComplexFunctions

open Complexes.FirstOrder3 Complexes.IndexedDefinability in
theorem SmoothHypersurfaces2.Vojta.definable_closure_properties : GaloisBasis → SmoothHypersurfaces2.Vojta.FormulaClosureProperties := fun K =>
  ⟨fun _ _ _ h h' => ⟨isFormula_or2 K h h', isFormula_imp K h h'⟩, fun _ _ _ h h' => ⟨DefinableComplexFunctions.is_scalar_inv2 K h, DefinableComplexFunctions.is_scalar_div2 K h h'⟩,
    fun _ _ _ _ t => ⟨fun _ h => (isFormula_exists_index2 K t h :), fun _ h => (isFormula_exists_point K t h :)⟩, fun _ _ _ hp h => DefinableComplexFunctions.det K hp h⟩
