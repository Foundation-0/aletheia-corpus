/- Reading edition
Under the directional degree bounds, a nonzero term of outer slot degree at least (T +
1)pᵐ has inner Witt weight at least pᵐ. The proof compares two opposite Laurent scalings.
-/

import P.Arithmetic.W.WittLaurentFiltrationHelpers
import P.Arithmetic.W.WittLinearChangeOfVariables
import P.Arithmetic.W.WittColumnSplittingAndWeightControl
import P.Arithmetic.T.TriangularTranslationVanishingCriterion
import P.Arithmetic.P.PerturbedWittTranslationReduction

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial)

namespace DirectionalSlotDegreeBound

section RescaledSpace
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {R ι κ : Type} [CommRing R]

private abbrev NestedLaurentPolynomial (R ι κ : Type) [CommRing R] (m : ℕ) : Type :=
  CoordPolynomial (CoordPolynomial (LaurentPolynomial R) fun _ : ι => m + 1) fun _ : κ => m + 1

variable (p m) in
private def scaleInner (R ι : Type) [CommRing R] :
    CoordPolynomial R (fun _ : ι => m + 1) →+* CoordPolynomial (LaurentPolynomial R) fun _ : ι => m + 1 :=
  (scaleVariables fun v : CoordIndex (fun _ : ι => m + 1) => LaurentPolynomial.T (-1) ^ p ^ v.1.2).comp
    (MvPolynomial.map LaurentPolynomial.C)

variable (p m) in
private def scaleSlot [DecidableEq κ] (k : κ) :
    CoordPolynomial (CoordPolynomial R fun _ : ι => m + 1) (fun _ : κ => m + 1) →+* NestedLaurentPolynomial R ι κ m :=
  (scaleVariables fun v : CoordIndex (fun _ : κ => m + 1) =>
    C (LaurentPolynomial.T 1) ^ (if v.1.1 = k then p ^ v.1.2 else 0)).comp
    (MvPolynomial.map (scaleInner p m R ι))

omit [Fact p.Prime] in
private theorem scale_inner_const (r : R) :
    scaleInner p m R ι (C r) = C (LaurentPolynomial.C r) := by
  rw [scaleInner, RingHom.comp_apply, map_C, scaleVariables, eval₂Hom_C]

omit [Fact p.Prime] in
private theorem scale_inner_variable (v : CoordIndex fun _ : ι => m + 1) :
    scaleInner p m R ι (X v) = C (LaurentPolynomial.T (-1) ^ p ^ v.1.2) * X v := by
  rw [scaleInner, RingHom.comp_apply, map_X, scaleVariables, eval₂Hom_X']

omit [Fact p.Prime] in
private theorem scale_slot_const [DecidableEq κ] (k : κ) (s : CoordPolynomial R fun _ : ι => m + 1) :
    scaleSlot p m k (C s : CoordPolynomial (CoordPolynomial R fun _ : ι => m + 1) fun _ : κ => m + 1) =
      C (scaleInner p m R ι s) := by
  rw [scaleSlot, RingHom.comp_apply, map_C, scaleVariables, eval₂Hom_C]

omit [Fact p.Prime] in
private theorem scale_slot_variable [DecidableEq κ] (k : κ) (v : CoordIndex fun _ : κ => m + 1) :
    scaleSlot p m k (X v : CoordPolynomial (CoordPolynomial R fun _ : ι => m + 1) fun _ : κ => m + 1) =
      C (C (LaurentPolynomial.T 1) ^ (if v.1.1 = k then p ^ v.1.2 else 0)) * X v := by
  rw [scaleSlot, RingHom.comp_apply, map_X, scaleVariables, eval₂Hom_X']

omit [Fact p.Prime] in
private theorem scale_slot_coeff_coeff [DecidableEq κ] (k : κ)
    (g : CoordPolynomial (CoordPolynomial R fun _ : ι => m + 1) fun _ : κ => m + 1) (I : WittMultiIndex fun _ : κ => m + 1)
    (c : WittMultiIndex fun _ : ι => m + 1) :
    ((scaleSlot p m k g).coeff I).coeff c = LaurentPolynomial.C ((g.coeff I).coeff c) *
      LaurentPolynomial.T ((slotDegree p I k : ℤ) -
        (Finsupp.weight (fun v : CoordIndex (fun _ : ι => m + 1) => p ^ v.1.2) c : ℕ)) := by
  rw [scaleSlot, RingHom.comp_apply, coeff_torusRescaleHom, coeff_map,
    finsupp_prod_pow_eq_pow_weight I (fun v => if v.1.1 = k then p ^ v.1.2 else 0), ← map_pow, coeff_C_mul,
    scaleInner, RingHom.comp_apply, coeff_torusRescaleHom, coeff_map,
    finsupp_prod_pow_eq_pow_weight c (fun v => p ^ v.1.2), LaurentPolynomial.T_pow, LaurentPolynomial.T_pow,
    sub_eq_add_neg, LaurentPolynomial.T_add]
  simp only [slotDegree, mul_one, mul_neg]
  ring

end RescaledSpace

section Bounded
variable {R ι κ : Type} [CommRing R] {m : ℕ}

variable (R ι κ m) in
private def laurentDegreeBound (D : ℤ) : AddSubgroup (NestedLaurentPolynomial R ι κ m) :=
  coeffwiseSubgroup (coeffwiseSubgroup (laurentDegreeAtMost R D))

private theorem laurent_degree_bound_mul {D E : ℤ} {g h : NestedLaurentPolynomial R ι κ m} (hg : g ∈ laurentDegreeBound R ι κ m D)
    (hh : h ∈ laurentDegreeBound R ι κ m E) : g * h ∈ laurentDegreeBound R ι κ m (D + E) :=
  mul_mem_of_coeff_mul_mem (fun _ hx _ hy => mul_mem_of_coeff_mul_mem (fun _ ha _ hb => laurent_degree_bound_mul_mem ha hb) hx hy) hg hh

private theorem laurent_degree_bound_mono {D E : ℤ} (h : D ≤ E) : laurentDegreeBound R ι κ m D ≤ laurentDegreeBound R ι κ m E :=
  coeffwiseSubgroup_mono (coeffwiseSubgroup_mono (laurent_degree_bound_mono2 h))

private theorem one_mem_laurent_bound : (1 : LaurentPolynomial R) ∈ laurentDegreeAtMost R 0 := by
  simpa using laurent_C_mem_degree_zero (1 : R)

private theorem nested_const_mem_degree_bound {b : LaurentPolynomial R} {D : ℤ} (hb : b ∈ laurentDegreeAtMost R D) :
    (C (C b) : NestedLaurentPolynomial R ι κ m) ∈ laurentDegreeBound R ι κ m D :=
  C_mem_coeffwiseSubgroup (C_mem_coeffwiseSubgroup hb)

private theorem outer_variable_mem_degree_bound (v : CoordIndex fun _ : κ => m + 1) :
    (X v : NestedLaurentPolynomial R ι κ m) ∈ laurentDegreeBound R ι κ m 0 :=
  X_mem_coeffwiseSubgroup (by simpa using C_mem_coeffwiseSubgroup (σ := CoordIndex fun _ : ι => m + 1) one_mem_laurent_bound) v

private theorem inner_variable_mem_degree_bound (v : CoordIndex fun _ : ι => m + 1) :
    (C (X v) : NestedLaurentPolynomial R ι κ m) ∈ laurentDegreeBound R ι κ m 0 :=
  C_mem_coeffwiseSubgroup (X_mem_coeffwiseSubgroup one_mem_laurent_bound v)

private theorem laurent_degree_bound_pow {D : ℤ} {g : NestedLaurentPolynomial R ι κ m} (hg : g ∈ laurentDegreeBound R ι κ m D)
    (e : ℕ) : g ^ e ∈ laurentDegreeBound R ι κ m (e * D) := by
  induction e with
  | zero => simpa using nested_const_mem_degree_bound (R := R) (ι := ι) (κ := κ) (m := m) one_mem_laurent_bound
  | succ e ih =>
    rw [pow_succ]
    have := laurent_degree_bound_mul ih hg
    rwa [show ((e : ℤ) * D + D) = ((e + 1 : ℕ) : ℤ) * D by push_cast; ring] at this

private theorem laurent_degree_bound_prod {α : Type} (s : Finset α) (f : α → NestedLaurentPolynomial R ι κ m)
    (d : α → ℤ) (h : ∀ i ∈ s, f i ∈ laurentDegreeBound R ι κ m (d i)) :
    ∏ i ∈ s, f i ∈ laurentDegreeBound R ι κ m (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using nested_const_mem_degree_bound (R := R) (ι := ι) (κ := κ) (m := m) one_mem_laurent_bound
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact laurent_degree_bound_mul (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

variable (R ι κ m) in
private def nonpositiveDegreeSubring : Subring (NestedLaurentPolynomial R ι κ m) where
  carrier := laurentDegreeBound R ι κ m 0
  mul_mem' hg hh := by simpa using laurent_degree_bound_mul hg hh
  one_mem' := by simpa using nested_const_mem_degree_bound (R := R) (ι := ι) (κ := κ) (m := m) one_mem_laurent_bound
  add_mem' := (laurentDegreeBound R ι κ m 0).add_mem
  zero_mem' := (laurentDegreeBound R ι κ m 0).zero_mem
  neg_mem' := (laurentDegreeBound R ι κ m 0).neg_mem

end Bounded

section Points
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {R ι κ : Type} [CommRing R] [Fintype κ] [DecidableEq κ]

variable (m) in
private def nestedConst (R ι κ : Type) [CommRing R] : R →+* NestedLaurentPolynomial R ι κ m :=
  C.comp (C.comp LaurentPolynomial.C)

variable (p m) in
private def outerVariables (R ι κ : Type) [CommRing R] : CoordinateFamily p κ (NestedLaurentPolynomial R ι κ m) :=
  wittVariables p (fun _ : κ => m + 1) (CoordPolynomial (LaurentPolynomial R) fun _ : ι => m + 1)

variable (p m) in
private def innerVariables (R ι κ : Type) [CommRing R] : CoordinateFamily p ι (NestedLaurentPolynomial R ι κ m) :=
  CoordinateFamily.map C (wittVariables p (fun _ : ι => m + 1) (LaurentPolynomial R))

variable (p m) in
private def scaledOuterVariable (R ι : Type) [CommRing R] (k : κ) : WittVector p (NestedLaurentPolynomial R ι κ m) :=
  WittVector.teichmuller p (C (C (LaurentPolynomial.T 1)) : NestedLaurentPolynomial R ι κ m) *
    outerVariables p m R ι κ k

variable (p m) in
private def directionBase (x : CoordinateFamily p ι R) (ν : Matrix ι κ (WittVector p R)) (k : κ) :
    CoordinateFamily p ι (NestedLaurentPolynomial R ι κ m) := fun l =>
  WittVector.map (nestedConst m R ι κ) (x l) + innerVariables p m R ι κ l * outerVariables p m R ι κ k +
    ∑ k' ∈ Finset.univ.erase k, WittVector.map (nestedConst m R ι κ) (ν l k') *
      outerVariables p m R ι κ k'

omit [Fact p.Prime] [Fintype κ] in
private theorem scale_slot_comp_constants (k : κ) :
    (scaleSlot p m k).comp (C.comp C) = nestedConst m R ι κ := by
  refine RingHom.ext fun r => ?_
  simp [scale_slot_const, scale_inner_const, nestedConst]

omit [Fintype κ] in
private theorem map_scale_slot_outer_variable [CharP (NestedLaurentPolynomial R ι κ m) p] (k k' : κ) :
    WittVector.map (scaleSlot p m k) (wittVariables p (fun _ : κ => m + 1) (CoordPolynomial R fun _ : ι => m + 1) k') =
      if k' = k then scaledOuterVariable p m R ι k else outerVariables p m R ι κ k' := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, witt_variable_coeff_of_lt]
  by_cases hk : k' = k
  · subst hk
    simp only [↓reduceIte, scaledOuterVariable, teichmuller_mul_coeff, outerVariables, witt_variable_coeff_of_lt]
    by_cases hj : j < m + 1
    · simp only [hj, ↓reduceDIte]
      rw [scale_slot_variable]
      simp [map_pow]
    · simp [hj]
  · simp only [hk, ↓reduceIte, outerVariables, witt_variable_coeff_of_lt]
    by_cases hj : j < m + 1
    · simp only [hj, ↓reduceDIte]
      rw [scale_slot_variable]
      simp [hk]
    · simp [hj]

omit [Fintype κ] in
private theorem map_scale_slot_inner_variable [CharP (NestedLaurentPolynomial R ι κ m) p] (k : κ) (l : ι) :
    WittVector.map ((scaleSlot p m k).comp C) (wittVariables p (fun _ : ι => m + 1) R l) =
      WittVector.teichmuller p (C (C (LaurentPolynomial.T (-1))) : NestedLaurentPolynomial R ι κ m) *
        innerVariables p m R ι κ l := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, teichmuller_mul_coeff, innerVariables, CoordinateFamily.map, WittVector.map_coeff,
    witt_variable_coeff_of_lt, witt_variable_coeff_of_lt]
  split_ifs with hj
  · rw [RingHom.comp_apply, scale_slot_const, scale_inner_variable, map_mul, map_pow, map_pow]
    rfl
  · simp

end Points

section Expansion
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K R ι κ : Type} [Field K] [CommRing R] [Algebra K R]
  [Fintype κ] [DecidableEq κ]

omit [Fact p.Prime] [Fintype κ] in
private theorem scale_slot_algebra_map (k : κ) (r : K) :
    scaleSlot p m k (algebraMap K (CoordPolynomial (CoordPolynomial R fun _ : ι => m + 1) fun _ : κ => m + 1) r) =
      algebraMap K (NestedLaurentPolynomial R ι κ m) r := by
  simp [scale_slot_const, scale_inner_const,
    LaurentPolynomial.algebraMap_apply]

private theorem scale_slot_affine_eval [CharP (NestedLaurentPolynomial R ι κ m) p] (Q : WittCoordinatePolynomial K (m + 1) ι)
    (x : CoordinateFamily p ι R) (ν : Matrix ι κ (WittVector p R)) (a : ι → ℕ) (k : κ) :
    scaleSlot p m k (segmentPoint p m (CoordinateFamily.map C x) (translatedColumnMatrix p m a k ν) Q) =
      ev K _ (fun l => directionBase p m x ν k l + (a l : WittVector p _) * scaledOuterVariable p m R ι k)
        Q := by
  rw [segmentPoint, ev_map_eq _ (scale_slot_algebra_map k)]
  refine congrArg (fun z => ev K _ z Q) (funext fun l => ?_)
  have hBA : WittVector.teichmuller p (C (C (LaurentPolynomial.T (-1))) : NestedLaurentPolynomial R ι κ m) *
      WittVector.teichmuller p (C (C (LaurentPolynomial.T 1)) : NestedLaurentPolynomial R ι κ m) = 1 := by
    rw [← map_mul, ← map_mul, ← map_mul, ← LaurentPolynomial.T_add]
    simp
  have hSumErase : ∑ k' ∈ Finset.univ.erase k, WittVector.map (scaleSlot p m k)
      (WittVector.map C (translatedColumnMatrix p m a k ν l k') *
        wittVariables p (fun _ : κ => m + 1) (CoordPolynomial R fun _ : ι => m + 1) k') =
      ∑ k' ∈ Finset.univ.erase k, WittVector.map (nestedConst m R ι κ) (ν l k') *
        outerVariables p m R ι κ k' := by
    refine Finset.sum_congr rfl fun k' hk' => ?_
    have hNeK := Finset.ne_of_mem_erase hk'
    simp only [translatedColumnMatrix, hNeK, ↓reduceIte, map_mul, witt_map_map_comp, scale_slot_comp_constants,
      map_scale_slot_outer_variable]
  have hk : WittVector.map (scaleSlot p m k) (WittVector.map C (translatedColumnMatrix p m a k ν l k) *
      wittVariables p (fun _ : κ => m + 1) (CoordPolynomial R fun _ : ι => m + 1) k) =
      ((a l : WittVector p _) + WittVector.teichmuller p
        (C (C (LaurentPolynomial.T (-1))) : NestedLaurentPolynomial R ι κ m) * innerVariables p m R ι κ l) *
        scaledOuterVariable p m R ι k := by
    simp only [translatedColumnMatrix, ↓reduceIte, map_mul, map_add, map_natCast, witt_map_map_comp,
      map_scale_slot_inner_variable, map_scale_slot_outer_variable]
  simp only [CoordinateFamily.map]
  rw [map_add, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hSumErase, hk, witt_map_map_comp,
    witt_map_map_comp, RingHom.comp_assoc, scale_slot_comp_constants, directionBase, scaledOuterVariable]
  linear_combination (innerVariables p m R ι κ l * outerVariables p m R ι κ k) * hBA

end Expansion

section Universal
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K R ι κ : Type} [Field K] [CommRing R] [Algebra K R]
  [Fintype κ] [DecidableEq κ]

variable (p m K) in
private def directionEval (x : CoordinateFamily p ι R) (ν : Matrix ι κ (WittVector p R)) (k : κ) :
    CoordPolynomial (CoordPolynomial K fun _ : ι => m + 1) (fun _ : Unit => m + 1) →+* NestedLaurentPolynomial R ι κ m :=
  eval₂Hom (aeval fun v : CoordIndex (fun _ : ι => m + 1) => (directionBase p m x ν k v.1.1).coeff v.1.2 :
      CoordPolynomial K (fun _ : ι => m + 1) →ₐ[K] NestedLaurentPolynomial R ι κ m).toRingHom
    fun v => (scaledOuterVariable p m R ι k).coeff v.1.2

omit [Fact p.Prime] [Fintype κ] [DecidableEq κ] in
private theorem nested_algebra_map_eq (r : K) :
    algebraMap K (NestedLaurentPolynomial R ι κ m) r = C (C (LaurentPolynomial.C (algebraMap K R r))) := by
  simp [LaurentPolynomial.algebraMap_apply]

private theorem direction_eval_algebra_map (x : CoordinateFamily p ι R) (ν : Matrix ι κ (WittVector p R)) (k : κ)
    (r : K) : directionEval p m K x ν k (algebraMap K _ r) = algebraMap K _ r := by
  simp [directionEval, MvPolynomial.algebraMap_eq]

private theorem direction_eval_affine_eval [CharP (NestedLaurentPolynomial R ι κ m) p] (Q : WittCoordinatePolynomial K (m + 1) ι)
    (x : CoordinateFamily p ι R) (ν : Matrix ι κ (WittVector p R)) (a : ι → ℕ) (k : κ) :
    directionEval p m K x ν k (segmentPoint p m (wittVariables p (fun _ : ι => m + 1) K)
        (Matrix.of fun l (_ : Unit) => (a l : WittVector p _)) Q) =
      ev K _ (fun l => WittVector.init (m + 1) (directionBase p m x ν k l) +
        (a l : WittVector p _) * scaledOuterVariable p m R ι k) Q := by
  rw [segmentPoint, ev_map_eq _ (direction_eval_algebra_map x ν k)]
  refine congrArg (fun z => ev K _ z Q) (funext fun l => ?_)
  have h1 : WittVector.map (directionEval p m K x ν k)
      (WittVector.map C (wittVariables p (fun _ : ι => m + 1) K l)) =
      WittVector.init (m + 1) (directionBase p m x ν k l) := by
    refine WittVector.ext fun j => ?_
    rw [WittVector.map_coeff, WittVector.map_coeff, witt_variable_coeff_of_lt, init_coeff_eq_ite]
    split_ifs with hj
    · simp [directionEval]
    · simp
  have h2 : ∀ u : Unit, WittVector.map (directionEval p m K x ν k)
      (wittVariables p (fun _ : Unit => m + 1) (CoordPolynomial K fun _ : ι => m + 1) u) = scaledOuterVariable p m R ι k := by
    intro u
    refine WittVector.ext fun j => ?_
    rw [WittVector.map_coeff, witt_variable_coeff_of_lt]
    split_ifs with hj
    · simp [directionEval]
    · rw [scaledOuterVariable, teichmuller_mul_coeff, outerVariables, witt_variable_coeff_of_lt]
      simp [hj]
  simp only [CoordinateFamily.map, Fintype.sum_unique, Matrix.of_apply, map_add, map_mul, map_natCast, h1, h2]

private theorem direction_base_mem_subring_image (x : CoordinateFamily p ι R) (ν : Matrix ι κ (WittVector p R)) (k : κ) (l : ι) :
    directionBase p m x ν k l ∈ (WittVector.map (p := p) (nonpositiveDegreeSubring R ι κ m).subtype).range := by
  have hc : ∀ w : WittVector p R, WittVector.map (nestedConst m R ι κ) w ∈
      (WittVector.map (p := p) (nonpositiveDegreeSubring R ι κ m).subtype).range := fun w =>
    mem_witt_map_range_iff.2 fun j => by
      rw [WittVector.map_coeff]
      exact nested_const_mem_degree_bound (laurent_C_mem_degree_zero _)
  have hz : innerVariables p m R ι κ l ∈
      (WittVector.map (p := p) (nonpositiveDegreeSubring R ι κ m).subtype).range :=
    mem_witt_map_range_iff.2 fun j => by
      rw [innerVariables, CoordinateFamily.map, WittVector.map_coeff, witt_variable_coeff_of_lt]
      split_ifs
      · exact inner_variable_mem_degree_bound _
      · rw [map_zero]
        exact (nonpositiveDegreeSubring R ι κ m).zero_mem
  have hu : ∀ k', outerVariables p m R ι κ k' ∈
      (WittVector.map (p := p) (nonpositiveDegreeSubring R ι κ m).subtype).range := fun k' =>
    mem_witt_map_range_iff.2 fun j => by
      rw [outerVariables, witt_variable_coeff_of_lt]
      split_ifs
      · exact outer_variable_mem_degree_bound _
      · exact (nonpositiveDegreeSubring R ι κ m).zero_mem
  exact add_mem (add_mem (hc _) (mul_mem hz (hu k))) (sum_mem fun k' _ => mul_mem (hc _) (hu k'))

omit [Fact p.Prime] [Fintype κ] [DecidableEq κ] in
private theorem aeval_mem_nonpositive_subring (g : CoordIndex (fun _ : ι => m + 1) → NestedLaurentPolynomial R ι κ m)
    (hg : ∀ v, g v ∈ nonpositiveDegreeSubring R ι κ m) (q : CoordPolynomial K fun _ : ι => m + 1) :
    aeval g q ∈ nonpositiveDegreeSubring R ι κ m := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    rw [aeval_C, nested_algebra_map_eq]
    exact nested_const_mem_degree_bound (laurent_C_mem_degree_zero _)
  | add f h hf hh =>
    rw [map_add]
    exact add_mem hf hh
  | mul_X f v hf =>
    rw [map_mul, aeval_X]
    exact mul_mem hf (hg v)

omit [Fintype κ] [DecidableEq κ] in
private theorem scaled_outer_coeff_degree_bound [CharP (NestedLaurentPolynomial R ι κ m) p] (k : κ) (j : ℕ) :
    (scaledOuterVariable p m R ι k).coeff j ∈ laurentDegreeBound R ι κ m ((p ^ j : ℕ) : ℤ) := by
  rw [scaledOuterVariable, teichmuller_mul_coeff]
  have h1 := laurent_degree_bound_pow (nested_const_mem_degree_bound (ι := ι) (κ := κ) (m := m)
    (laurent_T_mem_degree (R := R) 1)) (p ^ j)
  have h2 : (outerVariables p m R ι κ k).coeff j ∈ laurentDegreeBound R ι κ m 0 := by
    rw [outerVariables, witt_variable_coeff_of_lt]
    split_ifs
    · exact outer_variable_mem_degree_bound _
    · exact (laurentDegreeBound R ι κ m 0).zero_mem
  simpa using laurent_degree_bound_mul h1 h2

omit [Fact p.Prime] in
private theorem unit_slot_degree_eq_sum (γ : WittMultiIndex fun _ : Unit => m + 1) :
    ((slotDegree p γ () : ℕ) : ℤ) = ∑ v ∈ γ.support, (γ v : ℤ) * ((p ^ v.1.2 : ℕ) : ℤ) := by
  simp [slotDegree, Finsupp.weight_apply, Finsupp.sum]

private theorem direction_eval_degree_bound [CharP (NestedLaurentPolynomial R ι κ m) p] (x : CoordinateFamily p ι R)
    (ν : Matrix ι κ (WittVector p R)) (k : κ) (D : ℕ)
    (P : CoordPolynomial (CoordPolynomial K fun _ : ι => m + 1) fun _ : Unit => m + 1)
    (hP : ∀ γ ∈ P.support, slotDegree p γ () ≤ D) : directionEval p m K x ν k P ∈ laurentDegreeBound R ι κ m D := by
  rw [P.as_sum, map_sum]
  refine AddSubgroup.sum_mem _ fun γ hγ => ?_
  rw [directionEval, coe_eval₂Hom, eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have h1 := aeval_mem_nonpositive_subring (K := K) _
    (fun v => mem_witt_map_range_iff.1 (direction_base_mem_subring_image x ν k v.1.1) v.1.2) (P.coeff γ)
  have h2 := laurent_degree_bound_prod γ.support
    (fun v => (scaledOuterVariable p m R ι k).coeff v.1.2 ^ γ v)
    (fun v => (γ v : ℤ) * ((p ^ v.1.2 : ℕ) : ℤ))
    (fun v _ => laurent_degree_bound_pow (scaled_outer_coeff_degree_bound k v.1.2) (γ v))
  rw [← unit_slot_degree_eq_sum] at h2
  have h3 := laurent_degree_bound_mul h1 h2
  rw [zero_add] at h3
  exact laurent_degree_bound_mono (by exact_mod_cast hP γ hγ) h3

end Universal

end DirectionalSlotDegreeBound

open DirectionalSlotDegreeBound in
theorem directional_slot_degree_bound : DirectionalSlotDegreeBound := by
  intro p _ m B T K R ι κ _ _ _ _ _ _ _ Q x ν a k I ha hdir hI c hc
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact absurd (Subsingleton.elim _ _) (mem_support_iff.1 hc)
  have : CharP (NestedLaurentPolynomial R ι κ m) p := charP_of_injective_algebraMap' K p
  have hmem : scaleSlot p m k (segmentPoint p m (CoordinateFamily.map C x) (translatedColumnMatrix p m a k ν) Q) ∈
      laurentDegreeBound R ι κ m ((T * p ^ m : ℕ) : ℤ) := by
    have e := ev_eq_of_truncate_eq (K := K) (n := m)
      (z := fun l => directionBase p m x ν k l + (a l : WittVector p _) * scaledOuterVariable p m R ι k)
      (z' := fun l => WittVector.init (m + 1) (directionBase p m x ν k l) +
        (a l : WittVector p _) * scaledOuterVariable p m R ι k)
      (fun _ _ hj => (init_add_coeff_of_lt hj).symm) Q
    rw [scale_slot_affine_eval, e, ← direction_eval_affine_eval]
    exact direction_eval_degree_bound x ν k _ _ fun γ hγ => hdir a ha γ hγ
  have hCoeffVanish : ∀ n, ((T * p ^ m : ℕ) : ℤ) < n → (((scaleSlot p m k
      (segmentPoint p m (CoordinateFamily.map C x) (translatedColumnMatrix p m a k ν) Q)).coeff I).coeff c).coeff n = 0 :=
    hmem I c
  rw [scale_slot_coeff_coeff] at hCoeffVanish
  by_contra hle
  have hlt := not_le.1 hle
  have h1 : (((T + 1) * p ^ m : ℕ) : ℤ) ≤ (slotDegree p I k : ℤ) := by exact_mod_cast hI
  have h2 : ((Finsupp.weight (fun v : CoordIndex (fun _ : ι => m + 1) => p ^ v.1.2) c : ℕ) : ℤ) <
      ((p ^ m : ℕ) : ℤ) := by exact_mod_cast hlt
  have h0 := hCoeffVanish ((slotDegree p I k : ℤ) -
    (Finsupp.weight (fun v : CoordIndex (fun _ : ι => m + 1) => p ^ v.1.2) c : ℕ))
    (by push_cast at h1 h2 ⊢; linarith)
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_same] at h0
  exact mem_support_iff.1 hc h0

end ArithmeticCore.FixedDegree2

end

namespace ArithmeticCore.FixedDegree2

theorem cone_auxiliary_bound : HighDegreeCoeffAssembly :=
  cone_bound_of_auxiliary_estimates segment_column_coeff_weight_bounds directional_slot_degree_bound translated_witt_vanishing all_coeff_mem_of_translation_bounds column_evaluation_filtration_bound

end ArithmeticCore.FixedDegree2
