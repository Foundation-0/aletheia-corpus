/- Reading edition
Constructs a polynomial of exact weight nk from one of weight at most k and proves its
evaluation formula and preservation of nonvanishing.
-/

import P.Arithmetic.W.WittPullbacksAndClearedTaylorOperators
import P.Arithmetic.I.InverseNumeratorAlgebra

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.IsSplitGadget
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.WittPolynomialInputs

section Inverse
variable {p : ℕ} [Fact p.Prime]

theorem map_inverse_numerator {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (n : ℕ)
    (D : WittVector p S) :
    WittVector.map f (wittInverseNumerator n D) = wittInverseNumerator n (WittVector.map f D) := by
  simp only [wittInverseNumerator, map_sum, map_mul, map_pow, map_sub, map_neg, map_one,
      WittVector.map_teichmuller,
    WittVector.map_coeff]

theorem truncate_inverse_numerator_congr {S : Type} [CommRing S] {m : ℕ} (hm : 0 < m) (n : ℕ)
    {D D' : WittVector p S}
    (h : WittVector.truncate m D = WittVector.truncate m D') :
    WittVector.truncate m (wittInverseNumerator n D) = WittVector.truncate m (wittInverseNumerator n D') := by
  have h0 : D.coeff 0 = D'.coeff 0 := AdditionPullback.truncate_eq_iff_coeff.1 h 0 hm
  simp only [wittInverseNumerator, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, h, h0]

end Inverse

section Grading
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

def coordWeightInt {ι : Type} (dep : ι → ℕ) (v : CoordIndex dep) : ℤ := (p : ℤ) ^ v.1.2

def indexWeightFiltration {ι : Type} (dep : ι → ℕ) : WittAuxiliary.Filtration2 (CoordPolynomial K dep) where
  F γ := (weightedHomogeneousSubmodule K (coordWeightInt p dep) γ).toAddSubgroup
  one := show IsWeightedHomogeneous (coordWeightInt p dep)
      (1 : CoordPolynomial K dep) 0 from isWeightedHomogeneous_one K _
  mul := fun {_ _ _ _} ha hb => show IsWeightedHomogeneous _ _ _ from
      IsWeightedHomogeneous.mul ha hb

theorem mem_witt_homogeneous_filtration {ι : Type} (dep : ι → ℕ) {P : CoordPolynomial K dep} {γ : ℤ} :
    P ∈ (indexWeightFiltration p K dep).F γ ↔ IsWeightedHomogeneous (coordWeightInt p dep) P γ := Iff.rfl

theorem smul_mem_witt_homogeneous_filtration {ι : Type} (dep : ι → ℕ) {γ : ℤ} (c : K) {P : CoordPolynomial K dep}
    (h : P ∈ (indexWeightFiltration p K dep).F γ) : c • P ∈ (indexWeightFiltration p K dep).F γ :=
  Submodule.smul_mem (weightedHomogeneousSubmodule K (coordWeightInt p dep) γ) c h

theorem weight_coordWeightInt {ι : Type} {dep : ι → ℕ} (a : WittMultiIndex dep) :
    Finsupp.weight (coordWeightInt p dep) a = (wittWeightedDegree p a : ℤ) := by
  rw [wittWeightedDegree, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
      Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [coordWeightInt]

theorem wittVariables_filtered {ι : Type} (dep : ι → ℕ) (l : ι) (m : ℕ) :
    WittAuxiliary.HasWittDegreeBound (indexWeightFiltration p K dep) 1 m (wittVariables p dep K l) := fun j _ => by
  by_cases h : j < dep l
  · rw [AdditionPullback.wittVariables_coeff h, one_mul]
    exact (mem_witt_homogeneous_filtration p K dep).2 (isWeightedHomogeneous_X K _ _)
  · have h0 : (wittVariables p dep K l).coeff j = 0 := by simp [wittVariables, WittVector.coeff_mk, h]
    rw [h0]; exact zero_mem _

end Grading

section RingLemmas
variable {S : Type} [CommRing S]

theorem pow_mem_mul4 (Φ : WittAuxiliary.Filtration2 S) {x : S} {γ : ℤ} (hx : x ∈ Φ.F γ) (e : ℕ) :
    x ^ e ∈ Φ.F (e * γ) := by
  induction e with
  | zero => simpa using Φ.one
  | succ e ih =>
    rw [pow_succ]
    have h := Φ.mul ih hx
    rwa [show (e : ℤ) * γ + γ = ((e + 1 : ℕ) : ℤ) * γ by push_cast; ring] at h

theorem prod_pow_mem2 (Φ : WittAuxiliary.Filtration2 S) {σ : Type*} (s : Finset σ) (f : σ → S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ i ∈ s, f i ∈ Φ.F (γ i)) : ∏ i ∈ s, f i ^ e i ∈ Φ.F (∑ i ∈ s, (e i : ℤ) * γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Φ.mul (pow_mem_mul4 Φ (h i (Finset.mem_insert_self _ _)) _)
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

end RingLemmas

section Params3
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

theorem ev_monomial_mem {κ : Type} {dep : κ → ℕ} {S : Type} [CommRing S] [Algebra K S]
    (Φ : WittAuxiliary.Filtration2 S) {γ : ℤ}
    (z : CoordinateFamily p κ S) (hz : ∀ l j, (z l).coeff j ∈ Φ.F (γ * (p : ℤ) ^ j)) (a : WittMultiIndex dep) :
    ev K dep z (monomial a 1) ∈ Φ.F (γ * wittWeightedDegree p a) := by
  have hPhi := prod_pow_mem2 Φ a.support (fun v : CoordIndex dep => (z v.1.1).coeff v.1.2) a
    (fun v => γ * (p : ℤ) ^ v.1.2) (fun v _ => hz _ _)
  have e : γ * (wittWeightedDegree p a : ℤ) = ∑ v ∈ a.support, (a v : ℤ) * (γ * (p : ℤ) ^ v.1.2) := by
    rw [wittWeightedDegree, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [smul_eq_mul, Nat.cast_mul, Nat.cast_pow]; ring
  rw [e]
  show aeval (fun v : CoordIndex dep => (z v.1.1).coeff v.1.2) (monomial a 1) ∈ _
  rw [aeval_monomial, map_one, one_mul]
  exact hPhi

theorem eval_scaled_witt_monomial {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S]
    [Algebra K S] (c : S)
    (y : CoordinateFamily p ι S) (a : WittMultiIndex dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial a 1) =
      c ^ wittWeightedDegree p a * ev K dep y (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, WittAuxiliary.teichmuller_mul_coeff2, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [wittWeightedDegree, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, smul_eq_mul, mul_comm]

variable {n : ℕ}

theorem indexWeight_constantDepth {ι : Type} (a : WittMultiIndex fun _ : ι => n) :
    indexWeight p 1 a = (wittWeightedDegree p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [indexWeight, wittWeightedDegree, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
      Nat.cast_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [coordWeight, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

theorem perturbation_weight_le_of_index_le2 {ι : Type} (hn : 0 < n) {a : WittMultiIndex fun _ : ι => n} {k : ℕ}
    (h : indexWeight p 1 a ≤ k) :
    wittWeightedDegree p a ≤ p ^ (n - 1) * k := by
  rw [indexWeight_constantDepth] at h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp0 : (p : ℝ) ≠ 0 := hp.ne'
  simp only [Nat.add_sub_cancel]
  have e : (wittWeightedDegree p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) =
      (wittWeightedDegree p a : ℝ) / (p : ℝ) ^ m := by
    rw [pow_succ]; field_simp
  rw [e, div_le_iff₀ (by positivity)] at h
  exact_mod_cast (by linarith : (wittWeightedDegree p a : ℝ) ≤ (p : ℝ) ^ m * k)

theorem exact_weight_of_witt_homogeneous {ι : Type} {P : WittCoordinatePolynomial K n ι} {W : ℕ}
    (hP : P ∈ (indexWeightFiltration p K (fun _ : ι => n)).F (W : ℤ)) :
    P ∈ exactWeight p _ K 1 ((W : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
  show P ∈ restrictSupport K {a | indexWeight p 1 a = _}
  rw [mem_restrictSupport_iff]
  intro a ha
  have hw : Finsupp.weight (coordWeightInt p _) a = (W : ℤ) :=
      (mem_witt_homogeneous_filtration p K _).1 hP (mem_support_iff.1 ha)
  rw [weight_coordWeightInt] at hw
  have hW : wittWeightedDegree p a = W := by exact_mod_cast hw
  show indexWeight p 1 a = _
  rw [indexWeight_constantDepth, hW]

theorem rescale_cleared_degree (hn : 0 < n) (k : ℕ) :
    ((n * (p ^ (n - 1) * k) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = ((n * k : ℕ) : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

end Params3

section Clear
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

theorem clear_witt_denominator_homogeneous {ζ : Type} (k : ℕ) (R : WittCoordinatePolynomial K n ζ) (hn : 0 < n)
    (hR : R ∈ weightAtMost p _ K 1 k) :
    clearWittDenominator p K n k R ∈ (indexWeightFiltration p K (fun _ : Option ζ => n)).F
        ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
  have hR' : R ∈ restrictSupport K {a | indexWeight p 1 a ≤ (k : ℝ)} := hR
  rw [mem_restrictSupport_iff] at hR'
  have hz : ∀ (w : ζ) (j : ℕ), (wittVariables p (fun _ : Option ζ => n) K (some w) *
      wittInverseNumerator n (wittVariables p (fun _ : Option ζ => n) K none)).coeff j ∈
        (indexWeightFiltration p K (fun _ : Option ζ => n)).F ((n : ℤ) * (p : ℤ) ^ j) := by
    intro w j
    have h := ((wittVariables_filtered p K (fun _ : Option ζ => n) (some w) j).mul
      (inverse_numerator_degree_bound n (wittVariables_filtered p K (fun _ : Option ζ => n) none j))) j le_rfl
    rwa [show (1 : ℤ) + ((n : ℤ) - 1) = n by ring] at h
  have h0 : (wittVariables p (fun _ : Option ζ => n) K none).coeff 0 ∈
      (indexWeightFiltration p K (fun _ : Option ζ => n)).F 1 := by
    simpa using wittVariables_filtered p K (fun _ : Option ζ => n) none 0 0 le_rfl
  refine AddSubgroup.sum_mem _ fun a ha => smul_mem_witt_homogeneous_filtration p K _ _ ?_
  have hL : wittWeightedDegree p a ≤ p ^ (n - 1) * k := perturbation_weight_le_of_index_le2 p hn (hR' ha)
  have hm := ev_monomial_mem p K (indexWeightFiltration p K (fun _ : Option ζ => n))
    (fun w => wittVariables p (fun _ : Option ζ => n) K (some w) * wittInverseNumerator n
        (wittVariables p (fun _ : Option ζ => n) K none)) hz a
  have h := (indexWeightFiltration p K (fun _ : Option ζ => n)).mul
      (pow_mem_mul4 _ h0 (n * (p ^ (n - 1) * k - wittWeightedDegree p a))) hm
  have e : ((n * (p ^ (n - 1) * k - wittWeightedDegree p a) : ℕ) : ℤ) * 1 + (n : ℤ) *
      (wittWeightedDegree p a : ℤ) =
      ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
    rw [mul_one, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.mul_add, Nat.sub_add_cancel hL]
  rwa [e] at h

theorem ev_clear_witt_denominator {ζ : Type} (k : ℕ) (R : WittCoordinatePolynomial K n ζ) (hn : 0 < n) (hR : R ∈ weightAtMost p _ K 1 k)
    (S : Type) [CommRing S] [CharP S p] [Algebra K S] (x : CoordinateFamily p (Option ζ) S) (y : CoordinateFamily p ζ S)
    (hxy : ∀ w, x (some w) = x none * y w) :
    ev K _ x (clearWittDenominator p K n k R) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R := by
  have hR' : R ∈ restrictSupport K {a | indexWeight p 1 a ≤ (k : ℝ)} := hR
  rw [mem_restrictSupport_iff] at hR'
  have hu : ∀ l, WittVector.truncate n (WittVector.map
      (ev K (fun _ : Option ζ => n) x : WittCoordinatePolynomial K n (Option ζ) →+* S)
      (wittVariables p (fun _ : Option ζ => n) K l)) = WittVector.truncate n (x l) := fun l =>
    truncate_map_ev_genericWitt (K := K) (dep := fun _ : Option ζ => n) x l
  have hEvalCoeffZeroNone : ev K _ x ((wittVariables p (fun _ : Option ζ => n) K none).coeff 0) = (x none).coeff 0 := by
    have h := AdditionPullback.truncate_eq_iff_coeff.1 (hu none) 0 hn
    simpa only [WittVector.map_coeff, AlgHom.coe_toRingHom, RingHom.coe_coe] using h
  have hz : ∀ w : ζ, WittVector.truncate n
      (CoordinateFamily.map (ev K (fun _ : Option ζ => n) x : WittCoordinatePolynomial K n (Option ζ) →+* S)
      (fun w => wittVariables p (fun _ : Option ζ => n) K (some w) * wittInverseNumerator n
          (wittVariables p (fun _ : Option ζ => n) K none)) w) =
        WittVector.truncate n (WittVector.teichmuller p ((x none).coeff 0 ^ n) * y w) := by
    intro w
    show WittVector.truncate n (WittVector.map _ (_ * _)) = _
    rw [map_mul, map_inverse_numerator, map_mul, hu, truncate_inverse_numerator_congr hn n (hu none), ← map_mul, hxy,
      show x none * y w * wittInverseNumerator n (x none) = y w * (x none * wittInverseNumerator n (x none)) by
        ring, map_mul,
      truncate_mul_inverse_numerator, ← map_mul, ← map_pow, mul_comm]
  have hmono : ∀ a : WittMultiIndex fun _ : ζ => n,
      ev K _ x (ev K _ (fun w => wittVariables p (fun _ : Option ζ => n) K (some w) *
      wittInverseNumerator n (wittVariables p (fun _ : Option ζ => n) K none)) (monomial a 1)) =
        (x none).coeff 0 ^ (n * wittWeightedDegree p a) * ev K _ y (monomial a 1) := by
    intro a
    rw [ev_map_eq, ev_eq_of_truncate_eq (z := CoordinateFamily.map (ev K (fun _ : Option ζ => n) x : WittCoordinatePolynomial K n (Option ζ) →+* S)
        (fun w => wittVariables p (fun _ : Option ζ => n) K
      (some w) * wittInverseNumerator n (wittVariables p (fun _ : Option ζ => n) K none)))
      (z' := fun w => WittVector.teichmuller p ((x none).coeff 0 ^ n) * y w) hz,
      eval_scaled_witt_monomial, ← pow_mul]
  rw [clearWittDenominator, map_sum]
  conv_rhs => rw [R.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hL : wittWeightedDegree p a ≤ p ^ (n - 1) * k := perturbation_weight_le_of_index_le2 p hn (hR' ha)
  have e : n * (p ^ (n - 1) * k - wittWeightedDegree p a) + n * wittWeightedDegree p a =
      p ^ (n - 1) * (n * k) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hL]; ring
  rw [map_smul, map_mul, map_pow, hEvalCoeffZeroNone, hmono a,
    show monomial a (R.coeff a) = R.coeff a • monomial a (1 : K) by
      rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, mul_smul_comm, ← mul_assoc, ← pow_add, e, ← pow_mul]

theorem clear_witt_denominator_ne_zero {ζ : Type} (k : ℕ) (R : WittCoordinatePolynomial K n ζ) (hn : 0 < n) (hR : R ∈ weightAtMost p _ K 1 k)
    (h0 : R ≠ 0) :
    clearWittDenominator p K n k R ≠ 0 := by
  intro hc
  letI : Algebra K (FractionRing (WittCoordinatePolynomial K n ζ)) :=
    ((algebraMap (WittCoordinatePolynomial K n ζ) (FractionRing (WittCoordinatePolynomial K n ζ))).comp (algebraMap K (WittCoordinatePolynomial K n ζ))).toAlgebra
  haveI : CharP (FractionRing (WittCoordinatePolynomial K n ζ)) p :=
    charP_of_injective_algebraMap (algebraMap K (FractionRing (WittCoordinatePolynomial K n ζ))).injective p
  let φ : WittCoordinatePolynomial K n ζ →ₐ[K] FractionRing (WittCoordinatePolynomial K n ζ) :=
    { algebraMap (WittCoordinatePolynomial K n ζ) (FractionRing (WittCoordinatePolynomial K n ζ)) with commutes' := fun _ => rfl }
  have h := ev_clear_witt_denominator p K n k R hn hR (FractionRing (WittCoordinatePolynomial K n ζ))
    (fun o => o.elim 1 (CoordinateFamily.map (φ : WittCoordinatePolynomial K n ζ →+* FractionRing (WittCoordinatePolynomial K n ζ)) (wittVariables p _ K)))
    (CoordinateFamily.map (φ : WittCoordinatePolynomial K n ζ →+* FractionRing (WittCoordinatePolynomial K n ζ)) (wittVariables p _ K)) (fun w => (one_mul _).symm)
  rw [hc, map_zero, ← ev_map_eq, ev_witt_variables] at h
  simp only [Option.elim, WittVector.one_coeff_zero, one_pow, one_mul] at h
  have h' : algebraMap (WittCoordinatePolynomial K n ζ) (FractionRing (WittCoordinatePolynomial K n ζ)) R =
      algebraMap (WittCoordinatePolynomial K n ζ) (FractionRing (WittCoordinatePolynomial K n ζ)) 0 := by
    rw [map_zero]; exact h.symm
  exact h0 (IsFractionRing.injective _ _ h')

end Clear

theorem clear : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
    ArithmeticCore.UniformSelection.WittPolynomialInputs.HomogenizationProperty p K n := by
  intro p _ K _ _ n
  unfold ArithmeticCore.UniformSelection.WittPolynomialInputs.HomogenizationProperty
  intro ζ _ k R hn hR
  refine ⟨clearWittDenominator p K n k R, ?_, clear_witt_denominator_ne_zero p K n k R hn hR, ?_⟩
  · have h := exact_weight_of_witt_homogeneous p K (clear_witt_denominator_homogeneous p K n k R hn hR)
    rwa [rescale_cleared_degree p hn] at h
  · intro S _ _ x y _ hxy
    haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
    exact ev_clear_witt_denominator p K n k R hn hR S x y hxy

end ArithmeticCore.UniformSelection.IsSplitGadget
