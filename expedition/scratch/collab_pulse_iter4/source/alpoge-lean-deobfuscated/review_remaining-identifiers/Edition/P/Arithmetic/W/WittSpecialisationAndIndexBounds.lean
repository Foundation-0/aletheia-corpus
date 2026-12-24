/- Reading edition
Constructs a Witt substitution with auxiliary derivative variables, recovers the original
substitution by specialisation, and bounds the indices of nonzero coefficients using a
filtration criterion.
-/

import P.Arithmetic.W.WittDirectionalAndRescalingReductions
import P.Arithmetic.W.WittGroundRelationFiltration

noncomputable section
namespace ArithmeticCore.FixedDegree2.WittGroundRelation
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial evalWittPolynomial)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)
open Fintype (card)

section Frame
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CommRing S] [Algebra K S]
  [Fintype σ] [Fintype ν] [Fintype κ] [DecidableEq κ]

abbrev AuxiliaryWittPolynomial2 (m : ℕ) (S ν κ : Type) [CommRing S] (A : Finset κ) : Type :=
  CoordPolynomial (CoordPolynomial S fun _ : ν × A => m + 1) fun _ : κ => m + 1

def formalDirectionalDerivative (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : CoordinateFamily p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (q : ν × A) :
    WittVector p (CoordPolynomial S fun _ : ν × A => m + 1) :=
  WittVector.mk p fun j => if h : j < m + 1 then X ⟨(q, j), h⟩ else C
      ((derivJacobian p ρ x v A q).coeff j)

def coeffSpecialization (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : CoordinateFamily p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) :
    (CoordPolynomial S fun _ : ν × A => m + 1) →ₐ[S] S :=
  aeval fun q => (derivJacobian p ρ x v A q.1.1).coeff q.1.2

def liftedLinearIncrement (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (l : σ ⊕ ν) :
    WittVector p (AuxiliaryWittPolynomial2 m S ν κ A) :=
  ∑ a, WittVector.map (algebraMap S _) (v l a) * wittVariables p (fun _ : κ => m + 1) _ a

def formalWittSubstitution (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : CoordinateFamily p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) :
    CoordinateFamily p (σ ⊕ ν) (AuxiliaryWittPolynomial2 m S ν κ A) :=
  Sum.elim (fun s => liftedLinearIncrement v A (.inl s)) fun i =>
    (eval₂ (WittVector.map (algebraMap K _)) (fun l => WittVector.map (algebraMap S _) (x l) +
        liftedLinearIncrement v A l) (ρ i) -
      eval₂ (WittVector.map (algebraMap K _))
          (fun l => WittVector.map (algebraMap S _) (x l)) (ρ i) -
      ∑ l, eval₂ (WittVector.map (algebraMap K _)) (fun l => WittVector.map (algebraMap S _) (x l))
        (pderiv l (ρ i)) * liftedLinearIncrement v A l) +
    ∑ a ∈ Aᶜ, (∑ l, eval₂ (WittVector.map (algebraMap K _))
        (fun l => WittVector.map (algebraMap S _) (x l)) (pderiv l (ρ i)) *
          WittVector.map (algebraMap S _) (v l a)) * wittVariables p (fun _ : κ => m + 1) _ a +
    ∑ a : A, WittVector.map C (formalDirectionalDerivative (m := m) ρ x v A (i, a)) *
      wittVariables p (fun _ : κ => m + 1) _ a

private theorem map_eval₂ {R T U ι : Type} [CommRing R] [CommRing T] [CommRing U] (f : R →+* T)
    (g : T →+* U) (z : ι → WittVector p T) (P : MvPolynomial ι (WittVector p R)) :
    WittVector.map g (eval₂ (WittVector.map f) z P) =
      eval₂ (WittVector.map (g.comp f)) (fun l => WittVector.map g (z l)) P := by
  rw [eval₂_comp_left]
  congr 1

private theorem C_comp_algebraMap :
    (C : S →+* CoordPolynomial S fun _ : κ => m + 1).comp (algebraMap K S) =
      algebraMap K (CoordPolynomial S fun _ : κ => m + 1) := by
  refine RingHom.ext fun k => ?_
  simp [MvPolynomial.algebraMap_apply]

private theorem specialise_C (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : CoordinateFamily p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (s : S) :
    (coeffSpecialization (m := m) ρ x v A).toRingHom (C s) = s := by
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, coeffSpecialization, aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply]

private theorem map_specialise_comp_algebraMap (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : CoordinateFamily p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) :
    (MvPolynomial.map (coeffSpecialization (m := m) ρ x v A).toRingHom).comp
        (algebraMap K (AuxiliaryWittPolynomial2 m S ν κ A)) = algebraMap K (CoordPolynomial S fun _ : κ => m + 1) := by
  refine RingHom.ext fun k => ?_
  rw [RingHom.comp_apply, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_apply, map_C,
    specialise_C, MvPolynomial.algebraMap_apply]

private theorem map_specialization_constant (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : CoordinateFamily p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ)
    (s : WittVector p S) :
    WittVector.map (MvPolynomial.map (coeffSpecialization (m := m) ρ x v A).toRingHom)
      (WittVector.map (algebraMap S (AuxiliaryWittPolynomial2 m S ν κ A)) s) = WittVector.map C s := by
  refine WittVector.ext fun n => ?_
  rw [WittVector.map_coeff, WittVector.map_coeff, MvPolynomial.algebraMap_apply,
    MvPolynomial.algebraMap_eq, map_C, specialise_C, WittVector.map_coeff]

private theorem map_specialization_variable (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : CoordinateFamily p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (a : κ) :
    WittVector.map (MvPolynomial.map (coeffSpecialization (m := m) ρ x v A).toRingHom)
      (wittVariables p (fun _ : κ => m + 1) (CoordPolynomial S fun _ : ν × A => m + 1) a) =
        wittVariables p (fun _ : κ => m + 1) S a := by
  refine WittVector.ext fun n => ?_
  simp only [WittVector.map_coeff, wittVariables, WittVector.coeff_mk]
  split_ifs
  · exact map_X _ _
  · exact map_zero _

private theorem map_specialise_formalDerivative (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : CoordinateFamily p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (q : ν × A) :
    WittVector.map (MvPolynomial.map (coeffSpecialization (m := m) ρ x v A).toRingHom)
      (WittVector.map (C : (CoordPolynomial S fun _ : ν × A => m + 1) →+* AuxiliaryWittPolynomial2 m S ν κ A)
        (formalDirectionalDerivative (m := m) ρ x v A q)) =
        WittVector.map (C : S →+* CoordPolynomial S fun _ : κ => m + 1) (derivJacobian p ρ x v A q) := by
  refine WittVector.ext fun n => ?_
  simp only [WittVector.map_coeff, formalDirectionalDerivative, WittVector.coeff_mk, map_C]
  congr 1
  split_ifs with h
  · rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, coeffSpecialization]
    exact aeval_X _ _
  · rw [specialise_C]

private theorem map_specialise_linearIncrement (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : CoordinateFamily p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (l : σ ⊕ ν) :
    WittVector.map (MvPolynomial.map (coeffSpecialization (m := m) ρ x v A).toRingHom)
      (liftedLinearIncrement (m := m) v A l) = linearWittDirections p m v l := by
  simp only [liftedLinearIncrement, linearWittDirections, map_sum, map_mul, map_specialization_constant, map_specialization_variable]

private theorem map_C_evalWittPolynomial (x : CoordinateFamily p (σ ⊕ ν) S) (P : MvPolynomial (σ ⊕ ν) (WittVector p K)) :
    WittVector.map (C : S →+* CoordPolynomial S fun _ : κ => m + 1) (evalWittPolynomial p K x P) =
      eval₂ (WittVector.map (algebraMap K (CoordPolynomial S fun _ : κ => m + 1)))
        (fun l => WittVector.map C (x l)) P := by
  rw [ArithmeticCore.UniformSelection.WittPolynomialInputs.evalWittPolynomial, coe_eval₂Hom, map_eval₂, C_comp_algebraMap]

private theorem witt_substitution_inl (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : CoordinateFamily p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (s : σ) :
    translatedCoordinateDirections p m ρ x v (.inl s) = linearWittDirections p m v (.inl s) := by
  simp [translatedCoordinateDirections, translatedWittCoordinates]

private theorem witt_substitution_inr (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : CoordinateFamily p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (i : ν) :
    translatedCoordinateDirections p m ρ x v (.inr i) =
      eval₂ (WittVector.map (algebraMap K (CoordPolynomial S fun _ : κ => m + 1)))
        (fun l => WittVector.map C (x l) + linearWittDirections p m v l) (ρ i) -
      WittVector.map C (evalWittPolynomial p K x (ρ i)) := by
  have key := congrArg (fun f => f (ρ i)) (MvPolynomial.ringHom_ext
      (f := (eval₂Hom (WittVector.map (C : S →+* CoordPolynomial S fun _ : κ => m + 1)) (linearWittDirections p m v)).comp
        ((aeval (fun l => C (x l) + X l)).toRingHom.comp
          (MvPolynomial.map (WittVector.map (algebraMap K S)))))
      (g := eval₂Hom (WittVector.map (algebraMap K (CoordPolynomial S fun _ : κ => m + 1)))
        (fun l => WittVector.map C (x l) + linearWittDirections p m v l)) ?_ ?_)
  · simp only [translatedCoordinateDirections, translatedWittCoordinates, Sum.elim_inr, eval₂_sub, eval₂_C]
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      coe_eval₂Hom] at key
    rw [key]
  · intro a
    simp only [RingHom.coe_comp, Function.comp_apply, map_C, AlgHom.coe_toRingHom, aeval_C,
      coe_eval₂Hom, eval₂_C, algebraMap_eq]
    refine WittVector.ext fun n => ?_
    simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
  · intro l
    simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, aeval_X,
      coe_eval₂Hom, eval₂_X, eval₂_add, eval₂_C]

private theorem indexWeight_one_eq_weight_div_pow {ι : Type} (d : WittMultiIndex fun _ : ι => m + 1) :
    indexWeight p (1 : ι → ℝ) d =
      ((Finsupp.weight (fun q : CoordIndex fun _ : ι => m + 1 => p ^ q.1.2) d : ℕ) : ℝ) / p ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [indexWeight, coordWeight, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div,
    nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow, Pi.one_apply, one_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp, mul_div_assoc]

theorem specialise_formalWittSubstitution (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : CoordinateFamily p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (l : σ ⊕ ν) :
    WittVector.map (MvPolynomial.map (coeffSpecialization (m := m) ρ x v A).toRingHom)
      (formalWittSubstitution ρ x v A l) = translatedCoordinateDirections p m ρ x v l := by
  cases l with
  | inl s =>
    simp only [formalWittSubstitution, Sum.elim_inl]
    rw [map_specialise_linearIncrement, witt_substitution_inl]
  | inr i =>
    rw [witt_substitution_inr]
    simp only [formalWittSubstitution, Sum.elim_inr, map_add, map_sub, map_sum, map_mul, map_eval₂,
      map_specialise_comp_algebraMap, map_specialization_constant, map_specialise_linearIncrement, map_specialization_variable, map_specialise_formalDerivative,
      ← map_C_evalWittPolynomial, derivJacobian]
    have hsum : ∑ l, WittVector.map (C : S →+* CoordPolynomial S fun _ : κ => m + 1)
          (evalWittPolynomial p K x (pderiv l (ρ i))) * linearWittDirections p m v l =
        ∑ a ∈ Aᶜ, (∑ l, WittVector.map (C : S →+* CoordPolynomial S fun _ : κ => m + 1)
          (evalWittPolynomial p K x (pderiv l (ρ i))) * WittVector.map C (v l a)) *
            wittVariables p (fun _ : κ => m + 1) S a +
        ∑ a : A, (∑ l, WittVector.map (C : S →+* CoordPolynomial S fun _ : κ => m + 1)
          (evalWittPolynomial p K x (pderiv l (ρ i))) * WittVector.map C (v l a)) *
            wittVariables p (fun _ : κ => m + 1) S a := by
      rw [Finset.sum_coe_sort A (fun a => (∑ l, WittVector.map (C : S →+* CoordPolynomial S fun _ : κ => m + 1)
          (evalWittPolynomial p K x (pderiv l (ρ i))) * WittVector.map C (v l a)) *
            wittVariables p (fun _ : κ => m + 1) S a), Finset.sum_compl_add_sum]
      simp only [linearWittDirections, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    rw [hsum]
    abel

theorem ev_monomial_coeff_eq_specialization (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : CoordinateFamily p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ)
    (I' : WittMultiIndex fun _ : σ ⊕ ν => m + 1) (I : WittMultiIndex fun _ : κ => m + 1) :
    (ev S (fun _ : σ ⊕ ν => m + 1) (translatedCoordinateDirections p m ρ x v) (monomial I' 1)).coeff I =
      coeffSpecialization ρ x v A ((ev (CoordPolynomial S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1)
        (formalWittSubstitution ρ x v A) (monomial I' 1)).coeff I) := by
  have hN := funext (specialise_formalWittSubstitution (m := m) ρ x v A)
  rw [← hN]
  have hEvSpecialise : ev S (fun _ : σ ⊕ ν => m + 1) (fun l =>
      WittVector.map (MvPolynomial.map (coeffSpecialization (m := m) ρ x v A).toRingHom)
        (formalWittSubstitution (m := m) ρ x v A l)) (monomial I' 1) =
      MvPolynomial.map (coeffSpecialization (m := m) ρ x v A).toRingHom
        (ev (CoordPolynomial S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (formalWittSubstitution ρ x v A)
          (monomial I' 1)) := by
    simp only [ev, aeval_monomial, map_one, one_mul, Finsupp.prod, map_prod, map_pow,
      WittVector.map_coeff]
  rw [hEvSpecialise, coeff_map]
  rfl

theorem specialise_mem_iSup_weight_mul (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : CoordinateFamily p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ)
    (P : ℕ → Prop) (J : Submodule K S) (f : CoordPolynomial S fun _ : ν × A => m + 1)
    (hf : ∀ d, f.coeff d ≠ 0 →
      P (Finsupp.weight (fun q : CoordIndex fun _ : ν × A => m + 1 => p ^ q.1.2) d) ∧ f.coeff d ∈ J) :
    coeffSpecialization ρ x v A f ∈ ⨆ (U : ℕ) (_ : P U), directionalDerivativeExactSpan p m ρ x v A U * J := by
  classical
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  obtain ⟨hP, hCoeffMem⟩ := hf d (mem_support_iff.1 hd)
  refine Submodule.mem_iSup_of_mem
    (Finsupp.weight (fun q : CoordIndex fun _ : ν × A => m + 1 => p ^ q.1.2) d)
    (Submodule.mem_iSup_of_mem hP ?_)
  have hSpecialiseMonomial : coeffSpecialization ρ x v A (monomial d (f.coeff d)) =
      ev K (fun _ : ν × A => m + 1) (derivJacobian p ρ x v A) (monomial d 1) * f.coeff d := by
    simp only [coeffSpecialization, ev, aeval_monomial, map_one, one_mul, Algebra.algebraMap_self,
      RingHom.id_apply]
    ring
  rw [hSpecialiseMonomial]
  refine Submodule.mul_mem_mul (Submodule.mem_map_of_mem ?_) hCoeffMem
  have hDMem := indexWeight_one_eq_weight_div_pow (p := p) d
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · rw [weightAtLeast, mem_restrictSupport_iff]
    intro a ha
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 ha))
    rw [Set.mem_setOf_eq, hDMem]
  · rw [weightAtMost, mem_restrictSupport_iff]
    intro a ha
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 ha))
    rw [Set.mem_setOf_eq, hDMem]
end Frame

end ArithmeticCore.FixedDegree2.WittGroundRelation

end

noncomputable section
namespace ArithmeticCore.FixedDegree2.WittGroundRelation
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial evalWittPolynomial)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)
open Fintype (card)

private def negativeWeightFiltration (K S : Type) [Field K] [CommRing S] [Algebra K S] (n : ℤ) (U : ℕ) :
    Submodule K S :=
  if 0 ≤ n + (U : ℤ) then ⊤ else ⊥

section FieldAlgebra
variable {K S : Type} [Field K] [CommRing S] [Algebra K S]

private theorem negative_weight_filtration_laws (p m : ℕ) (μ : Type) :
    IsMultiplicativeFiltration (coeffwiseFiltration (μ := μ) p m (negativeWeightFiltration K S)) := by
  apply coeffwiseFiltration_isMultiplicative
  · intro U a b hab
    unfold negativeWeightFiltration
    by_cases h : 0 ≤ a + (U : ℤ)
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h]
      exact bot_le
  · simp [negativeWeightFiltration]
  · intro a b U U'
    unfold negativeWeightFiltration
    by_cases h : 0 ≤ a + b + ((U + U' : ℕ) : ℤ)
    · rw [if_pos h]
      exact le_top
    · rw [if_neg h]
      by_cases ha : 0 ≤ a + (U : ℤ)
      · have hb : ¬ 0 ≤ b + (U' : ℤ) := by push_cast at h; omega
        rw [if_neg hb, Submodule.mul_bot]
      · rw [if_neg ha, Submodule.bot_mul]

private theorem mem_negative_weight_of_nonneg {p m : ℕ} {μ : Type} {n : ℤ} (hn : 0 ≤ n)
    (f : CoordPolynomial S fun _ : μ => m + 1) : f ∈ coeffwiseFiltration p m (negativeWeightFiltration K S) n := by
  refine fun d => ?_
  unfold negativeWeightFiltration
  rw [if_pos (by positivity)]
  exact Submodule.mem_top

private theorem add_weight_nonneg_of_coeff_ne_zero {p m : ℕ} {μ : Type} {n : ℤ} {f : CoordPolynomial S fun _ : μ => m + 1}
    (hf : f ∈ coeffwiseFiltration p m (negativeWeightFiltration K S) n) {d : WittMultiIndex fun _ : μ => m + 1} (hd : f.coeff d ≠ 0) :
    0 ≤ n + (Finsupp.weight (fun v : CoordIndex fun _ : μ => m + 1 => p ^ v.1.2) d : ℤ) := by
  have h := hf d
  unfold negativeWeightFiltration at h
  split_ifs at h with h'
  · exact h'
  · exact absurd ((Submodule.mem_bot K).1 h) hd
private theorem X_mem_negative_weight_filtration {p m : ℕ} {μ : Type} (w : CoordIndex fun _ : μ => m + 1) {n : ℤ}
    (hn : 0 ≤ n + (p : ℤ) ^ w.1.2) :
    (X w : CoordPolynomial S fun _ : μ => m + 1) ∈ coeffwiseFiltration p m (negativeWeightFiltration K S) n := by
  classical
  refine fun e => ?_
  by_cases he : Finsupp.single w 1 = e
  · subst he
    unfold negativeWeightFiltration
    rw [if_pos]
    · exact Submodule.mem_top
    · simpa [Finsupp.weight_apply, Finsupp.sum_single_index] using hn
  · rw [MvPolynomial.coeff_X, if_neg he]
    exact zero_mem _
end FieldAlgebra

private theorem weight_eq_index_add_compl_slotDegree {p m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {Γ : ℕ}
    (hΓ : 2 * m + 2 ≤ Γ) (A : Finset κ) (I : WittMultiIndex fun _ : κ => m + 1) :
    Finsupp.weight (fun w : CoordIndex fun _ : κ => m + 1 =>
        (p : ℤ) ^ w.1.2 * ((Γ : ℤ) - 2 * w.1.2) + if w.1.1 ∈ A then 0 else (p : ℤ) ^ w.1.2) I =
      (index p m Γ I : ℤ) + ((∑ a ∈ Aᶜ, slotDegree p I a : ℕ) : ℤ) := by
  simp only [index, slotDegree, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul]
  push_cast
  rw [Finset.sum_comm (s := Aᶜ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : 2 * w.1.2 ≤ Γ := by have : w.1.2 < m + 1 := w.2; omega
  rw [Nat.cast_sub hw, ← Finset.mul_sum]
  rw [Finset.sum_ite_eq]
  by_cases ha : w.1.1 ∈ A
  · rw [if_pos ha, if_neg (by simpa using ha)]
    push_cast
    ring
  · rw [if_neg ha, if_pos (by simpa using ha)]
    push_cast
    ring

private theorem weight_eq_index_add_inr_slotDegree {p m : ℕ} {σ ν : Type} [Fintype ν] [DecidableEq σ]
    [DecidableEq ν] {Γ : ℕ} (hΓ : 2 * m + 2 ≤ Γ) (I' : WittMultiIndex fun _ : σ ⊕ ν => m + 1) :
    Finsupp.weight (fun w : CoordIndex fun _ : σ ⊕ ν => m + 1 => (p : ℤ) ^ w.1.2 *
        ((Sum.elim (fun _ => (Γ : ℤ)) (fun _ => (Γ : ℤ) + 1) : σ ⊕ ν → ℤ) w.1.1 - 2 * w.1.2)) I' =
      (index p m Γ I' : ℤ) + ((∑ i, slotDegree p I' (Sum.inr i) : ℕ) : ℤ) := by
  simp only [index, slotDegree, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul]
  push_cast
  rw [Finset.sum_comm (s := Finset.univ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : 2 * w.1.2 ≤ Γ := by have : w.1.2 < m + 1 := w.2; omega
  rw [Nat.cast_sub hw, ← Finset.mul_sum]
  obtain ⟨⟨l, j⟩, hj⟩ := w
  cases l with
  | inl s => simp
  | inr i =>
    simp only [Sum.elim_inr, Sum.inr.injEq, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    push_cast
    ring

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S]
  [Fintype σ] [Fintype ν] [Fintype κ] [DecidableEq κ]

theorem index_le [DecidableEq σ] [DecidableEq ν] (hSub : WittFiltrationCriterion) {Γ : ℕ} (hΓ : 2 * m + 2 ≤ Γ)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : CoordinateFamily p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (I' : WittMultiIndex fun _ : σ ⊕ ν => m + 1)
    (I : WittMultiIndex fun _ : κ => m + 1) (d : WittMultiIndex fun _ : ν × A => m + 1)
    (h : ((ev (CoordPolynomial S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (formalWittSubstitution ρ x v A)
      (monomial I' 1)).coeff I).coeff d ≠ 0) :
    index p m Γ I' + ∑ i, slotDegree p I' (Sum.inr i) ≤ index p m Γ I + ∑ a ∈ Aᶜ, slotDegree p I a +
      Finsupp.weight (fun q : CoordIndex fun _ : ν × A => m + 1 => p ^ q.1.2) d := by
  let Φ : ℤ → Submodule K (CoordPolynomial S fun _ : ν × A => m + 1) := coeffwiseFiltration p m (negativeWeightFiltration K S)
  have hΦ : IsMultiplicativeFiltration Φ := negative_weight_filtration_laws p m (ν × A)
  let ω : (CoordIndex fun _ : κ => m + 1) → ℤ := fun w =>
    (p : ℤ) ^ w.1.2 * ((Γ : ℤ) - 2 * w.1.2) + if w.1.1 ∈ A then 0 else (p : ℤ) ^ w.1.2
  let γ : σ ⊕ ν → ℤ := Sum.elim (fun _ => (Γ : ℤ)) fun _ => (Γ : ℤ) + 1
  have hC : ∀ s : WittVector p (CoordPolynomial S fun _ : ν × A => m + 1),
      HasWittFiltrationBound p m Φ ω 0 (WittVector.map (C : _ →+* AuxiliaryWittPolynomial2 m S ν κ A) s) := fun s =>
    HasWittFiltrationBound.map_C2 s fun j _ => mem_negative_weight_of_nonneg (by
      have : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
      linarith) _
  have hS : ∀ s : WittVector p S, HasWittFiltrationBound p m Φ ω 0
      (WittVector.map (algebraMap S (AuxiliaryWittPolynomial2 m S ν κ A)) s) := by
    intro s
    have e : WittVector.map (algebraMap S (AuxiliaryWittPolynomial2 m S ν κ A)) s =
        WittVector.map C (WittVector.map (algebraMap S (CoordPolynomial S fun _ : ν × A => m + 1)) s) := by
      ext n
      simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    rw [e]
    exact hC _
  have hK : ∀ s : WittVector p K, HasWittFiltrationBound p m Φ ω 0
      (WittVector.map (algebraMap K (AuxiliaryWittPolynomial2 m S ν κ A)) s) := by
    intro s
    have e : WittVector.map (algebraMap K (AuxiliaryWittPolynomial2 m S ν κ A)) s =
        WittVector.map C (WittVector.map (algebraMap K (CoordPolynomial S fun _ : ν × A => m + 1)) s) := by
      ext n
      simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    rw [e]
    exact hC _
  have hWittCondition : ∀ a ∈ A, HasWittFiltrationBound p m Φ ω Γ (wittVariables p (fun _ : κ => m + 1)
      (CoordPolynomial S fun _ : ν × A => m + 1) a) := by
    intro a ha
    refine HasWittFiltrationBound.wittVariables hΦ a fun j hj => ?_
    show _ ≤ (p : ℤ) ^ j * ((Γ : ℤ) - 2 * j) + if a ∈ A then 0 else (p : ℤ) ^ j
    rw [if_pos ha, add_zero]
  have hGroundOut : ∀ a ∉ A, HasWittFiltrationBound p m Φ ω (Γ + 1)
      (wittVariables p (fun _ : κ => m + 1) (CoordPolynomial S fun _ : ν × A => m + 1) a) := by
    intro a ha
    refine HasWittFiltrationBound.wittVariables hΦ a fun j hj => ?_
    show _ ≤ (p : ℤ) ^ j * ((Γ : ℤ) - 2 * j) + if a ∈ A then 0 else (p : ℤ) ^ j
    rw [if_neg ha]
    exact le_of_eq (by ring)
  have hGroundAll : ∀ a, HasWittFiltrationBound p m Φ ω Γ (wittVariables p (fun _ : κ => m + 1) (CoordPolynomial S fun _ : ν × A => m + 1) a) := by
    intro a
    by_cases ha : a ∈ A
    · exact hWittCondition a ha
    · exact HasWittFiltrationBound.mono hΦ (by omega) (hGroundOut a ha)
  have hGroundL : ∀ l, HasWittFiltrationBound p m Φ ω Γ (liftedLinearIncrement v A l) := by
    intro l
    refine HasWittFiltrationBound.sum2 hSub hΦ _ _ fun a _ => ?_
    exact HasWittFiltrationBound.mono hΦ (by omega) (HasWittFiltrationBound.mul hSub hΦ (hS (v l a)) (hGroundAll a))
  have hx : ∀ l, HasWittFiltrationBound p m Φ ω 0 (WittVector.map (algebraMap S (AuxiliaryWittPolynomial2 m S ν κ A)) (x l)) :=
      fun l => hS _
  have hGroundConst : ∀ q, HasWittFiltrationBound p m Φ ω 1 (WittVector.map (C : _ →+* AuxiliaryWittPolynomial2 m S ν κ A)
      (formalDirectionalDerivative (m := m) ρ x v A q)) := by
    intro q
    refine HasWittFiltrationBound.map_C2 _ fun j hj => ?_
    have hj' : j < m + 1 := by omega
    simp only [formalDirectionalDerivative, WittVector.coeff_mk, dif_pos hj']
    refine X_mem_negative_weight_filtration _ ?_
    show (0 : ℤ) ≤ _ + (p : ℤ) ^ j
    have : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
    nlinarith
  have hGroundSubst : ∀ l, HasWittFiltrationBound p m Φ ω (γ l) (formalWittSubstitution ρ x v A l) := by
    rintro (s | i)
    · exact hGroundL (.inl s)
    · have hT := (HasWittFiltrationBound.ev_add_taylor hSub hΦ (WittVector.map (algebraMap K (AuxiliaryWittPolynomial2 m S ν κ A)))
        (fun l => WittVector.map (algebraMap S (AuxiliaryWittPolynomial2 m S ν κ A)) (x l)) (liftedLinearIncrement v A) hK hx
        (Int.natCast_nonneg Γ) hGroundL (ρ i)).2
      show HasWittFiltrationBound p m Φ ω ((Γ : ℤ) + 1) (_ + _ + _)
      refine (HasWittFiltrationBound.add hSub hΦ (HasWittFiltrationBound.add hSub hΦ (HasWittFiltrationBound.mono hΦ (by omega) hT) ?_).1 ?_).1
      · refine HasWittFiltrationBound.sum2 hSub hΦ _ _ fun a ha => ?_
        have h0 : HasWittFiltrationBound p m Φ ω 0 (∑ l, eval₂ (WittVector.map (algebraMap K (AuxiliaryWittPolynomial2 m S ν κ A)))
            (fun l => WittVector.map (algebraMap S (AuxiliaryWittPolynomial2 m S ν κ A)) (x l)) (pderiv l (ρ i)) *
              WittVector.map (algebraMap S (AuxiliaryWittPolynomial2 m S ν κ A)) (v l a)) :=
          HasWittFiltrationBound.sum2 hSub hΦ _ _ fun l _ =>
            HasWittFiltrationBound.mono hΦ (by omega) (HasWittFiltrationBound.mul hSub hΦ (HasWittFiltrationBound.eval hSub hΦ _ _ hK hx _) (hS _))
        exact HasWittFiltrationBound.mono hΦ (by omega) (HasWittFiltrationBound.mul hSub hΦ h0 (hGroundOut a (Finset.mem_compl.1 ha)))
      · refine HasWittFiltrationBound.sum2 hSub hΦ _ _ fun a _ => ?_
        exact HasWittFiltrationBound.mono hΦ (by omega) (HasWittFiltrationBound.mul hSub hΦ (hGroundConst (i, a)) (hWittCondition a a.2))
  have hM := HasWittFiltrationBound.ev_monomial_coeff_mem hSub hΦ γ (formalWittSubstitution ρ x v A) hGroundSubst I' I
  have h0 := add_weight_nonneg_of_coeff_ne_zero hM h
  rw [weight_eq_index_add_compl_slotDegree hΓ A I, weight_eq_index_add_inr_slotDegree hΓ I'] at h0
  omega

end ArithmeticCore.FixedDegree2.WittGroundRelation

end
