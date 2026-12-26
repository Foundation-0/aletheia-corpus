/- Reading edition
Establishes weight bounds and relation space membership for Frobenius lifts, proves
compatibility with variable renaming, and assembles logarithmic house estimates for
algebraic integers.
-/

import P.Vojta.W.WittChartAndQuotientFoundations
import P.Arithmetic.W.WeightedWittRelationElimination
import P.CoordinateModels.M.MonomialPowerSubstitution
import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
import P.Arithmetic.L.LogHouseClosurePropertiesDuplicate
import P.Arithmetic.W.WittCompletenessAndInfinitePlaceBounds
import P.Arithmetic.H.HeightNormFormulaDuplicate

section

noncomputable section
namespace ArithmeticCore.V.QuotientAndDeterminantSizeBounds
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.WittPolynomialInputs

namespace Denominators2
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem mem_weight_at_most_of_le16 {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : WittCoordinatePolynomial K n ι} (h : A ∈ weightAtMost p _ K ω x)
    (hxy : x ≤ y) :
    A ∈ weightAtMost p _ K ω y := mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 h a ha).trans hxy

theorem prod_mem_weight_at_most_sum11 {ι α : Type} {ω : ι → ℝ} (s : Finset α) (A : α → WittCoordinatePolynomial K n ι) (d : α → ℝ)
    (h : ∀ i ∈ s, A i ∈ weightAtMost p _ K ω (d i)) : ∏ i ∈ s, A i ∈ weightAtMost p _ K ω (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pow_mem_weight_le (Submodule.zero_mem (weightAtMost p (fun _ : ι => n) K ω 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_weightAtMost (h a (Finset.mem_insert_self _ _))
        (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem prod_mem_weight_at_most_card_mul2 {ι : Type} {ω : ι → ℝ} {a : ℕ} {γ : ℝ} (A : Fin a → WittCoordinatePolynomial K n ι)
    (h : ∀ j, A j ∈ weightAtMost p _ K ω γ) : ∏ j, A j ∈ weightAtMost p _ K ω (a * γ) := by
  have := prod_mem_weight_at_most_sum11 Finset.univ A (fun _ => γ) fun j _ => h j
  rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this

theorem mul_mem_submodule_mul_weight_at_most6 {ι : Type} {M : Submodule K (WittCoordinatePolynomial K n ι)} {c c' : ℝ} {x y : WittCoordinatePolynomial K n ι}
    (hx : x ∈ M * weightAtMost p _ K 1 c) (hy : y ∈ weightAtMost p _ K 1 c') : x * y ∈ M * weightAtMost p _ K 1 (c + c') := by
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem m hm d hd =>
    rw [mul_assoc]
    exact Submodule.mul_mem_mul hm (mul_mem_weightAtMost hd hy)
  | add x _ z _ hx hz =>
    rw [add_mul]
    exact add_mem hx hz

theorem relation_space_mul_weight_at_most_mono {ι κ : Type} (r : CoordinateFamily p κ (WittCoordinatePolynomial K n ι)) {b k : ℕ} {c c' : ℝ} (hb : b ≤ k)
    (hc : c ≤ c') :
    relationSpace p K n b r * weightAtMost p _ K 1 c ≤ relationSpace p K n k r * weightAtMost p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h =>
      mem_weight_at_most_of_le16 h (by exact_mod_cast hb)))
    fun _ h => mem_weight_at_most_of_le16 h hc

def coordIndex4 {ι : Type} (l : ι) (j : ℕ) (h : j < n) : CoordIndex fun _ : ι => n := ⟨(l, j), h⟩

def coordVar (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : WittCoordinatePolynomial K n ι :=
  (wittVariables p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

def frobeniusConstantCoeff (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] :
    WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

theorem frobeniusConstantCoeff_apply {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    frobeniusConstantCoeff p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

theorem coord_var_mem_weight_at_most_one {ι : Type} (hn : 0 < n) (l : ι) : coordVar p K n l ∈ weightAtMost p _ K 1 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hu : (wittVariables p (fun _ : ι => n) K l).coeff 0 = (X (coordIndex4 l 0 hn) : WittCoordinatePolynomial K n ι) := dif_pos hn
  rw [coordVar, hu, X_pow_eq_monomial]
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), indexWeight, Finsupp.weight_apply,
      Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [coordWeight, coordIndex4, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp

omit [Fact p.Prime] in
theorem pull_inl_witt_variables_coeff {α β : Type} (a : α) (j : ℕ) :
    pull p K n (Sum.inl : α → α ⊕ β) ((wittVariables p (fun _ : α => n) K a).coeff j) =
      (wittVariables p (fun _ : α ⊕ β => n) K (.inl a)).coeff j := by
  by_cases h : j < n
  · have e : (wittVariables p (fun _ : α => n) K a).coeff j = X (coordIndex4 a j h) := dif_pos h
    rw [e, pull, ev, aeval_X]
    rfl
  · have e : (wittVariables p (fun _ : α => n) K a).coeff j = 0 := dif_neg h
    have e' : (wittVariables p (fun _ : α ⊕ β => n) K (.inl a)).coeff j = 0 := dif_neg h
    rw [e, e', map_zero]

theorem jet_relation_prod_sub_pow_mul_prod {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)}
    {a : ℕ} (P R : Fin a → WittCoordinatePolynomial K n (α ⊕ β)) (g : WittCoordinatePolynomial K n (α ⊕ β))
    (h : ∀ j, VanishesOnGraph p K n den num (P j - g * R j)) :
    VanishesOnGraph p K n den num (∏ j, P j - g ^ a * ∏ j, R j) := by
  intro S _ _ x h0 hrel
  have hj : ∀ j ∈ Finset.univ, ev K _ x (P j) = ev K _ x g * ev K _ x (R j) := fun j _ => by
    have := h j S x h0 hrel
    rwa [map_sub, map_mul, sub_eq_zero] at this
  rw [map_sub, map_mul, map_pow, map_prod, map_prod, Finset.prod_congr rfl hj,
      Finset.prod_mul_distrib, Fin.prod_const,
    sub_self]

theorem jet_relation_pow_sub_pow {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)}
    {Y Z : WittCoordinatePolynomial K n (α ⊕ β)} (a : ℕ) (h : VanishesOnGraph p K n den num (Y - Z)) :
    VanishesOnGraph p K n den num (Y ^ a - Z ^ a) := by
  intro S _ _ x h0 hrel
  have := h S x h0 hrel
  rw [map_sub, sub_eq_zero] at this
  rw [map_sub, map_pow, map_pow, this, sub_self]

theorem left_variable_frobenius_power_eq_pull {α β : Type} (u : α) :
    leftVariableFrobeniusPower p K n (β := β) u = pull p K n Sum.inl (coordVar p K n u) := by
  rw [coordVar, map_pow, pull_inl_witt_variables_coeff]
  rfl

theorem denominator_frobenius_power_eq_pull {α β : Type} (den : MvPolynomial α (WittVector p K)) :
    denominatorFrobeniusPower p K n (β := β) den =
      pull p K n Sum.inl ((evalWittPolynomial p K (wittVariables p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1)) := by
  rw [map_pow, denominatorFrobeniusPower]
  congr 1
  have hMapComp : (WittVector.map (pull p K n (Sum.inl : α → α ⊕ β)).toRingHom).comp
      (evalWittPolynomial p K (wittVariables p (fun _ : α => n) K)) = evalWittPolynomial p K fun a =>
          wittVariables p (fun _ : α ⊕ β => n) K (.inl a) := by
    rw [evalWittPolynomial, comp_eval₂Hom, evalWittPolynomial]
    congr 1
    · ext c j
      simp [WittVector.map_coeff]
    · funext a
      refine WittVector.ext fun j => ?_
      rw [WittVector.map_coeff]
      exact pull_inl_witt_variables_coeff a j
  rw [← hMapComp, RingHom.comp_apply, WittVector.map_coeff]
  rfl

variable [CharP K p]

theorem denominator_frobenius_power_weight_bound {α β : Type} (hn : 0 < n) {den : MvPolynomial α (WittVector p K)} {N : ℕ}
    (hden : den.totalDegree ≤ N) : denominatorFrobeniusPower p K n (β := β) den ∈ weightAtMost p
    (fun _ : α ⊕ β => n) K 1 N := by
  have key : denominatorFrobeniusPower p K n (β := β) den =
      ((frobeniusConstantCoeff p n (WittCoordinatePolynomial K n (α ⊕ β))).comp
          (evalWittPolynomial p K fun a => wittVariables p (fun _ : α ⊕ β => n) K (.inl a))) den := rfl
  rw [key, evalWittPolynomial, comp_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hc : ((frobeniusConstantCoeff p n (WittCoordinatePolynomial K n (α ⊕ β))).comp
      (WittVector.map (algebraMap K (WittCoordinatePolynomial K n (α ⊕ β))))) (den.coeff m) =
      algebraMap K (WittCoordinatePolynomial K n (α ⊕ β)) ((den.coeff m).coeff 0 ^ p ^ (n - 1)) := by
    rw [RingHom.comp_apply, frobeniusConstantCoeff_apply, WittVector.map_coeff, map_pow]
  rw [hc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (mem_weight_at_most_of_le16 (prod_mem_weight_at_most_sum11 _ _ (fun i => (m i : ℝ) * 1)
    fun i _ => pow_mem_weight_le (coord_var_mem_weight_at_most_one (K := K) hn (Sum.inl i : α ⊕ β)) _) ?_)
  have := (le_totalDegree hm).trans hden
  simp only [mul_one]
  exact_mod_cast this

end Denominators2

end ArithmeticCore.V.QuotientAndDeterminantSizeBounds

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.V.QuotientAndDeterminantSizeBounds.FrobeniusLiftRelations
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.WittPolynomialInputs ArithmeticCore.UniformSelection.IntegralCoefficientBound

section placeEmbedding
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

def zeroCoordIndex4 (m : ℕ) (l : ι) : CoordIndex fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

theorem witt_variable_coeff_zero (m : ℕ) (l : ι) :
    (wittVariables p (fun _ : ι => m + 1) K l).coeff 0 = X (zeroCoordIndex4 m l) := by
  simp only [wittVariables, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]
  rfl

theorem frobenius_lift_X3 (m : ℕ) (l : ι) :
    wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (X l) = X (zeroCoordIndex4 m l) ^ p ^ m := by
  rw [wittFrobeniusSubstitution, aeval_X, witt_variable_coeff_zero, Nat.add_sub_cancel]

theorem pow_mul_zeroth_coord_weight (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * coordWeight p (zeroCoordIndex4 m l)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [coordWeight, zeroCoordIndex4, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem witt_coeff_degree_bound (m : ℕ) {κ : Type} (r : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => m + 1))
    (k : ℕ) (i : κ)
    (hk : 1 ≤ k) : (r i).coeff 0 ^ p ^ m ∈ relationSpace p K (m + 1) k r := by
  have hd : indexWeight p (1 : κ → ℝ)
      (Finsupp.single (zeroCoordIndex4 m i) (p ^ m)) = 1 := by
    rw [indexWeight, Finsupp.weight_single, nsmul_eq_mul]
    exact pow_mul_zeroth_coord_weight m 1 i
  have hs : ∀ a ∈ (X (zeroCoordIndex4 m i) ^ p ^ m :
      CoordPolynomial K fun _ : κ => m + 1).support, a = Finsupp.single (zeroCoordIndex4 m i) (p ^ m) := by
    intro a ha
    rw [X_pow_eq_monomial] at ha
    exact Finset.mem_singleton.1 (support_monomial_subset ha)
  refine Submodule.mem_map.2 ⟨X (zeroCoordIndex4 m i) ^ p ^ m,
      Submodule.mem_inf.2 ⟨mem_weightAtLeast_iff.2 fun a ha => ?_, mem_weightAtMost_iff.2 fun a ha => ?_⟩, ?_⟩
  · rw [hs a ha, hd]
  · rw [hs a ha, hd]
    exact_mod_cast hk
  · change ev K (fun _ : κ => m + 1) r (X (zeroCoordIndex4 m i) ^ p ^ m) = (r i).coeff 0 ^ p ^ m
    rw [map_pow, ev, aeval_X]
    try rfl

theorem frobenius_lift_weight_bound (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ)
    (ht : 0 ≤ t₀)
    (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    wittFrobeniusSubstitution p (fun _ : ι => m + 1) K F ∈ weightAtMost p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine mem_weightAtMost_iff.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := PolynomialElimination.exists_up_of_mem_map_support
    (f := fun l => zeroCoordIndex4 m l) (e := fun _ => p ^ m)
    (fun l => frobenius_lift_X3 m l) hb
  have hw : indexWeight p τ (PolynomialElimination.up (fun l => zeroCoordIndex4 m l)
      (fun _ => p ^ m) a) = Finsupp.weight τ a :=
    PolynomialElimination.weight_up (fun l => pow_mul_zeroth_coord_weight m τ l) a
  have hle : ∑ l ∈ a.support, (a l : ℝ) ≤ F.totalDegree := by
    have := le_totalDegree ha
    rw [Finsupp.sum] at this
    exact_mod_cast this
  rw [hw, Finsupp.weight_apply, Finsupp.sum]
  calc ∑ l ∈ a.support, a l • τ l ≤ ∑ l ∈ a.support, (a l : ℝ) * t₀ :=
        Finset.sum_le_sum fun l hl => by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hτ l ((mem_vars l).2 ⟨a, ha, hl⟩)) (Nat.cast_nonneg _)
    _ = t₀ * ∑ l ∈ a.support, (a l : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ t₀ * F.totalDegree := mul_le_mul_of_nonneg_left hle ht
end placeEmbedding

section frobenius
variable {p : ℕ} [Fact p.Prime]

def iteratedFrobeniusCoeff (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) : WittVector p R →+* R :=
  (iterateFrobenius R p m).comp WittVector.constantCoeff

theorem iteratedFrobeniusCoeff_apply (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) (w : WittVector p R) :
    iteratedFrobeniusCoeff R m w = w.coeff 0 ^ p ^ m := rfl

variable {K : Type} [Field K] [CharP K p]

theorem frobeniusCoeff_eval_eq_frobeniusLift {ι γ : Type} (m : ℕ) (y : γ → ι) (P : MvPolynomial γ (WittVector p K)) :
    iteratedFrobeniusCoeff (CoordPolynomial K fun _ : ι => m + 1) m
        (eval₂ (WittVector.map C) (fun l => wittVariables p (fun _ : ι => m + 1) K (y l)) P) =
      wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (rename y (map (iteratedFrobeniusCoeff K m) P)) := by
  have h : (iteratedFrobeniusCoeff (CoordPolynomial K fun _ : ι => m + 1) m).comp
        (eval₂Hom (WittVector.map C) fun l => wittVariables p (fun _ : ι => m + 1) K (y l)) =
      (wittFrobeniusSubstitution p (fun _ : ι => m + 1) K).toRingHom.comp
          ((rename y).toRingHom.comp (map (iteratedFrobeniusCoeff K m))) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, iteratedFrobeniusCoeff_apply,
          WittVector.map_coeff, map_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, wittFrobeniusSubstitution, aeval_C,
            MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', iteratedFrobeniusCoeff_apply, map_X,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X, wittFrobeniusSubstitution, aeval_X, Nat.add_sub_cancel]
  exact RingHom.congr_fun h P

theorem lift_succ_eq {α β : Type} (m : ℕ) (den : MvPolynomial α (WittVector p K)) :
    denominatorFrobeniusPower p K (m + 1) (β := β) den = wittFrobeniusSubstitution p _ K (rename Sum.inl (map (iteratedFrobeniusCoeff K m) den)) := by
  rw [← frobeniusCoeff_eval_eq_frobeniusLift m Sum.inl den, iteratedFrobeniusCoeff_apply, denominatorFrobeniusPower, evalWittPolynomial, MvPolynomial.algebraMap_eq,
      Nat.add_sub_cancel,
    coe_eval₂Hom]

theorem left_variable_eq_lift_X {α β : Type} (n : ℕ) (a : α) : leftVariableFrobeniusPower p K n (β := β) a =
    wittFrobeniusSubstitution p _ K (X (.inl a)) := by
  rw [leftVariableFrobeniusPower, wittFrobeniusSubstitution, aeval_X]

theorem frobeniusLift_rel_mem_relationSpace {ι κ γ : Type} (m k : ℕ) (hk : 1 ≤ k)
    (Rel : κ → MvPolynomial γ (WittVector p K))
    (y : κ → γ → ι) (q : κ) :
    wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (rename (y q) (map (iteratedFrobeniusCoeff K m) (Rel q))) ∈
      relationSpace p K (m + 1) k
        (fun q => eval₂ (WittVector.map C) (fun l => wittVariables p (fun _ : ι => m + 1) K (y q l))
            (Rel q)) := by
  rw [← frobeniusCoeff_eval_eq_frobeniusLift, iteratedFrobeniusCoeff_apply]
  exact witt_coeff_degree_bound m _ k q hk

theorem total_degree_map_le8 {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial γ R) :
    (map f P).totalDegree ≤ P.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem frobenius_lift_X_mem_weight_at_most7 {ι : Type} (m : ℕ) (τ : ι → ℝ) (l : ι) (hl : 0 ≤ τ l) :
    wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (X l) ∈ weightAtMost p _ K τ (τ l) := by
  have h := frobenius_lift_weight_bound (p := p) (K := K) m (X l) τ (τ l) hl (fun l' hl' => by
    rw [vars_X, Finset.mem_singleton] at hl'
    rw [hl'])
  rwa [totalDegree_X, Nat.cast_one, mul_one] at h
end frobenius

section pull
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem pull_C {σ ι : Type} (n : ℕ) (e : σ → ι) (c : K) : pull p K n e (C c) = C c := by
  rw [← MvPolynomial.algebraMap_eq]
  exact (pull p K n e).commutes c

theorem map_pull_wittVariables {σ ι : Type} (n : ℕ) (e : σ → ι) (l : σ) :
    WittVector.map (pull p K n e).toRingHom (wittVariables p (fun _ : σ => n) K l) =
        wittVariables p (fun _ : ι => n) K (e l) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · have hX : (wittVariables p (fun _ : σ => n) K l).coeff j = X ⟨(l, j), h⟩ := by
      simp only [wittVariables, WittVector.coeff_mk, h, ↓reduceDIte]
    rw [hX, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, pull]
    exact ev_X _ _
  · simp only [wittVariables, WittVector.coeff_mk, h, ↓reduceDIte, map_zero]

theorem map_pull_eval_wittVariables {σ ι γ : Type} (n : ℕ) (e : σ → ι) (y : γ → σ)
    (P : MvPolynomial γ (WittVector p K)) :
    WittVector.map (pull p K n e).toRingHom
        (eval₂ (WittVector.map C) (fun l => wittVariables p (fun _ : σ => n) K (y l)) P) =
      eval₂ (WittVector.map C) (fun l => wittVariables p (fun _ : ι => n) K (e (y l))) P := by
  rw [eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun w => ?_
    ext j
    simp only [RingHom.coe_comp, Function.comp_apply, WittVector.map_coeff, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, pull_C]
  · funext l
    exact map_pull_wittVariables n e (y l)
end pull

section WittWeights
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem pow_sub_pow_mem_mul_weight_at_most4 {M : Submodule K (CoordPolynomial K dep)} {x y : CoordPolynomial K dep} {c : ℝ} (hc : 0 ≤ c)
    (hx : x ∈ weightAtMost p dep K 1 c)
    (hy : y ∈ weightAtMost p dep K 1 c) (hxy : x - y ∈ M) (E : ℕ) :
        x ^ E - y ^ E ∈ M * weightAtMost p dep K 1 (2 * E * c) := by
  rw [← (Commute.all x y).geom_sum₂_mul E, mul_comm (∑ i ∈ Finset.range E, x ^ i * y ^ (E - 1 - i))]
  refine Submodule.mul_mem_mul hxy (Submodule.sum_mem _ fun i hi => ?_)
  have hi' : i ≤ E := (Finset.mem_range.1 hi).le
  refine weight_at_most_mono9 ?_ (mul_mem_weightAtMost (pow_mem_weight_le hx i) (pow_mem_weight_le hy (E - 1 - i)))
  have h1 : (i : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi') hc
  have h2 : ((E - 1 - i : ℕ) : ℝ) * c ≤ E * c :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hc
  linarith

end WittWeights

end ArithmeticCore.V.QuotientAndDeterminantSizeBounds.FrobeniusLiftRelations

end

end

noncomputable section
namespace ArithmeticCore.V.QuotientAndDeterminantSizeBounds
open NumberField Module ArithmeticCore.HeightElimination ArithmeticCore.F StatementData

theorem height_le_log_house {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ht (x : F) ≤ logHouse x := by
  have h := height_norm_formula F x 1 one_ne_zero
  have hSpanTop : Ideal.span ({x, 1} : Set (𝓞 F)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one
  have hN : logNorm2 (1 : 𝓞 F) = 0 := by simp [logNorm2]
  rw [hSpanTop, Ideal.absNorm_top, hN] at h
  have h1 : ((1 : 𝓞 F) : F) = 1 := rfl
  rw [h1, div_one] at h
  simp only [Nat.cast_one, Real.log_one, add_zero, zero_add] at h
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w (x : F))) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * logHouse x := by
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold logHouse
    exact Real.log_le_log (by positivity) (max_le_max le_rfl (infinite_place_le_house4 w _))
  rw [← Finset.sum_mul, sum_place_mult_eq_finrank] at hle
  have : (finrank ℚ F : ℝ) * ht (x : F) ≤ finrank ℚ F * logHouse x := h ▸ hle
  exact le_of_mul_le_mul_left this hd

theorem logHeight_norm_eq {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (hx : x ≠ 0) :
    integerLogHeight (Algebra.norm ℤ x) = logNorm2 x := by
  unfold integerLogHeight logNorm2
  rw [max_eq_right (HeightLemmas3.one_le_abs_norm_of_ne_zero2 x hx)]

theorem period_height_bounds : HouseBoundsStatement := by
  intro F _ _
  refine ⟨one_le_lD, fun x y => ?_⟩
  obtain ⟨hmul, hOne, hneg, hnn, hTriangle, hnorm, -, hint⟩ := log_house_norm_properties F x y
  refine ⟨hmul, hOne, hneg, hnn, hTriangle, height_le_log_house x, ?_, ?_, ?_, fun n => (hint n).1⟩
  · by_cases hx : x = 0
    · subst hx
      have : (0 : ℝ) ≤ finrank ℚ F * logHouse (0 : 𝓞 F) := mul_nonneg (by positivity) hnn
      simpa [integerLogHeight] using this
    · rw [logHeight_norm_eq x hx]
      exact (hnorm hx).2
  · intro hx
    rw [logHeight_norm_eq x hx, sum_mult_log_place_eq_log_norm x hx]
  · intro L hL
    refine ⟨fun h w => ?_, log_house_le_of_infinite_place_le hL⟩
    have h1 : w (x : F) ≤ Real.exp (logHouse x) := by
      unfold logHouse
      rw [Real.exp_log (by positivity)]
      exact (infinite_place_le_house4 w _).trans (le_max_right _ _)
    exact h1.trans (Real.exp_le_exp.2 h)

end ArithmeticCore.V.QuotientAndDeterminantSizeBounds

end
