/- Reading edition
Uses vanishing of powers with zero initial Witt coefficient to establish the truncated
inverse identity and derives weight bounds for inverse numerators, denominators and
relations.
-/

import P.Arithmetic.W.WittPullbacksAndClearedTaylorOperators
import Q.AdditionalResults.S.ShiftedTeichmullerExpansions
import Q.AdditionalResults.T.TeichmullerScalingAndFilteredWitt

section

noncomputable section
namespace ArithmeticCore.UniformSelection.IsSplitGadget
open WittAuxiliary ArithmeticCore.UniformSelection.Core

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem sub_coeff_eq_of_vanishing {n : ℕ} (a x : WittVector p S) (hx : WittVanishing.Z n x) {j : ℕ}
    (hj : j < n) :
    (a - x).coeff j = a.coeff j := by
  have ht : WittVector.truncate n (a - x) = WittVector.truncate n a := by
    have h0 : WittVector.truncate n x = 0 := by
      ext i
      rw [WittVector.coeff_truncate, hx i i.2, TruncatedWittVector.coeff_zero]
    rw [map_sub, h0, sub_zero]
  have := congrArg (fun t => TruncatedWittVector.coeff ⟨j, hj⟩ t) ht
  simpa only [WittVector.coeff_truncate] using this

theorem pow_vanishes_of_coeff_zero [CharP S p] {E : WittVector p S} (hE : E.coeff 0 = 0) (k : ℕ) :
    WittVanishing.Z k (E ^ k) := by
  induction k with
  | zero => exact fun j hj => absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
    rw [pow_succ]
    exact WittVanishing.Z.mul ih fun j hj => by rw [Nat.lt_one_iff.mp hj]; exact hE

private theorem mul_inverseNumerator (n : ℕ) (D : WittVector p S) :
    D * wittInverseNumerator n D = WittVector.teichmuller p (D.coeff 0) ^ n -
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ n := by
  have hinv : wittInverseNumerator n D = ∑ k ∈ Finset.range n,
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ k *
      WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) := by
    unfold wittInverseNumerator
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [neg_pow (D - WittVector.teichmuller p (D.coeff 0))]
    ring
  have h := geom_sum₂_mul (-(D - WittVector.teichmuller p (D.coeff 0)))
      (WittVector.teichmuller p (D.coeff 0)) n
  rw [hinv]
  generalize WittVector.teichmuller p (D.coeff 0) = T at h ⊢
  generalize ∑ k ∈ Finset.range n, (-(D - T)) ^ k * T ^ (n - 1 - k) = s at h ⊢
  generalize hE : D - T = E at h ⊢
  linear_combination (-1 : WittVector p S) * h + s * hE

end ArithmeticCore.UniformSelection.IsSplitGadget

open ArithmeticCore.UniformSelection.IsSplitGadget in
theorem ArithmeticCore.UniformSelection.IsSplitGadget.truncated_inverse_identity : ArithmeticCore.UniformSelection.IsSplitGadget.HasTruncatedInverseIdentity := by
  intro p _ S _ _ n D j hj
  rw [mul_inverseNumerator, neg_pow (D - WittVector.teichmuller p (D.coeff 0))]
  refine sub_coeff_eq_of_vanishing _ _ ?_ hj
  have hE : (D - WittVector.teichmuller p (D.coeff 0)).coeff 0 = 0 := by
    change WittVector.constantCoeff (D - WittVector.teichmuller p (D.coeff 0)) = 0
    rw [map_sub]
    change D.coeff 0 - (WittVector.teichmuller p (D.coeff 0)).coeff 0 = 0
    rw [WittVector.teichmuller_coeff_zero, sub_self]
  simpa using WittAuxiliary.WittVanishing.Z.mul (i := 0) (fun i hi => absurd hi (Nat.not_lt_zero i))
      (pow_vanishes_of_coeff_zero hE n)

end

end

section

noncomputable section
namespace ArithmeticCore.UniformSelection.IsSplitGadget
open AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.UniformSelection.WittPolynomialInputs ArithmeticCore.UniformSelection.Core

def inverseWeightFiltration (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (ω : ι → ℝ) (u : ℝ) :
    WittAuxiliary.Filtration2 (WittCoordinatePolynomial K n ι) where
  F x := (weightAtMost p _ K ω (x * u)).toAddSubgroup
  one := by
    show (1 : WittCoordinatePolynomial K n ι) ∈ weightAtMost p _ K ω (((0 : ℤ) : ℝ) * u)
    simpa using pow_mem_weight_le (Submodule.zero_mem (weightAtMost p (fun _ : ι => n) K ω 0)) 0
  mul := fun {x y a b} ha hb => by
    show a * b ∈ weightAtMost p _ K ω (((x + y : ℤ) : ℝ) * u)
    rw [Int.cast_add, add_mul]
    exact mul_mem_weightAtMost ha hb

theorem inverse_numerator_degree_bound2 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WittAuxiliary.Filtration2 S} {m : ℕ} (n : ℕ)
    {D : WittVector p S} (hD : WittAuxiliary.HasWittDegreeBound Φ 1 m D) : WittAuxiliary.HasWittDegreeBound Φ ((n : ℤ) - 1) m (wittInverseNumerator n D) := by
  have h0 : D.coeff 0 ∈ Φ.F 1 := by simpa using hD 0 (Nat.zero_le _)
  have ht : WittAuxiliary.HasWittDegreeBound Φ 1 m (WittVector.teichmuller p (D.coeff 0)) := WittAuxiliary.HasWittDegreeBound.teichmuller2 h0
  have hs : WittAuxiliary.HasWittDegreeBound Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]
    exact hD.add ht.neg2
  have hneg : WittAuxiliary.HasWittDegreeBound Φ 0 m (-1 : WittVector p S) := (WittAuxiliary.HasWittDegreeBound.one2 (Φ := Φ) (m := m)).neg2
  refine WittAuxiliary.HasWittDegreeBound.sum2 fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  exact (((hneg.pow i).mul (ht.pow (n - 1 - i))).mul (hs.pow i)).of_eq2 (by omega)

theorem inverse_numerator_weight_bounds : HasInverseNumeratorWeightBounds := by
  intro p _ K _ _ n ι ω γ D hD j hj
  have hn : 1 ≤ n := by omega
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have key : ∀ (x : ℤ) (i : ℕ), ((x * (p : ℤ) ^ i : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)) =
      x * γ * ((p : ℝ) ^ (i + 1) / (p : ℝ) ^ n) := by
    intro x i
    have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hpn, pow_succ, mul_div_mul_right _ _ hp.ne']
    push_cast
    ring
  have hRescaled : WittAuxiliary.HasWittDegreeBound (inverseWeightFiltration p K n ω (γ / (p : ℝ) ^ (n - 1))) 1 (n - 1) D := fun i hi => by
    show D.coeff i ∈ weightAtMost p _ K ω (((1 * (p : ℤ) ^ i : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)))
    rw [key 1 i, Int.cast_one, one_mul]
    exact hD i (by omega)
  have hI := inverse_numerator_degree_bound2 n hRescaled
  have hc : ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)) =
      ((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
    rw [key _ j, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  refine ⟨?_, ?_⟩
  · have h := hI j (by omega)
    change (wittInverseNumerator n D).coeff j ∈
      weightAtMost p _ K ω ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) * (γ / (p : ℝ) ^ (n - 1))) at h
    rwa [hc] at h
  · have h := hI.neg2 j (by omega)
    change (-wittInverseNumerator n D).coeff j ∈
      weightAtMost p _ K ω ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) * (γ / (p : ℝ) ^ (n - 1))) at h
    rwa [hc] at h

end ArithmeticCore.UniformSelection.IsSplitGadget

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.IsSplitGadget
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.WittPolynomialInputs ArithmeticCore.UniformSelection.Core

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ)

theorem weight_at_most_mono9 {ι : Type} (ω : ι → ℝ) {γ γ' : ℝ} (h : γ ≤ γ') :
    weightAtMost p (fun _ : ι => n) K ω γ ≤ weightAtMost p (fun _ : ι => n) K ω γ' := by
  intro P hP
  exact mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hP a ha).trans h

theorem constant_mem_weight_at_most_zero {ι : Type} {dep : ι → ℕ} (ω : ι → ℝ) (r : K) :
    (C r : CoordPolynomial K dep) ∈ weightAtMost p dep K ω 0 := by
  classical
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  rw [MvPolynomial.mem_support_iff, coeff_C] at ha
  have h0 : a = 0 := by
    by_contra h
    exact ha (if_neg (Ne.symm h))
  subst h0
  simp [indexWeight]

def scaledWeightFiltration2 {ι : Type} (τ : ι → ℝ) (u : ℝ) : WittAuxiliary.Filtration2 (WittCoordinatePolynomial K n ι) where
  F x := (weightAtMost p _ K τ (x * u)).toAddSubgroup
  one := by
    show (1 : WittCoordinatePolynomial K n ι) ∈ weightAtMost p _ K τ (((0 : ℤ) : ℝ) * u)
    rw [Int.cast_zero, zero_mul, ← C_1]
    exact constant_mem_weight_at_most_zero p K τ 1
  mul := fun {x y a b} ha hb => by
    show a * b ∈ weightAtMost p _ K τ (((x + y : ℤ) : ℝ) * u)
    rw [Int.cast_add, add_mul]
    exact mul_mem_weightAtMost ha hb

theorem scaled_weight_filtration_mono {ι : Type} (τ : ι → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    Monotone (scaledWeightFiltration2 p K n τ u).F := by
  intro x y hxy P hP
  exact weight_at_most_mono9 p K n τ (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hxy) hu) hP

theorem algebra_map_mem_scaled_weight_zero {ι : Type} (τ : ι → ℝ) (u : ℝ) (r : K) :
    algebraMap K (WittCoordinatePolynomial K n ι) r ∈ (scaledWeightFiltration2 p K n τ u).F 0 := by
  show algebraMap K (WittCoordinatePolynomial K n ι) r ∈ weightAtMost p _ K τ (((0 : ℤ) : ℝ) * u)
  rw [Int.cast_zero, zero_mul, MvPolynomial.algebraMap_eq]
  exact constant_mem_weight_at_most_zero p K τ r

theorem witt_variable_scaled_degree_bound {ι : Type} {τ : ι → ℝ} {t₀ : ℝ} (hτ : ∀ l, τ l ≤ t₀) (l : ι)
    {m : ℕ} (hm : m < n) :
    WittAuxiliary.HasWittDegreeBound (scaledWeightFiltration2 p K n τ (t₀ * p / (p : ℝ) ^ n)) 1 m (wittVariables p (fun _ : ι => n) K l) := by
  intro j hj
  have hjn : j < n := lt_of_le_of_lt hj hm
  show (wittVariables p (fun _ : ι => n) K l).coeff j ∈
    weightAtMost p _ K τ ((((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n))
  rw [show (wittVariables p (fun _ : ι => n) K l).coeff j =
      MvPolynomial.X (⟨(l, j), hjn⟩ : CoordIndex fun _ : ι => n) by simp [wittVariables, hjn]; rfl]
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  classical
  have hs : a ∈ ({Finsupp.single (⟨(l, j), hjn⟩ : CoordIndex fun _ : ι => n) 1} : Finset _) := by
    rw [← MvPolynomial.support_X (R := K)]
    exact ha
  have h0 : a = Finsupp.single (⟨(l, j), hjn⟩ : CoordIndex fun _ : ι => n) 1 := Finset.mem_singleton.1 hs
  subst h0
  show Finsupp.weight (fun v : CoordIndex fun _ : ι => n => τ v.1.1 * coordWeight p v)
    (Finsupp.single (⟨(l, j), hjn⟩ : CoordIndex fun _ : ι => n) 1) ≤ _
  refine (Finsupp.weight_single ..).trans_le ?_
  show (1 : ℕ) • (τ l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ≤ _
  have hp : (0 : ℝ) ≤ (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by positivity
  rw [one_smul]
  calc τ l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) ≤ t₀ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right (hτ l) hp
    _ = (((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n) := by
        push_cast
        ring

theorem eval_witt_polynomial_degree_bound {σ S : Type} [CommRing S] [Algebra K S] {Φ : WittAuxiliary.Filtration2 S}
    (hm : Monotone Φ.F) (hK : ∀ r : K, algebraMap K S r ∈ Φ.F 0) {m : ℕ}
    {x : σ → WittVector p S} {γ : ℤ}
    (hγ : 0 ≤ γ) (hx : ∀ i, WittAuxiliary.HasWittDegreeBound Φ γ m (x i)) {P : MvPolynomial σ (WittVector p K)} {e : ℕ}
    (hP : P.totalDegree ≤ e) :
    WittAuxiliary.HasWittDegreeBound Φ (e * γ) m (eval₂Hom (WittVector.map (algebraMap K S)) x P) := by
  rw [coe_eval₂Hom, eval₂_eq]
  refine WittAuxiliary.HasWittDegreeBound.sum2 fun a ha => ?_
  have hSumProp : ∀ s : Finset σ, WittAuxiliary.HasWittDegreeBound Φ (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, x i ^ a i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using WittAuxiliary.HasWittDegreeBound.one2
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hx i).pow (a i)).mul ih).of_eq2 (by push_cast; ring)
  refine ((WittAuxiliary.HasWittDegreeBound.constantLift hK (P.coeff a)).mul (hSumProp a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

end

theorem dependence_bound : RelationCoeffWeightBound := by
  intro p _ K _ _ n α β den num c τ t₀ hden hnum ht₀ hτ j hj
  have hu : 0 ≤ t₀ * p / (p : ℝ) ^ n := by positivity
  have hm := scaled_weight_filtration_mono p K n (ι := α ⊕ β) τ hu
  have hK := algebra_map_mem_scaled_weight_zero p K n (ι := α ⊕ β) τ (t₀ * p / (p : ℝ) ^ n)
  have huni : ∀ l, WittAuxiliary.HasWittDegreeBound (scaledWeightFiltration2 p K n τ (t₀ * p / (p : ℝ) ^ n)) 1 j
      (wittVariables p (fun _ : α ⊕ β => n) K l) :=
    fun l => witt_variable_scaled_degree_bound p K n (fun l => (hτ l).2) l hj
  have hD : WittAuxiliary.HasWittDegreeBound (scaledWeightFiltration2 p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) * 1) j
      (evaluatedDenominator p K n (β := β) den) :=
    eval_witt_polynomial_degree_bound p K hm hK zero_le_one (fun a => huni (.inl a)) hden
  have hW : ∀ l, WittAuxiliary.HasWittDegreeBound (scaledWeightFiltration2 p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) * 1) j
      (evalWittPolynomial p K (fun a => wittVariables p (fun _ : α ⊕ β => n) K (.inl a)) (num l)) :=
    fun l => eval_witt_polynomial_degree_bound p K hm hK zero_le_one (fun a => huni (.inl a)) (hnum l)
  refine ⟨?_, fun l => ?_⟩
  · have h : (evaluatedDenominator p K n (β := β) den).coeff j ∈
        weightAtMost p _ K τ ((((c : ℤ) * 1 * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n)) := hD j le_rfl
    have e : ((((c : ℤ) * 1 * (p : ℤ) ^ j : ℤ)) : ℝ) * (t₀ * p / (p : ℝ) ^ n) =
        t₀ * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
      push_cast
      ring
    rwa [e] at h
  · have hrel : WittAuxiliary.HasWittDegreeBound (scaledWeightFiltration2 p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) + 1) j
        (rel p K n den num l) := by
      show WittAuxiliary.HasWittDegreeBound _ _ j (evalWittPolynomial p K (fun a => wittVariables p (fun _ : α ⊕ β => n) K (.inl a)) den *
        wittVariables p (fun _ : α ⊕ β => n) K (.inr l) -
        evalWittPolynomial p K (fun a => wittVariables p (fun _ : α ⊕ β => n) K (.inl a)) (num l))
      rw [sub_eq_add_neg]
      exact WittAuxiliary.HasWittDegreeBound.add ((hD.mul (huni (.inr l))).of_eq2 (by ring)) ((hW l).neg2.mono hm (by omega))
    have h : (rel p K n den num l).coeff j ∈
        weightAtMost p _ K τ (((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n)) :=
                hrel j le_rfl
    have e : (((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ)) : ℝ) * (t₀ * p / (p : ℝ) ^ n) =
        t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
      push_cast
      ring
    rwa [e] at h

end ArithmeticCore.UniformSelection.IsSplitGadget

end

end
