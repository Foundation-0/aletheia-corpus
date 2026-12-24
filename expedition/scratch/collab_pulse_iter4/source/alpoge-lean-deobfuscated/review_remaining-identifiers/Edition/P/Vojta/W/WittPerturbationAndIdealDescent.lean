/- Reading edition
Proves the weighted perturbation formula and descends ideal membership with nonvanishing
multipliers to derive generic relation lifting from regular system lifting.
-/

import P.Vojta.W.WeightedWittAuxiliaryPolynomialHypotheses
import P.Vojta.W.WittChartConstructionAndDescentCriteria
import P.Vojta.W.WeightedPerturbationsAndWittDerivatives
import P.Vojta.F.FrozenWittCoordinatesAndLocalIdeals

section

noncomputable section

namespace ArithmeticCore.V.FourPointHypotheses

open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial)

section Weight

variable {σ τ S : Type} [CommRing S] (wt : σ → ℕ)

private def weightAtLeast2 (n : ℕ) (P : MvPolynomial σ S) : Prop :=
  ∀ a ∈ P.support, n ≤ Finsupp.weight wt a

private lemma weight_at_least_zero3 (n : ℕ) : weightAtLeast2 wt n (0 : MvPolynomial σ S) := by
  simp [weightAtLeast2]

private lemma weight_at_least_add {n : ℕ} {P Q : MvPolynomial σ S} (hP : weightAtLeast2 wt n P)
    (hQ : weightAtLeast2 wt n Q) : weightAtLeast2 wt n (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.1 (support_add ha) with h | h
  exacts [hP a h, hQ a h]

private lemma weight_at_least_mono {n n' : ℕ} (h : n ≤ n') {P : MvPolynomial σ S}
    (hP : weightAtLeast2 wt n' P) : weightAtLeast2 wt n P :=
  fun a ha => h.trans (hP a ha)

private lemma weight_at_least_mul {n n' : ℕ} {P Q : MvPolynomial σ S} (hP : weightAtLeast2 wt n P)
    (hQ : weightAtLeast2 wt n' Q) : weightAtLeast2 wt (n + n') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul P Q ha)
  rw [map_add]
  exact Nat.add_le_add (hP b hb) (hQ c hc)

private lemma weight_at_least_sum {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ S) {n : ℕ}
    (h : ∀ i ∈ s, weightAtLeast2 wt n (f i)) : weightAtLeast2 wt n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weight_at_least_zero3 wt n
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact weight_at_least_add wt (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

private lemma weight_at_least_of_weighted_homogeneous {n : ℕ} {P : MvPolynomial σ S}
    (h : IsWeightedHomogeneous wt P n) : weightAtLeast2 wt n P :=
  fun _ ha => (h (mem_support_iff.1 ha)).ge

private lemma weighted_component_eq_zero_of_succ_le {n : ℕ} {P : MvPolynomial σ S} (h : weightAtLeast2 wt (n + 1) P) :
    weightedHomogeneousComponent wt n P = 0 := by
  classical
  ext d
  by_cases hd : Finsupp.weight wt d = n
  · have hP : P.coeff d = 0 := by
      by_contra hNonzero
      have := h d (mem_support_iff.2 hNonzero)
      omega
    simp [coeff_weightedHomogeneousComponent, hd, hP]
  · simp [coeff_weightedHomogeneousComponent, hd]

private def HasWeightedInitialForm2 (n : ℕ) (P Q : MvPolynomial σ S) : Prop :=
  IsWeightedHomogeneous wt Q n ∧ weightAtLeast2 wt (n + 1) (P - Q)

private lemma HasWeightedInitialForm2.weight_at_least2 {n : ℕ} {P Q : MvPolynomial σ S} (h : HasWeightedInitialForm2 wt n P Q) :
    weightAtLeast2 wt n P := by
  have := weight_at_least_add wt (weight_at_least_of_weighted_homogeneous wt h.1) (weight_at_least_mono wt n.le_succ h.2)
  simpa using this

private lemma HasWeightedInitialForm2.mul {n n' : ℕ} {P Q P' Q' : MvPolynomial σ S} (h : HasWeightedInitialForm2 wt n P Q)
    (h' : HasWeightedInitialForm2 wt n' P' Q') : HasWeightedInitialForm2 wt (n + n') (P * P') (Q * Q') := by
  refine ⟨h.1.mul h'.1, ?_⟩
  have e : P * P' - Q * Q' = (P - Q) * P' + Q * (P' - Q') := by ring
  rw [e]
  refine weight_at_least_add wt ?_ ?_
  · exact weight_at_least_mono wt (by omega) (weight_at_least_mul wt h.2 (h'.weight_at_least2 wt))
  · exact weight_at_least_mono wt (by omega) (weight_at_least_mul wt (weight_at_least_of_weighted_homogeneous wt h.1) h'.2)

private lemma HasWeightedInitialForm2.pow {n : ℕ} {P Q : MvPolynomial σ S} (h : HasWeightedInitialForm2 wt n P Q) (k : ℕ) :
    HasWeightedInitialForm2 wt (k * n) (P ^ k) (Q ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero, zero_mul]
    exact ⟨isWeightedHomogeneous_one S wt, by rw [sub_self]; exact weight_at_least_zero3 wt _⟩
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact ih.mul wt h

variable (coordWeight5 : τ → ℕ)

private lemma initial_form_map_monomial (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, HasWeightedInitialForm2 coordWeight5 (wt v) (f (X v)) (g (X v))) (a : σ →₀ ℕ) (c : S) :
    HasWeightedInitialForm2 coordWeight5 (Finsupp.weight wt a) (f (monomial a c)) (g (monomial a c)) := by
  induction a using Finsupp.induction with
  | zero =>
    simp only [map_zero, monomial_zero', algHom_C, algebraMap_eq]
    exact ⟨isWeightedHomogeneous_C coordWeight5 c, by rw [sub_self]; exact weight_at_least_zero3 coordWeight5 _⟩
  | single_add v k a _ _ ih =>
    rw [monomial_single_add, map_mul, map_mul, map_pow, map_pow, map_add, Finsupp.weight_single,
      smul_eq_mul]
    exact ((hX v).pow coordWeight5 k).mul coordWeight5 ih

private lemma weight_and_component_map_monomial (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, HasWeightedInitialForm2 coordWeight5 (wt v) (f (X v)) (g (X v))) {n : ℕ} (a : σ →₀ ℕ) (c : S)
    (ha : n ≤ Finsupp.weight wt a) :
    weightAtLeast2 coordWeight5 n (f (monomial a c)) ∧ weightedHomogeneousComponent coordWeight5 n (f (monomial a c)) =
      g (weightedHomogeneousComponent wt n (monomial a c)) := by
  classical
  have hc := initial_form_map_monomial wt coordWeight5 f g hX a c
  refine ⟨weight_at_least_mono coordWeight5 ha (hc.weight_at_least2 coordWeight5), ?_⟩
  rcases ha.eq_or_lt with h | h
  · rw [weightedHomogeneousComponent_eq_self (isWeightedHomogeneous_monomial wt a c h.symm)]
    rw [← h] at hc
    have e : f (monomial a c) = g (monomial a c) + (f (monomial a c) - g (monomial a c)) := by
      ring
    rw [e, map_add, weightedHomogeneousComponent_eq_self hc.1, weighted_component_eq_zero_of_succ_le coordWeight5 hc.2,
      add_zero]
  · rw [weightedHomogeneousComponent_of_mem
      ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_monomial wt a c rfl)),
]
    simp only [h.ne, ↓reduceIte, map_zero]
    exact weighted_component_eq_zero_of_succ_le coordWeight5 (weight_at_least_mono coordWeight5 h (hc.weight_at_least2 coordWeight5))

private lemma weight_and_component_map_of_initial_forms (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, HasWeightedInitialForm2 coordWeight5 (wt v) (f (X v)) (g (X v))) {n : ℕ} {P : MvPolynomial σ S}
    (hP : weightAtLeast2 wt n P) :
    weightAtLeast2 coordWeight5 n (f P) ∧
      weightedHomogeneousComponent coordWeight5 n (f P) = g (weightedHomogeneousComponent wt n P) := by
  classical
  rw [P.as_sum]
  simp only [map_sum]
  exact ⟨weight_at_least_sum coordWeight5 _ _ fun a ha => (weight_and_component_map_monomial wt coordWeight5 f g hX a _ (hP a ha)).1,
    Finset.sum_congr rfl fun a ha => (weight_and_component_map_monomial wt coordWeight5 f g hX a _ (hP a ha)).2⟩

end Weight

private lemma coeff_add_congr_right {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (n : ℕ)
    (A B B' : WittVector p R) (h : ∀ i < n, B.coeff i = B'.coeff i) (j : ℕ) (hj : j < n) :
    (A + B).coeff j = (A + B').coeff j := by
  have hB : WittVector.truncate n B = WittVector.truncate n B' := by
    ext i
    simp only [WittVector.coeff_truncate]
    exact h i i.2
  have e : WittVector.truncate n (A + B) = WittVector.truncate n (A + B') := by
    rw [map_add, map_add, hB]
  have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) e
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this

private lemma coeff_map_add_witt_variables {p : ℕ} [Fact p.Prime] {m : ℕ} {S ι κ : Type} [CommRing S]
    (x : CoordinateFamily p ι S) (x' : CoordinateFamily p ι (CoordPolynomial S fun _ : κ => m + 1))
    (φ : CoordPolynomial S (fun _ : ι => m + 1) →+* CoordPolynomial S fun _ : κ => m + 1) (hC : ∀ s, φ (C s) = C s)
    (hPhiX4 : ∀ v : CoordIndex (fun _ : ι => m + 1),
      φ (X v) = (x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2)
    (l : ι) (j : ℕ) (hj : j < m + 1) :
    (WittVector.map φ (WittVector.map C (x l) + wittVariables p (fun _ : ι => m + 1) S l)).coeff j =
      (x' l).coeff j := by
  have hA : WittVector.map φ (WittVector.map C (x l)) = WittVector.map C (x l) :=
    WittVector.ext fun n => by simp [WittVector.map_coeff, hC]
  have e : x' l = WittVector.map C (x l) + (x' l - WittVector.map C (x l)) := by ring
  rw [map_add, hA, e]
  refine coeff_add_congr_right (m + 1) _ _ _ (fun i hi => ?_) j hj
  simp only [WittVector.map_coeff, wittVariables, WittVector.coeff_mk, hi, ↓reduceDIte]
  exact hPhiX4 ⟨(l, i), hi⟩

theorem perturbation_initial_form_formula : LeadingComponentPullback := by
  intro p _ m K S ι κ _ _ _ _ Q x J x' w hQ hShift
  let φ : CoordPolynomial S (fun _ : ι => m + 1) →ₐ[S] CoordPolynomial S fun _ : κ => m + 1 :=
    aeval fun v => (x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2
  have hEvShift : ev K _ x' Q = φ (shift p m x Q) := by
    have h1 : φ (shift p m x Q) = (φ.restrictScalars K) (shift p m x Q) := rfl
    rw [h1, shift, ev_map_eq]
    unfold ev
    congr 2
    funext v
    exact (coeff_map_add_witt_variables x x' φ (fun s => by simp [φ]) (fun v => by simp [φ]) v.1.1 v.1.2
      v.2).symm
  have hX : ∀ v : CoordIndex (fun _ : ι => m + 1),
      HasWeightedInitialForm2 (fun v : CoordIndex (fun _ : κ => m + 1) => wittLevelWeight p m v.1.2) (wittLevelWeight p m v.1.2)
        (φ (X v)) (ratio_scalar_descends p m J (X v)) := by
    intro v
    refine ⟨?_, ?_⟩
    · simp only [ratio_scalar_descends, aeval_X]
      exact IsWeightedHomogeneous.sum _ _ _ fun k _ =>
        (isWeightedHomogeneous_X S (fun v : CoordIndex (fun _ : κ => m + 1) => wittLevelWeight p m v.1.2)
          _).C_mul _
    · change RationalPairAbove p m (wittLevelWeight p m v.1.2 + 1) (φ (X v) - ratio_scalar_descends p m J (X v))
      simpa [φ, aeval_X] using hShift v
  rw [hEvShift]
  exact weight_and_component_map_of_initial_forms (fun v : CoordIndex (fun _ : ι => m + 1) =>
      wittLevelWeight p m v.1.2) _ φ (ratio_scalar_descends p m J)
    hX hQ

end ArithmeticCore.V.FourPointHypotheses

end

end

section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials

section PolynomialMaps
variable {F Ω V : Type}

private def mapCoeffLinear [CommRing F] [CommRing Ω] [Algebra F Ω] (l : Ω →ₗ[F] F) :
    MvPolynomial V Ω →+ MvPolynomial V F where
  toFun := AddMonoidAlgebra.map l.toAddMonoidHom
  map_zero' := AddMonoidAlgebra.map_zero _
  map_add' := AddMonoidAlgebra.map_add _

private theorem coeff_map_coeff_linear [CommRing F] [CommRing Ω] [Algebra F Ω] (l : Ω →ₗ[F] F)
    (q : MvPolynomial V Ω) (n : V →₀ ℕ) : (mapCoeffLinear l q).coeff n = l (q.coeff n) :=
  rfl

private theorem map_coeff_linear_mul_map [CommRing F] [CommRing Ω] [Algebra F Ω] (l : Ω →ₗ[F] F)
    (c : MvPolynomial V Ω) (g : MvPolynomial V F) :
    mapCoeffLinear l (c * map (algebraMap F Ω) g) = mapCoeffLinear l c * g := by
  classical
  ext n
  rw [coeff_map_coeff_linear, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [coeff_map, coeff_map_coeff_linear, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul,
    mul_comm]

open Classical in
private theorem eq_sum_basis_mul_coord_polynomials [Field F] [Field Ω] [Algebra F Ω] (q : MvPolynomial V Ω) :
    let b := Module.Basis.ofVectorSpace F Ω
    q = ∑ k ∈ q.support.biUnion fun n => (b.repr (q.coeff n)).support,
      C (b k) * map (algebraMap F Ω) (mapCoeffLinear (b.coord k) q) := by
  intro b
  ext n
  rw [coeff_sum]
  simp only [coeff_C_mul, coeff_map, coeff_map_coeff_linear, Module.Basis.coord_apply]
  have hsub : (b.repr (q.coeff n)).support ⊆
      q.support.biUnion fun n => (b.repr (q.coeff n)).support := by
    by_cases hn : n ∈ q.support
    · exact Finset.subset_biUnion_of_mem (fun n => (b.repr (q.coeff n)).support) hn
    · rw [notMem_support_iff.mp hn, map_zero, Finsupp.support_zero]
      exact Finset.empty_subset _
  conv_lhs => rw [← b.linearCombination_repr (q.coeff n), Finsupp.linearCombination_apply]
  rw [Finsupp.sum_of_support_subset _ hsub (fun i a => a • b i) fun i _ => zero_smul F (b i)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.smul_def, mul_comm]

open Classical in
private theorem descend_span_multiplier_of_field_extension [Field F] [Field Ω] [Algebra F Ω]
    (S : Set (MvPolynomial V F)) (f₀ : MvPolynomial V F) (s : MvPolynomial V Ω) (a : V → Ω)
    (hs : eval a s ≠ 0)
    (hmem : s * map (algebraMap F Ω) f₀ ∈ Ideal.span (map (algebraMap F Ω) '' S)) :
    ∃ q : MvPolynomial V F, eval a (map (algebraMap F Ω) q) ≠ 0 ∧ q * f₀ ∈ Ideal.span S := by
  set b := Module.Basis.ofVectorSpace F Ω
  have hk : ∃ k, eval a (map (algebraMap F Ω) (mapCoeffLinear (b.coord k) s)) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply hs
    rw [eq_sum_basis_mul_coord_polynomials (F := F) s, map_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [map_mul, h k, mul_zero]
  obtain ⟨k, hk⟩ := hk
  refine ⟨mapCoeffLinear (b.coord k) s, hk, ?_⟩
  rw [← Ideal.submodule_span_eq] at hmem
  obtain ⟨t, ht, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun _).1 hmem
  rw [← map_coeff_linear_mul_map, ← hc, map_sum]
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [smul_eq_mul, map_coeff_linear_mul_map]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (ht i.2))

end PolynomialMaps

section FractionField
variable {R F Ω V : Type} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
  [Field Ω] [Algebra F Ω]

omit [IsDomain R] [IsFractionRing R F] in
private theorem exists_map_eq_C_mul_of_integral_coeffs (b : R) (q : MvPolynomial V F)
    (hq : ∀ y ∈ q.coeffs, IsLocalization.IsInteger R (b • y)) :
    ∃ q' : MvPolynomial V R, map (algebraMap R F) q' = C (algebraMap R F b) * q := by
  have hr : C (algebraMap R F b) * q ∈ Set.range (map (algebraMap R F)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro y hy
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.mp hy
    rw [mem_support_iff, coeff_C_mul] at hn
    rw [coeff_C_mul]
    have hCoeffMem : q.coeff n ∈ q.coeffs :=
      coeff_mem_coeffs n (right_ne_zero_of_mul hn)
    obtain ⟨r, hr⟩ := hq _ hCoeffMem
    exact ⟨r, by rw [hr, Algebra.smul_def]⟩
  exact hr

open Classical in
private theorem descend_span_multiplier_of_localization (S : Set (MvPolynomial V R)) (f₀ : MvPolynomial V R)
    (q : MvPolynomial V F) (a : V → Ω) (hq : eval a (map (algebraMap F Ω) q) ≠ 0)
    (hmem : q * map (algebraMap R F) f₀ ∈ Ideal.span (map (algebraMap R F) '' S)) :
    ∃ t : MvPolynomial V R, eval a (map ((algebraMap F Ω).comp (algebraMap R F)) t) ≠ 0 ∧
      t * f₀ ∈ Ideal.span S := by
  rw [← Ideal.submodule_span_eq] at hmem
  obtain ⟨u, hu, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun _).1 hmem
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R)
    ((insert q (Finset.univ.image c)).biUnion fun y => y.coeffs)
  have hint : ∀ y ∈ insert q (Finset.univ.image c), ∃ y' : MvPolynomial V R,
      map (algebraMap R F) y' = C (algebraMap R F b) * y := fun y hy =>
    exists_map_eq_C_mul_of_integral_coeffs (b : R) y fun z hz => hb z (Finset.mem_biUnion.mpr ⟨y, hy, hz⟩)
  obtain ⟨t, ht⟩ := hint q (Finset.mem_insert_self _ _)
  choose c' hc' using fun i => hint (c i)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ i)))
  have hMapBNeZero : algebraMap R F b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr (nonZeroDivisors.coe_ne_zero b)
  refine ⟨t, ?_, ?_⟩
  · rw [← map_map, ht, map_mul, map_C, map_mul, eval_C]
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap F Ω).injective).mpr hMapBNeZero) hq
  · have heq : t * f₀ = ∑ i, c' i * (i : MvPolynomial V R) := by
      apply map_injective _ (IsFractionRing.injective R F)
      rw [map_mul, ht, map_sum, mul_assoc, ← hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, hc' i, smul_eq_mul, mul_assoc]
    rw [heq]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (hu i.2))

end FractionField

open Classical in
private theorem descend_span_multiplier_of_injective {R Ω V : Type} [CommRing R] [IsDomain R] [Field Ω]
    (e : R →+* Ω) (he : Function.Injective e) (S : Set (MvPolynomial V R)) (f₀ : MvPolynomial V R)
    (s : MvPolynomial V Ω) (a : V → Ω) (hs : eval a s ≠ 0)
    (hmem : s * map e f₀ ∈ Ideal.span (map e '' S)) :
    ∃ t : MvPolynomial V R, eval a (map e t) ≠ 0 ∧ t * f₀ ∈ Ideal.span S := by
  let _ : Algebra (FractionRing R) Ω := (IsFractionRing.lift he).toAlgebra
  have hcomp : (algebraMap (FractionRing R) Ω).comp (algebraMap R (FractionRing R)) = e :=
    RingHom.ext fun r => IsFractionRing.lift_algebraMap he r
  have hMapFactor : ∀ q : MvPolynomial V R, map e q =
      map (algebraMap (FractionRing R) Ω) (map (algebraMap R (FractionRing R)) q) := fun q => by
    rw [map_map, hcomp]
  have hMapEq34 : ⇑(map e : MvPolynomial V R →+* MvPolynomial V Ω) = fun q =>
      map (algebraMap (FractionRing R) Ω) (map (algebraMap R (FractionRing R)) q) := funext hMapFactor
  rw [hMapFactor, hMapEq34] at hmem
  obtain ⟨q, hq, hqProp⟩ := descend_span_multiplier_of_field_extension
    (map (algebraMap R (FractionRing R)) '' S) _ s a hs (by simpa only [Set.image_image] using hmem)
  obtain ⟨t, ht, hEval11⟩ := descend_span_multiplier_of_localization S f₀ q a hq hqProp
  exact ⟨t, by rwa [hcomp] at ht, hEval11⟩

section Variables
variable {m : ℕ} {K ι : Type} [Field K] (T : Finset ι)

private def restrictWittCoordIdx (v : CoordIndex fun _ : ι => m + 1) (h : v.1.1 ∈ T) : CoordIndex fun _ : T => m + 1 :=
  ⟨(⟨v.1.1, h⟩, v.1.2), v.2⟩

private def includeWittCoordIdx (w : CoordIndex fun _ : T => m + 1) : CoordIndex fun _ : ι => m + 1 :=
  ⟨(w.1.1.1, w.1.2), w.2⟩

private def splitWittCoeffs [DecidableEq ι] :
    MvPolynomial (CoordIndex fun _ : ι => m + 1) K →ₐ[K]
      MvPolynomial (CoordIndex fun _ : ι => m + 1) (MvPolynomial (CoordIndex fun _ : T => m + 1) K) :=
  aeval fun v => if h : v.1.1 ∈ T then C (X (restrictWittCoordIdx T v h)) else X v

private def flattenWittCoeffs :
    MvPolynomial (CoordIndex fun _ : ι => m + 1) (MvPolynomial (CoordIndex fun _ : T => m + 1) K) →+*
      MvPolynomial (CoordIndex fun _ : ι => m + 1) K :=
  eval₂Hom (rename (includeWittCoordIdx T)).toRingHom X

private theorem flatten_split_witt_coeffs [DecidableEq ι] (q : MvPolynomial (CoordIndex fun _ : ι => m + 1) K) :
    flattenWittCoeffs T (splitWittCoeffs T q) = q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [splitWittCoeffs, flattenWittCoeffs, MvPolynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, hp]
    congr 1
    by_cases h : v.1.1 ∈ T
    · simp only [splitWittCoeffs, flattenWittCoeffs, aeval_X, h, dite_true, coe_eval₂Hom, eval₂_C]
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]
      rfl
    · simp [splitWittCoeffs, flattenWittCoeffs, h]

end Variables

private theorem ev_X_eq_witt_coeff {p : ℕ} {ι : Type} (K : Type) [Field K] (d : ι → ℕ) {S : Type} [CommRing S]
    [Algebra K S] (z : CoordinateFamily p ι S) (v : CoordIndex d) : ev K d z (X v) = (z v.1.1).coeff v.1.2 :=
  aeval_X _ _

private theorem partial_specialization_eq_map_split_coeffs {p : ℕ} {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω]
    [Algebra K Ω] [DecidableEq ι] (T : Finset ι) (x : CoordinateFamily p ι Ω)
    (q : MvPolynomial (CoordIndex fun _ : ι => m + 1) K) :
    partialSpecialization T x q =
      map (ev K (fun _ : T => m + 1) fun l => x l).toRingHom (splitWittCoeffs T q) := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [partialSpecialization, splitWittCoeffs, MvPolynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    by_cases h : v.1.1 ∈ T
    · simp only [partialSpecialization, wittCoord, aeval_X, h, ↓reduceIte, AlgHom.toRingHom_eq_coe,
        splitWittCoeffs, restrictWittCoordIdx, ↓reduceDIte, map_C, RingHom.coe_coe, C_inj]
      exact (ev_X_eq_witt_coeff K (fun _ : T => m + 1) (fun l => x l) ⟨(⟨v.1.1, h⟩, v.1.2), v.2⟩).symm
    · simp [partialSpecialization, splitWittCoeffs, h]

private theorem ev_flatten_witt_coeffs {p : ℕ} {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    (T : Finset ι) (x : CoordinateFamily p ι Ω)
    (u : MvPolynomial (CoordIndex fun _ : ι => m + 1) (MvPolynomial (CoordIndex fun _ : T => m + 1) K)) :
    ev K (fun _ : ι => m + 1) x (flattenWittCoeffs T u) =
      eval (wittCoord x) (map (ev K (fun _ : T => m + 1) fun l => x l).toRingHom u) := by
  induction u using MvPolynomial.induction_on with
  | C r =>
    have hr : (ev K (fun _ : ι => m + 1) x).comp (rename (includeWittCoordIdx T)) =
        ev K (fun _ : T => m + 1) fun l => x l := by
      apply MvPolynomial.algHom_ext
      intro w
      simp only [AlgHom.comp_apply, rename_X, ev_X_eq_witt_coeff]
      rfl
    simp only [flattenWittCoeffs, coe_eval₂Hom, eval₂_C, map_C, eval_C]
    exact DFunLike.congr_fun hr r
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    simp [flattenWittCoeffs, ev, wittCoord]

theorem witt_lift_statement_holds : WittLiftStatement := by
  intro p _ m K Ω ι _ _ _ _ T x hInj G f s hs hmem
  obtain ⟨t, ht, hEval11⟩ := descend_span_multiplier_of_injective
    (ev K (fun _ : T => m + 1) fun l => x l).toRingHom hInj (splitWittCoeffs T '' G) (splitWittCoeffs T f) s
    (wittCoord x) hs (by
      have hMapEq34 : ⇑(partialSpecialization T x) = fun q =>
          map (ev K (fun _ : T => m + 1) fun l => x l).toRingHom (splitWittCoeffs T q) :=
        funext (partial_specialization_eq_map_split_coeffs T x)
      rw [hMapEq34] at hmem
      simpa only [Set.image_image] using hmem)
  refine ⟨flattenWittCoeffs T t, ?_, ?_⟩
  · rw [ev_flatten_witt_coeffs]
    exact ht
  · have h := Ideal.mem_map_of_mem (flattenWittCoeffs T) hEval11
    rw [Ideal.map_span, Set.image_image] at h
    simp only [flatten_split_witt_coeffs, Set.image_id'] at h
    rwa [map_mul, flatten_split_witt_coeffs] at h

end ArithmeticCore.V.FourPointHypotheses

end

end

section

namespace ArithmeticCore.V.FourPointHypotheses

theorem generic_lifting_from_regular : GenericApproximationFromWittApproximation :=
  generic_lifting_reduction_holds witt_family_coordinate_statement_holds witt_lift_statement_holds

end ArithmeticCore.V.FourPointHypotheses

end
