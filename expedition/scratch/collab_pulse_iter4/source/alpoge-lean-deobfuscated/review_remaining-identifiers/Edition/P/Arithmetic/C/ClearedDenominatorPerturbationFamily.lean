/- Reading edition
Defines p-power weight filtrations on polynomial rings and a perturbed Witt family with
Teichmüller geometric-series components, then shows clearing denominators keeps evaluated
coefficients inside bounded-weight subspaces.
-/

import P.Arithmetic.W.WittDirectionalAndRescalingReductions
import P.Vojta.W.WittUnitRescalingByGeometricSeries

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.FourPointHypotheses.ScaledComponentRepresentation
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial)
open ArithmeticCore.UniformSelection.Core (WittCoeffAgreement2)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)

namespace ClearedDenominatorPerturbation

def wittWeight2 (p : ℕ) {ζ : Type} {dep : ζ → ℕ} (a : WittMultiIndex dep) : ℕ :=
  Finsupp.weight (fun v : CoordIndex dep => p ^ v.1.2) a

def wittWeightAtMost2 (p : ℕ) {ζ : Type} (dep : ζ → ℕ) (K : Type) [CommRing K] (γ : ℤ) :
    Set (CoordPolynomial K dep) :=
  {x | ∀ a ∈ x.support, (wittWeight2 p a : ℤ) ≤ γ}

lemma mul_mem_weight_bound {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [CommRing K] {γ δ : ℤ}
    {x y : CoordPolynomial K dep} (hx : x ∈ wittWeightAtMost2 p dep K γ) (hy : y ∈ wittWeightAtMost2 p dep K δ) :
    x * y ∈ wittWeightAtMost2 p dep K (γ + δ) := by
  classical
  intro a ha
  obtain ⟨a₁, h₁, a₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul x y ha)
  have e₁ := hx a₁ h₁
  have e₂ := hy a₂ h₂
  unfold wittWeight2 at e₁ e₂ ⊢
  rw [map_add, Nat.cast_add]
  omega

lemma witt_weight_at_most_mono {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [CommRing K] {γ δ : ℤ}
    {x : CoordPolynomial K dep} (hx : x ∈ wittWeightAtMost2 p dep K γ) (h : γ ≤ δ) : x ∈ wittWeightAtMost2 p dep K δ :=
  fun a ha => (hx a ha).trans h

lemma X_mem_weight_bound {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [Field K] (v : CoordIndex dep) :
    X v ∈ wittWeightAtMost2 p dep K (p ^ v.1.2 : ℕ) := by
  intro a ha
  rw [support_X, Finset.mem_singleton] at ha
  subst ha
  simp [wittWeight2, Finsupp.weight_apply, Finsupp.sum_single_index]

def weightFiltration (p m : ℕ) (ζ μ K : Type) [Field K] :
    WittAuxiliary.Filtration2 (CoordPolynomial (CoordPolynomial K fun _ : ζ => m + 1) fun _ : μ => m + 1) where
  F γ :=
    { carrier := {P | ∀ b, P.coeff b ∈ wittWeightAtMost2 p (fun _ : ζ => m + 1) K (γ + wittWeight2 p b)}
      add_mem' := fun {P Q} hP hQ b a ha => by
        classical
        rw [show (P + Q).coeff b = P.coeff b + Q.coeff b by simp] at ha
        rcases Finset.mem_union.mp (support_add ha) with h | h
        · exact hP b a h
        · exact hQ b a h
      zero_mem' := fun b a ha => by simp at ha
      neg_mem' := fun {P} hP b a ha => by
        rw [coeff_neg, support_neg] at ha
        exact hP b a ha }
  one := fun b a ha => by
    classical
    rw [coeff_one] at ha
    split_ifs at ha with h
    · subst h
      rw [support_one, Finset.mem_singleton] at ha
      subst ha
      simp [wittWeight2]
    · simp at ha
  mul := fun {x y P Q} hP hQ b a ha => by
    classical
    rw [coeff_mul] at ha
    obtain ⟨⟨b₁, b₂⟩, hb, ha'⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum ha)
    have h := mul_mem_weight_bound (hP b₁) (hQ b₂) a ha'
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hb
    have : wittWeight2 p b = wittWeight2 p b₁ + wittWeight2 p b₂ := by rw [← hb]; unfold wittWeight2; rw [map_add]
    rw [this, Nat.cast_add]
    linarith

lemma filtration_mono (p m : ℕ) (ζ μ K : Type) [Field K] : Monotone (weightFiltration p m ζ μ K).F :=
  fun _ _ h _ hP b => witt_weight_at_most_mono (hP b) (by linarith)

lemma C_mem_weight_filtration {p m : ℕ} {ζ μ K : Type} [Field K] {γ : ℤ}
    {c : CoordPolynomial K fun _ : ζ => m + 1} (hc : c ∈ wittWeightAtMost2 p _ K γ) :
    (C c : CoordPolynomial _ fun _ : μ => m + 1) ∈ (weightFiltration p m ζ μ K).F γ := by
  classical
  intro b a ha
  rw [coeff_C] at ha
  split_ifs at ha with h
  · subst h
    simpa [wittWeight2] using hc a ha
  · simp at ha

lemma X_mem_weight_filtration_neg {p m : ℕ} {ζ μ K : Type} [Field K] (v : CoordIndex fun _ : μ => m + 1) :
    (X v : CoordPolynomial (CoordPolynomial K fun _ : ζ => m + 1) fun _ : μ => m + 1) ∈
      (weightFiltration p m ζ μ K).F (-(p ^ v.1.2 : ℕ) : ℤ) := by
  classical
  intro b a ha
  rw [coeff_X] at ha
  split_ifs at ha with h
  · subst h
    rw [support_one, Finset.mem_singleton] at ha
    subst ha
    simp [wittWeight2, Finsupp.weight_apply, Finsupp.sum_single_index]
  · simp at ha

lemma witt_variable_degree_bound {p : ℕ} {m : ℕ} {ζ μ K : Type} [Field K] (k : μ) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p m ζ μ K) (-1) m (wittVariables p (fun _ : μ => m + 1) (CoordPolynomial K fun _ : ζ => m + 1) k) := by
  intro j hj
  simp only [wittVariables, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)]
  have := X_mem_weight_filtration_neg (p := p) (ζ := ζ) (K := K)
    (⟨(k, j), Nat.lt_succ_of_le hj⟩ : CoordIndex fun _ : μ => m + 1)
  simpa using this

lemma pow_mem_filtration_zero {S : Type} [CommRing S] (Φ : WittAuxiliary.Filtration2 S) {x : S} (hx : x ∈ Φ.F 0) (n : ℕ) :
    x ^ n ∈ Φ.F 0 := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih => rw [pow_succ]; simpa using Φ.mul ih hx

lemma prod_mem_filtration4 {S α : Type} [CommRing S] (Φ : WittAuxiliary.Filtration2 S) (s : Finset α) (f : α → S)
    (h : ∀ i ∈ s, f i ∈ Φ.F 0) : ∏ i ∈ s, f i ∈ Φ.F 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    simpa using Φ.mul (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma witt_variables_coeff_mem_weight_bound {p m : ℕ} {ζ K : Type} [Field K] (v : ζ) (j : ℕ) (hj : j ≤ m) :
    (wittVariables p (fun _ : ζ => m + 1) K v).coeff j ∈ wittWeightAtMost2 p (fun _ : ζ => m + 1) K (p ^ j : ℕ) := by
  have h := X_mem_weight_bound (p := p) (K := K) (dep := fun _ : ζ => m + 1)
    ⟨(v, j), Nat.lt_succ_of_le hj⟩
  simp only [wittVariables, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)]
  exact h

lemma indexWeight_mul_pow_eq_pPowWeight {p m : ℕ} [Fact p.Prime] {ζ : Type} (a : WittMultiIndex fun _ : ζ => m + 1) :
    indexWeight p 1 a * (p : ℝ) ^ m = wittWeight2 p a := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [indexWeight, wittWeight2, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [coordWeight, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring

lemma weight_eq_witt_weight_cast {p : ℕ} {ζ : Type} {dep : ζ → ℕ} (a : WittMultiIndex dep) :
    Finsupp.weight (fun v : CoordIndex dep => ((p ^ v.1.2 : ℕ) : ℤ)) a = (wittWeight2 p a : ℤ) := by
  simp only [wittWeight2, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, nsmul_eq_mul, smul_eq_mul,
    Nat.cast_mul]

def firstWittIdx (m : ℕ) {μ : Type} (o : μ) : CoordIndex fun _ : μ => m + 1 := ⟨(o, 0), Nat.succ_pos m⟩

def zerothVariable (m : ℕ) {μ S : Type} [CommRing S] (o : μ) : CoordPolynomial S fun _ : μ => m + 1 :=
  X (firstWittIdx m o)

lemma witt_variables_coeff_zero12 {p m : ℕ} {μ S : Type} [CommRing S] (o : μ) :
    (wittVariables p (fun _ : μ => m + 1) S o).coeff 0 = zerothVariable m o := by
  simp [wittVariables, WittVector.coeff_mk, zerothVariable, firstWittIdx]

def scaledGeometricSeries (m b : ℕ) {μ S : Type} [CommRing S] (t : S) (o : μ) :
    CoordPolynomial S fun _ : μ => m + 1 :=
  C t * ∑ i ∈ Finset.range (b + 1), (-zerothVariable m o) ^ i

def unitPerturbationFamily (p : ℕ) [Fact p.Prime] (m b δ : ℕ) {ι S : Type} [CommRing S]
    (u : WittVector p S) (u' : ι → WittVector p S) (t : ι → S) :
    CoordinateFamily p (Option ι ⊕ ι) (CoordPolynomial S fun _ : Option ι => m + 1) :=
  Sum.elim (fun o => o.elim
      (WittVector.map C u + (δ : WittVector p _) * wittVariables p (fun _ : Option ι => m + 1) S none)
      fun l => WittVector.map C (u' l) * (1 + wittVariables p (fun _ : Option ι => m + 1) S (some l)))
    fun l => WittVector.teichmuller p (scaledGeometricSeries m b (t l) (some l))

lemma natCast_eq_teichmuller_of_zero_or_one {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] {δ : ℕ}
    (hδ : δ = 0 ∨ δ = 1) : ((δ : ℕ) : WittVector p A) = WittVector.teichmuller p (δ : A) := by
  rcases hδ with rfl | rfl
  · simp
  · simp

lemma unitPerturbationFamily_map (p : ℕ) [Fact p.Prime] (m b δ : ℕ) {ι S S' : Type} [CommRing S]
    [CommRing S'] (f : S →+* S') (u : WittVector p S) (u' : ι → WittVector p S) (t : ι → S) :
    CoordinateFamily.map (MvPolynomial.map f) (unitPerturbationFamily p m b δ u u' t) =
      unitPerturbationFamily p m b δ (WittVector.map f u) (fun l => WittVector.map f (u' l)) (f ∘ t) := by
  have hC : ∀ a : WittVector p S, WittVector.map (MvPolynomial.map f)
      (WittVector.map (C : S →+* CoordPolynomial S fun _ : Option ι => m + 1) a) =
        WittVector.map C (WittVector.map f a) := fun a => by
    ext j; simp [WittVector.map_coeff]
  funext z
  rcases z with (_ | l) | l
  · simp only [CoordinateFamily.map, unitPerturbationFamily, Sum.elim_inl, Option.elim, map_add, map_mul, map_natCast, hC,
      map_ev_wittVariables]
  · simp only [CoordinateFamily.map, unitPerturbationFamily, Sum.elim_inl, Option.elim, map_add, map_mul, map_one, hC,
      map_ev_wittVariables]
  · simp only [CoordinateFamily.map, unitPerturbationFamily, Sum.elim_inr, WittVector.map_teichmuller, scaledGeometricSeries,
      zerothVariable, map_mul, map_C, map_sum, map_pow, map_neg, Function.comp_apply]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    erw [MvPolynomial.map_X]

lemma ev_unitPerturbationFamily_congr {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] (m b δ : ℕ)
    {ι S : Type} [CommRing S] [Algebra K S] {u v : WittVector p S} {u' v' : ι → WittVector p S}
    (hu : WittCoeffAgreement2 (m + 1) u v) (hu' : ∀ l, WittCoeffAgreement2 (m + 1) (u' l) (v' l)) (t : ι → S)
    (R : CoordPolynomial K fun _ : Option ι ⊕ ι => m + 1) :
    ev K _ (unitPerturbationFamily p m b δ u u' t) R = ev K _ (unitPerturbationFamily p m b δ v v' t) R := by
  have hC : ∀ {a a' : WittVector p S}, WittCoeffAgreement2 (m + 1) a a' →
      WittVector.truncate (m + 1) (WittVector.map (C : S →+* CoordPolynomial S fun _ : Option ι => m + 1) a) =
        WittVector.truncate (m + 1) (WittVector.map C a') := fun {a a'} h => by
    rw [← coeff_eq_below_iff_truncate_eq]
    intro j hj
    simp [WittVector.map_coeff, h j hj]
  apply ScaledComponentRepresentation.ev_eq_of_truncate_eq
  rintro ((_ | l) | l)
  · rw [coeff_eq_below_iff_truncate_eq]
    simp only [unitPerturbationFamily, Sum.elim_inl, Option.elim, map_add, map_mul, hC hu]
  · rw [coeff_eq_below_iff_truncate_eq]
    simp only [unitPerturbationFamily, Sum.elim_inl, Option.elim, map_add, map_mul, hC (hu' l)]
  · exact fun _ _ => rfl

lemma C_mem_pPowWeightAtMost {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [Field K] (c : K) {γ : ℤ}
    (hγ : 0 ≤ γ) : (C c : CoordPolynomial K dep) ∈ wittWeightAtMost2 p dep K γ := by
  classical
  intro a ha
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · subst h; simpa [wittWeight2] using hγ
  · exact absurd rfl ha

lemma map_C_has_witt_degree_bound {p : ℕ} [Fact p.Prime] {m : ℕ} {ζ μ K : Type} [Field K]
    (a : WittVector p (CoordPolynomial K fun _ : ζ => m + 1)) (γ : ℕ)
    (ha : ∀ j ≤ m, a.coeff j ∈ wittWeightAtMost2 p (fun _ : ζ => m + 1) K (γ * p ^ j : ℕ)) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p m ζ μ K) γ m (WittVector.map C a) := by
  intro j hj
  rw [WittVector.map_coeff]
  have := C_mem_weight_filtration (μ := μ) (ha j hj)
  simpa using this

lemma zerothVariable_mem_filtration_zero {p m : ℕ} {ζ μ K : Type} [Field K] (o : μ) :
    (zerothVariable m o : CoordPolynomial (CoordPolynomial K fun _ : ζ => m + 1) fun _ : μ => m + 1) ∈ (weightFiltration p m ζ μ K).F 0 :=
  filtration_mono p m ζ μ K (by norm_num) (X_mem_weight_filtration_neg (p := p) (ζ := ζ) (K := K)
    (⟨(o, 0), Nat.succ_pos m⟩ : CoordIndex fun _ : μ => m + 1))

def clearedEvaluation (p : ℕ) [Fact p.Prime] (m b δ D : ℕ) {K ι S : Type} [Field K] [CommRing S]
    [Algebra K S] [Fintype ι] (R : CoordPolynomial K fun _ : Option ι ⊕ ι => m + 1) (u : WittVector p S)
    (u' : ι → WittVector p S) (t : ι → S) : CoordPolynomial S fun _ : Option ι => m + 1 :=
  (∏ l, (1 + zerothVariable m (some l)) ^ (D * p ^ m)) * ev K _ (unitPerturbationFamily p m b δ u u' t) R

def universalWittVariables2 (p : ℕ) (m : ℕ) (K ι κ : Type) [CommRing K] :
    CoordinateFamily p ((Option ι ⊕ ι) ⊕ Option ι × κ) (CoordPolynomial K fun _ : (Option ι ⊕ ι) ⊕ Option ι × κ => m + 1) :=
  wittVariables p _ K

lemma cleared_evaluation_coeff_mem {p : ℕ} [Fact p.Prime] {m : ℕ} {K ι κ : Type} [Field K]
    [Fintype ι] (b δ D k θ : ℕ) (hδ : δ = 0 ∨ δ = 1)
    (R : CoordPolynomial K fun _ : Option ι ⊕ ι => m + 1)
    (hR : R ∈ weightAtMost p (fun _ : Option ι ⊕ ι => m + 1) K 1 k) (J : WittMultiIndex fun _ : Option ι => m + 1)
    (hIndexJ : wittWeight2 p J < (θ + 1) * p ^ m) :
    (clearedEvaluation p m b δ D R (universalWittVariables2 p m K ι κ (.inl (.inl none)))
      (fun l => universalWittVariables2 p m K ι κ (.inl (.inl (some l))))
      (fun l => (universalWittVariables2 p m K ι κ (.inl (.inr l))).coeff 0)).coeff J ∈
      weightAtMost p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × κ => m + 1) K 1 (k + θ + 1 : ℕ) := by
  set ζ := (Option ι ⊕ ι) ⊕ Option ι × κ
  set univ := universalWittVariables2 p m K ι κ with huniv
  have hΦ := filtration_mono p m ζ (Option ι) K
  set Φ := weightFiltration p m ζ (Option ι) K with hPhiDef
  have hu1 : ∀ v : ζ, WittAuxiliary.HasWittDegreeBound Φ 1 m (WittVector.map C (univ v)) := fun v =>
    map_C_has_witt_degree_bound _ 1 fun j hj => by
      have := witt_variables_coeff_mem_weight_bound (p := p) (K := K) v j hj
      simp only [one_mul]
      exact this
  have hu2 : ∀ v : ζ, WittAuxiliary.HasWittDegreeBound Φ 2 m (WittVector.map C (univ v)) := fun v =>
    map_C_has_witt_degree_bound _ 2 fun j hj => witt_weight_at_most_mono (p := p) (x := (univ v).coeff j)
      (witt_variables_coeff_mem_weight_bound (p := p) (K := K) v j hj) (by
      push_cast
      have : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
      linarith)
  have hargs : ∀ z, WittAuxiliary.HasWittDegreeBound Φ 1 m (unitPerturbationFamily p m b δ (univ (.inl (.inl none)))
      (fun l => univ (.inl (.inl (some l)))) (fun l => (univ (.inl (.inr l))).coeff 0) z) := by
    rintro ((_ | l) | l)
    · simp only [unitPerturbationFamily, Sum.elim_inl, Option.elim]
      refine (hu1 _).add ?_
      rw [natCast_eq_teichmuller_of_zero_or_one hδ, ← map_natCast (C : CoordPolynomial K (fun _ : ζ => m + 1) →+* _)]
      have hc : ((δ : CoordPolynomial K fun _ : ζ => m + 1)) ∈ wittWeightAtMost2 p (fun _ : ζ => m + 1) K 2 := by
        rw [← map_natCast (C : K →+* CoordPolynomial K fun _ : ζ => m + 1)]
        exact C_mem_pPowWeightAtMost _ (by norm_num)
      have h := (WittAuxiliary.HasWittDegreeBound.teichmuller2 (m := m) (p := p) (C_mem_weight_filtration (μ := Option ι) hc)).mul
        (witt_variable_degree_bound (p := p) (ζ := ζ) (K := K) (none : Option ι))
      norm_num at h
      exact h
    · simp only [unitPerturbationFamily, Sum.elim_inl, Option.elim, mul_add, mul_one]
      have h := (hu2 (.inl (.inl (some l)))).mul
        (witt_variable_degree_bound (p := p) (ζ := ζ) (K := K) (some l : Option ι))
      norm_num at h
      exact (hu1 _).add h
    · simp only [unitPerturbationFamily, Sum.elim_inr]
      refine WittAuxiliary.HasWittDegreeBound.teichmuller2 ?_
      have hCoeffZeroMem : (univ (.inl (.inr l))).coeff 0 ∈ wittWeightAtMost2 p (fun _ : ζ => m + 1) K 1 := by
        have := witt_variables_coeff_mem_weight_bound (p := p) (K := K) (m := m) (Sum.inl (Sum.inr l) : ζ) 0
          (Nat.zero_le m)
        simp only [pow_zero, Nat.cast_one] at this
        exact this
      have ht : C ((univ (.inl (.inr l))).coeff 0) ∈ Φ.F 1 := C_mem_weight_filtration hCoeffZeroMem
      have hs : ∑ i ∈ Finset.range (b + 1), (-zerothVariable m (some l)) ^ i ∈ Φ.F 0 :=
        AddSubgroup.sum_mem _ fun i _ => pow_mem_filtration_zero _ (AddSubgroup.neg_mem _ (zerothVariable_mem_filtration_zero _)) i
      simpa [scaledGeometricSeries] using Φ.mul ht hs
  have hG : ev K _ (unitPerturbationFamily p m b δ (univ (.inl (.inl none)))
      (fun l => univ (.inl (.inl (some l)))) (fun l => (univ (.inl (.inr l))).coeff 0)) R ∈
        Φ.F ((k * p ^ m : ℕ) : ℤ) := by
    refine WittAuxiliary.Filtration2.aeval_mem_of_weight_le Φ hΦ ?_ (fun v => ((p ^ v.1.2 : ℕ) : ℤ)) _ _ R ?_ ?_
    · intro c
      classical
      rw [MvPolynomial.algebraMap_apply]
      refine C_mem_weight_filtration (γ := 0) ?_
      intro a ha
      rw [MvPolynomial.algebraMap_apply, mem_support_iff, coeff_C] at ha
      split_ifs at ha with h
      · subst h; simp [wittWeight2]
      · exact absurd rfl ha
    · intro v _
      have := hargs v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
      simpa using this
    · intro a ha
      rw [weight_eq_witt_weight_cast]
      have h1 := hR ha
      simp only [Set.mem_ofPred_eq] at h1
      have h2 := indexWeight_mul_pow_eq_pPowWeight (p := p) a
      have hPowPos7 : (0 : ℝ) < (p : ℝ) ^ m := by
        have := (Fact.out : p.Prime).pos; positivity
      have : (wittWeight2 p a : ℝ) ≤ k * (p : ℝ) ^ m := by
        rw [← h2]; exact mul_le_mul_of_nonneg_right h1 hPowPos7.le
      exact_mod_cast this
  have hP0 : ∏ l, (1 + zerothVariable m (some l)) ^ (D * p ^ m) ∈ Φ.F 0 :=
    prod_mem_filtration4 _ _ _ fun l _ => pow_mem_filtration_zero _ ((Φ.F 0).add_mem (by simpa using Φ.one)
      (zerothVariable_mem_filtration_zero _)) _
  have hP := Φ.mul hP0 hG
  rw [zero_add] at hP
  rw [weightAtMost, mem_restrictSupport_iff]
  intro a ha
  have h1 := hP J a ha
  have h2 := indexWeight_mul_pow_eq_pPowWeight (p := p) a
  have hPowPos7 : (0 : ℝ) < (p : ℝ) ^ m := by
    have := (Fact.out : p.Prime).pos; positivity
  change indexWeight p 1 a ≤ ((k + θ + 1 : ℕ) : ℝ)
  have hWeightLe : (wittWeight2 p a : ℝ) ≤ k * (p : ℝ) ^ m + wittWeight2 p J := by exact_mod_cast h1
  have hJ' : (wittWeight2 p J : ℝ) ≤ (θ + 1) * (p : ℝ) ^ m := by exact_mod_cast hIndexJ.le
  have : indexWeight p 1 a * (p : ℝ) ^ m ≤ ((k + θ + 1 : ℕ) : ℝ) * (p : ℝ) ^ m := by
    push_cast; nlinarith
  exact le_of_mul_le_mul_right this hPowPos7

lemma pPowWeight_le_index {p : ℕ} {m Γ : ℕ} {μ : Type} (hΓ : 2 * m + 2 ≤ Γ)
    (J : WittMultiIndex fun _ : μ => m + 1) : wittWeight2 p J ≤ index p m Γ J := by
  unfold wittWeight2 index
  simp only [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_le_sum fun v _ => ?_
  simp only [smul_eq_mul]
  have hV := v.2
  refine Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ ?_)
  simp at hV; omega

lemma index_add_single_zeroth {p : ℕ} {m Γ : ℕ} {ι : Type} (J : WittMultiIndex fun _ : Option ι => m + 1)
    (n : ℕ) : index p m Γ (J + Finsupp.single (firstWittIdx m none) n) = index p m Γ J + n * Γ := by
  unfold index
  rw [map_add]
  erw [Finsupp.weight_single]
  simp [firstWittIdx, mul_comm]

lemma pow_mem_evaluatedFiltration3 (hAssume2 : PeriodRepresentation.weightedSpanLawsStatement) {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K]
    [CharP K p] [CommRing S] [Algebra K S] (n : ℕ) (w : η → WittVector p S) {a : S} {d : ℝ}
    (ha : a ∈ evalSpace p K n w d) (e : ℕ) : a ^ e ∈ evalSpace p K n w (e * d) := by
  obtain ⟨_, h1, hmul, -⟩ := hAssume2 p K n η S w
  induction e with
  | zero => simpa using h1
  | succ e ih =>
    rw [pow_succ]
    have := hmul _ _ _ _ ih ha
    convert this using 2
    push_cast; ring

lemma intCast_mem_evaluatedFiltration_zero (hAssume2 : PeriodRepresentation.weightedSpanLawsStatement) {p : ℕ} [Fact p.Prime] {K S η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (m : ℕ) (w : η → WittVector p S) (z : ℤ) :
    (z : S) ∈ evalSpace p K (m + 1) w 0 := by
  obtain ⟨-, -, -, -, hint, -⟩ := hAssume2 p K (m + 1) η S w
  have := hint z 0 (Nat.succ_pos m)
  rw [← WittVector.constantCoeff_apply, map_intCast] at this
  simpa using this

lemma coeff_zero_pow_mem_evaluated_filtration (hAssume2 : PeriodRepresentation.weightedSpanLawsStatement) {p : ℕ} [Fact p.Prime] {K S η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (m c : ℕ) (w : η → WittVector p S)
    {a : WittVector p S} (ha : WittWeightBound p K (m + 1) w c a) :
    a.coeff 0 ^ p ^ m ∈ evalSpace p K (m + 1) w c := by
  have h := pow_mem_evaluatedFiltration3 hAssume2 (m + 1) w (ha 0 (Nat.succ_pos m)) (p ^ m)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  convert h using 2
  push_cast
  field_simp
  ring

end ClearedDenominatorPerturbation

end ArithmeticCore.FixedDegree2
