/- Reading edition
Combines the perturbation chain rule and initial form formula with filtration estimates
for Witt lifts to obtain a coefficient formula with controlled weight.
-/

import P.Vojta.W.WittUnitRescalingByGeometricSeries

section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials
open ArithmeticCore.UniformSelection.Core (WittCoeffAgreement2)
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial)
open ArithmeticCore.V.FourPointHypotheses.ScaledComponentRepresentation

private lemma shift_coeff_eq_mul_witt_lift_coeff (hL : WeightedLinearPartCalculus) (hI : LeadingComponentPullback)
    {p : ℕ} [Fact p.Prime] {m : ℕ}
    {K ι μ : Type} [Field K] [CharP K p] [Fintype ι] [Fintype μ] (Q : WittCoordinatePolynomial K (m + 1) ι) (D : ℕ)
    (e : ι → ℤ) (ε N : ℕ) (R : CoordPolynomial K fun _ : Option ι ⊕ ι => m + 1)
    (hR : ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : CoordinateFamily p ι A) (u : WittVector p A) (t : ι →
        A),
      (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) → (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^
          ε) →
      (∀ l, WittCoeffAgreement2 (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
      u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
        ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
            R)
    (Ω : Type) [Field Ω] [Algebra K Ω] (x u' t : CoordinateFamily p ι Ω) (u : WittVector p Ω)
    (y : Option ι → μ → Ω) (I : WittMultiIndex fun _ : μ => m + 1)
    (hx : ∀ l, (x l).coeff 0 ≠ 0) (hu : u.coeff 0 ≠ 0) (ht : ∀ l, t l * u' l = u ^ ε)
    (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) (hy : ε ≠ 0 → ∀ a, y none a = 0)
    (hA : RationalPairAbove p m (perturbationIndexWeight p m I) (shift p m x Q)) :
    u.coeff 0 ^ (N * p ^ m) * (ratio_scalar_descends p m (fun l a => (x l).coeff 0 *
        (y (some l) a + e l * y none a / u.coeff 0)) (coordinateSubmodule p m (perturbationIndexWeight p m I) (shift p m x
            Q))).coeff I =
      (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
        (ev K _ (wittLiftPoly p m (perturbationIndexWeight p m I) u u' (fun l => (t l).coeff 0) y) R).coeff I := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set w := perturbationIndexWeight p m I with hw
  obtain ⟨x', hLin, hx0, hrel⟩ := exists_rescaled_perturbation_mod_ideal (m := m) hL e x u' u y w hu hxu
  obtain ⟨hInductionLeft, hInductionRight⟩ := hI p m K Ω ι μ Q x _ x' w hA hLin
  set mk := Ideal.Quotient.mk (highWeightIdeal p m μ Ω w) with hAuxBound6
  set U := wittGeomLift m u (y none) with hU
  set U' : CoordinateFamily p ι (CoordPolynomial Ω fun _ : μ => m + 1) := fun l => wittGeomLift m (u' l) fun a => (u' l).coeff 0 * y
      (some l) a
    with hU'
  set T : ι → CoordPolynomial Ω fun _ : μ => m + 1 := fun l => scaledGeomSum m w ((t l).coeff 0) (y (some l)) with hT
  have hUCoeffZero : U.coeff 0 = C (u.coeff 0) + geomBasePoly m (y none) := coeff_zero_teichmuller m u _
  have hcU : constantCoeff (U.coeff 0) = u.coeff 0 := by
    rw [hUCoeffZero, map_add, constant_coeff_linear_form_eq_zero, constantCoeff_C, add_zero]
  have hQuotientMapEq : (Ideal.Quotient.mkₐ K (highWeightIdeal p m μ Ω w)).toRingHom = mk := RingHom.ext fun _ =>
      rfl
  have key := hR ((CoordPolynomial Ω fun _ : μ => m + 1) ⧸ highWeightIdeal p m μ Ω w) (CoordinateFamily.map mk x')
      (CoordinateFamily.map mk U')
    (WittVector.map mk U) (fun l => mk (T l))
    (fun l => by
      rw [CoordinateFamily.map, WittVector.map_coeff]
      exact isUnit_quotient_mk_of_constantCoeff_ne_zero (by rw [hx0]; exact hx l))
    (by
      rw [WittVector.map_coeff]
      exact isUnit_quotient_mk_of_constantCoeff_ne_zero (by rw [hcU]; exact hu))
    (fun l => by
      have h0 : (t l).coeff 0 * (u' l).coeff 0 = u.coeff 0 ^ ε := by
        have := congrArg (fun z => WittVector.constantCoeff z) (ht l)
        simp only [map_mul, map_pow, WittVector.constantCoeff_apply] at this
        exact this
      have hUPrimeCoeffZero : (U' l).coeff 0 = C ((u' l).coeff 0) * (1 + geomBasePoly m (y (some l))) := by
        rw [hU', coeff_zero_teichmuller, geomBasePoly_mul_left]; ring
      rw [CoordinateFamily.map, WittVector.map_coeff, WittVector.map_coeff, ← map_mul, ← map_pow, hUPrimeCoeffZero, hT]
      simp only [scaledGeomSum]
      have hg : C ((t l).coeff 0) * (∑ i ∈ Finset.range (w + 1), (-geomBasePoly m (y (some l))) ^ i) *
          (C ((u' l).coeff 0) * (1 + geomBasePoly m (y (some l)))) =
          C (u.coeff 0 ^ ε) - C (u.coeff 0 ^ ε) * (-geomBasePoly m (y (some l))) ^ (w + 1) := by
        rw [← h0, map_mul]
        have := mul_neg_geom_sum (-geomBasePoly m (y (some l))) (w + 1)
        rw [sub_neg_eq_add] at this
        linear_combination (C ((t l).coeff 0) * C ((u' l).coeff 0)) * this
      rw [hg, map_sub, map_mul, (Ideal.Quotient.eq_zero_iff_mem).mpr
        (pow_succ_mem_ideal_of_constantCoeff_eq_zero (by rw [map_neg, constant_coeff_linear_form_eq_zero, neg_zero]) w), mul_zero,
            sub_zero]
      rcases eq_or_ne ε 0 with h | h
      · simp [h]
      · rw [hUCoeffZero, show y none = fun _ => 0 from funext (hy h)]
        simp [geomBasePoly, map_pow])
    (fun l => by
      have := hrel l
      simpa only [map_mul, map_pow, CoordinateFamily.map] using this)
  have hL' : mk (U.coeff 0 ^ (N * p ^ m) * ev K _ x' Q) =
      mk ((∏ l, (x' l).coeff 0) ^ (D * p ^ m) * ev K _ (wittLiftPoly p m w u u' (fun l => (t l).coeff
          0) y) R) := by
    have e1 : ev K _ (CoordinateFamily.map mk x') Q = mk (ev K _ x' Q) := by
      rw [← hQuotientMapEq, ← ev_map_algHom]; rfl
    have e2 : ev K _ (Sum.elim (fun o : Option ι => o.elim (WittVector.map mk U) (CoordinateFamily.map mk U'))
        fun l => WittVector.teichmuller p (mk (T l))) R =
        mk (ev K _ (wittLiftPoly p m w u u' (fun l => (t l).coeff 0) y) R) := by
      refine Eq.trans (congrArg (fun z => ev K (fun _ : Option ι ⊕ ι => m + 1) z R) (funext fun z
          => ?_))
        (ev_map_algHom (Ideal.Quotient.mkₐ K (highWeightIdeal p m μ Ω w)) _ R).symm
      rw [hQuotientMapEq]
      rcases z with (_ | l) | l
      · rfl
      · rfl
      · change WittVector.teichmuller p _ = WittVector.map _ (WittVector.teichmuller p _)
        rw [WittVector.map_teichmuller]
    rw [e1, e2] at key
    simpa only [map_mul, map_pow, map_prod, CoordinateFamily.map, WittVector.map_coeff] using key
  have hb : constantCoeff ((∏ l, (x' l).coeff 0) ^ (D * p ^ m)) ≠ 0 := by
    rw [map_pow, map_prod]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun l _ => by rw [hx0]; exact hx l)
  have hc := constantCoeff_of_weighted_relation hInductionLeft hL' hb rfl
  rw [map_pow, hcU, map_pow, map_prod] at hc
  simp only [hx0] at hc
  rw [← hc, ← hInductionRight]
  simp only [coordinateSubmodule, coeff_weightedHomogeneousComponent]
  split_ifs with h
  · rfl
  · exact (h rfl).elim

private def rawWeight (p : ℕ) {ζ : Type} {dep : ζ → ℕ} (a : WittMultiIndex dep) : ℕ :=
  Finsupp.weight (fun v : CoordIndex dep => p ^ v.1.2) a

private def rawWeightAtMost (p : ℕ) {ζ : Type} (dep : ζ → ℕ) (K : Type) [CommRing K] (γ : ℤ) : Set (CoordPolynomial K dep)
    :=
  {x | ∀ a ∈ x.support, (rawWeight p a : ℤ) ≤ γ}

private lemma mul_mem_raw_weight_at_most {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [CommRing K] {γ δ : ℤ}
    {x y : CoordPolynomial K dep} (hx : x ∈ rawWeightAtMost p dep K γ) (hy : y ∈ rawWeightAtMost p dep K δ) :
    x * y ∈ rawWeightAtMost p dep K (γ + δ) := by
  classical
  intro a ha
  obtain ⟨a₁, h₁, a₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul x y ha)
  have e₁ := hx a₁ h₁
  have e₂ := hy a₂ h₂
  unfold rawWeight at e₁ e₂ ⊢
  rw [map_add, Nat.cast_add]
  omega

private lemma raw_weight_at_most_mono {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [CommRing K] {γ δ : ℤ}
    {x : CoordPolynomial K dep} (hx : x ∈ rawWeightAtMost p dep K γ) (h : γ ≤ δ) : x ∈ rawWeightAtMost p dep K δ :=
  fun a ha => (hx a ha).trans h

private lemma X_mem_raw_weight_at_most {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [Field K] (v : CoordIndex dep) :
    X v ∈ rawWeightAtMost p dep K (p ^ v.1.2 : ℕ) := by
  intro a ha
  rw [support_X, Finset.mem_singleton] at ha
  subst ha
  simp [rawWeight, Finsupp.weight_apply, Finsupp.sum_single_index]

private def signedWeightFiltration (p m : ℕ) (ζ μ K : Type) [Field K] :
    WittAuxiliary.Filtration2 (CoordPolynomial (CoordPolynomial K fun _ : ζ => m + 1) fun _ : μ => m + 1) where
  F γ :=
    { carrier := {P | ∀ b, P.coeff b ∈ rawWeightAtMost p (fun _ : ζ => m + 1) K (γ + rawWeight p b)}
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
      simp [rawWeight]
    · simp at ha
  mul := fun {x y P Q} hP hQ b a ha => by
    classical
    rw [coeff_mul] at ha
    obtain ⟨⟨b₁, b₂⟩, hb, ha'⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum ha)
    have h := mul_mem_raw_weight_at_most (hP b₁) (hQ b₂) a ha'
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hb
    have : rawWeight p b = rawWeight p b₁ + rawWeight p b₂ := by rw [← hb]; unfold rawWeight; rw [map_add]
    rw [this, Nat.cast_add]
    linarith

private lemma monotone_signed_weight_filtration (p m : ℕ) (ζ μ K : Type) [Field K] : Monotone (signedWeightFiltration p m ζ μ K).F :=
  fun _ _ h _ hP b => raw_weight_at_most_mono (hP b) (by linarith)

private lemma C_mem_signed_weight_filtration {p m : ℕ} {ζ μ K : Type} [Field K] {γ : ℤ} {c : CoordPolynomial K fun _ : ζ => m + 1}
    (hc : c ∈ rawWeightAtMost p _ K γ) : (C c : CoordPolynomial _ fun _ : μ => m + 1) ∈ (signedWeightFiltration p m ζ μ K).F γ := by
  classical
  intro b a ha
  rw [coeff_C] at ha
  split_ifs at ha with h
  · subst h
    simpa [rawWeight] using hc a ha
  · simp at ha

private lemma X_mem_signed_weight_filtration {p m : ℕ} {ζ μ K : Type} [Field K] (v : CoordIndex fun _ : μ => m + 1) :
    (X v : CoordPolynomial (CoordPolynomial K fun _ : ζ => m + 1) fun _ : μ => m + 1) ∈
      (signedWeightFiltration p m ζ μ K).F (-(p ^ v.1.2 : ℕ) : ℤ) := by
  classical
  intro b a ha
  rw [coeff_X] at ha
  split_ifs at ha with h
  · subst h
    rw [support_one, Finset.mem_singleton] at ha
    subst ha
    simp [rawWeight, Finsupp.weight_apply, Finsupp.sum_single_index]
  · simp at ha

private lemma has_witt_degree_bound_sum {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WittAuxiliary.Filtration2 S} {γ : ℤ} {m : ℕ}
    {α : Type} (s : Finset α) (f : α → WittVector p S) (h : ∀ i ∈ s, WittAuxiliary.HasWittDegreeBound Φ γ m (f i)) :
    WittAuxiliary.HasWittDegreeBound Φ γ m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro j _; simp [(Φ.F _).zero_mem]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun i hi' => h i (Finset.mem_insert_of_mem
        hi'))

private lemma witt_variables_has_neg_one_degree_bound {p : ℕ} {m : ℕ} {ζ μ K : Type} [Field K] (k : μ) :
    WittAuxiliary.HasWittDegreeBound (signedWeightFiltration p m ζ μ K) (-1) m (wittVariables p (fun _ : μ =>
        m + 1) (CoordPolynomial K fun _ : ζ => m + 1) k) := by
  intro j hj
  simp only [wittVariables, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)]
  have := X_mem_signed_weight_filtration (p := p) (ζ := ζ) (K := K) (⟨(k, j), Nat.lt_succ_of_le hj⟩ : CoordIndex fun _ : μ
      => m + 1)
  simpa using this

private lemma witt_geom_lift_has_witt_degree_bound {p : ℕ} [Fact p.Prime] {m : ℕ} {ζ μ K : Type} [Field K] [Fintype μ]
    (a : WittVector p (CoordPolynomial K fun _ : ζ => m + 1)) (c : μ → CoordPolynomial K fun _ : ζ => m + 1)
    (ha : ∀ j ≤ m, a.coeff j ∈ rawWeightAtMost p _ K (p ^ j : ℕ)) (hc : ∀ k, c k ∈ rawWeightAtMost p _ K 2) :
    WittAuxiliary.HasWittDegreeBound (signedWeightFiltration p m ζ μ K) 1 m (wittGeomLift m a c) := by
  unfold wittGeomLift
  refine WittAuxiliary.HasWittDegreeBound.add ?_ (has_witt_degree_bound_sum _ _ fun k _ => ?_)
  · intro j hj
    rw [WittVector.map_coeff]
    have := C_mem_signed_weight_filtration (μ := μ) (ha j hj)
    simpa using this
  · have h := (WittAuxiliary.HasWittDegreeBound.teichmuller2 (m := m) (p := p) (C_mem_signed_weight_filtration (μ :=
      μ) (hc k))).mul (witt_variables_has_neg_one_degree_bound (p :=
      p) (ζ := ζ) (K := K) k)
    norm_num at h
    exact h

private lemma pow_mem_filtration_zero {S : Type} [CommRing S] (Φ : WittAuxiliary.Filtration2 S) {x : S} (hx : x ∈ Φ.F 0) (n : ℕ) :
    x ^ n ∈ Φ.F 0 := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih => rw [pow_succ]; simpa using Φ.mul ih hx

private lemma coordinate_lift_mem_signed_weight_filtration {p m w : ℕ} {ζ μ K : Type} [Field K] [Fintype μ]
    {t : CoordPolynomial K fun _ : ζ => m + 1} {c : μ → CoordPolynomial K fun _ : ζ => m + 1} (ht : t ∈ rawWeightAtMost p _ K 1)
    (hc : ∀ k, c k ∈ rawWeightAtMost p _ K 1) : scaledGeomSum m w t c ∈ (signedWeightFiltration p m ζ μ K).F 1 := by
  unfold scaledGeomSum
  have hL : geomBasePoly m c ∈ (signedWeightFiltration p m ζ μ K).F 0 := by
    unfold geomBasePoly
    refine AddSubgroup.sum_mem _ fun k _ => ?_
    have := (signedWeightFiltration p m ζ μ K).mul (C_mem_signed_weight_filtration (μ := μ) (hc k))
      (X_mem_signed_weight_filtration (p := p) (ζ := ζ) (K := K) (⟨(k, 0), Nat.succ_pos m⟩ : CoordIndex fun _ : μ => m + 1))
    simpa using this
  have hs : ∑ i ∈ Finset.range (w + 1), (-geomBasePoly m c) ^ i ∈ (signedWeightFiltration p m ζ μ K).F 0 :=
    AddSubgroup.sum_mem _ fun i _ => pow_mem_filtration_zero _ (AddSubgroup.neg_mem _ hL) i
  simpa using (signedWeightFiltration p m ζ μ K).mul (C_mem_signed_weight_filtration (μ := μ) ht) hs

private lemma witt_variables_coeff_mem_raw_weight_at_most {p m : ℕ} {ζ K : Type} [Field K] (v : ζ) (j : ℕ) (hj : j ≤ m) :
    (wittVariables p (fun _ : ζ => m + 1) K v).coeff j ∈ rawWeightAtMost p (fun _ : ζ => m + 1) K (p ^ j : ℕ) := by
  have h := X_mem_raw_weight_at_most (p := p) (K := K) (dep := fun _ : ζ => m + 1) ⟨(v, j), Nat.lt_succ_of_le hj⟩
  simp only [wittVariables, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)]
  exact h

private lemma witt_variables_coeff_zero_mem_raw_weight {p m : ℕ} {ζ K : Type} [Field K] (v : ζ) :
    (wittVariables p (fun _ : ζ => m + 1) K v).coeff 0 ∈ rawWeightAtMost p (fun _ : ζ => m + 1) K 1 := by
  simpa using witt_variables_coeff_mem_raw_weight_at_most (p := p) (K := K) v 0 (Nat.zero_le m)

private lemma index_weight_mul_pow_eq_raw_weight {p m : ℕ} [Fact p.Prime] {ζ : Type} (a : WittMultiIndex fun _ : ζ => m + 1) :
    indexWeight p 1 a * (p : ℝ) ^ m = rawWeight p a := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [indexWeight, rawWeight, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [coordWeight, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring

private lemma int_weight_eq_cast_raw_weight {p : ℕ} {ζ : Type} {dep : ζ → ℕ} (a : WittMultiIndex dep) :
    Finsupp.weight (fun v : CoordIndex dep => ((p ^ v.1.2 : ℕ) : ℤ)) a = (rawWeight p a : ℤ) := by
  simp only [rawWeight, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, nsmul_eq_mul, smul_eq_mul,
    Nat.cast_mul]

private lemma universal_witt_lift_coeff_weight_bound {p : ℕ} [Fact p.Prime] {m : ℕ} {K ι μ : Type} [Field K]
    [Fintype μ] (k θ : ℕ) (R : CoordPolynomial K fun _ : Option ι ⊕ ι => m + 1)
    (hR : R ∈ weightAtMost p (fun _ : Option ι ⊕ ι => m + 1) K 1 k) (I : WittMultiIndex fun _ : μ => m + 1)
    (hI : indexWeight p 1 I ≤ θ) :
    let univ := wittVariables p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K
    (ev K _ (wittLiftPoly p m (perturbationIndexWeight p m I) (univ (.inl (.inl none))) (fun l => univ (.inl (.inl
        (some l))))
      (fun l => (univ (.inl (.inr l))).coeff 0) (fun o a => (univ (.inr (o, a))).coeff 0)) R).coeff
          I ∈
      weightAtMost p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K 1 (k + θ : ℕ) := by
  intro univ
  have hΦ := monotone_signed_weight_filtration p m ((Option ι ⊕ ι) ⊕ Option ι × μ) μ K
  set Φ := signedWeightFiltration p m ((Option ι ⊕ ι) ⊕ Option ι × μ) μ K with hPhiDef
  have hargs : ∀ z, WittAuxiliary.HasWittDegreeBound Φ 1 m (wittLiftPoly p m (perturbationIndexWeight p m I) (univ (.inl (.inl none)))
      (fun l => univ (.inl (.inl (some l)))) (fun l => (univ (.inl (.inr l))).coeff 0)
      (fun o a => (univ (.inr (o, a))).coeff 0) z) := by
    rintro ((_ | l) | l)
    · exact witt_geom_lift_has_witt_degree_bound _ _ (fun j hj => witt_variables_coeff_mem_raw_weight_at_most _ j hj)
        (fun k => raw_weight_at_most_mono (witt_variables_coeff_zero_mem_raw_weight _) (by norm_num))
    · have hc : ∀ b, (univ (.inl (.inl (some l)))).coeff 0 * (univ (.inr (some l, b))).coeff 0 ∈
          rawWeightAtMost p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K 2 := fun b => by
        have h := mul_mem_raw_weight_at_most
          (witt_variables_coeff_zero_mem_raw_weight (p := p) (K := K) (m := m) (ζ := (Option ι ⊕ ι) ⊕ Option ι × μ)
            (.inl (.inl (some l))))
          (witt_variables_coeff_zero_mem_raw_weight (p := p) (K := K) (m := m) (ζ := (Option ι ⊕ ι) ⊕ Option ι × μ)
            (.inr (some l, b)))
        norm_num at h
        exact h
      exact witt_geom_lift_has_witt_degree_bound _ _ (fun j hj => witt_variables_coeff_mem_raw_weight_at_most _ j hj) hc
    · exact WittAuxiliary.HasWittDegreeBound.teichmuller2 (coordinate_lift_mem_signed_weight_filtration
        (witt_variables_coeff_zero_mem_raw_weight _) fun k => witt_variables_coeff_zero_mem_raw_weight _)
  have hG : ev K _ (wittLiftPoly p m (perturbationIndexWeight p m I) (univ (.inl (.inl none)))
      (fun l => univ (.inl (.inl (some l)))) (fun l => (univ (.inl (.inr l))).coeff 0)
      (fun o a => (univ (.inr (o, a))).coeff 0)) R ∈ Φ.F ((k * p ^ m : ℕ) : ℤ) := by
    refine WittAuxiliary.Filtration2.aeval_mem_of_weight_le Φ hΦ ?_ (fun v => ((p ^ v.1.2 : ℕ) : ℤ)) _ _ R ?_ ?_
    · intro c
      classical
      rw [MvPolynomial.algebraMap_apply]
      refine C_mem_signed_weight_filtration (γ := 0) ?_
      intro a ha
      rw [MvPolynomial.algebraMap_apply, mem_support_iff, coeff_C] at ha
      split_ifs at ha with h
      · subst h; simp [rawWeight]
      · exact absurd rfl ha
    · intro v _
      have := hargs v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
      simpa using this
    · intro a ha
      rw [int_weight_eq_cast_raw_weight]
      have h1 := hR ha
      simp only [Set.mem_ofPred_eq] at h1
      have h2 := index_weight_mul_pow_eq_raw_weight (p := p) a
      have hPowPos9 : (0 : ℝ) < (p : ℝ) ^ m := by
        have := (Fact.out : p.Prime).pos; positivity
      have : (rawWeight p a : ℝ) ≤ k * (p : ℝ) ^ m := by
        rw [← h2]; exact mul_le_mul_of_nonneg_right h1 hPowPos9.le
      exact_mod_cast this
  rw [weightAtMost, mem_restrictSupport_iff]
  intro a ha
  have h1 := hG I a ha
  have h2 := index_weight_mul_pow_eq_raw_weight (p := p) a
  have h3 := index_weight_mul_pow_eq_raw_weight (p := p) I
  have hPowPos9 : (0 : ℝ) < (p : ℝ) ^ m := by
    have := (Fact.out : p.Prime).pos; positivity
  change indexWeight p 1 a ≤ ((k + θ : ℕ) : ℝ)
  have hWeightCastLe : (rawWeight p a : ℝ) ≤ k * (p : ℝ) ^ m + rawWeight p I := by exact_mod_cast h1
  have h4 : indexWeight p 1 I * (p : ℝ) ^ m ≤ θ * (p : ℝ) ^ m := mul_le_mul_of_nonneg_right hI hPowPos9.le
  have : indexWeight p 1 a * (p : ℝ) ^ m ≤ ((k + θ : ℕ) : ℝ) * (p : ℝ) ^ m := by
    push_cast; nlinarith
  exact le_of_mul_le_mul_right this hPowPos9

theorem coefficient_formula_from_perturbations : ScaledComponentFromPullback := by
  intro hL hI p _ m K ι μ _ _ _ _ Q D k θ e ε N I hT hθ
  obtain ⟨R, hRCondition, hR⟩ := hT
  refine ⟨_, universal_witt_lift_coeff_weight_bound k θ R hRCondition I hθ, ?_⟩
  intro Ω _ _ x u' t u y w hx hu ht hxu hy hA hw
  have hww : w = perturbationIndexWeight p m I := hw.symm
  subst hww
  rw [shift_coeff_eq_mul_witt_lift_coeff hL hI Q D e ε N R hR Ω x u' t u (fun o a => (y (o, a)).coeff 0) I hx hu ht hxu
    (fun h a => by simp [hy h a]) hA]
  congr 1
  set φ := ev K (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1)
    (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) with hφ
  have hφc : ∀ P : CoordPolynomial (CoordPolynomial K fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) fun _ : μ => m + 1,
      φ (P.coeff I) = (MvPolynomial.mapAlgHom φ P).coeff I := fun P => by
    rw [MvPolynomial.mapAlgHom_apply, coeff_map]; rfl
  have hMapAlgHomEq : (MvPolynomial.mapAlgHom (σ := CoordIndex fun _ : μ => m + 1) φ).toRingHom =
      MvPolynomial.map (φ : _ →+* Ω) := RingHom.ext fun P => by simp
  rw [hφc, ev_map_algHom (MvPolynomial.mapAlgHom φ), hMapAlgHomEq, evalWitt_mapAlgHom]
  have hX : ∀ v : (Option ι ⊕ ι) ⊕ Option ι × μ, ∀ j (hj : j < m + 1),
      φ (X (σ := CoordIndex fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) ⟨(v, j), hj⟩) =
        (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y v).coeff j := by
    intro v j hj
    rw [hφ]
    unfold ev
    erw [aeval_X]
  have hE : ∀ v, WittCoeffAgreement2 (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y v)
      (WittVector.map (φ : _ →+* Ω) (wittVariables p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K v))
          := by
    intro v j hj
    rw [WittVector.map_coeff]
    simp only [wittVariables, WittVector.coeff_mk, dite_eq_left hj]
    exact (hX v j hj).symm
  have h0 : ∀ v, (WittVector.map (φ : _ →+* Ω)
      (wittVariables p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K v)).coeff 0 =
        (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y v).coeff 0 :=
    fun v => ((hE v) 0 (Nat.succ_pos m)).symm
  have hc := witt_truncate_eq_of_eval (K := K) m (perturbationIndexWeight p m I) (hE (.inl (.inl none)))
    (fun l => hE (.inl (.inl (some l)))) (fun l => (h0 (.inl (.inl (some l)))).symm)
    (fun l => (t l).coeff 0) (fun o a => (y (o, a)).coeff 0) R
  refine Eq.trans (congrArg (fun P => P.coeff I) hc) ?_
  have hCoeffZeroComp : (fun l => (t l).coeff 0) = (φ : _ →+* Ω) ∘ fun l =>
      (wittVariables p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K (.inl (.inr l))).coeff 0 :=
    funext fun l => (h0 (.inl (.inr l))).symm.trans (by rw [WittVector.map_coeff]; rfl)
  have hy0 : (fun o a => (y (o, a)).coeff 0) = fun o a => (φ : _ →+* Ω)
      ((wittVariables p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K (.inr (o, a))).coeff 0) :=
    funext fun o => funext fun a => (h0 (.inr (o, a))).symm.trans (by rw [WittVector.map_coeff])
  rw [hCoeffZeroComp, hy0]

end ArithmeticCore.V.FourPointHypotheses
