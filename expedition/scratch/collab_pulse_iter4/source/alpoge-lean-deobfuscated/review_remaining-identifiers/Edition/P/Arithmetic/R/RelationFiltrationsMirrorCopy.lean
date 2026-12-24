/- Reading edition
Repeats the construction of order, Taylor and relation filtrations on jet polynomial
coefficients, with membership criteria, monotonicity, Witt variable degree bounds, and the
resulting derivative bound for evaluated relations.
-/

import P.Arithmetic.A.ArithmeticModelsAndWittPolynomialInputs
import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
import Q.AdditionalResults.T.TeichmullerScalingAndFilteredWitt
import P.CoordinateModels.W.WittAdditionPullbackVariables

section

noncomputable section
namespace ArithmeticCore.UniformSelection.IsSplitGadget.RelationFiltrations
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.WittPolynomialInputs

section degrees
variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem eq_zero_of_mem_constant_support {σ R : Type} [CommSemiring R] {r : R} {a : σ →₀ ℕ}
    (h : a ∈ (C r : MvPolynomial σ R).support) : a = 0 := by
  classical
  rw [mem_support_iff, coeff_C] at h
  split_ifs at h with h'
  · exact h'.symm
  · exact absurd rfl h

theorem indexWeight_zero2 (ω : ι → ℝ) : indexWeight p ω (0 : WittMultiIndex dep) = 0 := by
  rw [indexWeight, map_zero]

theorem index_weight_add5 (ω : ι → ℝ) (a b : WittMultiIndex dep) : indexWeight p ω (a + b) = indexWeight p ω a + indexWeight p ω b := by
  rw [indexWeight, indexWeight, indexWeight, map_add]

theorem index_weight_single_one4 (v : CoordIndex dep) : indexWeight p 1 (Finsupp.single v 1) = coordWeight p v := by
  rw [indexWeight, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp

variable [Fact p.Prime]

theorem constant_mem_weight_at_most {ω : ι → ℝ} {γ : ℝ} (r : K) (hγ : 0 ≤ γ) : (C r : CoordPolynomial K dep) ∈ weightAtMost p dep K ω γ :=
  mem_weightAtMost_iff.2 fun a ha => by rw [eq_zero_of_mem_constant_support ha, indexWeight_zero2]; exact hγ

theorem C_mem_weightAtLeast {ω : ι → ℝ} {γ : ℝ} (r : K) (hγ : γ ≤ 0) : (C r : CoordPolynomial K dep) ∈ weightAtLeast p dep K ω γ :=
  mem_weightAtLeast_iff.2 fun a ha => by rw [eq_zero_of_mem_constant_support ha, indexWeight_zero2]; exact hγ

theorem one_mem_weight_at_most8 {ω : ι → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) : (1 : CoordPolynomial K dep) ∈ weightAtMost p dep K ω γ := by
  rw [← C_1]; exact constant_mem_weight_at_most 1 hγ

theorem one_mem_weight_at_least2 {ω : ι → ℝ} {γ : ℝ} (hγ : γ ≤ 0) : (1 : CoordPolynomial K dep) ∈ weightAtLeast p dep K ω γ := by
  rw [← C_1]; exact C_mem_weightAtLeast 1 hγ

theorem variable_mem_weight_at_most2 [Nontrivial K] {γ : ℝ} (v : CoordIndex dep) (h : coordWeight p v ≤ γ) :
    (X v : CoordPolynomial K dep) ∈ weightAtMost p dep K 1 γ :=
  mem_weightAtMost_iff.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, index_weight_single_one4]; exact h

theorem coord_variable_weight_ge [Nontrivial K] {γ : ℝ} (v : CoordIndex dep) (h : γ ≤ coordWeight p v) :
    (X v : CoordPolynomial K dep) ∈ weightAtLeast p dep K 1 γ :=
  mem_weightAtLeast_iff.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, index_weight_single_one4]; exact h

theorem weight_at_most_mono31 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : weightAtMost p dep K ω γ ≤ weightAtMost p dep K ω γ' :=
  fun _ hQ => mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

theorem weight_at_least_antitone {ω : ι → ℝ} {γ γ' : ℝ} (h : γ' ≤ γ) : weightAtLeast p dep K ω γ ≤ weightAtLeast p dep K ω γ' :=
  fun _ hQ => mem_weightAtLeast_iff.2 fun a ha => h.trans (mem_weightAtLeast_iff.1 hQ a ha)

end degrees

section PolynomialVariables
variable {S σ : Type} [CommRing S]

theorem pow_mem_filtration3 (Φ : WittAuxiliary.Filtration2 S) {γ : ℤ} {x : S} (hx : x ∈ Φ.F γ) (e : ℕ) :
    x ^ e ∈ Φ.F (e * γ) := by
  induction e with
  | zero => simpa using Φ.one
  | succ e ih =>
    rw [pow_succ]
    convert Φ.mul ih hx using 2
    push_cast; ring

theorem weight_prod_pow_le (Φ : WittAuxiliary.Filtration2 S) (s : Finset σ) (x : σ → S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ v ∈ s, x v ∈ Φ.F (γ v)) : ∏ v ∈ s, x v ^ e v ∈ Φ.F (∑ v ∈ s, (e v : ℤ) * γ v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert v s hWitness ih =>
    rw [Finset.prod_insert hWitness, Finset.sum_insert hWitness]
    exact Φ.mul (pow_mem_filtration3 Φ (h v (Finset.mem_insert_self _ _)) _)
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

variable {p : ℕ} [Fact p.Prime]

theorem has_witt_degree_bound_prod_pow3 {Φ : WittAuxiliary.Filtration2 S} {m : ℕ} (s : Finset σ) (z : σ → WittVector p S)
    (e : σ → ℕ) {γ : ℤ}
    (h : ∀ v ∈ s, WittAuxiliary.HasWittDegreeBound Φ γ m (z v)) :
    WittAuxiliary.HasWittDegreeBound Φ (((∑ v ∈ s, e v : ℕ) : ℤ) * γ) m (∏ v ∈ s, z v ^ e v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (WittAuxiliary.HasWittDegreeBound.one2 : WittAuxiliary.HasWittDegreeBound Φ 0 m (1 : WittVector p S))
  | insert v s hWitness ih =>
    rw [Finset.prod_insert hWitness, Finset.sum_insert hWitness]
    exact (((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))).of_eq2 (by push_cast; ring)

end PolynomialVariables

section WittEvaluation2
variable (p : ℕ) {ι : Type} {dep : ι → ℕ} {K A : Type} [CommRing K] [CommRing A] [Algebra K A]

def weightFiltration4 (M : ℝ → Submodule K A) : AddSubgroup (CoordPolynomial A dep) where
  carrier := {P | ∀ J, P.coeff J ∈ M (indexWeight p 1 J)}
  add_mem' {a b} ha hb J := by simpa using add_mem (ha J) (hb J)
  zero_mem' J := by simp
  neg_mem' {a} ha J := by simpa using neg_mem (ha J)

variable {p}

theorem mem_coeff_filtration_iff {M : ℝ → Submodule K A} {P : CoordPolynomial A dep} :
    P ∈ weightFiltration4 p M ↔ ∀ J, P.coeff J ∈ M (indexWeight p 1 J) := Iff.rfl

variable (p dep)

def coeffwiseFiltration (M : ℤ → ℝ → Submodule K A) (one : (1 : A) ∈ M 0 0)
    (mul : ∀ γ δ s t, M γ s * M δ t ≤ M (γ + δ) (s + t)) : WittAuxiliary.Filtration2 (CoordPolynomial A dep) where
  F γ := weightFiltration4 p (M γ)
  one := mem_coeff_filtration_iff.2 fun J => by
    classical
    rw [coeff_one]
    split_ifs with h
    · rw [← h, indexWeight_zero2]; exact one
    · exact zero_mem _
  mul {γ δ a b} ha hb := mem_coeff_filtration_iff.2 fun J => by
    classical
    rw [coeff_mul]
    refine sum_mem fun x hx => ?_
    have hWeightSum : indexWeight p 1 x.1 + indexWeight p 1 x.2 = indexWeight p 1 J := by
      rw [← index_weight_add5, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
    have := mul γ δ _ _ (Submodule.mul_mem_mul (mem_coeff_filtration_iff.1 ha x.1) (mem_coeff_filtration_iff.1 hb x.2))
    rwa [hWeightSum] at this

end WittEvaluation2

section coordinateTransport
variable {p : ℕ} {K : Type} [Field K] {n : ℕ} {ι κ : Type}

variable (p n) in
def weightScale : ℝ := (p : ℝ) / (p : ℝ) ^ n

theorem filtration_scale_nonneg : 0 ≤ weightScale p n := by
  unfold weightScale; positivity

theorem coord_weight_eq_pow_mul (v : CoordIndex fun _ : ι => n) : coordWeight p v = (p : ℝ) ^ v.1.2 * weightScale p n := by
  simp only [coordWeight, weightScale]; ring

variable (p K n ι) in
def coeffWeightSpace (γ : ℤ) (s : ℝ) : Submodule K (WittCoordinatePolynomial K n ι) := if (γ : ℝ) * weightScale p n ≤ s then ⊤ else ⊥

theorem mem_scaled_filtration {γ : ℤ} {s : ℝ} {x : WittCoordinatePolynomial K n ι} (h : (γ : ℝ) * weightScale p n ≤ s) :
    x ∈ coeffWeightSpace p K n ι γ s := by
  simp [coeffWeightSpace, h]

theorem coeff_eq_zero_of_weight_lt {γ : ℤ} {s : ℝ} {x : WittCoordinatePolynomial K n ι} (hx : x ∈ coeffWeightSpace p K n ι γ s)
    (h : ¬ (γ : ℝ) * weightScale p n ≤ s) : x = 0 := by
  simpa [coeffWeightSpace, h] using hx

variable (p K n ι) in
def wittCoeffFiltration : WittAuxiliary.Filtration2 (CoordPolynomial (WittCoordinatePolynomial K n ι) fun _ : ι => n) :=
  coeffwiseFiltration p _ (coeffWeightSpace p K n ι) (mem_scaled_filtration (by simp)) fun γ δ s t => by
    by_cases h1 : (γ : ℝ) * weightScale p n ≤ s
    · by_cases h2 : (δ : ℝ) * weightScale p n ≤ t
      · have h3 : ((γ : ℝ) + δ) * weightScale p n ≤ s + t := by linarith
        simp [coeffWeightSpace, h1, h2, h3]
      · simp [coeffWeightSpace, h2]
    · simp [coeffWeightSpace, h1]

theorem mem_witt_coeff_filtration_iff {γ : ℤ} {P : CoordPolynomial (WittCoordinatePolynomial K n ι) fun _ : ι => n} :
    P ∈ (wittCoeffFiltration p K n ι).F γ ↔ ∀ J, P.coeff J ∈ coeffWeightSpace p K n ι γ (indexWeight p 1 J) := Iff.rfl

variable [Fact p.Prime]

variable (p K n ι) in
def weightFiltration3 : WittAuxiliary.Filtration2 (CoordPolynomial (WittCoordinatePolynomial K n ι) fun _ : ι => n) :=
  coeffwiseFiltration p _ (fun γ s => weightAtMost p (fun _ : ι => n) K 1 (γ * weightScale p n - s))
      (one_mem_weight_at_most8 (by simp)) fun γ δ s t =>
    Submodule.mul_le.2 fun x hx y hy => by
      have e : ((γ + δ : ℤ) : ℝ) * weightScale p n - (s + t) =
          (γ * weightScale p n - s) + (δ * weightScale p n - t) := by
        push_cast; ring
      show x * y ∈ weightAtMost p (fun _ : ι => n) K 1 (((γ + δ : ℤ) : ℝ) * weightScale p n - (s + t))
      rw [e]; exact mul_mem_weightAtMost hx hy

theorem mem_weightFiltration_iff2 {γ : ℤ} {P : CoordPolynomial (WittCoordinatePolynomial K n ι) fun _ : ι => n} :
    P ∈ (weightFiltration3 p K n ι).F γ ↔ ∀ J, P.coeff J ∈ weightAtMost p (fun _ : ι => n) K 1
        (γ * weightScale p n - indexWeight p 1 J) := Iff.rfl

theorem witt_filtration_mono : Monotone (weightFiltration3 p K n ι).F := fun γ δ h _ hP => mem_weightFiltration_iff2.2 fun J => by
  have h' : (γ : ℝ) ≤ δ := by exact_mod_cast h
  refine weight_at_most_mono31 ?_ (mem_weightFiltration_iff2.1 hP J)
  nlinarith [filtration_scale_nonneg (p := p) (n := n)]

variable (K) in
def weightBandSpace (r : CoordinateFamily p κ (WittCoordinatePolynomial K n ι)) (lo hi e : ℝ) : Submodule K (WittCoordinatePolynomial K n ι) :=
  (weightAtLeast p (fun _ : κ => n) K 1 lo ⊓ weightAtMost p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap *
    weightAtMost p (fun _ : ι => n) K 1 e

variable {r : CoordinateFamily p κ (WittCoordinatePolynomial K n ι)}

theorem interval_bounds_add {lo₁ hi₁ e₁ lo₂ hi₂ e₂ lo hi e : ℝ} (hl : lo₁ + lo₂ = lo) (hh : hi₁ + hi₂ = hi)
    (he : e₁ + e₂ = e) : weightBandSpace K r lo₁ hi₁ e₁ * weightBandSpace K r lo₂ hi₂ e₂ ≤ weightBandSpace K r lo hi e := by
  subst hl hh he
  unfold weightBandSpace
  rw [mul_mul_mul_comm]
  have h1 : (weightAtLeast p (fun _ : κ => n) K 1 lo₁ ⊓ weightAtMost p (fun _ : κ => n) K 1 hi₁).map
      (ev K (fun _ : κ => n) r).toLinearMap *
      (weightAtLeast p (fun _ : κ => n) K 1 lo₂ ⊓ weightAtMost p (fun _ : κ => n) K 1 hi₂).map
          (ev K (fun _ : κ => n) r).toLinearMap ≤
      (weightAtLeast p (fun _ : κ => n) K 1 (lo₁ + lo₂) ⊓ weightAtMost p (fun _ : κ => n) K 1 (hi₁ + hi₂)).map
        (ev K (fun _ : κ => n) r).toLinearMap := by
    refine Submodule.mul_le.2 fun a ha b hb => ?_
    obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 ha
    obtain ⟨Q', hQ', rfl⟩ := Submodule.mem_map.1 hb
    refine Submodule.mem_map.2 ⟨Q * Q', Submodule.mem_inf.2 ⟨mul_mem_weight_ge (Submodule.mem_inf.1 hQ).1
      (Submodule.mem_inf.1 hQ').1, mul_mem_weightAtMost (Submodule.mem_inf.1 hQ).2
          (Submodule.mem_inf.1 hQ').2⟩, ?_⟩
    simp
  have h2 : weightAtMost p (fun _ : ι => n) K 1 e₁ * weightAtMost p (fun _ : ι => n) K 1 e₂ ≤
      weightAtMost p (fun _ : ι => n) K 1 (e₁ + e₂) :=
    Submodule.mul_le.2 fun a ha b hb => mul_mem_weightAtMost ha hb
  exact Submodule.mul_le.2 fun x hx y hy => Submodule.mul_mem_mul (h1 hx) (h2 hy)

theorem interval_bound_mono {lo hi e lo' hi' e' : ℝ} (hl : lo' ≤ lo) (hh : hi ≤ hi') (he : e ≤ e') :
    weightBandSpace K r lo hi e ≤ weightBandSpace K r lo' hi' e' :=
  Submodule.mul_le.2 fun _ hx _ hy => Submodule.mul_mem_mul
    (Submodule.map_mono (inf_le_inf (weight_at_least_antitone hl) (weight_at_most_mono31 hh)) hx) (weight_at_most_mono31 he hy)

theorem weight_bound_mem {lo hi e e' : ℝ} {x y : WittCoordinatePolynomial K n ι} (hx : x ∈ weightBandSpace K r lo hi e)
    (hy : y ∈ weightAtMost p (fun _ : ι => n) K 1 e') : x * y ∈ weightBandSpace K r lo hi (e + e') := by
  have h := Submodule.mul_mem_mul hx hy
  unfold weightBandSpace at h ⊢
  rw [mul_assoc] at h
  exact (Submodule.mul_le.2 fun u hu w hw => Submodule.mul_mem_mul hu
    ((Submodule.mul_le.2 fun a ha b hb => mul_mem_weightAtMost ha hb :
      weightAtMost p (fun _ : ι => n) K 1 e * weightAtMost p (fun _ : ι => n) K 1 e' ≤
              weightAtMost p (fun _ : ι => n) K 1 (e + e')) hw)) h

theorem mem_weightBand_of_bounds {lo hi e : ℝ} {x : WittCoordinatePolynomial K n ι} (hl : lo ≤ 0) (hh : 0 ≤ hi)
    (hx : x ∈ weightAtMost p (fun _ : ι => n) K 1 e) : x ∈ weightBandSpace K r lo hi e := by
  have h1 : (1 : WittCoordinatePolynomial K n ι) ∈ (weightAtLeast p (fun _ : κ => n) K 1 lo ⊓ weightAtMost p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap :=
    Submodule.mem_map.2 ⟨1, Submodule.mem_inf.2 ⟨one_mem_weight_at_least2 hl, one_mem_weight_at_most8 hh⟩, by simp⟩
  have h := Submodule.mul_mem_mul h1 hx
  rw [one_mul] at h
  exact h

variable (K r) in
def wittDegreeFiltration (c : ℝ) : WittAuxiliary.Filtration2 (CoordPolynomial (WittCoordinatePolynomial K n ι) fun _ : ι => n) :=
  coeffwiseFiltration p _ (fun γ s => weightBandSpace K r (γ * weightScale p n - s) (γ * weightScale p n)
      (c * (γ * weightScale p n) - s))
    (mem_weightBand_of_bounds (by simp) (by simp) (one_mem_weight_at_most8 (by simp))) fun γ δ s t =>
      interval_bounds_add (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)

theorem mem_witt_filtration_iff {c : ℝ} {γ : ℤ} {P : CoordPolynomial (WittCoordinatePolynomial K n ι) fun _ : ι => n} :
    P ∈ (wittDegreeFiltration K r c).F γ ↔ ∀ J, P.coeff J ∈
      weightBandSpace K r (γ * weightScale p n - indexWeight p 1 J) (γ * weightScale p n)
          (c * (γ * weightScale p n) - indexWeight p 1 J) := Iff.rfl

theorem coeff_height_le {c : ℝ} {γ δ : ℤ} {P : CoordPolynomial (WittCoordinatePolynomial K n ι) fun _ : ι => n}
    (hI : P ∈ (wittCoeffFiltration p K n ι).F γ)
    (hT : P ∈ (weightFiltration3 p K n ι).F δ) (hδ : (δ : ℝ) = c * γ) (hγ : 0 ≤ γ) : P ∈ (wittDegreeFiltration K r c).F γ :=
  mem_witt_filtration_iff.2 fun J => by
    by_cases h : (γ : ℝ) * weightScale p n ≤ indexWeight p 1 J
    · refine mem_weightBand_of_bounds (by linarith) (mul_nonneg (by exact_mod_cast hγ) filtration_scale_nonneg) ?_
      have := mem_weightFiltration_iff2.1 hT J
      rwa [hδ, mul_assoc] at this
    · rw [coeff_eq_zero_of_weight_lt (mem_witt_coeff_filtration_iff.1 hI J) h]; exact zero_mem _

end coordinateTransport

section WittLifts2
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type}

theorem map_eval_witt_polynomial4 {α S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    (φ : S →+* S')
    (hφ : ∀ a : K, φ (algebraMap K S a) = algebraMap K S' a) (x : α → WittVector p S)
    (P : MvPolynomial α (WittVector p K)) :
    WittVector.map φ (evalWittPolynomial p K x P) = evalWittPolynomial p K (fun a => WittVector.map φ (x a)) P := by
  have e : (WittVector.map φ).comp (evalWittPolynomial p K x) =
      evalWittPolynomial p K (fun a => WittVector.map φ (x a)) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) fun i => ?_
    · ext j
      simp [evalWittPolynomial, WittVector.map_coeff, hφ]
    · simp [evalWittPolynomial]
  exact RingHom.congr_fun e P

theorem coeff_eval_congr {α S : Type} [CommRing S] [Algebra K S]
    {x x' : α → WittVector p S} {N : ℕ}
    (h : ∀ a, WittVector.truncate N (x a) = WittVector.truncate N (x' a))
    (P : MvPolynomial α (WittVector p K))
    {j : ℕ} (hj : j < N) : (evalWittPolynomial p K x P).coeff j = (evalWittPolynomial p K x' P).coeff j := by
  have e : (WittVector.truncate N).comp (evalWittPolynomial p K x) =
      (WittVector.truncate N).comp (evalWittPolynomial p K x') :=
    MvPolynomial.ringHom_ext (fun w => by simp [evalWittPolynomial]) fun i => by simpa [evalWittPolynomial] using h i
  exact AdditionPullback.truncate_eq_iff_coeff.1 (RingHom.congr_fun e P) j hj

variable (p K n ι) in
def constantWittVariables2 : CoordinateFamily p ι (CoordPolynomial (WittCoordinatePolynomial K n ι) fun _ : ι => n) :=
  CoordinateFamily.map (C : WittCoordinatePolynomial K n ι →+* CoordPolynomial (WittCoordinatePolynomial K n ι) fun _ : ι => n) (wittVariables p (fun _ : ι => n) K)

variable (p K n ι) in
def translatedWittVariables2 : CoordinateFamily p ι (CoordPolynomial (WittCoordinatePolynomial K n ι) fun _ : ι => n) :=
  constantWittVariables2 p K n ι + wittVariables p (fun _ : ι => n) (WittCoordinatePolynomial K n ι)

theorem coeff_eval_lt (P : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j < n) :
    wittAdditionPullback p (fun _ : ι => n) K ((evalWittPolynomial p K (wittVariables p (fun _ : ι => n) K) P).coeff j) =
      (evalWittPolynomial p K (translatedWittVariables2 p K n ι) P).coeff j := by
  have h1 : wittAdditionPullback p (fun _ : ι => n) K ((evalWittPolynomial p K (wittVariables p (fun _ : ι => n) K) P).coeff j) =
      (WittVector.map (ev K (fun _ : ι => n) (translatedWittVariables2 p K n ι) :
          WittCoordinatePolynomial K n ι →+* CoordPolynomial (WittCoordinatePolynomial K n ι) fun _ : ι => n)
        (evalWittPolynomial p K (wittVariables p (fun _ : ι => n) K) P)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  rw [h1, map_eval_witt_polynomial4 _ (fun a => by simp)]
  exact coeff_eval_congr (fun l => truncate_map_ev_genericWitt (translatedWittVariables2 p K n ι) l) P hj

theorem eval_constantWittVariables (P : MvPolynomial ι (WittVector p K)) :
    evalWittPolynomial p K (constantWittVariables2 p K n ι) P =
      WittVector.map (C : WittCoordinatePolynomial K n ι →+* CoordPolynomial (WittCoordinatePolynomial K n ι) fun _ : ι => n)
          (evalWittPolynomial p K (wittVariables p (fun _ : ι => n) K) P) :=
  (map_eval_witt_polynomial4 _ (fun a => (MvPolynomial.algebraMap_apply a).symm) _ P).symm

theorem witt_mem_weight_one {m : ℕ} (a : WittVector p (CoordPolynomial (WittCoordinatePolynomial K n ι) fun _ : ι => n)) :
    WittAuxiliary.HasWittDegreeBound (wittCoeffFiltration p K n ι) 0 m a := fun j _ => mem_witt_coeff_filtration_iff.2 fun J => mem_scaled_filtration (by
  have := indexWeight_nonneg (p := p) (ω := 1) (fun _ => zero_le_one) J
  simpa using this)

omit [Fact p.Prime] in
theorem witt_variable_degree_bound2 {m : ℕ} (hm : m < n) (l : ι) :
    WittAuxiliary.HasWittDegreeBound (wittCoeffFiltration p K n ι) 1 m (wittVariables p (fun _ : ι => n) (WittCoordinatePolynomial K n ι) l) := fun j hj => by
  have hjn : j < n := lt_of_le_of_lt hj hm
  refine mem_witt_coeff_filtration_iff.2 fun J => ?_
  classical
  rw [AdditionPullback.wittVariables_coeff (dep := fun _ : ι => n) hjn, coeff_X]
  split_ifs with h
  · refine mem_scaled_filtration ?_
    rw [← h, index_weight_single_one4, coord_weight_eq_pow_mul]
    simp [AdditionPullback.mkCoord]
  · exact zero_mem _

theorem algebraMap_mem_filtration_zero (a : K) :
    algebraMap K (CoordPolynomial (WittCoordinatePolynomial K n ι) fun _ : ι => n) a ∈ (weightFiltration3 p K n ι).F 0 := mem_weightFiltration_iff2.2 fun J => by
  classical
  rw [MvPolynomial.algebraMap_apply, coeff_C]
  split_ifs with h
  · rw [← h, indexWeight_zero2, MvPolynomial.algebraMap_eq]; exact constant_mem_weight_at_most a (by simp)
  · exact zero_mem _

theorem constantVariable_degreeBound_taylor {m : ℕ} (hm : m < n) (l : ι) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration3 p K n ι) 1 m (constantWittVariables2 p K n ι l) :=
  fun j hj => by
    have hjn : j < n := lt_of_le_of_lt hj hm
    refine mem_weightFiltration_iff2.2 fun J => ?_
    classical
    simp only [constantWittVariables2, CoordinateFamily.map, WittVector.map_coeff,
        AdditionPullback.wittVariables_coeff (dep := fun _ : ι => n) hjn]
    rw [coeff_C]
    split_ifs with h
    · rw [← h, indexWeight_zero2, sub_zero]
      refine variable_mem_weight_at_most2 _ (le_of_eq ?_)
      rw [coord_weight_eq_pow_mul]; simp [AdditionPullback.mkCoord]
    · exact zero_mem _

theorem wittVar_mem_filtration {m : ℕ} (hm : m < n) (l : ι) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration3 p K n ι) 1 m (wittVariables p (fun _ : ι => n) (WittCoordinatePolynomial K n ι) l) := fun j hj => by
  have hjn : j < n := lt_of_le_of_lt hj hm
  refine mem_weightFiltration_iff2.2 fun J => ?_
  classical
  rw [AdditionPullback.wittVariables_coeff (dep := fun _ : ι => n) hjn, coeff_X]
  split_ifs with h
  · rw [← h, index_weight_single_one4, coord_weight_eq_pow_mul]
    exact one_mem_weight_at_most8 (by simp [AdditionPullback.mkCoord])
  · exact zero_mem _

theorem translatedVariable_degreeBound_taylor {m : ℕ} (hm : m < n) (l : ι) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration3 p K n ι) 1 m (translatedWittVariables2 p K n ι l) :=
  (constantVariable_degreeBound_taylor hm l).add (wittVar_mem_filtration hm l)

theorem witt_degree_bound_eval {m : ℕ} {z : ι → WittVector p (CoordPolynomial (WittCoordinatePolynomial K n ι) fun _ : ι => n)}
    (hz : ∀ l, WittAuxiliary.HasWittDegreeBound (weightFiltration3 p K n ι) 1 m (z l)) (c : ℕ) (P : MvPolynomial ι (WittVector p K))
    (hP : P.totalDegree ≤ c) : WittAuxiliary.HasWittDegreeBound (weightFiltration3 p K n ι) c m (evalWittPolynomial p K z P) := by
  classical
  rw [P.as_sum, map_sum]
  refine WittAuxiliary.HasWittDegreeBound.sum2 fun a ha => ?_
  rw [evalWittPolynomial, eval₂Hom_monomial]
  have h1 : WittAuxiliary.HasWittDegreeBound (weightFiltration3 p K n ι) 0 m (WittVector.map (algebraMap K _) (P.coeff a)) :=
    WittAuxiliary.HasWittDegreeBound.constantLift (fun w => algebraMap_mem_filtration_zero w) (P.coeff a)
  have h2 := has_witt_degree_bound_prod_pow3 (m := m) a.support z (fun l => a l) (γ := 1) fun l _ => hz l
  refine (h1.mul h2).mono witt_filtration_mono ?_
  have h3 : (∑ l ∈ a.support, a l) ≤ c := (le_totalDegree ha).trans hP
  have h4 : ((∑ l ∈ a.support, a l : ℕ) : ℤ) ≤ c := by exact_mod_cast h3
  linarith

theorem witt_eval_coeff_weight_bound {m : ℕ} (hm : m < n) (P : MvPolynomial ι (WittVector p K)) :
    WittAuxiliary.HasWittDegreeBound (wittCoeffFiltration p K n ι) 1 m (evalWittPolynomial p K (translatedWittVariables2 p K n ι) P - evalWittPolynomial p K
        (constantWittVariables2 p K n ι) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [evalWittPolynomial, eval₂Hom_C, sub_self]; exact WittAuxiliary.HasWittDegreeBound.zero_wittVector
  | add P Q hP hQ => rw [map_add, map_add, add_sub_add_comm]; exact hP.add hQ
  | mul_X P l hP =>
    have e : evalWittPolynomial p K (translatedWittVariables2 p K n ι) (P * X l) - evalWittPolynomial p K (constantWittVariables2 p K n ι) (P * X l) =
        evalWittPolynomial p K (translatedWittVariables2 p K n ι) P * wittVariables p (fun _ : ι => n) (WittCoordinatePolynomial K n ι) l +
          (evalWittPolynomial p K (translatedWittVariables2 p K n ι) P - evalWittPolynomial p K (constantWittVariables2 p K n ι) P) * constantWittVariables2 p K n
              ι l := by
      simp only [map_mul, evalWittPolynomial, eval₂Hom_X', translatedWittVariables2, Pi.add_apply]
      ring
    rw [e]
    exact (((witt_mem_weight_one _).mul (witt_variable_degree_bound2 hm l)).of_eq2 (zero_add 1)).add
      ((hP.mul (witt_mem_weight_one _)).of_eq2 (add_zero 1))

theorem coord_mem_relationEvalSubmodule {r : CoordinateFamily p κ (WittCoordinatePolynomial K n ι)} (i : κ) {j : ℕ} (hj : j < n) {lo hi e : ℝ}
    (hl : lo ≤ (p : ℝ) ^ j * weightScale p n) (hh : (p : ℝ) ^ j * weightScale p n ≤ hi) (he : 0 ≤ e) :
    (r i).coeff j ∈ weightBandSpace K r lo hi e := by
  have h1 : (r i).coeff j ∈ (weightAtLeast p (fun _ : κ => n) K 1 lo ⊓ weightAtMost p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap :=
    Submodule.mem_map.2 ⟨X (AdditionPullback.mkCoord i j hj), Submodule.mem_inf.2
      ⟨coord_variable_weight_ge _ (by rw [coord_weight_eq_pow_mul]; exact hl), variable_mem_weight_at_most2 _ (by rw [coord_weight_eq_pow_mul]; exact hh)⟩, by
        exact ev_X r _⟩
  have h := Submodule.mul_mem_mul h1 (one_mem_weight_at_most8 (p := p) (dep := fun _ : ι => n) (K := K)
      (ω := 1) he)
  rw [mul_one] at h
  exact h

theorem witt_coeff_mem_of_nonneg {r : CoordinateFamily p κ (WittCoordinatePolynomial K n ι)} {c : ℝ} (hc : 0 ≤ c) (i : κ) {j : ℕ}
    (hj : j < n) :
    (C ((r i).coeff j) : CoordPolynomial (WittCoordinatePolynomial K n ι) fun _ : ι => n) ∈ (wittDegreeFiltration K r c).F (1 * (p : ℤ) ^ j) :=
  mem_witt_filtration_iff.2 fun J => by
    classical
    rw [coeff_C]
    split_ifs with h
    · rw [← h, indexWeight_zero2, sub_zero, sub_zero]
      exact coord_mem_relationEvalSubmodule i hj (le_of_eq (by push_cast; ring)) (le_of_eq (by push_cast; ring))
        (mul_nonneg hc (mul_nonneg (by positivity) filtration_scale_nonneg))
    · exact zero_mem _

theorem totalDegree_coeff_le (F : κ → MvPolynomial ι (WittVector p K)) (c : ℕ)
    (hF : ∀ i, (F i).totalDegree ≤ c)
    (i : κ) {j : ℕ} (hj : j < n) :
    wittAdditionPullback p (fun _ : ι => n) K ((evalWittPolynomial p K (wittVariables p (fun _ : ι => n) K) (F i)).coeff j) ∈
      (wittDegreeFiltration K (fun i => evalWittPolynomial p K (wittVariables p (fun _ : ι => n) K) (F i)) c).F ((p : ℤ) ^ j) := by
  have hm : n - 1 < n := by omega
  have hjm : j ≤ n - 1 := by omega
  rw [coeff_eval_lt _ hj]
  have hT : WittAuxiliary.HasWittDegreeBound (weightFiltration3 p K n ι) c (n - 1)
      (evalWittPolynomial p K (translatedWittVariables2 p K n ι) (F i) - evalWittPolynomial p K (constantWittVariables2 p K n ι) (F i)) := by
    rw [sub_eq_add_neg]
    exact (witt_degree_bound_eval (translatedVariable_degreeBound_taylor hm) c _ (hF i)).add
      (witt_degree_bound_eval (constantVariable_degreeBound_taylor hm) c _ (hF i)).neg2
  have hG : WittAuxiliary.HasWittDegreeBound (wittDegreeFiltration K (fun i => evalWittPolynomial p K (wittVariables p (fun _ : ι => n) K) (F i)) c) 1 (n - 1)
      (evalWittPolynomial p K (translatedWittVariables2 p K n ι) (F i) - evalWittPolynomial p K (constantWittVariables2 p K n ι) (F i)) := fun j' hj' =>
    coeff_height_le (witt_eval_coeff_weight_bound hm (F i) j' hj') (hT j' hj') (by push_cast; ring) (by positivity)
  have hY : WittAuxiliary.HasWittDegreeBound (wittDegreeFiltration K (fun i => evalWittPolynomial p K (wittVariables p (fun _ : ι => n) K) (F i)) c) 1 (n - 1)
      (evalWittPolynomial p K (constantWittVariables2 p K n ι) (F i)) := fun j' hj' => by
    rw [eval_constantWittVariables, WittVector.map_coeff]
    exact witt_coeff_mem_of_nonneg (r := fun i => evalWittPolynomial p K (wittVariables p (fun _ : ι => n) K) (F i))
        (Nat.cast_nonneg c) i
      (by omega)
  have h := (hY.add hG) j hjm
  have e : evalWittPolynomial p K (constantWittVariables2 p K n ι) (F i) +
      (evalWittPolynomial p K (translatedWittVariables2 p K n ι) (F i) - evalWittPolynomial p K (constantWittVariables2 p K n ι) (F i)) =
      evalWittPolynomial p K (translatedWittVariables2 p K n ι) (F i) := by abel
  rw [e, one_mul] at h
  exact h

theorem substitution_weight_bound (F : κ → MvPolynomial ι (WittVector p K)) (c : ℕ)
    (hF : ∀ i, (F i).totalDegree ≤ c)
    (a : WittMultiIndex fun _ : κ => n) :
    wittAdditionPullback p (fun _ : ι => n) K
            (ev K (fun _ : κ => n) (fun i => evalWittPolynomial p K (wittVariables p (fun _ : ι => n) K) (F i))
                (monomial a 1)) ∈
      (wittDegreeFiltration K (fun i => evalWittPolynomial p K (wittVariables p (fun _ : ι => n) K) (F i)) c).F
        (∑ v ∈ a.support, (a v : ℤ) * (p : ℤ) ^ v.1.2) := by
  rw [ev, aeval_monomial, map_one, one_mul, map_finsuppProd]
  simp only [map_pow]
  exact weight_prod_pow_le _ a.support _ (fun v => a v) _ fun v _ =>
      totalDegree_coeff_le F c hF v.1.1 v.2

omit [Fact p.Prime] in
theorem index_weight_one_eq_sum_mul_unit_weight (a : WittMultiIndex fun _ : κ => n) :
    indexWeight p 1 a = ((∑ v ∈ a.support, (a v : ℤ) * (p : ℤ) ^ v.1.2 : ℤ) : ℝ) * weightScale p n := by
  rw [indexWeight, Finsupp.weight_apply, Finsupp.sum]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [coord_weight_eq_pow_mul]
  simp only [Pi.one_apply, one_mul, nsmul_eq_mul]
  ring

theorem D_monomial_mul_mem_relationEvalSubmodule [Fintype ι] (F : κ → MvPolynomial ι (WittVector p K)) (c k : ℕ)
    (t b : ℝ)
    (hF : ∀ i, (F i).totalDegree ≤ c) (I : WittMultiIndex fun _ : ι => n) (a : WittMultiIndex fun _ : κ => n)
    (hPowAux4 : t ≤ indexWeight p 1 a)
    (hak : indexWeight p 1 a ≤ k) {B : WittCoordinatePolynomial K n ι} (hB : B ∈ weightAtMost p (fun _ : ι => n) K 1 b) :
    D p K I (ev K (fun _ : κ => n) (fun i => evalWittPolynomial p K (wittVariables p (fun _ : ι => n) K) (F i))
        (monomial a 1) * B) ∈
      weightBandSpace K (fun i => evalWittPolynomial p K (wittVariables p (fun _ : ι => n) K) (F i)) (t - indexWeight p 1 I) k
          (b + c * k) := by
  classical
  rw [diff_mul]
  refine sum_mem fun x hx => ?_
  have hx' : indexWeight p 1 x.1 + indexWeight p 1 x.2 = indexWeight p 1 I := by
    rw [← index_weight_add5, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
  have h1 := mem_witt_filtration_iff.1 (substitution_weight_bound F c hF a) x.1
  rw [← index_weight_one_eq_sum_mul_unit_weight] at h1
  have h3 := weight_bound_mem h1 (deriv_mem_weightedDegLe x.2 hB)
  have hx1 : 0 ≤ indexWeight p 1 x.1 := indexWeight_nonneg (ω := 1) (fun _ => zero_le_one) _
  have hx2 : 0 ≤ indexWeight p 1 x.2 := indexWeight_nonneg (ω := 1) (fun _ => zero_le_one) _
  have hMulWeightLe : (c : ℝ) * indexWeight p 1 a ≤ c * k := mul_le_mul_of_nonneg_left hak (Nat.cast_nonneg c)
  exact interval_bound_mono (by linarith) hak (by linarith) h3

end WittLifts2

end ArithmeticCore.UniformSelection.IsSplitGadget.RelationFiltrations

namespace ArithmeticCore.UniformSelection.IsSplitGadget
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.WittPolynomialInputs RelationFiltrations

theorem witt_coordinate_degree_bound : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
    HasRelationDerivativeBound p K n := by
  intro p _ K _ _ n ι κ _ _ F c k t b I A hF hA
  classical
  refine Submodule.mul_induction_on hA (fun x hx y hy => ?_) fun x y hx hy => ?_
  · obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hx
    rw [Q.as_sum, map_sum, Finset.sum_mul, map_sum]
    refine sum_mem fun a ha => ?_
    have e : monomial a (Q.coeff a) = Q.coeff a • monomial a 1 := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [e, map_smul, smul_mul_assoc, map_smul]
    exact Submodule.smul_mem _ _ (D_monomial_mul_mem_relationEvalSubmodule F c k t b hF I a
      (mem_weightAtLeast_iff.1 (Submodule.mem_inf.1 hQ).1 a ha) (mem_weightAtMost_iff.1 (Submodule.mem_inf.1 hQ).2 a ha) hy)
  · rw [map_add]; exact add_mem hx hy

end ArithmeticCore.UniformSelection.IsSplitGadget
