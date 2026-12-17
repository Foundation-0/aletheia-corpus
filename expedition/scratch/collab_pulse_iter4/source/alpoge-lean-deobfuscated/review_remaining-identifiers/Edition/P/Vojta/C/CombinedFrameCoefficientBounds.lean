/- Reading edition
Defines coefficients obtained by substituting a combined frame into a weighted component
of a shifted Witt polynomial, bounds their weights, and proves conditional nonvanishing.
-/

import P.Vojta.W.WittSubstitutionAndLeadingCoefficients

section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses.AdaptedRescalingRepresentation
open MvPolynomial WittAuxiliary AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.UniformSelection.AuxVar
    ArithmeticCore.UniformSelection.Approximation3 ArithmeticCore.V.Vojta
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial evalWittPolynomial)
open ArithmeticCore.UniformSelection.Core (WittCoeffAgreement2)
open Fintype (card)

section Section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def adaptedMatrix {σ S : Type} [DecidableEq σ] [CommRing S] {r' r : ℕ}
    (x : CoordinateFamily p (σ ⊕ Fin r) S) (ν : (σ ⊕ Fin r) × Fin r' → WittVector p S) :
    σ ⊕ Fin r → Fin r' ⊕ Fin r → S :=
  fun l => Sum.elim (fun a => (x l).coeff 0 * (ν (l, a)).coeff 0)
    fun k => if l = .inr k then (x (.inr k)).coeff 0 else 0

def baseVariables2 (K σ : Type) [Field K] (r' r : ℕ) :
    CoordinateFamily p (σ ⊕ Fin r) (CoordPolynomial K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) :=
  fun l => wittVariables p _ K (.inl l)

def directionVariables (K σ : Type) [Field K] (r' r : ℕ) :
    (σ ⊕ Fin r) × Fin r' → WittVector p (CoordPolynomial K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) :=
  fun la => wittVariables p _ K (.inr la)

def adaptedCoeff (K σ : Type) [Field K] [DecidableEq σ] (r' r w : ℕ) (Q : WittCoordinatePolynomial K (m + 1) (σ ⊕ Fin r))
    (I : WittMultiIndex fun _ : Fin r' ⊕ Fin r => m + 1) :
    CoordPolynomial K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1 :=
  (ratio_scalar_descends p m (adaptedMatrix (baseVariables2 (p := p) (m := m) K σ r' r) (directionVariables K σ r' r))
    (coordinateSubmodule p m w (shift p m (baseVariables2 K σ r' r) Q))).coeff I

lemma ev_adaptedCoeff {K Ω σ : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq σ]
    {r' r : ℕ} (w : ℕ) (Q : WittCoordinatePolynomial K (m + 1) (σ ⊕ Fin r)) (I : WittMultiIndex fun _ : Fin r' ⊕ Fin r => m + 1)
    (x : CoordinateFamily p (σ ⊕ Fin r) Ω) (ν : (σ ⊕ Fin r) × Fin r' → WittVector p Ω) :
    ev K _ (Sum.elim x ν) (adaptedCoeff (p := p) (m := m) K σ r' r w Q I) =
      (ratio_scalar_descends p m (adaptedMatrix x ν) (coordinateSubmodule p m w (shift p m x Q))).coeff I := by
  classical
  set φ := ev K (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) (Sum.elim x ν) with hφ
  have hu : ∀ (v : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r') (j : ℕ), j < m + 1 →
      φ ((wittVariables p (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) K v).coeff j) =
        (Sum.elim x ν v).coeff j := by
    intro v j hj
    have hX : (wittVariables p (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) K v).coeff j =
        X (⟨(v, j), hj⟩ : CoordIndex fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) := by
      simp only [AuxiliaryTheory.CoordinateModels.WittPolynomials.wittVariables, WittVector.coeff_mk, hj, ↓reduceDIte]
      rfl
    rw [hX, hφ]
    exact AuxiliaryTheory.CoordinateModels.WittPolynomials.ev_X (p := p) (K := K) (Sum.elim x ν) _
  have hcols : (fun l k => (φ : _ →+* Ω)
      (adaptedMatrix (baseVariables2 (p := p) (m := m) K σ r' r) (directionVariables K σ r' r) l k)) =
      adaptedMatrix x ν := by
    funext l k
    rcases k with a | k
    · simp only [adaptedMatrix, Sum.elim_inl, baseVariables2, directionVariables, RingHom.coe_coe, map_mul]
      rw [hu _ 0 (Nat.succ_pos m), hu _ 0 (Nat.succ_pos m)]
      rfl
    · simp only [adaptedMatrix, Sum.elim_inr, baseVariables2, RingHom.coe_coe]
      split_ifs
      · rw [hu _ 0 (Nat.succ_pos m)]
        rfl
      · exact map_zero _
  have hshift : shift p m (CoordinateFamily.map (φ : _ →+* Ω) (baseVariables2 (p := p) (m := m) K σ r' r)) Q =
      shift p m x Q := by
    refine witt_eval_coeff_congr (fun l j hj => ?_) Q
    simp only [CoordinateFamily.map, baseVariables2, WittVector.map_coeff, RingHom.coe_coe]
    rw [hu _ j hj]
    rfl
  have h1 : φ (adaptedCoeff (p := p) (m := m) K σ r' r w Q I) =
      ((ratio_scalar_descends p m (adaptedMatrix (baseVariables2 (p := p) (m := m) K σ r' r) (directionVariables K σ r' r))
        (coordinateSubmodule p m w (shift p m (baseVariables2 K σ r' r) Q))).map (φ : _ →+* Ω)).coeff I :=
    (coeff_map _ _ _).symm
  rw [h1, map_witt_substitution, coordinateSubmodule_map, evalWitt_algHom φ, hshift, hcols]

lemma mem_weightAtMost_mono4 {ι K : Type} [CommRing K] {dep : ι → ℕ} {γ γ' : ℝ} (h : γ ≤ γ')
    {f : CoordPolynomial K dep} (hf : f ∈ weightAtMost p dep K 1 γ) : f ∈ weightAtMost p dep K 1 γ' := by
  rw [mem_weightAtMost_iff] at hf ⊢
  exact fun a ha => (hf a ha).trans h

omit [Fact p.Prime] in
lemma unit_index_weight_nonneg {ι : Type} {dep : ι → ℕ} (a : WittMultiIndex dep) :
    0 ≤ indexWeight p (1 : ι → ℝ) a := by
  rw [indexWeight, Finsupp.weight_apply]
  exact Finset.sum_nonneg fun v _ => by
    simp only [Pi.one_apply, one_mul, coordWeight, nsmul_eq_mul]
    positivity

lemma one_mem_weightAtMost4 {ι K : Type} [CommRing K] {dep : ι → ℕ} :
    (1 : CoordPolynomial K dep) ∈ weightAtMost p dep K 1 0 := by
  rw [mem_weightAtMost_iff]
  intro a ha
  have : a = 0 := by
    have h1 : (1 : CoordPolynomial K dep) = monomial 0 1 := rfl
    rw [h1] at ha
    simpa using support_monomial_subset ha
  subst this
  simp [indexWeight]

lemma pow_mem_weightAtMost4 {ι K : Type} [CommRing K] {dep : ι → ℕ} {γ : ℝ} {f : CoordPolynomial K dep}
    (hf : f ∈ weightAtMost p dep K 1 γ) (n : ℕ) : f ^ n ∈ weightAtMost p dep K 1 (n * γ) := by
  induction n with
  | zero => simpa using one_mem_weightAtMost4
  | succ n ih =>
    rw [pow_succ]
    have := mul_mem_weightAtMost ih hf
    convert this using 2
    push_cast
    ring

lemma X_mem_weightAtMost_of_coord_zero {ι K : Type} [CommRing K] (v : CoordIndex fun _ : ι => m + 1)
    (hWitness : v.1.2 = 0) : (X v : CoordPolynomial K fun _ : ι => m + 1) ∈ weightAtMost p _ K 1 (1 / (p : ℝ) ^ m) := by
  rw [mem_weightAtMost_iff]
  intro a ha
  have : a = Finsupp.single v 1 := by simpa using support_monomial_subset ha
  subst this
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum_single_index, Pi.one_apply, one_mul, coordWeight, hWitness,
    one_smul, zero_add, pow_one, zero_smul]
  rw [pow_succ]
  field_simp
  rfl

lemma coeff_mul_mem_weightAtMost {ι κ K : Type} [CommRing K] {dep : ι → ℕ}
    {F G : CoordPolynomial (CoordPolynomial K dep) fun _ : κ => m + 1} {γ γ' : ℝ} (hF : ∀ b, F.coeff b ∈ weightAtMost p dep K 1 γ)
    (hG : ∀ b, G.coeff b ∈ weightAtMost p dep K 1 γ') : ∀ b, (F * G).coeff b ∈ weightAtMost p dep K 1 (γ + γ') := by
  classical
  intro b
  rw [coeff_mul]
  exact Submodule.sum_mem _ fun x _ => mul_mem_weightAtMost (hF _) (hG _)

lemma coeff_one_mem_weightAtMost {ι κ K : Type} [CommRing K] {dep : ι → ℕ} :
    ∀ b, (1 : CoordPolynomial (CoordPolynomial K dep) fun _ : κ => m + 1).coeff b ∈ weightAtMost p dep K 1 0 := by
  classical
  intro b
  rw [coeff_one]
  split_ifs
  · exact one_mem_weightAtMost4
  · exact Submodule.zero_mem _

lemma coeff_pow_mem_weightAtMost {ι κ K : Type} [CommRing K] {dep : ι → ℕ}
    {F : CoordPolynomial (CoordPolynomial K dep) fun _ : κ => m + 1} {γ : ℝ} (hF : ∀ b, F.coeff b ∈ weightAtMost p dep K 1 γ) (n : ℕ) :
    ∀ b, (F ^ n).coeff b ∈ weightAtMost p dep K 1 (n * γ) := by
  induction n with
  | zero => simpa using coeff_one_mem_weightAtMost (p := p) (m := m)
  | succ n ih =>
    rw [pow_succ]
    intro b
    have := coeff_mul_mem_weightAtMost ih hF b
    convert this using 2
    push_cast
    ring

lemma coeff_prod_mem_weightAtMost {ι κ K α : Type} [CommRing K] {dep : ι → ℕ}
    (s : Finset α) (F : α → CoordPolynomial (CoordPolynomial K dep) fun _ : κ => m + 1) (γ : α → ℝ)
    (hF : ∀ i ∈ s, ∀ b, (F i).coeff b ∈ weightAtMost p dep K 1 (γ i)) :
    ∀ b, (∏ i ∈ s, F i).coeff b ∈ weightAtMost p dep K 1 (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeff_one_mem_weightAtMost (p := p) (m := m)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact coeff_mul_mem_weightAtMost (hF i (Finset.mem_insert_self i s))
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

lemma ev_baseVariables_mem_weightAtMost {K σ : Type} [Field K] {r' r : ℕ} {γ : ℝ}
    {f : CoordPolynomial K fun _ : σ ⊕ Fin r => m + 1} (hf : f ∈ weightAtMost p _ K 1 γ) :
    ev K _ (baseVariables2 (p := p) (m := m) K σ r' r) f ∈ weightAtMost p _ K 1 γ := by
  let φ : (CoordIndex fun _ : σ ⊕ Fin r => m + 1) →
      CoordIndex fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1 :=
    fun v => ⟨(.inl v.1.1, v.1.2), v.2⟩
  have hφ : Function.Injective φ := by
    intro v w h
    apply Subtype.ext
    have h' := congrArg Subtype.val h
    simp only [φ, Prod.mk.injEq, Sum.inl.injEq] at h'
    exact Prod.ext h'.1 h'.2
  have he : ev K _ (baseVariables2 (p := p) (m := m) K σ r' r) f = rename φ f := by
    have : ev K _ (baseVariables2 (p := p) (m := m) K σ r' r) = rename φ := by
      apply MvPolynomial.algHom_ext
      intro v
      rw [AuxiliaryTheory.CoordinateModels.WittPolynomials.ev_X, rename_X]
      simp only [baseVariables2, AuxiliaryTheory.CoordinateModels.WittPolynomials.wittVariables, WittVector.coeff_mk]
      split_ifs with h
      · rfl
      · exact absurd v.2 h
    rw [this]
  classical
  rw [he, mem_weightAtMost_iff]
  rw [mem_weightAtMost_iff] at hf
  intro a ha
  rw [support_rename_of_injective hφ, Finset.mem_image] at ha
  obtain ⟨c, hc, rfl⟩ := ha
  refine le_trans (le_of_eq ?_) (hf c hc)
  simp only [indexWeight, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  rfl

lemma D_mem_weightAtMost_of_slotDegree_le {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] (d : ℕ)
    (Q : CoordPolynomial K fun _ : ι => m + 1) (hQ : ∀ b ∈ Q.support, ∀ l, slotDegree p b l ≤ (d + 1) * p ^ m)
    (a : WittMultiIndex fun _ : ι => m + 1) :
    AuxiliaryTheory.CoordinateModels.WittPolynomials.D p K a Q ∈
      weightAtMost p _ K 1 (((card ι * (d + 1) : ℕ) : ℝ) - indexWeight p 1 a) := by
  rw [mem_weightAtMost_iff]
  intro c hc
  obtain ⟨b, hb, hbAux⟩ := slot_degree_of_mem_diff_support hc
  rw [indexWeight_eq_sum, indexWeight_eq_sum]
  have hsum : ∑ i, slotDegree p b i = ∑ i, slotDegree p c i + ∑ i, slotDegree p a i := by
    rw [hbAux]; simp [Finset.sum_add_distrib]
  have hb' : ∑ i, slotDegree p b i ≤ card ι * ((d + 1) * p ^ m) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset ι) (slotDegree p b) ((d + 1) * p ^ m)
      (fun i _ => hQ b hb i)
    simpa using this
  have hp : (0 : ℝ) < (p : ℝ) ^ m := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  rw [div_le_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
  have h1 : ((∑ i, slotDegree p c i : ℕ) : ℝ) + ((∑ i, slotDegree p a i : ℕ) : ℝ) ≤
      ((card ι * ((d + 1) * p ^ m) : ℕ) : ℝ) := by
    exact_mod_cast hsum ▸ hb'
  push_cast at h1 ⊢
  nlinarith

lemma coeff_zero_wittVariables_mem_weightAtMost {ι K : Type} [Field K] (i : ι) :
    (wittVariables p (fun _ : ι => m + 1) K i).coeff 0 ∈ weightAtMost p _ K 1 (1 / (p : ℝ) ^ m) := by
  have : (wittVariables p (fun _ : ι => m + 1) K i).coeff 0 = X ⟨(i, 0), Nat.succ_pos m⟩ := by
    simp [AuxiliaryTheory.CoordinateModels.WittPolynomials.wittVariables, WittVector.coeff_mk]
  rw [this]
  exact X_mem_weightAtMost_of_coord_zero _ rfl

lemma adaptedMatrix_entry_mem_weightAtMost {K σ : Type} [Field K] [DecidableEq σ] {r' r : ℕ}
    (l : σ ⊕ Fin r) (k : Fin r' ⊕ Fin r) :
    adaptedMatrix (baseVariables2 (p := p) (m := m) K σ r' r) (directionVariables K σ r' r) l k ∈
      weightAtMost p _ K 1 (2 / (p : ℝ) ^ m) := by
  rcases k with a | k
  · have := mul_mem_weightAtMost (coeff_zero_wittVariables_mem_weightAtMost (p := p) (m := m) (K := K) (Sum.inl l))
      (coeff_zero_wittVariables_mem_weightAtMost (p := p) (m := m) (K := K) (Sum.inr (l, a)))
    refine mem_weightAtMost_mono4 (le_of_eq ?_) this
    ring
  · simp only [adaptedMatrix, Sum.elim_inr]
    split_ifs
    · refine mem_weightAtMost_mono4 ?_ (coeff_zero_wittVariables_mem_weightAtMost (p := p) (m := m) (K := K) _)
      have : (0 : ℝ) ≤ 1 / (p : ℝ) ^ m := by positivity
      have h2 : 2 / (p : ℝ) ^ m = 2 * (1 / (p : ℝ) ^ m) := by ring
      linarith
    · exact Submodule.zero_mem _

omit [Fact p.Prime] in
lemma coeff_C_mul_X_mem_weightAtMost {ι κ K : Type} [CommRing K] {dep : ι → ℕ} {γ : ℝ} {c : CoordPolynomial K dep}
    (hc : c ∈ weightAtMost p dep K 1 γ) (w : CoordIndex fun _ : κ => m + 1) (b : WittMultiIndex fun _ : κ => m + 1) :
    (C c * X w : CoordPolynomial (CoordPolynomial K dep) fun _ : κ => m + 1).coeff b ∈ weightAtMost p dep K 1 γ := by
  classical
  rw [coeff_C_mul, coeff_X]
  split_ifs
  · rw [mul_one]; exact hc
  · rw [mul_zero]; exact Submodule.zero_mem _

lemma coeff_adapted_linear_form_mem_weightAtMost {K σ : Type} [Field K] [DecidableEq σ] {r' r : ℕ}
    (v : CoordIndex fun _ : σ ⊕ Fin r => m + 1) (b : WittMultiIndex fun _ : Fin r' ⊕ Fin r => m + 1) :
    (∑ k, C (adaptedMatrix (baseVariables2 (p := p) (m := m) K σ r' r) (directionVariables K σ r' r) v.1.1 k ^
        p ^ v.1.2) * (X ⟨(k, v.1.2), v.2⟩ : CoordPolynomial _ fun _ : Fin r' ⊕ Fin r => m + 1)).coeff b ∈
      weightAtMost p _ K 1 (2 * coordWeight p v) := by
  rw [coeff_sum]
  refine Submodule.sum_mem _ fun k _ => coeff_C_mul_X_mem_weightAtMost ?_ _ _
  refine mem_weightAtMost_mono4 (le_of_eq ?_) (pow_mem_weightAtMost4 (adaptedMatrix_entry_mem_weightAtMost v.1.1 k) _)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [coordWeight]
  push_cast
  rw [pow_succ, pow_succ]
  field_simp

lemma coeff_adapted_substitution_mem_weightAtMost {K σ : Type} [Field K] [DecidableEq σ] {r' r : ℕ} {θ : ℝ}
    (F : CoordPolynomial (CoordPolynomial K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) fun _ : σ ⊕ Fin r => m + 1)
    (hF : ∀ a, F.coeff a ∈ weightAtMost p _ K 1 (θ - indexWeight p 1 a)) (hIndexWeightEq : ∀ a ∈ F.support, indexWeight p 1 a ≤ θ)
    (I : WittMultiIndex fun _ : Fin r' ⊕ Fin r => m + 1) :
    (ratio_scalar_descends p m (adaptedMatrix (baseVariables2 (p := p) (m := m) K σ r' r) (directionVariables K σ r' r))
      F).coeff I ∈
      weightAtMost p _ K 1 (2 * θ) := by
  classical
  rw [F.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ratio_scalar_descends, aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  have hSupportSum := coeff_prod_mem_weightAtMost (p := p) (m := m) (K := K) a.support _ (fun v => a v * (2 * coordWeight p v))
    (fun v _ => coeff_pow_mem_weightAtMost (coeff_adapted_linear_form_mem_weightAtMost (K := K) (σ := σ) (r' := r') (r := r) v) (a v))
  have hC : ∀ b, (C (F.coeff a) : CoordPolynomial _ fun _ : Fin r' ⊕ Fin r => m + 1).coeff b ∈
      weightAtMost p _ K 1 (θ - indexWeight p 1 a) := by
    intro b
    rw [coeff_C]
    split_ifs
    · exact hF a
    · exact Submodule.zero_mem _
  have := coeff_mul_mem_weightAtMost hC hSupportSum I
  refine mem_weightAtMost_mono4 ?_ this
  have hsum : ∑ v ∈ a.support, (a v : ℝ) * (2 * coordWeight p v) = 2 * indexWeight p 1 a := by
    simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hsum]
  have := hIndexWeightEq a ha
  linarith

lemma adaptedCoeff_mem_weightAtMost {K σ : Type} [Field K] [Fintype σ] [DecidableEq σ] {r' r : ℕ}
    (D w : ℕ) (Q : WittCoordinatePolynomial K (m + 1) (σ ⊕ Fin r))
    (hQ : ∀ a ∈ Q.support, ∀ l, slotDegree p a l ≤ (D + 1) * p ^ m)
    (I : WittMultiIndex fun _ : Fin r' ⊕ Fin r => m + 1) :
    adaptedCoeff (p := p) (m := m) K σ r' r w Q I ∈
      weightAtMost p _ K 1 (3 * (card (σ ⊕ Fin r) * (D + 1)) : ℕ) := by
  classical
  have hCardMulNonneg : (0 : ℝ) ≤ ((card (σ ⊕ Fin r) * (D + 1) : ℕ) : ℝ) := by positivity
  have hF : ∀ a, (coordinateSubmodule p m w (shift p m (baseVariables2 (p := p) (m := m) K σ r' r) Q)).coeff a ∈
      weightAtMost p _ K 1 (((card (σ ⊕ Fin r) * (D + 1) : ℕ) : ℝ) - indexWeight p 1 a) := by
    intro a
    rw [coordinateSubmodule, coeff_weightedHomogeneousComponent]
    split_ifs
    · rw [coeff_shift_eq_ev_D]
      exact ev_baseVariables_mem_weightAtMost (D_mem_weightAtMost_of_slotDegree_le D Q hQ a)
    · exact Submodule.zero_mem _
  have hIndexWeightEq : ∀ a ∈ (coordinateSubmodule p m w (shift p m (baseVariables2 (p := p) (m := m) K σ r' r) Q)).support,
      indexWeight p 1 a ≤ ((card (σ ⊕ Fin r) * (D + 1) : ℕ) : ℝ) := by
    intro a ha
    have hCoeffNeZero := mem_support_iff.mp ha
    have h := hF a
    rw [mem_weightAtMost_iff] at h
    obtain ⟨c, hc⟩ : ((coordinateSubmodule p m w (shift p m (baseVariables2 (p := p) (m := m) K σ r' r) Q)).coeff
        a).support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr fun h => hCoeffNeZero (support_eq_empty.mp h)
    have := h c hc
    have := unit_index_weight_nonneg (p := p) c
    linarith
  refine mem_weightAtMost_mono4 ?_ (coeff_adapted_substitution_mem_weightAtMost _ hF hIndexWeightEq I)
  push_cast
  push_cast at hCardMulNonneg
  linarith

lemma linearSubstitution_identity {ι S : Type} [Fintype ι] [DecidableEq ι] [CommRing S]
    (P : CoordPolynomial S fun _ : ι => m + 1) :
    ratio_scalar_descends p m (fun l k : ι => if l = k then (1 : S) else 0) P = P := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h : ratio_scalar_descends p m (fun l k : ι => if l = k then (1 : S) else 0) = AlgHom.id S _ := by
    apply MvPolynomial.algHom_ext
    intro v
    simp only [ratio_scalar_descends, aeval_X, AlgHom.id_apply]
    rw [Finset.sum_eq_single v.1.1]
    · simp
      rfl
    · intro k _ hk
      simp [Ne.symm hk, hp]
    · simp
  rw [h]
  rfl

lemma adapted_substitution_ne_zero_of_ne_zero (hInv : CoordinateSubmoduleTranslationInvariance) {K Ω σ κ :
    Type} [Field K] [CharP K p] [Field Ω]
    [Algebra K Ω] [Finite σ] [DecidableEq σ] [Fintype κ] {r' r : ℕ}
    (Q : WittCoordinatePolynomial K (m + 1) (σ ⊕ Fin r)) (x : CoordinateFamily p (σ ⊕ Fin r) Ω) (A : σ ⊕ Fin r → κ → Ω)
    (ν : (σ ⊕ Fin r) × Fin r' → WittVector p Ω) (w : ℕ) (hx : ∀ l, (x l).coeff 0 ≠ 0)
    (hw : RationalPairAbove p m w (shift p m x Q)) (hSmall16 : HasWeightedApproximation p m K x fun l k => (x l).coeff 0 * A l k)
    (hSpanning : ∀ z : σ → Ω, ∃ (b : κ → Ω) (b' : Fin r' → Ω),
      ∀ s, z s = ∑ k, A (.inl s) k * b k + ∑ a, (ν (.inl s, a)).coeff 0 * b' a)
    (hP : coordinateSubmodule p m w (shift p m x Q) ≠ 0) :
    ratio_scalar_descends p m (adaptedMatrix x ν) (coordinateSubmodule p m w (shift p m x Q)) ≠ 0 := by
  have := Fintype.ofFinite σ
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  intro hT
  apply hP
  choose basisCoeff auxCoeff2 hCoeffSpec5 using fun l' : σ ⊕ Fin r => hSpanning fun s =>
    (if (Sum.inl s : σ ⊕ Fin r) = l' then (1 : Ω) else 0) / (x (.inl s)).coeff 0
  let blockMap : Fin r' ⊕ Fin r → σ ⊕ Fin r → Ω := fun a l' => Sum.elim (fun a => auxCoeff2 l' a)
    (fun k => (if (Sum.inr k : σ ⊕ Fin r) = l' then (1 : Ω) else 0) / (x (.inr k)).coeff 0 -
      ∑ a, (ν (.inr k, a)).coeff 0 * auxCoeff2 l' a - ∑ k', A (.inr k) k' * basisCoeff l' k') a
  let b : κ → σ ⊕ Fin r → Ω := fun k l' => basisCoeff l' k
  have hDeltaEqSum : ∀ l l', (if l = l' then (1 : Ω) else 0) = ∑ a, adaptedMatrix x ν l a * blockMap a l' +
      ∑ k, algebraMap Ω Ω ((x l).coeff 0 * A l k) * b k l' := by
    intro l l'
    rcases l with s | k
    · have h := hCoeffSpec5 l' s
      have hx0 := hx (.inl s)
      simp only [adaptedMatrix, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, blockMap, b,
        reduceCtorEq, ite_false, zero_mul, Finset.sum_const_zero, add_zero,
        Algebra.algebraMap_self, RingHom.id_apply]
      have e1 : ∑ a, (x (.inl s)).coeff 0 * (ν (.inl s, a)).coeff 0 * auxCoeff2 l' a +
          ∑ k, (x (.inl s)).coeff 0 * A (.inl s) k * basisCoeff l' k = (x (.inl s)).coeff 0 *
          (∑ k, A (.inl s) k * basisCoeff l' k + ∑ a, (ν (.inl s, a)).coeff 0 * auxCoeff2 l' a) := by
        simp only [mul_add, Finset.mul_sum, mul_assoc]
        ring
      rw [e1, ← h]
      field_simp
    · have hx0 := hx (.inr k)
      simp only [adaptedMatrix, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, blockMap, b,
        Algebra.algebraMap_self, RingHom.id_apply, Sum.inr.injEq, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      field_simp
      simp only [Finset.mul_sum, mul_assoc]
      ring
  have key := hInv p m K Ω (σ ⊕ Fin r) κ (σ ⊕ Fin r) Q x (fun l k => (x l).coeff 0 * A l k) w hw
    hSmall16 Ω (fun l l' => ∑ a, adaptedMatrix x ν l a * blockMap a l') b
  have hBlockProductEq : (fun l a => ∑ a', adaptedMatrix x ν l a' * blockMap a' a +
      ∑ k, algebraMap Ω Ω ((fun l k => (x l).coeff 0 * A l k) l k) * b k a) =
      fun l k => if l = k then (1 : Ω) else 0 := by
    funext l a
    exact (hDeltaEqSum l a).symm
  rw [hBlockProductEq, Algebra.algebraMap_self, MvPolynomial.map_id, linearSubstitution_identity,
      ← linearSubstitution_comp, hT, map_zero] at key
  exact key
end Section

end ArithmeticCore.V.FourPointHypotheses.AdaptedRescalingRepresentation
