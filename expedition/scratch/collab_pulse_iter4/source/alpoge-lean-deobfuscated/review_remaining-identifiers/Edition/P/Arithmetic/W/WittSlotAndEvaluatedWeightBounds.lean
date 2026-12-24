/- Reading edition
Uses two coefficientwise filtrations to bound auxiliary monomial weights by selected slot
degrees and control substitution coefficients through weighted span and degree estimates.
-/

import P.Arithmetic.W.WittGroundRelationFiltration
import P.Arithmetic.W.WittSpecialisationAndIndexBounds

noncomputable section
namespace ArithmeticCore.FixedDegree2.WittGroundRelation
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial evalWittPolynomial)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)
open Fintype (card)

section OrderedLevels
variable {K S μ : Type} [Field K] [CommRing S] [Algebra K S]

def scaledWeightFiltration6 (L : ℤ) (n : ℤ) (U : ℕ) : Submodule K S :=
  if L * U ≤ n then ⊤ else ⊥

private theorem mem_weighted_coeff_submodule_iff {p m : ℕ} {Ψ : ℤ → ℕ → Submodule K S} {n : ℤ}
    {f : CoordPolynomial S fun _ : μ => m + 1} :
    f ∈ coeffwiseFiltration p m Ψ n ↔
      ∀ d, f.coeff d ∈ Ψ n (Finsupp.weight (fun v : CoordIndex fun _ : μ => m + 1 => p ^ v.1.2) d) :=
  Iff.rfl

theorem scaled_weight_filtration_laws (p m : ℕ) (L : ℤ) :
    IsMultiplicativeFiltration (coeffwiseFiltration (μ := μ) p m (scaledWeightFiltration6 (K := K) (S := S) L)) := by
  refine coeffwiseFiltration_isMultiplicative (fun U a b hab => ?_) ?_ (fun a b U U' => ?_)
  · unfold scaledWeightFiltration6
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans hab) h2
    · exact bot_le
    · exact le_rfl
  · simp [scaledWeightFiltration6]
  · unfold scaledWeightFiltration6
    split_ifs with h1 h2 h3 <;> simp_all
    push_cast
    linarith

theorem C_mem_filtration {p m : ℕ} {L n : ℤ} (hn : 0 ≤ n) (s : S) :
    (C s : CoordPolynomial S fun _ : μ => m + 1) ∈ coeffwiseFiltration p m (scaledWeightFiltration6 (K := K) L) n := by
  classical
  rw [mem_weighted_coeff_submodule_iff]
  intro d
  rw [coeff_C]
  split_ifs with h
  · subst h
    simp [scaledWeightFiltration6, hn]
  · exact zero_mem _

theorem X_mem_coeffwiseFiltration {p m : ℕ} {L n : ℤ} (v : CoordIndex fun _ : μ => m + 1)
    (hn : L * p ^ v.1.2 ≤ n) :
    (X v : CoordPolynomial S fun _ : μ => m + 1) ∈ coeffwiseFiltration p m (scaledWeightFiltration6 (K := K) L) n := by
  classical
  rw [mem_weighted_coeff_submodule_iff]
  intro d
  rw [coeff_X']
  split_ifs with h
  · subst h
    simp [scaledWeightFiltration6, Finsupp.weight_single, hn]
  · exact zero_mem _
end OrderedLevels

section Frame
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype σ] [Fintype ν] [Fintype κ] [DecidableEq κ]

def selectedSlotWeight (A : Finset κ) (L : ℤ) (v : CoordIndex fun _ : κ => m + 1) : ℤ :=
  if v.1.1 ∈ A then L * p ^ v.1.2 else 0

theorem weight_eq_mul_sum_slotDegree (A : Finset κ) (L : ℤ) (I : WittMultiIndex fun _ : κ => m + 1) :
    Finsupp.weight (selectedSlotWeight (p := p) A L) I = L * ∑ a ∈ A, (slotDegree p I a : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, slotDegree, Nat.cast_sum, Finset.mul_sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [selectedSlotWeight, Nat.cast_mul, Nat.cast_ite, Nat.cast_pow, Nat.cast_zero, mul_ite,
    mul_zero]
  rw [Finset.sum_ite_eq, nsmul_eq_mul]
  split_ifs <;> ring

theorem ground_relation_of_double_constants {R : Type} [CommRing R] {L : ℤ} {A : Finset κ}
    (f : R →+* AuxiliaryWittPolynomial2 m S ν κ A) (hf : ∀ r, ∃ s : S, f r = C (C s)) (y : WittVector p R) :
    HasWittFiltrationBound p m (coeffwiseFiltration (μ := ν × A) p m (scaledWeightFiltration6 (K := K) L)) (selectedSlotWeight (p := p) A L) 0
      (WittVector.map f y) := by
  classical
  intro j _ I
  rw [WittVector.map_coeff]
  obtain ⟨s, hs⟩ := hf (y.coeff j)
  rw [hs, coeff_C]
  split_ifs with h
  · subst h
    refine C_mem_filtration ?_ s
    simp only [map_zero, zero_sub]
    have : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
    linarith
  · exact zero_mem _

theorem ground_relation_selected_slots (hSub : WittFiltrationCriterion) (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : CoordinateFamily p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) {L : ℤ}
    (hL : 0 ≤ L) (l : σ ⊕ ν) :
    HasWittFiltrationBound p m (coeffwiseFiltration (μ := ν × A) p m (scaledWeightFiltration6 (K := K) L)) (selectedSlotWeight (p := p) A L) 0
      (formalWittSubstitution ρ x v A l) := by
  have hΦ := scaled_weight_filtration_laws (K := K) (S := S) (μ := ν × A) p m L
  have hWittEq : ∀ {a b : WittVector p (AuxiliaryWittPolynomial2 m S ν κ A)},
      HasWittFiltrationBound p m (coeffwiseFiltration (μ := ν × A) p m (scaledWeightFiltration6 (K := K) L)) (selectedSlotWeight (p := p) A L) 0 a →
      HasWittFiltrationBound p m (coeffwiseFiltration (μ := ν × A) p m (scaledWeightFiltration6 (K := K) L)) (selectedSlotWeight (p := p) A L) 0 b →
      HasWittFiltrationBound p m (coeffwiseFiltration (μ := ν × A) p m (scaledWeightFiltration6 (K := K) L)) (selectedSlotWeight (p := p) A L) 0
        (a * b) := fun ha hb => by
    have := HasWittFiltrationBound.mul hSub hΦ ha hb
    rwa [zero_add] at this
  have hK : ∀ b : WittVector p K, HasWittFiltrationBound p m (coeffwiseFiltration (μ := ν × A) p m (scaledWeightFiltration6 (K := K) L))
      (selectedSlotWeight (p := p) A L) 0 (WittVector.map (algebraMap K (AuxiliaryWittPolynomial2 m S ν κ A)) b) :=
    ground_relation_of_double_constants _ fun r => ⟨algebraMap K S r, by simp [MvPolynomial.algebraMap_apply]⟩
  have hS : ∀ s : WittVector p S, HasWittFiltrationBound p m (coeffwiseFiltration (μ := ν × A) p m (scaledWeightFiltration6 (K := K) L))
      (selectedSlotWeight (p := p) A L) 0 (WittVector.map (algebraMap S (AuxiliaryWittPolynomial2 m S ν κ A)) s) :=
    ground_relation_of_double_constants _ fun r => ⟨r, by simp [MvPolynomial.algebraMap_apply]⟩
  have hu : ∀ a : κ, HasWittFiltrationBound p m (coeffwiseFiltration (μ := ν × A) p m (scaledWeightFiltration6 (K := K) L))
      (selectedSlotWeight (p := p) A L) 0 (wittVariables p (fun _ : κ => m + 1) (CoordPolynomial S fun _ : ν × A => m + 1) a) :=
    fun a => HasWittFiltrationBound.wittVariables hΦ a fun j hj => by
      have h1 : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
      have h2 : (0 : ℤ) ≤ (p : ℤ) ^ j * L := by positivity
      simp only [selectedSlotWeight]
      split_ifs <;> nlinarith
  have hfr : ∀ l, HasWittFiltrationBound p m (coeffwiseFiltration (μ := ν × A) p m (scaledWeightFiltration6 (K := K) L))
      (selectedSlotWeight (p := p) A L) 0 (liftedLinearIncrement (m := m) v A l) := fun l =>
    HasWittFiltrationBound.sum2 hSub hΦ _ _ fun a _ => hWittEq (hS _) (hu a)
  have hWittEval : ∀ z : σ ⊕ ν → WittVector p (AuxiliaryWittPolynomial2 m S ν κ A),
      (∀ l, HasWittFiltrationBound p m (coeffwiseFiltration (μ := ν × A) p m (scaledWeightFiltration6 (K := K) L)) (selectedSlotWeight (p := p) A L) 0
        (z l)) → ∀ F : MvPolynomial (σ ⊕ ν) (WittVector p K),
      HasWittFiltrationBound p m (coeffwiseFiltration (μ := ν × A) p m (scaledWeightFiltration6 (K := K) L)) (selectedSlotWeight (p := p) A L) 0
        (eval₂ (WittVector.map (algebraMap K (AuxiliaryWittPolynomial2 m S ν κ A))) z F) :=
    fun z hz F => HasWittFiltrationBound.eval hSub hΦ _ z hK hz F
  have hx : ∀ l, HasWittFiltrationBound p m (coeffwiseFiltration (μ := ν × A) p m (scaledWeightFiltration6 (K := K) L))
      (selectedSlotWeight (p := p) A L) 0 (WittVector.map (algebraMap S (AuxiliaryWittPolynomial2 m S ν κ A)) (x l)) :=
    fun l => hS _
  cases l with
  | inl s => exact hfr _
  | inr i =>
    have hT : ∀ a : A, HasWittFiltrationBound p m (coeffwiseFiltration (μ := ν × A) p m (scaledWeightFiltration6 (K := K) L))
        (selectedSlotWeight (p := p) A L) (-L)
        (WittVector.map C (formalDirectionalDerivative (m := m) ρ x v A (i, a))) := fun a =>
      HasWittFiltrationBound.map_C2 _ fun j hj => by
        simp only [formalDirectionalDerivative, WittVector.coeff_mk, dif_pos (show j < m + 1 by omega)]
        refine X_mem_coeffwiseFiltration _ ?_
        have h1 : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
        nlinarith
    have hProjEq : ∀ a : A, HasWittFiltrationBound p m (coeffwiseFiltration (μ := ν × A) p m (scaledWeightFiltration6 (K := K) L))
        (selectedSlotWeight (p := p) A L) L
        (wittVariables p (fun _ : κ => m + 1) (CoordPolynomial S fun _ : ν × A => m + 1) a) := fun a =>
      HasWittFiltrationBound.wittVariables hΦ (a : κ) fun j hj => by
        have h1 : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
        simp only [selectedSlotWeight, if_pos a.2]
        nlinarith
    show HasWittFiltrationBound _ _ _ _ _ (_ + _ + _)
    refine (HasWittFiltrationBound.add hSub hΦ (HasWittFiltrationBound.add hSub hΦ ?_ ?_).1 ?_).1
    · exact HasWittFiltrationBound.sub2 hSub hΦ (HasWittFiltrationBound.sub2 hSub hΦ (hWittEval _ (fun l => (HasWittFiltrationBound.add hSub hΦ (hx l) (hfr l)).1) _)
        (hWittEval _ hx _)) (HasWittFiltrationBound.sum2 hSub hΦ _ _ fun l _ => hWittEq (hWittEval _ hx _) (hfr l))
    · exact HasWittFiltrationBound.sum2 hSub hΦ _ _ fun a _ =>
        hWittEq (HasWittFiltrationBound.sum2 hSub hΦ _ _ fun l _ => hWittEq (hWittEval _ hx _) (hS _)) (hu a)
    · refine HasWittFiltrationBound.sum2 hSub hΦ _ _ fun a _ => ?_
      have := HasWittFiltrationBound.mul hSub hΦ (hT a) (hProjEq a)
      rwa [neg_add_cancel] at this

theorem aux_weight_le_sum_slotDegree (hSub : WittFiltrationCriterion)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : CoordinateFamily p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (I' : WittMultiIndex fun _ : σ ⊕ ν => m + 1)
    (I : WittMultiIndex fun _ : κ => m + 1) (d : WittMultiIndex fun _ : ν × A => m + 1)
    (h : ((ev (CoordPolynomial S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (formalWittSubstitution ρ x v A)
      (monomial I' 1)).coeff I).coeff d ≠ 0) :
    Finsupp.weight (fun q : CoordIndex fun _ : ν × A => m + 1 => p ^ q.1.2) d ≤ ∑ a ∈ A, slotDegree p I a := by
  set E : ℤ := Finsupp.weight (fun w : CoordIndex fun _ : σ ⊕ ν => m + 1 =>
      (p : ℤ) ^ w.1.2 * (2 * w.1.2)) I'
    with hE
  have hENonneg : 0 ≤ E := by
    simp only [hE, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    exact Finset.sum_nonneg fun _ _ => by positivity
  have hWeightEq2 : Finsupp.weight (fun w : CoordIndex fun _ : σ ⊕ ν => m + 1 =>
      (p : ℤ) ^ w.1.2 * ((fun _ => (0 : ℤ)) w.1.1 - 2 * w.1.2)) I' = -E := by
    simp only [hE, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring
  have hΦ := scaled_weight_filtration_laws (K := K) (S := S) (μ := ν × A) p m (E + 1)
  have hmem := HasWittFiltrationBound.ev_monomial_coeff_mem hSub hΦ (fun _ => (0 : ℤ)) (formalWittSubstitution ρ x v A)
    (ground_relation_selected_slots hSub ρ x v A (by linarith)) I' I
  rw [mem_weighted_coeff_submodule_iff] at hmem
  have hd := hmem d
  rw [hWeightEq2, weight_eq_mul_sum_slotDegree] at hd
  unfold scaledWeightFiltration6 at hd
  split_ifs at hd with hc
  · have hT : (0 : ℤ) ≤ ∑ a ∈ A, (slotDegree p I a : ℤ) := Finset.sum_nonneg fun _ _ => by positivity
    have key : ((Finsupp.weight (fun q : CoordIndex fun _ : ν × A => m + 1 => p ^ q.1.2) d  : ℕ) : ℤ) ≤
        ∑ a ∈ A, (slotDegree p I a : ℤ) := by
      by_contra hlt
      push_neg at hlt
      have h1 : ∑ a ∈ A, (slotDegree p I a : ℤ) + 1 ≤
          ((Finsupp.weight (fun q : CoordIndex fun _ : ν × A => m + 1 => p ^ q.1.2) d : ℕ) : ℤ) := by
        omega
      nlinarith
    exact_mod_cast key
  · exact absurd (by simpa using hd) h
end Frame

end ArithmeticCore.FixedDegree2.WittGroundRelation

end

noncomputable section
namespace ArithmeticCore.FixedDegree2.WittGroundRelation
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial evalWittPolynomial)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)
open Fintype (card)

private theorem total_degree_pderiv_le {ι R : Type} [CommRing R] (i : ι) (f : MvPolynomial ι R) :
    (pderiv i f).totalDegree ≤ f.totalDegree := by
  classical
  refine Finset.sup_le fun a ha => ?_
  rw [mem_support_iff, coeff_pderiv] at ha
  have h1 : a + Finsupp.single i 1 ∈ f.support := mem_support_iff.2 (left_ne_zero_of_mul ha)
  refine le_trans ?_ (le_totalDegree h1)
  show a.degree ≤ (a + Finsupp.single i 1).degree
  rw [map_add]; exact Nat.le_add_right _ _

section Span
variable (p m : ℕ) [Fact p.Prime] (K : Type) [Field K] {S η μ : Type} [CommRing S] [Algebra K S]

def scaledEvaluatedFiltration (w : η → WittVector p S) (c : ℕ) : ℤ → Submodule K (CoordPolynomial S fun _ : μ => m + 1) :=
  coeffwiseFiltration p m fun n _ => evalSpace p K (m + 1) w ((c : ℝ) * n / (p : ℝ) ^ m)

variable {p m K}

theorem mem_rescaledEvaluatedFiltration_iff {w : η → WittVector p S} {c : ℕ} {n : ℤ} {f : CoordPolynomial S fun _ : μ => m + 1} :
    f ∈ scaledEvaluatedFiltration p m K w c n ↔ ∀ d, f.coeff d ∈ evalSpace p K (m + 1) w ((c : ℝ) * n / (p : ℝ) ^ m) :=
  Iff.rfl

theorem rescaledEvaluatedFiltration_laws [CharP K p] (hAssume2 : PeriodRepresentation.weightedSpanLawsStatement) (w : η → WittVector p S) (c : ℕ) :
    IsMultiplicativeFiltration (scaledEvaluatedFiltration p m K (μ := μ) w c) := by
  obtain ⟨hmono, h1, hmul, -⟩ := hAssume2 p K (m + 1) η S w
  refine coeffwiseFiltration_isMultiplicative (fun U a b hab => hmono ?_) ?_ (fun a b U U' => ?_)
  · have : (a : ℝ) ≤ b := by exact_mod_cast hab
    gcongr
  · simpa using h1
  · rw [Submodule.mul_le]
    intro y hy z hz
    have := hmul _ _ y z hy hz
    convert this using 2
    push_cast
    ring

theorem C_mem_rescaledEvaluatedFiltration {w : η → WittVector p S} {c : ℕ} {n : ℤ} {s : S}
    (hs : s ∈ evalSpace p K (m + 1) w ((c : ℝ) * n / (p : ℝ) ^ m)) :
    (C s : CoordPolynomial S fun _ : μ => m + 1) ∈ scaledEvaluatedFiltration p m K w c n := by
  classical
  rw [mem_rescaledEvaluatedFiltration_iff]
  intro d
  rw [coeff_C]
  split_ifs
  · exact hs
  · exact zero_mem _

theorem X_mem_rescaledEvaluatedFiltration [CharP K p] (hAssume2 : PeriodRepresentation.weightedSpanLawsStatement) {w : η → WittVector p S} {c : ℕ} {n : ℤ}
    (hn : 0 ≤ n) (v : CoordIndex fun _ : μ => m + 1) :
        (X v : CoordPolynomial S fun _ : μ => m + 1) ∈ scaledEvaluatedFiltration p m K w c n := by
  classical
  obtain ⟨hmono, h1, -⟩ := hAssume2 p K (m + 1) η S w
  rw [mem_rescaledEvaluatedFiltration_iff]
  intro d
  rw [coeff_X']
  split_ifs
  · refine hmono ?_ h1
    have : (0 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  · exact zero_mem _
end Span

section Frame
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype σ] [Fintype ν] [Fintype κ] [DecidableEq κ] {η : Type}

theorem ground_relation_of_coeff_mem_rescaled (w : η → WittVector p S) (c : ℕ) (A : Finset κ) {R : Type} [CommRing R]
    (f : R →+* AuxiliaryWittPolynomial2 m S ν κ A) (g : R → S) (hf : ∀ r, f r = C (C (g r))) {γ : ℤ}
    (y : WittVector p R) (hy : ∀ j ≤ m, g (y.coeff j) ∈
      evalSpace p K (m + 1) w ((c : ℝ) * ((p : ℝ) ^ j * (2 * j - γ)) / (p : ℝ) ^ m)) :
    HasWittFiltrationBound p m (scaledEvaluatedFiltration p m K (μ := ν × A) w c) 0 γ (WittVector.map f y) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, hf, coeff_C]
  split_ifs with h
  · subst h
    refine C_mem_rescaledEvaluatedFiltration ?_
    convert hy j hj using 3
    simp only [map_zero, zero_sub]
    push_cast
    ring
  · exact zero_mem _

theorem coeff_mem_of_weightedSpanBound (hAssume2 : PeriodRepresentation.weightedSpanLawsStatement) {w : η → WittVector p S} {c : ℕ}
    {a : WittVector p S} (ha : WittWeightBound p K (m + 1) w c a) {j : ℕ} (hj : j ≤ m) :
    a.coeff j ∈ evalSpace p K (m + 1) w
      ((c : ℝ) * ((p : ℝ) ^ j * (2 * j - ((-1 : ℤ) : ℝ))) / (p : ℝ) ^ m) := by
  obtain ⟨hmono, -⟩ := hAssume2 p K (m + 1) η S w
  refine hmono ?_ (ha j (Nat.lt_succ_of_le hj))
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [div_le_div_iff₀ (pow_pos hp _) (pow_pos hp _)]
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  calc (c : ℝ) * (p : ℝ) ^ (j + 1) * (p : ℝ) ^ m = c * p ^ j * p ^ m * p * 1 := by ring
    _ ≤ c * p ^ j * p ^ m * p * (2 * j + 1) := by gcongr; linarith
    _ = c * (p ^ j * (2 * j - ((-1 : ℤ) : ℝ))) * p ^ (m + 1) := by push_cast; ring

theorem coeff_mem_coord_filtration (hAssume2 : PeriodRepresentation.weightedSpanLawsStatement) (hSub : WittFiltrationCriterion) {η : Type}
    (w : η → WittVector p S) {c k : ℕ}
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : CoordinateFamily p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (I' : WittMultiIndex fun _ : σ ⊕ ν => m + 1)
    (I : WittMultiIndex fun _ : κ => m + 1) (d : WittMultiIndex fun _ : ν × A => m + 1)
    (hk : m + 2 ≤ k) (hρ : ∀ i, (ρ i).totalDegree ≤ k)
    (hx : ∀ l, WittWeightBound p K (m + 1) w c (x l) ∧ ∀ a, WittWeightBound p K (m + 1) w c (v l a))
    (hI : Finsupp.weight (fun q : CoordIndex fun _ : σ ⊕ ν => m + 1 => p ^ q.1.2) I' ≤ k * p ^ m) :
    ((ev (CoordPolynomial S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (formalWittSubstitution ρ x v A)
      (monomial I' 1)).coeff I).coeff d ∈ evalSpace p K (m + 1) w ((c + k + 2) ^ 4 : ℕ) := by
  classical
  have hΦ : IsMultiplicativeFiltration (scaledEvaluatedFiltration p m K (μ := ν × A) w c) := rescaledEvaluatedFiltration_laws hAssume2 w c
  obtain ⟨hmono, h1, -⟩ := hAssume2 p K (m + 1) η S w
  have hMulVal : ∀ {γ γ' δ : ℤ} {a b : WittVector p (AuxiliaryWittPolynomial2 m S ν κ A)}, δ ≤ γ + γ' →
      HasWittFiltrationBound p m (scaledEvaluatedFiltration p m K (μ := ν × A) w c) 0 γ a →
      HasWittFiltrationBound p m (scaledEvaluatedFiltration p m K (μ := ν × A) w c) 0 γ' b →
      HasWittFiltrationBound p m (scaledEvaluatedFiltration p m K (μ := ν × A) w c) 0 δ (a * b) :=
    fun h ha hb => HasWittFiltrationBound.mono hΦ h (HasWittFiltrationBound.mul hSub hΦ ha hb)
  have hK : ∀ b : WittVector p K, HasWittFiltrationBound p m (scaledEvaluatedFiltration p m K (μ := ν × A) w c) 0 0
      (WittVector.map (algebraMap K (AuxiliaryWittPolynomial2 m S ν κ A)) b) := fun b =>
    ground_relation_of_coeff_mem_rescaled w c A _ (algebraMap K S) (fun r => by simp [MvPolynomial.algebraMap_apply]) b
      fun j _ => by
        refine hmono ?_ (by rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ h1)
        simp only [Int.cast_zero, sub_zero]
        positivity
  have hS : ∀ s : WittVector p S, (∀ j ≤ m, s.coeff j ∈ evalSpace p K (m + 1) w
      ((c : ℝ) * ((p : ℝ) ^ j * (2 * j - ((-1 : ℤ) : ℝ))) / (p : ℝ) ^ m)) →
      HasWittFiltrationBound p m (scaledEvaluatedFiltration p m K (μ := ν × A) w c) 0 (-1)
        (WittVector.map (algebraMap S (AuxiliaryWittPolynomial2 m S ν κ A)) s) := fun s hs =>
    ground_relation_of_coeff_mem_rescaled w c A _ id (fun r => by simp [MvPolynomial.algebraMap_apply]) s hs
  have hX : ∀ l, HasWittFiltrationBound p m (scaledEvaluatedFiltration p m K (μ := ν × A) w c) 0 (-1)
      (WittVector.map (algebraMap S (AuxiliaryWittPolynomial2 m S ν κ A)) (x l)) := fun l =>
    hS _ fun j hj => coeff_mem_of_weightedSpanBound hAssume2 (hx l).1 hj
  have hV : ∀ l a, HasWittFiltrationBound p m (scaledEvaluatedFiltration p m K (μ := ν × A) w c) 0 (-1)
      (WittVector.map (algebraMap S (AuxiliaryWittPolynomial2 m S ν κ A)) (v l a)) := fun l a =>
    hS _ fun j hj => coeff_mem_of_weightedSpanBound hAssume2 ((hx l).2 a) hj
  have hu : ∀ a : κ, HasWittFiltrationBound p m (scaledEvaluatedFiltration p m K (μ := ν × A) w c) 0 0
      (wittVariables p (fun _ : κ => m + 1) (CoordPolynomial S fun _ : ν × A => m + 1) a) := fun a =>
    HasWittFiltrationBound.wittVariables hΦ a fun j _ => by
      change (p : ℤ) ^ j * ((0 : ℤ) - 2 * j) ≤ 0
      have : (0 : ℤ) ≤ (p : ℤ) ^ j * j := by positivity
      nlinarith
  have hT : ∀ q, HasWittFiltrationBound p m (scaledEvaluatedFiltration p m K (μ := ν × A) w c) 0 0
      (WittVector.map C (formalDirectionalDerivative (m := m) ρ x v A q)) := fun q =>
    HasWittFiltrationBound.map_C2 (κ := κ) (ω := 0) _ fun j hj => by
      rw [formalDirectionalDerivative, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj)]
      refine X_mem_rescaledEvaluatedFiltration hAssume2 ?_ _
      have : (0 : ℤ) ≤ (p : ℤ) ^ j * j := by positivity
      nlinarith
  have hfr : ∀ l, HasWittFiltrationBound p m (scaledEvaluatedFiltration p m K (μ := ν × A) w c) 0 (-1) (liftedLinearIncrement (m := m) v A l) :=
    fun l => HasWittFiltrationBound.sum2 hSub hΦ _ _ fun a _ => hMulVal (by norm_num) (hV l a) (hu a)
  have hE : ∀ z : σ ⊕ ν → WittVector p (AuxiliaryWittPolynomial2 m S ν κ A),
      (∀ l, HasWittFiltrationBound p m (scaledEvaluatedFiltration p m K (μ := ν × A) w c) 0 (-1) (z l)) →
      ∀ F : MvPolynomial (σ ⊕ ν) (WittVector p K), F.totalDegree ≤ k →
      HasWittFiltrationBound p m (scaledEvaluatedFiltration p m K (μ := ν × A) w c) 0 (-(k : ℤ))
        (eval₂ (WittVector.map (algebraMap K (AuxiliaryWittPolynomial2 m S ν κ A))) z F) :=
    fun z hz F hF => HasWittFiltrationBound.eval_of_totalDegree_le hSub hΦ _ z hK hz F hF
  have hsum : ∀ l, HasWittFiltrationBound p m (scaledEvaluatedFiltration p m K (μ := ν × A) w c) 0 (-1)
      (WittVector.map (algebraMap S (AuxiliaryWittPolynomial2 m S ν κ A)) (x l) + liftedLinearIncrement (m := m) v A l) :=
    fun l => (HasWittFiltrationBound.add hSub hΦ (hX l) (hfr l)).1
  have hGround : ∀ l, HasWittFiltrationBound p m (scaledEvaluatedFiltration p m K (μ := ν × A) w c) 0 (-((k : ℤ) + 1))
      (formalWittSubstitution ρ x v A l) := by
    intro l
    cases l with
    | inl s =>
      simp only [formalWittSubstitution, Sum.elim_inl]
      exact HasWittFiltrationBound.mono hΦ (by linarith) (hfr (.inl s))
    | inr i =>
      simp only [formalWittSubstitution, Sum.elim_inr]
      refine (HasWittFiltrationBound.add hSub hΦ (HasWittFiltrationBound.add hSub hΦ (HasWittFiltrationBound.sub2 hSub hΦ (HasWittFiltrationBound.sub2 hSub hΦ ?_ ?_) ?_) ?_).1 ?_).1
      · exact HasWittFiltrationBound.mono hΦ (by linarith) (hE _ hsum _ (hρ i))
      · exact HasWittFiltrationBound.mono hΦ (by linarith) (hE _ hX _ (hρ i))
      · exact HasWittFiltrationBound.sum2 hSub hΦ _ _ fun l _ =>
          hMulVal (by linarith) (hE _ hX _ ((total_degree_pderiv_le _ _).trans (hρ i))) (hfr l)
      · exact HasWittFiltrationBound.sum2 hSub hΦ _ _ fun a _ => hMulVal (δ := -((k : ℤ) + 1)) (by linarith)
          (HasWittFiltrationBound.sum2 hSub hΦ _ _ fun l _ => hMulVal (δ := -((k : ℤ) + 1)) (by linarith)
            (hE _ hX _ ((total_degree_pderiv_le _ _).trans (hρ i))) (hV l a)) (hu a)
      · exact HasWittFiltrationBound.sum2 hSub hΦ _ _ fun a _ => hMulVal (by linarith) (hT _) (hu a)
  have hSubst := HasWittFiltrationBound.ev_monomial_coeff_mem hSub hΦ (fun _ => -((k : ℤ) + 1)) (formalWittSubstitution ρ x v A) hGround I' I
  rw [mem_rescaledEvaluatedFiltration_iff] at hSubst
  refine hmono ?_ (hSubst d)
  beta_reduce
  have h0 : Finsupp.weight (0 : (CoordIndex fun _ : κ => m + 1) → ℤ) I = 0 := by
    simp [Finsupp.weight_apply]
  have hN : -Finsupp.weight (fun v : CoordIndex fun _ : σ ⊕ ν => m + 1 =>
        (p : ℤ) ^ v.1.2 * (-((k : ℤ) + 1) - 2 * v.1.2)) I' ≤
      ((k : ℤ) + 1 + 2 * m) *
        ((Finsupp.weight (fun q : CoordIndex fun _ : σ ⊕ ν => m + 1 => p ^ q.1.2) I' : ℕ) : ℤ) := by
    simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, smul_eq_mul, Nat.cast_sum,
      Nat.cast_mul, Nat.cast_pow, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun q _ => ?_
    have hq : (q.1.2 : ℤ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ q.2
    have hIP : (0 : ℤ) ≤ (I' q : ℤ) * (p : ℤ) ^ q.1.2 := by positivity
    nlinarith [mul_nonneg hIP (sub_nonneg.mpr hq)]
  have hW : ((Finsupp.weight (fun q : CoordIndex fun _ : σ ⊕ ν => m + 1 => p ^ q.1.2) I' : ℕ) : ℤ) ≤
      k * p ^ m := by exact_mod_cast hI
  have hArith : c * (k + 1 + 2 * m) * k ≤ (c + k + 2) ^ 4 := by
    have e1 : c * (k + 1 + 2 * m) * k ≤ (c + k + 2) * (3 * (c + k + 2)) * (c + k + 2) := by
      gcongr <;> omega
    have h3 : 3 ≤ c + k + 2 := by omega
    calc c * (k + 1 + 2 * m) * k ≤ (c + k + 2) * (3 * (c + k + 2)) * (c + k + 2) := e1
      _ = 3 * ((c + k + 2) * (c + k + 2) * (c + k + 2)) := by ring
      _ ≤ (c + k + 2) * ((c + k + 2) * (c + k + 2) * (c + k + 2)) := Nat.mul_le_mul_right _ h3
      _ = (c + k + 2) ^ 4 := by ring
  have hWeightEq : (c : ℤ) * (Finsupp.weight (0 : (CoordIndex fun _ : κ => m + 1) → ℤ) I -
      Finsupp.weight (fun v : CoordIndex fun _ : σ ⊕ ν => m + 1 =>
        (p : ℤ) ^ v.1.2 * (-((k : ℤ) + 1) - 2 * v.1.2)) I') ≤
      (((c + k + 2) ^ 4 : ℕ) : ℤ) * (p : ℤ) ^ m := by
    rw [h0, zero_sub]
    have hc : (0 : ℤ) ≤ c := by positivity
    have hNonneg : (0 : ℤ) ≤ (k : ℤ) + 1 + 2 * m := by positivity
    have hArithInt : (c : ℤ) * (k + 1 + 2 * m) * k ≤ (((c + k + 2) ^ 4 : ℕ) : ℤ) := by
      exact_mod_cast hArith
    have hPowNonneg : (0 : ℤ) ≤ (p : ℤ) ^ m := by positivity
    calc (c : ℤ) * -Finsupp.weight (fun v : CoordIndex fun _ : σ ⊕ ν => m + 1 =>
          (p : ℤ) ^ v.1.2 * (-((k : ℤ) + 1) - 2 * v.1.2)) I'
        ≤ c * (((k : ℤ) + 1 + 2 * m) * (k * p ^ m)) :=
          mul_le_mul_of_nonneg_left (hN.trans (mul_le_mul_of_nonneg_left hW hNonneg)) hc
      _ = (c * (k + 1 + 2 * m) * k) * p ^ m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hArithInt hPowNonneg
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  rw [div_le_iff₀ hp]
  have := (Int.cast_le (R := ℝ)).mpr hWeightEq
  push_cast at this ⊢
  linarith

end Frame

end ArithmeticCore.FixedDegree2.WittGroundRelation

end
