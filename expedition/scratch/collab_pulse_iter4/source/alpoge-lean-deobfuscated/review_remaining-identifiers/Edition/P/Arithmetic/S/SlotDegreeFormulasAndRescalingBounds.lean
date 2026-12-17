/- Reading edition
Expresses unit weight as the sum of slot degrees divided by pᵐ, derives polynomial weight
bounds and proves monotonicity of the rescaling bound.
-/

import P.Arithmetic.W.WittSubstitutionFiltrationLemmas
import P.Vojta.W.WittSubstitutionAndLeadingCoefficients
import P.Arithmetic.W.WittStageCoefficientBoundReductions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)
open Fintype (card)

namespace LayeredLineStatement

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def includeWittSlot {ι : Type} (l : ι) (v : CoordIndex fun _ : Fin 1 => m + 1) : CoordIndex fun _ : ι => m + 1 :=
  ⟨(l, v.1.2), v.2⟩

lemma include_witt_slot_injective {ι : Type} (l : ι) : Function.Injective (includeWittSlot (m := m) l) := by
  intro v w h
  have h' := congrArg (fun z => z.1.2) h
  apply Subtype.ext
  exact Prod.ext (Subsingleton.elim _ _) h'

def slotMultiIndex {ι : Type} (l : ι) (b : WittMultiIndex fun _ : ι => m + 1) : WittMultiIndex fun _ : Fin 1 => m + 1 :=
  Finsupp.comapDomain (includeWittSlot l) b (include_witt_slot_injective l).injOn

def eraseSlot {ι : Type} [DecidableEq ι] (l : ι) (b : WittMultiIndex fun _ : ι => m + 1) :
    WittMultiIndex fun _ : ι => m + 1 :=
  b.filter fun v => v.1.1 ≠ l

def offWeight {ι : Type} [DecidableEq ι] (l : ι) (v : CoordIndex fun _ : ι => m + 1) : ℕ :=
  if v.1.1 = l then 0 else p ^ v.1.2

def slotCoefficient {K ι : Type} [Field K] [DecidableEq ι] (l : ι) (α : WittMultiIndex fun _ : ι => m + 1)
    (Q : WittCoordinatePolynomial K (m + 1) ι) : WittCoordinatePolynomial K (m + 1) (Fin 1) :=
  ∑ b ∈ Q.support.filter (fun b => eraseSlot l b = α), monomial (slotMultiIndex l b) (Q.coeff b)

lemma retarget_slot_add_erase_eq {ι : Type} [DecidableEq ι] (l : ι)
    (b : WittMultiIndex fun _ : ι => m + 1) : Finsupp.mapDomain (includeWittSlot l) (slotMultiIndex l b) + eraseSlot l b = b := by
  ext v
  rw [Finsupp.add_apply]
  by_cases hWitness : v.1.1 = l
  · rw [eraseSlot, Finsupp.filter_apply]
    simp only [ne_eq, hWitness, not_true_eq_false, ↓reduceIte, add_zero]
    let w : CoordIndex fun _ : Fin 1 => m + 1 := ⟨((0 : Fin 1), v.1.2), v.2⟩
    have hw : includeWittSlot l w = v := Subtype.ext (Prod.ext hWitness.symm rfl)
    rw [← hw, Finsupp.mapDomain_apply_of_injective (include_witt_slot_injective l), slotMultiIndex,
        Finsupp.comapDomain_apply]
  · rw [eraseSlot, Finsupp.filter_apply]
    simp only [ne_eq, hWitness, not_false_eq_true, ↓reduceIte]
    rw [Finsupp.mapDomain_of_notMem_range, zero_add]
    rintro ⟨w, rfl⟩
    exact hWitness rfl

omit [Fact p.Prime] in
lemma slot_degree_add {ι : Type} [DecidableEq ι] (a b : WittMultiIndex fun _ : ι => m + 1) (i : ι) :
    slotDegree p (a + b) i = slotDegree p a i + slotDegree p b i := by
  unfold slotDegree
  exact map_add _ a b

omit [Fact p.Prime] in
lemma slot_degree_retarget2 {ι : Type} [DecidableEq ι] (l : ι)
    (I : WittMultiIndex fun _ : Fin 1 => m + 1) (i : ι) :
    slotDegree p (Finsupp.mapDomain (includeWittSlot l) I) i = if i = l then slotDegree p I 0 else 0 := by
  unfold slotDegree
  induction I using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [Finsupp.mapDomain_add, map_add, map_add, hf, hg]
    split_ifs <;> simp
  | single v n =>
    rw [Finsupp.mapDomain_single]
    simp only [Finsupp.weight_apply]
    rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
    · by_cases h : i = l
      · subst h
        simp [includeWittSlot, Subsingleton.elim v.1.1 0]
      · simp [includeWittSlot, h, Ne.symm h]
    · simp
    · simp

omit [Fact p.Prime] in
lemma slot_degree_erase_self {ι : Type} [DecidableEq ι] (l : ι) (b : WittMultiIndex fun _ : ι => m + 1) :
    slotDegree p (eraseSlot l b) l = 0 := by
  unfold slotDegree
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun v hWitness => ?_
  rw [eraseSlot, Finsupp.support_filter, Finset.mem_filter] at hWitness
  simp [hWitness.2]

omit [Fact p.Prime] in
lemma slot_degree_erase_of_ne {ι : Type} [DecidableEq ι] (l : ι) (b : WittMultiIndex fun _ : ι => m + 1)
    {i : ι} (hi : i ≠ l) : slotDegree p (eraseSlot l b) i = slotDegree p b i := by
  have h := congrArg (fun a => slotDegree p a i) (retarget_slot_add_erase_eq l b)
  simp only [slot_degree_add, slot_degree_retarget2, hi, ↓reduceIte, zero_add] at h
  exact h

lemma weight_zero_of_zero_on_support {σ : Type} (w : σ → ℕ) (f : σ →₀ ℕ)
    (h : ∀ v ∈ f.support, w v = 0) : Finsupp.weight w f = 0 := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun v hWitness => by rw [h v hWitness, smul_zero]

omit [Fact p.Prime] in
lemma slot_degree_eq_zero_of_support {ι : Type} [DecidableEq ι] (a : WittMultiIndex fun _ : ι => m + 1) (i : ι)
    (h : ∀ v ∈ a.support, v.1.1 ≠ i) : slotDegree p a i = 0 := by
  unfold slotDegree
  exact weight_zero_of_zero_on_support _ _ fun v hWitness => if_neg (h v hWitness)

lemma eq_zero_of_slot_degrees_zero {ι : Type} [DecidableEq ι] (a : WittMultiIndex fun _ : ι => m + 1)
    (h : ∀ i, slotDegree p a i = 0) : a = 0 := by
  ext v
  have h1 := AdaptedRescalingRepresentation.mul_pow_le_slotDegree (p := p) a v
  rw [h] at h1
  have hp : 0 < p ^ v.1.2 := pow_pos (Nat.Prime.pos Fact.out) _
  exact (Nat.mul_eq_zero.mp (Nat.le_zero.mp h1)).resolve_right hp.ne'

lemma slot_degree_of_mem_D_monomial_support {K ι : Type} [Field K] [DecidableEq ι]
    {q r a : WittMultiIndex fun _ : ι => m + 1} {c : K} (ha : a ∈ (D p K q (monomial r c)).support) :
    slotDegree p r = slotDegree p a + slotDegree p q := by
  obtain ⟨b, hb, h⟩ := slot_degree_of_mem_diff_support ha
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)] at h
  exact h

lemma D_index_zero_of_slot_degree_zero {K ι : Type} [Field K] [DecidableEq ι]
    {q r : WittMultiIndex fun _ : ι => m + 1} {c : K} (hD : D p K q (monomial r c) ≠ 0) {i : ι}
    (hr : slotDegree p r i = 0) (v : CoordIndex fun _ : ι => m + 1) (hWitness : v.1.1 = i) : q v = 0 := by
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hD)
  have h := congrFun (slot_degree_of_mem_D_monomial_support ha) i
  simp only [Pi.add_apply] at h
  have hq : slotDegree p q v.1.1 = 0 := by rw [hWitness]; omega
  have h1 := AdaptedRescalingRepresentation.mul_pow_le_slotDegree (p := p) q v
  rw [hq] at h1
  have hp : 0 < p ^ v.1.2 := pow_pos (Nat.Prime.pos Fact.out) _
  exact (Nat.mul_eq_zero.mp (Nat.le_zero.mp h1)).resolve_right hp.ne'

lemma slot_degree_retarget_of_ne {ι : Type} [DecidableEq ι] (l : ι)
    (r : WittMultiIndex fun _ : Fin 1 => m + 1) {i : ι} (hi : i ≠ l) :
    slotDegree p (Finsupp.mapDomain (includeWittSlot l) r) i = 0 := by
  refine slot_degree_eq_zero_of_support _ _ fun v hWitness => ?_
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hWitness)
  exact fun h => hi (h ▸ rfl)

lemma erase_slot_degree_self_eq_zero {ι : Type} [DecidableEq ι] (l : ι) (b : WittMultiIndex fun _ : ι => m + 1) :
    slotDegree p (eraseSlot l b) l = 0 := by
  refine slot_degree_eq_zero_of_support _ _ fun v hWitness => ?_
  unfold eraseSlot at hWitness
  rw [Finsupp.support_filter, Finset.mem_filter] at hWitness
  exact hWitness.2

lemma erase_slot_degree_eq_of_ne {ι : Type} [DecidableEq ι] (l : ι) (b : WittMultiIndex fun _ : ι => m + 1) {i : ι}
    (hi : i ≠ l) : slotDegree p (eraseSlot l b) i = slotDegree p b i := by
  have e := Finsupp.filter_add_filter_not b fun v : CoordIndex (fun _ : ι => m + 1) => v.1.1 ≠ l
  have h0 : slotDegree p (b.filter fun v => ¬ v.1.1 ≠ l) i = 0 := by
    refine slot_degree_eq_zero_of_support _ _ fun v hWitness => ?_
    rw [Finsupp.support_filter, Finset.mem_filter] at hWitness
    intro h
    exact hWitness.2 (h ▸ hi)
  conv_rhs => rw [← e]
  unfold slotDegree at h0 ⊢
  rw [map_add, h0, add_zero]
  rfl

omit [Fact p.Prime] in
lemma off_slot_weight_eq_sum_degrees {ι : Type} [Fintype ι] [DecidableEq ι] (l : ι)
    (f : WittMultiIndex fun _ : ι => m + 1) :
    Finsupp.weight (offWeight (p := p) l) f = ∑ i ∈ Finset.univ.erase l, slotDegree p f i := by
  rw [AdaptedRescalingRepresentation.sum_slot_degree_eq]
  refine congrArg (fun w => Finsupp.weight w f) (funext fun v => ?_)
  by_cases h : v.1.1 = l <;> simp [offWeight, h]

lemma D_monomial_of_off_slot_weight_le {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] (l : ι)
    (α b : WittMultiIndex fun _ : ι => m + 1)
    (hα : Finsupp.weight (offWeight (p := p) l) b ≤ Finsupp.weight (offWeight (p := p) l) α)
    (hVanish46 : ∀ v : CoordIndex (fun _ : ι => m + 1), v.1.1 = l → α v = 0) :
    D p K α (monomial (eraseSlot l b) (1 : K)) = C (if eraseSlot l b = α then 1 else 0) := by
  have hSlotZero : slotDegree p α l = 0 := slot_degree_eq_zero_of_support _ _ fun v hWitness h => (Finsupp.mem_support_iff.mp hWitness) (hVanish46 v h)
  have hSupportZero : ∀ a ∈ (D p K α (monomial (eraseSlot l b) (1 : K))).support, a = 0 := by
    intro a ha
    have h := slot_degree_of_mem_D_monomial_support ha
    have hl : slotDegree p a l = 0 := by
      have := congrFun h l
      simp only [Pi.add_apply, erase_slot_degree_self_eq_zero] at this
      omega
    have hsum : ∑ i ∈ Finset.univ.erase l, slotDegree p (eraseSlot l b) i =
        ∑ i ∈ Finset.univ.erase l, slotDegree p a i + ∑ i ∈ Finset.univ.erase l, slotDegree p α i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => congrFun h i
    have hb : ∑ i ∈ Finset.univ.erase l, slotDegree p (eraseSlot l b) i = ∑ i ∈ Finset.univ.erase l, slotDegree p b i :=
      Finset.sum_congr rfl fun i hi => erase_slot_degree_eq_of_ne l b (Finset.ne_of_mem_erase hi)
    rw [off_slot_weight_eq_sum_degrees, off_slot_weight_eq_sum_degrees] at hα
    have h0 : ∑ i ∈ Finset.univ.erase l, slotDegree p a i = 0 := by omega
    refine eq_zero_of_slot_degrees_zero (p := p) a fun i => ?_
    by_cases hi : i = l
    · rw [hi]; exact hl
    · exact (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
  ext n
  rw [coeff_C]
  by_cases hn : n = 0
  · subst hn
    rw [if_pos rfl, ← constantCoeff_eq, constant_coeff_diff, coeff_monomial]
  · rw [if_neg (Ne.symm hn)]
    by_contra hNonzero
    exact hn (hSupportZero n (mem_support_iff.mpr hNonzero))

lemma shift_rename_retarget {K S ι : Type} [Field K] [CommRing S] [Algebra K S] (l : ι)
    (x : CoordinateFamily p ι S) (g : WittCoordinatePolynomial K (m + 1) (Fin 1)) :
    shift p m x (rename (includeWittSlot l) g) = rename (includeWittSlot l) (shift p m (fun _ => x l) g) := by
  unfold shift ev
  rw [aeval_rename]
  have h := MvPolynomial.comp_aeval (R := K)
    (fun v : CoordIndex (fun _ : Fin 1 => m + 1) =>
      (((CoordinateFamily.map (C : S →+* CoordPolynomial S fun _ : Fin 1 => m + 1) (fun _ : Fin 1 => x l) +
        wittVariables p (fun _ : Fin 1 => m + 1) S : CoordinateFamily p (Fin 1) (CoordPolynomial S fun _ : Fin 1 => m + 1)) v.1.1).coeff
          v.1.2))
    ((rename (includeWittSlot (m := m) l) : CoordPolynomial S (fun _ : Fin 1 => m + 1) →ₐ[S] CoordPolynomial S fun _ : ι =>
        m + 1).restrictScalars K)
  have h2 := congrArg (fun φ => φ g) h
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h2
  rw [h2]
  refine congrArg (fun f => aeval f g) (funext fun v => ?_)
  change (WittVector.map (C : S →+* CoordPolynomial S fun _ : ι => m + 1) (x l) +
      wittVariables p (fun _ : ι => m + 1) S l).coeff v.1.2 =
    rename (includeWittSlot l) ((WittVector.map (C : S →+* CoordPolynomial S fun _ : Fin 1 => m + 1) (x l) +
      wittVariables p (fun _ : Fin 1 => m + 1) S v.1.1).coeff v.1.2)
  have hw := WittVector.map_coeff (p := p)
    ((rename (includeWittSlot (m := m) l) : CoordPolynomial S (fun _ : Fin 1 => m + 1) →ₐ[S] CoordPolynomial S fun _ : ι => m + 1) :
      CoordPolynomial S (fun _ : Fin 1 => m + 1) →+* CoordPolynomial S fun _ : ι => m + 1)
    (WittVector.map (C : S →+* CoordPolynomial S fun _ : Fin 1 => m + 1) (x l) +
      wittVariables p (fun _ : Fin 1 => m + 1) S v.1.1) v.1.2
  simp only [RingHom.coe_coe] at hw
  rw [← hw, map_add]
  congr 2
  · refine WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  · refine WittVector.ext fun n => ?_
    simp only [WittVector.map_coeff, wittVariables, WittVector.coeff_mk]
    split_ifs with hn
    · simp only [RingHom.coe_coe]
      erw [rename_X]
      rfl
    · simp

lemma ev_D_rename_retarget {K S ι : Type} [Field K] [CommRing S] [Algebra K S] (l : ι)
    (x : CoordinateFamily p ι S) (g : WittCoordinatePolynomial K (m + 1) (Fin 1)) (I : WittMultiIndex fun _ : Fin 1 => m + 1) :
    ev K _ x (D p K (Finsupp.mapDomain (includeWittSlot l) I) (rename (includeWittSlot l) g)) =
      ev K _ (fun _ => x l) (D p K I g) := by
  rw [← AdaptedRescalingRepresentation.coeff_shift_eq_ev_D, ← AdaptedRescalingRepresentation.coeff_shift_eq_ev_D, shift_rename_retarget,
    coeff_rename_mapDomain _ (include_witt_slot_injective l)]

lemma ev_D_monomial_of_off_slot_weight_le {K S ι : Type} [Field K] [CommRing S] [Algebra K S] [Fintype ι]
    [DecidableEq ι] (l : ι) (x : CoordinateFamily p ι S) (α b : WittMultiIndex fun _ : ι => m + 1)
    (hα : Finsupp.weight (offWeight (p := p) l) b ≤ Finsupp.weight (offWeight (p := p) l) α)
    (hVanish46 : ∀ v : CoordIndex (fun _ : ι => m + 1), v.1.1 = l → α v = 0)
    (I : WittMultiIndex fun _ : Fin 1 => m + 1) (c : K) :
    ev K _ x (D p K (Finsupp.mapDomain (includeWittSlot l) I + α) (monomial b c)) =
      if eraseSlot l b = α then ev K _ (fun _ => x l) (D p K I (monomial (slotMultiIndex l b) c)) else 0 := by
  have hb : monomial b c =
      monomial (Finsupp.mapDomain (includeWittSlot l) (slotMultiIndex l b)) c * monomial (eraseSlot l b) (1 : K) := by
    rw [monomial_mul_monomial, mul_one, retarget_slot_add_erase_eq]
  have hq : ∀ q ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.mapDomain (includeWittSlot l) I + α),
      q ≠ (Finsupp.mapDomain (includeWittSlot l) I, α) →
        D p K q.1 (monomial (Finsupp.mapDomain (includeWittSlot l) (slotMultiIndex l b)) c) *
          D p K q.2 (monomial (eraseSlot l b) (1 : K)) = 0 := by
    intro q hq hNonzero
    by_contra h0
    have h1 := left_ne_zero_of_mul h0
    have h2 := right_ne_zero_of_mul h0
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    apply hNonzero
    refine Prod.ext (Finsupp.ext fun v => ?_) (Finsupp.ext fun v => ?_) <;>
    · have e := DFunLike.congr_fun hsum v
      simp only [Finsupp.coe_add, Pi.add_apply] at e
      by_cases hWitness : v.1.1 = l
      · have h3 := D_index_zero_of_slot_degree_zero h2 (erase_slot_degree_self_eq_zero l b) v hWitness
        have h4 := hVanish46 v hWitness
        simp only
        omega
      · have h3 := D_index_zero_of_slot_degree_zero h1 (slot_degree_retarget_of_ne l (slotMultiIndex l b) (Ne.symm
          (Ne.symm hWitness))) v rfl
        have h4 : Finsupp.mapDomain (includeWittSlot l) I v = 0 := by
          refine Finsupp.mapDomain_of_notMem_range _ _ fun ⟨w, hw⟩ => hWitness ?_
          rw [← hw]; rfl
        simp only
        omega
  have hmem : (Finsupp.mapDomain (includeWittSlot l) I, α) ∈
      Finset.HasAntidiagonal.antidiagonal (Finsupp.mapDomain (includeWittSlot l) I + α) :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  have hr : monomial (Finsupp.mapDomain (includeWittSlot l) (slotMultiIndex l b)) c =
      rename (includeWittSlot l) (monomial (slotMultiIndex l b) c) := (rename_monomial _ _ _).symm
  rw [hb, diff_mul, Finset.sum_eq_single (Finsupp.mapDomain (includeWittSlot l) I, α) hq
      (fun h => absurd hmem h)]
  rw [D_monomial_of_off_slot_weight_le l α b hα hVanish46, map_mul, hr, ev_D_rename_retarget]
  split_ifs <;> simp only [C_1, C_0, map_one, map_zero, mul_one, mul_zero]

lemma ev_D_of_maximal_off_slot_weight {K S ι : Type} [Field K] [CommRing S] [Algebra K S] [Fintype ι]
    [DecidableEq ι] (l : ι) (x : CoordinateFamily p ι S) (Q : WittCoordinatePolynomial K (m + 1) ι) (α : WittMultiIndex fun _ : ι => m + 1)
    (hα : ∀ b ∈ Q.support, Finsupp.weight (offWeight (p := p) l) b ≤
      Finsupp.weight (offWeight (p := p) l) α)
          (hVanish46 : ∀ v : CoordIndex (fun _ : ι => m + 1), v.1.1 = l → α v = 0)
    (I : WittMultiIndex fun _ : Fin 1 => m + 1) :
    ev K _ (fun _ => x l) (D p K I (slotCoefficient l α Q)) =
      ev K _ x (D p K (Finsupp.mapDomain (includeWittSlot l) I + α) Q) := by
  conv_rhs => rw [Q.as_sum]
  rw [slotCoefficient, map_sum, map_sum, map_sum, map_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun b hb => (ev_D_monomial_of_off_slot_weight_le l x α b (hα b hb) hVanish46 I _).symm

lemma slot_coefficient_ne_zero_of_mem {K ι : Type} [Field K] [DecidableEq ι] (l : ι)
    (Q : WittCoordinatePolynomial K (m + 1) ι) {b : WittMultiIndex fun _ : ι => m + 1} (hb : b ∈ Q.support) :
    slotCoefficient l (eraseSlot l b) Q ≠ 0 := by
  intro h
  have hc := congrArg (fun P : WittCoordinatePolynomial K (m + 1) (Fin 1) => P.coeff (slotMultiIndex l b)) h
  simp only [slotCoefficient, coeff_sum, AddMonoidAlgebra.coeff_zero] at hc
  rw [Finset.sum_eq_single b] at hc
  · simp only [coeff_monomial, ↓reduceIte] at hc
    exact (mem_support_iff.mp hb) hc
  · intro b' hb' hNonzero
    rw [coeff_monomial, ite_eq_right_iff]
    intro hr
    refine absurd ?_ hNonzero
    rw [Finset.mem_filter] at hb'
    rw [← retarget_slot_add_erase_eq l b', ← retarget_slot_add_erase_eq l b, hr, hb'.2]
  · intro hContra
    exact absurd (Finset.mem_filter.mpr ⟨hb, rfl⟩ :
      b ∈ Q.support.filter (fun b' => eraseSlot l b' = eraseSlot l b)) hContra

omit [Fact p.Prime] in
lemma slot_coefficient_degree_le {K ι : Type} [Field K] [DecidableEq ι] (l : ι) (α : WittMultiIndex fun _ : ι => m + 1)
    (Q : WittCoordinatePolynomial K (m + 1) ι) {d : ℕ} (hd : ∀ a ∈ Q.support, ∀ i, slotDegree p a i ≤ d * p ^ m) :
    ∀ a ∈ (slotCoefficient l α Q).support, slotDegree p a 0 ≤ d * p ^ m := by
  classical
  intro a ha
  rw [slotCoefficient] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  have hab' := support_monomial_subset hab
  rw [Finset.mem_singleton] at hab'
  subst hab'
  have hbMem := (Finset.mem_filter.mp hb).1
  have h := congrArg (fun a => slotDegree p a l) (retarget_slot_add_erase_eq l b)
  simp only [slot_degree_add, slot_degree_retarget2, ↓reduceIte] at h
  have := hd b hbMem l
  omega

lemma index_weight_retarget_add_erase_le {ι : Type} [Fintype ι] [DecidableEq ι] (l : ι)
    (I : WittMultiIndex fun _ : Fin 1 => m + 1) (b : WittMultiIndex fun _ : ι => m + 1) {d : ℕ}
    (hb : ∀ i, slotDegree p b i ≤ d * p ^ m) :
    indexWeight p (1 : ι → ℝ) (Finsupp.mapDomain (includeWittSlot l) I + eraseSlot l b) ≤
      indexWeight p (1 : Fin 1 → ℝ) I + ((card ι - 1) * d : ℕ) := by
  classical
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)) m
  rw [ArithmeticCore.V.FourPointHypotheses.AdaptedRescalingRepresentation.indexWeight_eq_sum, ArithmeticCore.V.FourPointHypotheses.AdaptedRescalingRepresentation.indexWeight_eq_sum, Fin.sum_univ_one]
  have hl : l ∈ Finset.univ := Finset.mem_univ l
  have hsum : ∑ i, slotDegree p (Finsupp.mapDomain (includeWittSlot l) I + eraseSlot l b) i =
      slotDegree p I 0 + ∑ i ∈ Finset.univ.erase l, slotDegree p b i := by
    rw [← Finset.add_sum_erase _ _ hl, slot_degree_add, slot_degree_retarget2, slot_degree_erase_self]
    simp only [↓reduceIte, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.ne_of_mem_erase hi
    rw [slot_degree_add, slot_degree_retarget2, slot_degree_erase_of_ne l b hi']
    simp only [hi', ↓reduceIte, zero_add]
  have hle : ∑ i ∈ Finset.univ.erase l, slotDegree p b i ≤ (card ι - 1) * d * p ^ m := by
    calc ∑ i ∈ Finset.univ.erase l, slotDegree p b i ≤ ∑ _i ∈ Finset.univ.erase l, d * p ^ m :=
          Finset.sum_le_sum fun i _ => hb i
      _ = (card ι - 1) * d * p ^ m := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hl, Finset.card_univ, smul_eq_mul,
            mul_assoc]
  rw [hsum, Nat.cast_add, add_div]
  have h2 : ((∑ i ∈ Finset.univ.erase l, slotDegree p b i : ℕ) : ℝ) / (p : ℝ) ^ m ≤
      (((card ι - 1) * d : ℕ) : ℝ) := by
    rw [div_le_iff₀ hp]
    exact_mod_cast hle
  linarith

end LayeredLineStatement

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials

namespace WeightBoundOfSlotDegreeSum

theorem sum_slot_degree_eq_sum_support {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : WittMultiIndex dep) :
    ∑ l, slotDegree p b l = ∑ v ∈ b.support, b v * p ^ v.1.2 := by
  simp only [slotDegree, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

theorem compatible_pairing_sum_formula {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : WittMultiIndex fun _ : ι => m + 1) : indexWeight p 1 b = ((∑ l, slotDegree p b l : ℕ) : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [sum_slot_degree_eq_sum_support]
  simp only [indexWeight, coordWeight, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp, mul_div_assoc]

end WeightBoundOfSlotDegreeSum

theorem weight_bound_of_slot_degree_sum : WeightBoundOfSlotDegreeSum := by
  intro p _ m K ι _ _ _ P d h
  rw [weightAtMost, mem_restrictSupport_iff]
  intro b hb
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  show indexWeight p 1 b ≤ d
  rw [WeightBoundOfSlotDegreeSum.compatible_pairing_sum_formula, div_le_iff₀ hp]
  exact_mod_cast h b hb

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open AuxiliaryTheory.CoordinateModels.WittPolynomials

namespace UnitWeightSlotDegreeFormula

private theorem sum_slot_degree_eq_finsupp_weight {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    (b : WittMultiIndex dep) :
    ∑ l, slotDegree p b l = Finsupp.weight (fun v : CoordIndex dep => p ^ v.1.2) b := by
  simp only [slotDegree, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

end UnitWeightSlotDegreeFormula

open UnitWeightSlotDegreeFormula in
theorem unit_weight_slot_degree_formula : UnitWeightSlotDegreeFormula := by
  intro p hp m ι _ _ I
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [sum_slot_degree_eq_finsupp_weight]
  simp only [indexWeight, coordWeight, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul, Pi.one_apply,
      one_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ]
  field_simp

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses

theorem rescaling_formula_bound_mono : RescalingFormulaBoundMono := by
  intro p _ m K ι _ _ Q D k k' e ε N hk hQ
  obtain ⟨R, hR, hR2⟩ := hQ
  refine ⟨R, mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hR a ha).trans (by exact_mod_cast hk), hR2⟩

end ArithmeticCore.FixedDegree2

end
