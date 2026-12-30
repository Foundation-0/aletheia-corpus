module

public import AbcConjecture.Foundations.JetTheory.RankTwo.Defs

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.RankTwoBounds

variable {k : Type} [Field k]

@[simp] theorem lineVanishingForm_infty (f g : k[X]) : lineVanishingForm OnePoint.infty f g = f := rfl
@[simp] theorem lineVanishingForm_coe (v : k) (f g : k[X]) : lineVanishingForm (v : OnePoint k) f g = g - C v * f := rfl
@[simp] theorem ordAt_infty (D : ℕ) (q : k[X]) : ordAt OnePoint.infty D q = D - q.natDegree := rfl
@[simp] theorem ordAt_coe (v : k) (D : ℕ) (q : k[X]) : ordAt (v : OnePoint k) D q = rootMultiplicity v q := rfl

theorem natDegree_left_le_lineDegree (f g : k[X]) : f.natDegree ≤ lineDegree₂ f g := le_max_left _ _
theorem natDegree_right_le_lineDegree (f g : k[X]) : g.natDegree ≤ lineDegree₂ f g := le_max_right _ _

theorem natDegree_lineVanishingForm_le (l : OnePoint k) (f g : k[X]) : (lineVanishingForm l f g).natDegree ≤ lineDegree₂ f g := by
  induction l using OnePoint.rec with
  | infty => exact natDegree_left_le_lineDegree f g
  | coe v =>
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_right_le_lineDegree f g) ?_)
    exact (natDegree_C_mul_le _ _).trans (natDegree_left_le_lineDegree f g)

theorem sum_ordAt_le {D : ℕ} {q : k[X]} (hq : q ≠ 0) (hD : q.natDegree ≤ D) (N : Finset (OnePoint k)) :
    ∑ v ∈ N, ordAt v D q ≤ D := by
  classical
  let S : Finset (OnePoint k) := q.roots.toFinset.map ⟨(↑), OnePoint.coe_injective⟩
  have hS : OnePoint.infty ∉ S := by simp [S]
  have h₁ : ∑ v ∈ N, ordAt v D q ≤ ∑ v ∈ insert OnePoint.infty S, ordAt v D q := by
    refine Finset.sum_le_sum_of_ne_zero fun v _ hv => ?_
    induction v using OnePoint.rec with
    | infty => exact Finset.mem_insert_self _ _
    | coe v =>
      refine Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨v, ?_, rfl⟩)
      rw [Multiset.mem_toFinset, mem_roots hq]
      exact (rootMultiplicity_pos hq).1 (Nat.pos_of_ne_zero hv)
  have h₂ : ∑ v ∈ S, ordAt v D q = q.roots.card := by
    rw [Finset.sum_map, ← Multiset.toFinset_sum_count_eq]
    exact Finset.sum_congr rfl fun v _ => (count_roots q).symm
  rw [Finset.sum_insert hS, h₂, ordAt_infty] at h₁
  have := card_roots' q
  omega

theorem ordAt_le {D : ℕ} {q : k[X]} (hq : q ≠ 0) (hD : q.natDegree ≤ D) (v : OnePoint k) : ordAt v D q ≤ D := by
  simpa using sum_ordAt_le hq hD {v}

theorem rootMultiplicity_pow {q : k[X]} (hq : q ≠ 0) (v : k) (n : ℕ) :
    rootMultiplicity v (q ^ n) = n * rootMultiplicity v q := by
  induction n with
  | zero => simp [rootMultiplicity_eq_zero]
  | succ n ih => rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hq) hq), ih, Nat.succ_mul]

theorem ordAt_pow {q : k[X]} (hq : q ≠ 0) (v : OnePoint k) (D n : ℕ) :
    ordAt v (n * D) (q ^ n) = n * ordAt v D q := by
  induction v using OnePoint.rec with
  | infty => rw [ordAt_infty, ordAt_infty, natDegree_pow, Nat.mul_sub]
  | coe v => exact rootMultiplicity_pow hq v n

theorem lineDegree_pow (f g : k[X]) (n : ℕ) : lineDegree₂ (f ^ n) (g ^ n) = n * lineDegree₂ f g := by
  rw [lineDegree₂, lineDegree₂, natDegree_pow, natDegree_pow, Nat.mul_max_mul_left]

theorem lineDegree_eq_zero_of_lineVanishingForm {f g : k[X]} (h : IsCoprime f g) {l : OnePoint k} (hl : lineVanishingForm l f g = 0) :
    lineDegree₂ f g = 0 := by
  induction l using OnePoint.rec with
  | infty =>
    obtain rfl : f = 0 := hl
    rw [lineDegree₂, natDegree_eq_zero_of_isUnit (isCoprime_zero_left.1 h)]
    rfl
  | coe v =>
    obtain rfl : g = C v * f := sub_eq_zero.1 hl
    have hf : f.natDegree = 0 := natDegree_eq_zero_of_isUnit (h.isUnit_of_dvd (dvd_mul_left _ _))
    have := natDegree_C_mul_le v f
    rw [lineDegree₂]
    omega

theorem lineVanishingForm_eq_zero_unique {f g : k[X]} (h : IsCoprime f g) {l l' : OnePoint k} (hl : lineVanishingForm l f g = 0)
    (hl' : lineVanishingForm l' f g = 0) : l = l' := by
  have hne : ¬ (f = 0 ∧ g = 0) := fun e => not_isCoprime_zero_zero (e.1 ▸ e.2 ▸ h)
  induction l using OnePoint.rec with
  | infty =>
    induction l' using OnePoint.rec with
    | infty => rfl
    | coe w => exact absurd ⟨hl, by simpa [show f = 0 from hl] using hl'⟩ hne
  | coe v =>
    induction l' using OnePoint.rec with
    | infty => exact absurd ⟨hl', by simpa [show f = 0 from hl'] using hl⟩ hne
    | coe w =>
      have e : g = C v * f := sub_eq_zero.1 hl
      have e' : g = C w * f := sub_eq_zero.1 hl'
      have hf : f ≠ 0 := fun h0 => hne ⟨h0, by simp [e, h0]⟩
      rw [C_injective (mul_right_cancel₀ hf (e.symm.trans e'))]

theorem contact_of_ne (a : ℕ) (b l : OnePoint k) {f g : k[X]} (hl : lineVanishingForm l f g ≠ 0) :
    contact a b l f g = min (a : ℤ) (2 * ordAt b (lineDegree₂ f g) (lineVanishingForm l f g) - a) := ite_eq_right hl

theorem contact_le (a : ℕ) (b l : OnePoint k) (f g : k[X]) : contact a b l f g ≤ a := by
  unfold contact
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem lineGap_le_of_const (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g)
    (hD : lineDegree₂ f g = 0) : lineGap (fun _ => a) N f g ≤ (2 - N.card) * a := by
  classical
  have hc : ∀ v ∈ N, contact a v v f g ≤ (if lineVanishingForm v f g = 0 then 2 * (a : ℤ) else 0) - a := by
    intro v _
    split_ifs with hv
    · linarith [contact_le a v v f g]
    · have := ordAt_le hv (natDegree_lineVanishingForm_le v f g) v
      rw [contact_of_ne a v v hv]
      refine (min_le_right _ _).trans ?_
      omega
  have hcard : (N.filter fun v => lineVanishingForm v f g = 0).card ≤ 1 :=
    Finset.card_le_one.2 fun v hv w hw =>
      lineVanishingForm_eq_zero_unique h (Finset.mem_filter.1 hv).2 (Finset.mem_filter.1 hw).2
  have hs := Finset.sum_le_sum hc
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
    nsmul_eq_mul] at hs
  have hcard' : ((N.filter fun v => lineVanishingForm v f g = 0).card : ℤ) ≤ 1 := by exact_mod_cast hcard
  have ha : (0 : ℤ) ≤ a := Int.natCast_nonneg a
  simp only [lineGap, gapAt, id, hD]
  nlinarith

theorem lineGap_of_pos (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g) (hD : lineDegree₂ f g ≠ 0) :
    lineGap (fun _ => a) N f g =
      ∑ v ∈ N, min (a : ℤ) (2 * ordAt v (lineDegree₂ f g) (lineVanishingForm v f g) - a) - 2 * lineDegree₂ f g := by
  simp only [lineGap, gapAt, id]
  congr 1
  exact Finset.sum_congr rfl fun v _ => contact_of_ne a v v fun e => hD (lineDegree_eq_zero_of_lineVanishingForm h e)

theorem ordAt_lineVanishingForm_le {f g : k[X]} (h : IsCoprime f g) (hD : lineDegree₂ f g ≠ 0) (v : OnePoint k) :
    ordAt v (lineDegree₂ f g) (lineVanishingForm v f g) ≤ lineDegree₂ f g :=
  ordAt_le (fun e => hD (lineDegree_eq_zero_of_lineVanishingForm h e)) (natDegree_lineVanishingForm_le v f g) v

theorem lineGap_le_card_mul_min_sub (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g) (hD : lineDegree₂ f g ≠ 0) :
    lineGap (fun _ => a) N f g ≤ N.card * min (a : ℤ) (2 * lineDegree₂ f g - a) - 2 * lineDegree₂ f g := by
  rw [lineGap_of_pos a N h hD, ← nsmul_eq_mul, ← Finset.sum_const]
  refine sub_le_sub_right (Finset.sum_le_sum fun v _ => min_le_min_left _ ?_) _
  have := ordAt_lineVanishingForm_le h hD v
  omega

theorem lineGap_nonpos_of_two (a : ℕ) {N : Finset (OnePoint k)} (h2 : N.card = 2) {f g : k[X]}
    (h : IsCoprime f g) : lineGap (fun _ => a) N f g ≤ 0 := by
  by_cases hD : lineDegree₂ f g = 0
  · simpa [h2] using lineGap_le_of_const a N h hD
  · have := lineGap_le_card_mul_min_sub a N h hD
    rw [h2] at this
    omega

end AbcFoundations.JetTheory.RankTwoBounds
