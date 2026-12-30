module

public import AbcConjecture.Foundations.DiagonalArgument.Indicators

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open Fintype (card)
noncomputable section
variable {D i j lo hi lo' hi' : ℕ} {H : ℕ → ℕ} {P : ExponentVector → Prop} {a b w : WeightRing} {ι : Type}

private lemma tot_add (e e' : ExponentVector) : tot (e + e') = tot e + tot e' :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
private lemma tot_single (i : ℕ) (k : ℤ) : tot (Finsupp.single i k) = k := Finsupp.sum_single_index rfl
private lemma tot_zero : tot 0 = 0 := rfl
private lemma tot_eq_range {e : ExponentVector} (h : ∀ j ∈ e.support, j < i) : tot e = ∑ k ∈ range i, e k :=
  Finsupp.sum_of_support_subset e (fun j hj => mem_range.2 (h j hj)) _ fun _ _ => rfl
private lemma len_eq_sum {e : ExponentVector} {s : Finset ℕ} (h : e.support ⊆ s) : len e = ∑ k ∈ s, (e k).natAbs :=
  Finsupp.sum_of_support_subset e h _ fun _ _ => rfl
private lemma len_add_le (e e' : ExponentVector) : len (e + e') ≤ len e + len e' := by
  rw [len_eq_sum (Finsupp.support_add (g₁ := e) (g₂ := e')), len_eq_sum (e := e) subset_union_left,
    len_eq_sum (e := e') subset_union_right, ← sum_add_distrib]
  exact sum_le_sum fun k _ => Int.natAbs_add_le _ _
private lemma len_single (i : ℕ) (k : ℤ) : len (Finsupp.single i k) = k.natAbs := Finsupp.sum_single_index rfl
private lemma natAbs_le_len (e : ExponentVector) (k : ℕ) : (e k).natAbs ≤ len e := by
  rw [len_eq_sum (subset_insert k e.support)]
  exact single_le_sum (f := fun k => (e k).natAbs) (fun _ _ => Nat.zero_le _) (mem_insert_self _ _)

private lemma intCast_eq (z : ℤ) : (z : WeightRing) = AddMonoidAlgebra.single 0 z := by
  rw [AddMonoidAlgebra.intCast_def, Int.cast_id]
private lemma eq_sum_single (w : WeightRing) : w = ∑ e ∈ w.coeff.support, AddMonoidAlgebra.single e (w.coeff e) :=
  (AddMonoidAlgebra.sum_coeff_single w).symm

private def wt (D : ℕ) (e : ExponentVector) : ℝ := 2 ^ ((len e : ℝ) / D)
private lemma one_le_wt (D : ℕ) (e : ExponentVector) : 1 ≤ wt D e := Real.one_le_rpow one_le_two (by positivity)
private lemma wt_nonneg (D : ℕ) (e : ExponentVector) : 0 ≤ wt D e := zero_le_one.trans (one_le_wt D e)
private lemma wt_add_le (D : ℕ) (e e' : ExponentVector) : wt D (e + e') ≤ wt D e * wt D e' := by
  unfold wt
  rw [← Real.rpow_add two_pos, ← add_div]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg D))
  exact_mod_cast len_add_le e e'
private lemma nrm_eq_sum {s : Finset ExponentVector} (h : w.coeff.support ⊆ s) :
    nrm D w = ∑ e ∈ s, |(w.coeff e : ℝ)| * wt D e :=
  Finsupp.sum_of_support_subset w.coeff h _ fun _ _ => by simp
private lemma nrm_single (e : ExponentVector) (z : ℤ) : nrm D (AddMonoidAlgebra.single e z) = |(z : ℝ)| * wt D e := by
  rw [nrm, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp), wt]
private lemma term_le_nrm (e : ExponentVector) : |(w.coeff e : ℝ)| * wt D e ≤ nrm D w := by
  rw [nrm_eq_sum (subset_insert e w.coeff.support)]
  exact single_le_sum (f := fun e => |(w.coeff e : ℝ)| * wt D e)
    (fun e _ => mul_nonneg (abs_nonneg _) (wt_nonneg D e)) (mem_insert_self _ _)
private lemma mass_le_nrm : ∑ e ∈ w.coeff.support, |(w.coeff e : ℝ)| ≤ nrm D w := by
  rw [nrm_eq_sum Subset.rfl]
  exact sum_le_sum fun e _ => le_mul_of_one_le_right (abs_nonneg _) (one_le_wt D e)

lemma nrm_nonneg (D w) : 0 ≤ nrm D w :=
  (mul_nonneg (abs_nonneg _) (wt_nonneg D 0)).trans (term_le_nrm (w := w) 0)
@[simp] lemma nrm_zero : nrm D 0 = 0 := by simp [nrm]
@[simp] lemma nrm_one : nrm D 1 = 1 := by simp [AddMonoidAlgebra.one_def, nrm_single, wt, len]
@[simp] lemma nrm_neg : nrm D (-w) = nrm D w := by
  rw [nrm_eq_sum (w := -w) (s := w.coeff.support) (by simp), nrm_eq_sum (w := w) Subset.rfl]
  simp
lemma nrm_add_le : nrm D (a + b) ≤ nrm D a + nrm D b := by
  have h : (a + b).coeff.support ⊆ a.coeff.support ∪ b.coeff.support := by
    rw [AddMonoidAlgebra.coeff_add]; exact Finsupp.support_add
  rw [nrm_eq_sum h, nrm_eq_sum (w := a) subset_union_left, nrm_eq_sum (w := b) subset_union_right,
    ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [← add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Int.cast_add]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (wt_nonneg D e)
private lemma nrm_sum_le' (s : Finset ι) (f : ι → WeightRing) : nrm D (∑ i ∈ s, f i) ≤ ∑ i ∈ s, nrm D (f i) :=
  Finset.le_sum_of_subadditive (nrm D) nrm_zero.le (fun _ _ => nrm_add_le) s f
lemma nrm_mul_le : nrm D (a * b) ≤ nrm D a * nrm D b := by
  conv_lhs => rw [eq_sum_single a, eq_sum_single b, sum_mul_sum]
  rw [nrm_eq_sum (w := a) Subset.rfl, nrm_eq_sum (w := b) Subset.rfl, sum_mul_sum]
  refine (nrm_sum_le' _ _).trans (sum_le_sum fun e _ => (nrm_sum_le' _ _).trans (sum_le_sum fun e' _ => ?_))
  rw [AddMonoidAlgebra.single_mul_single, nrm_single, Int.cast_mul, abs_mul, mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (wt_add_le D e e') (by positivity)
lemma nrm_sum_le (s : Finset ι) (f : ι → WeightRing) : nrm D (∑ i ∈ s, f i) ≤ ∑ i ∈ s, nrm D (f i) := nrm_sum_le' s f
lemma nrm_prod_le (s : Finset ι) (f : ι → WeightRing) : nrm D (∏ i ∈ s, f i) ≤ ∏ i ∈ s, nrm D (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [prod_insert hk, prod_insert hk]
    exact nrm_mul_le.trans (mul_le_mul_of_nonneg_left ih (nrm_nonneg _ _))
lemma IsSignOrZero.nrm_le (h : IsSignOrZero w) : nrm D w ≤ 1 := by
  obtain ⟨s, rfl⟩ := h
  cases s <;> simp
lemma nrm_ind_le (p : Prop) : nrm D (ind p) ≤ 1 := (IsSignOrZero.ind p).nrm_le
lemma nrm_mono {p : SignType × ℤ} (h : |p.2| ≤ D) : nrm D (mono i p) ≤ 2 := by
  have h1 : |((p.1 : ℤ) : ℝ)| ≤ 1 := by cases p.1 <;> simp
  have h2 : wt D (Finsupp.single i p.2) ≤ 2 := by
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_one_of_le₀ ?_ (Nat.cast_nonneg D))).trans
      (Real.rpow_one 2).le
    rw [len_single, Nat.cast_le]
    exact Int.ofNat_le.1 ((Int.natCast_natAbs p.2).trans_le h)
  rw [mono, nrm_single]
  exact (mul_le_of_le_one_left (wt_nonneg _ _) h1).trans h2
lemma norm_monomial₂ (e : ExponentVector) : nrm D (xp e) = 2 ^ ((len e : ℝ) / D) := by simp [xp, nrm_single, wt]
lemma coeff_le {c : ℕ} (h : nrm D w ≤ 2 ^ c) (e : ExponentVector) : |w.coeff e| ≤ 2 ^ c := by
  have := ((le_mul_of_one_le_right (abs_nonneg _) (one_le_wt D e)).trans (term_le_nrm (w := w) e)).trans h
  exact_mod_cast this
lemma len_le {c : ℕ} (hD : 0 < D) (h : nrm D w ≤ 2 ^ c) {e : ExponentVector} (he : e ∈ w.coeff.support) : len e ≤ D * c := by
  have h1 : (1 : ℝ) ≤ |(w.coeff e : ℝ)| := by exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.1 he)
  have h2 : wt D e ≤ 2 ^ (c : ℝ) := by
    rw [Real.rpow_natCast]
    exact ((le_mul_of_one_le_left (wt_nonneg D e) h1).trans (term_le_nrm e)).trans h
  rw [wt, Real.rpow_le_rpow_left_iff one_lt_two, div_le_iff₀' (by exact_mod_cast hD)] at h2
  exact_mod_cast h2

private lemma epochs_single {e : ExponentVector} (z : ℤ) (h : ∀ j ∈ e.support, lo ≤ j ∧ j < hi) :
    VariablesInRange lo hi (AddMonoidAlgebra.single e z) := fun e' he' => by
  rw [AddMonoidAlgebra.coeff_single] at he'
  rwa [mem_singleton.1 (Finsupp.support_single_subset he')]
lemma VariablesInRange.mono (h : VariablesInRange lo hi w) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : VariablesInRange lo' hi' w :=
  fun e he j hj => ⟨h1.trans (h e he j hj).1, (h e he j hj).2.trans_le h2⟩
lemma VariablesInRange.zero : VariablesInRange lo hi 0 := fun e he => by simp at he
lemma VariablesInRange.intCast (z : ℤ) : VariablesInRange lo hi (z : WeightRing) := intCast_eq z ▸ epochs_single z (by simp)
lemma IsSignOrZero.ep (h : IsSignOrZero w) : VariablesInRange lo hi w := by
  obtain ⟨s, rfl⟩ := h
  rw [← SignType.intCast_cast]
  exact VariablesInRange.intCast _
lemma VariablesInRange.add (h : VariablesInRange lo hi a) (h' : VariablesInRange lo hi b) : VariablesInRange lo hi (a + b) := fun e he => by
  rw [AddMonoidAlgebra.coeff_add] at he
  exact (mem_union.1 (Finsupp.support_add he)).elim (h e) (h' e)
lemma VariablesInRange.mul (h : VariablesInRange lo hi a) (h' : VariablesInRange lo hi b) : VariablesInRange lo hi (a * b) := fun e he j hj => by
  obtain ⟨e₁, h₁, e₂, h₂, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset a b he)
  exact (mem_union.1 (Finsupp.support_add hj)).elim (h e₁ h₁ j) (h' e₂ h₂ j)
lemma VariablesInRange.sum {s : Finset ι} {f : ι → WeightRing} (h : ∀ i ∈ s, VariablesInRange lo hi (f i)) : VariablesInRange lo hi (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => VariablesInRange.add) VariablesInRange.zero h
lemma VariablesInRange.prod {s : Finset ι} {f : ι → WeightRing} (h : ∀ i ∈ s, VariablesInRange lo hi (f i)) : VariablesInRange lo hi (∏ i ∈ s, f i) :=
  Finset.prod_induction f _ (fun _ _ => VariablesInRange.mul) IsSignOrZero.one.ep h
lemma epochs_mono (p : SignType × ℤ) (h1 : lo ≤ i) (h2 : i < hi) : VariablesInRange lo hi (mono i p) :=
  epochs_single _ fun j hj => by
    rw [mem_singleton.1 (Finsupp.support_single_subset hj)]
    exact ⟨h1, h2⟩
lemma epochs_xp {e : ExponentVector} (h : ∀ j ∈ e.support, lo ≤ j ∧ j < hi) : VariablesInRange lo hi (xp e) := epochs_single 1 h

private lemma keptValueOn_zero : keptValueOn P 0 = 0 := by simp [keptValueOn]
private lemma keptValueOn_eq_sum :
    keptValueOn P w = ∑ e ∈ w.coeff.support, if P e then w.coeff e * (2 : ℚ) ^ (-tot e) else 0 := rfl
lemma keptValueOn_add : keptValueOn P (a + b) = keptValueOn P a + keptValueOn P b := by
  unfold keptValueOn
  rw [AddMonoidAlgebra.coeff_add]
  refine Finsupp.sum_add_index' (fun e => by simp) fun e x y => ?_
  split_ifs <;> simp [add_mul]
lemma keptValueOn_sum (s : Finset ι) (f : ι → WeightRing) : keptValueOn P (∑ i ∈ s, f i) = ∑ i ∈ s, keptValueOn P (f i) :=
  map_sum (⟨⟨keptValueOn P, keptValueOn_zero⟩, fun _ _ => keptValueOn_add⟩ : WeightRing →+ ℚ) f s
lemma keptValueOn_intCast_mul (z : ℤ) : keptValueOn P ((z : WeightRing) * w) = z * keptValueOn P w := by
  rw [← zsmul_eq_mul, ← zsmul_eq_mul]
  exact map_zsmul (⟨⟨keptValueOn P, keptValueOn_zero⟩, fun _ _ => keptValueOn_add⟩ : WeightRing →+ ℚ) z w
lemma keptValueOn_single (e : ExponentVector) (z : ℤ) :
    keptValueOn P (AddMonoidAlgebra.single e z) = if P e then z * (2 : ℚ) ^ (-tot e) else 0 := by
  rw [keptValueOn, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
private lemma keptValueOn_mul_of_iff (hP : ∀ e, ∀ e' ∈ b.coeff.support, (P (e + e') ↔ P e)) :
    keptValueOn P (a * b) = keptValueOn P a * ev b := by
  conv_lhs => rw [eq_sum_single a, eq_sum_single b, sum_mul_sum]
  rw [keptValueOn_eq_sum (w := a), ev, keptValueOn_eq_sum (w := b), sum_mul_sum, keptValueOn_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [keptValueOn_sum]
  refine sum_congr rfl fun e' he' => ?_
  rw [AddMonoidAlgebra.single_mul_single, keptValueOn_single, ite_eq_left trivial, if_congr (hP e e' he') rfl rfl]
  split_ifs
  · rw [tot_add, neg_add, zpow_add₀ two_ne_zero, Int.cast_mul, mul_mul_mul_comm]
  · rw [zero_mul]
lemma ev_mul : ev (a * b) = ev a * ev b := keptValueOn_mul_of_iff fun _ _ _ => Iff.rfl
lemma ev_mono (p : SignType × ℤ) : ev (mono i p) = (p.1 : ℤ) * (2 : ℚ) ^ (-p.2) := by
  rw [ev, mono, keptValueOn_single, ite_eq_left trivial, tot_single]
lemma ev_intCast (z : ℤ) : ev (z : WeightRing) = z := by
  simp [ev, intCast_eq, keptValueOn_single, tot_zero]
lemma keptValueOn_mul_of_variablesInRange (hP : ∀ e h, P (e + Finsupp.single i h) ↔ P e) (hb : VariablesInRange i (i + 1) b) :
    keptValueOn P (a * b) = keptValueOn P a * ev b := by
  refine keptValueOn_mul_of_iff fun e e' he' => ?_
  have hs : e'.support ⊆ {i} := fun j hj => by
    have := hb e' he' j hj
    exact mem_singleton.2 (by omega)
  rw [Finsupp.support_subset_singleton.1 hs]
  exact hP e _
lemma inTruncationWindow_shift (h : j ≤ i) (e : ExponentVector) (k : ℤ) : InTruncationWindow H j (e + Finsupp.single i k) ↔ InTruncationWindow H j e := by
  refine forall₂_congr fun l hl => ?_
  have : ∑ m ∈ range (l + 1), (e + Finsupp.single i k) m = ∑ m ∈ range (l + 1), e m :=
    sum_congr rfl fun m hm => by
      have : m ≠ i := by have := mem_range.1 hm; omega
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne this, add_zero]
  rw [this]
private lemma inTruncationWindow_succ {e : ExponentVector} :
    InTruncationWindow H (i + 1) e ↔ InTruncationWindow H i e ∧ 0 < ∑ k ∈ range (i + 1), e k ∧ ∑ k ∈ range (i + 1), e k ≤ H i := by
  simp only [InTruncationWindow, Nat.forall_lt_succ_right]
private lemma inTruncationWindow_succ_tot (h : VariablesInRange 0 (i + 1) w) {e : ExponentVector} (he : e ∈ w.coeff.support) :
    InTruncationWindow H (i + 1) e ↔ InTruncationWindow H i e ∧ 0 < tot e ∧ tot e ≤ H i := by
  rw [inTruncationWindow_succ, tot_eq_range fun j hj => (h e he j hj).2]
private lemma tot_mem_of_inTruncationWindow (hi : 1 ≤ i) (h : VariablesInRange 0 i w) {e : ExponentVector} (he : e ∈ w.coeff.support)
    (hw : InTruncationWindow H i e) : 0 < tot e ∧ tot e ≤ H (i - 1) := by
  obtain ⟨i, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
  exact ((inTruncationWindow_succ_tot h he).1 hw).2

private lemma keptValueOn_congr {Q : ExponentVector → Prop} (h : ∀ e ∈ w.coeff.support, (P e ↔ Q e)) : keptValueOn P w = keptValueOn Q w :=
  sum_congr rfl fun e he => if_congr (h e he) rfl rfl
private lemma keptValueOn_split (Q : ExponentVector → Prop) :
    keptValueOn P w = keptValueOn (fun e => P e ∧ Q e) w + keptValueOn (fun e => P e ∧ ¬ Q e) w := by
  simp only [keptValueOn_eq_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases P e <;> by_cases Q e <;> simp [*]
private lemma twoPowDvd_keptValueOn {k : ℤ} (h : ∀ e ∈ w.coeff.support, P e → tot e ≤ k) : TwoPowDvd (-k) (keptValueOn P w) := by
  refine ⟨∑ e ∈ w.coeff.support, if P e then w.coeff e * 2 ^ (k - tot e).toNat else 0, ?_⟩
  rw [keptValueOn_eq_sum, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun e he => ?_
  split_ifs with hp
  · push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 (h e he hp)), mul_left_comm, ← zpow_add₀ two_ne_zero]
    congr 2
    ring
  · simp
private lemma abs_keptValueOn_le {k : ℕ} (h : ∀ e ∈ w.coeff.support, P e → (k : ℤ) ≤ tot e) :
    (|keptValueOn P w| : ℝ) ≤ nrm D w / 2 ^ k := by
  refine le_trans ?_ (div_le_div_of_nonneg_right mass_le_nrm (by positivity))
  rw [keptValueOn_eq_sum, Rat.cast_sum, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
  split_ifs with hp
  · push_cast
    rw [abs_mul, div_eq_mul_inv, ← zpow_natCast, ← zpow_neg, abs_of_pos (zpow_pos (two_pos (α := ℝ)) _)]
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ one_le_two (neg_le_neg (h e he hp))) (abs_nonneg _)
  · rw [Rat.cast_zero, abs_zero]
    positivity

lemma abs_kept_le (hi : 1 ≤ i) (h : VariablesInRange 0 i w) : (|kept H i w| : ℝ) ≤ nrm D w := by
  simpa [kept] using abs_keptValueOn_le (D := D) (k := 0) fun e he hw => (tot_mem_of_inTruncationWindow (H := H) hi h he hw).1.le
lemma kept_pole (hi : 1 ≤ i) (h : VariablesInRange 0 i w) : TwoPowDvd (-(H (i - 1) : ℤ)) (kept H i w) :=
  twoPowDvd_keptValueOn fun _ he hw => (tot_mem_of_inTruncationWindow hi h he hw).2
lemma kept_succ (hi : 1 ≤ i) (h : VariablesInRange 0 i w) (hH : H (i - 1) ≤ H i) : kept H (i + 1) w = kept H i w := by
  refine keptValueOn_congr fun e he => ?_
  rw [inTruncationWindow_succ_tot (h.mono le_rfl (Nat.le_succ i)) he, and_iff_left_iff_imp]
  intro hw
  obtain ⟨h1, h2⟩ := tot_mem_of_inTruncationWindow hi h he hw
  exact ⟨h1, h2.trans (Int.ofNat_le.2 hH)⟩
lemma kept_start (h : 0 < H 0) (z : ℤ) :
    kept H 1 (xp (Finsupp.single 0 (H 0)) * (z : WeightRing)) = z / 2 ^ H 0 := by
  have hw : InTruncationWindow H 1 (Finsupp.single 0 (H 0)) := by simpa [InTruncationWindow] using h
  rw [kept, mul_comm, keptValueOn_intCast_mul, xp, keptValueOn_single, ite_eq_left hw, tot_single]
  simp [div_eq_mul_inv]

lemma Cong.refl {ε : ℚ} (h : 0 ≤ ε) (a : ℚ) : Cong ε a a := ⟨0, by simpa using h⟩
lemma Cong.trans {ε ε' a b c : ℚ} (h : Cong ε a b) (h' : Cong ε' b c) : Cong (ε + ε') a c := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨z', hz'⟩ := h'
  refine ⟨z + z', le_trans ?_ ((abs_add_le _ _).trans (add_le_add hz hz'))⟩
  refine le_of_eq (congrArg _ ?_)
  push_cast
  ring
lemma Cong.mono {ε ε' a b : ℚ} (h : Cong ε a b) (h' : ε ≤ ε') : Cong ε' a b := h.imp fun _ k => k.trans h'
lemma Cong.add_right {ε a b : ℚ} (h : Cong ε a b) (c : ℚ) : Cong ε (a + c) (b + c) := by
  simpa only [Cong, add_sub_add_right_eq_sub] using h

theorem trunc {c s : ℕ} (h : VariablesInRange 0 (i + 1) w) (hn : nrm D w ≤ 2 ^ c) (hH : c + s ≤ H i) :
    Cong (1 / 2 ^ s) (kept H i w) (kept H (i + 1) w) := by
  obtain ⟨z, hz⟩ : TwoPowDvd (-0) (keptValueOn (fun e => InTruncationWindow H i e ∧ tot e ≤ 0) w) := twoPowDvd_keptValueOn fun _ _ h => h.2
  have hsmall := abs_keptValueOn_le (D := D) (w := w) (k := c + s)
    (P := fun e => (InTruncationWindow H i e ∧ ¬ tot e ≤ 0) ∧ ¬ tot e ≤ H i) fun e _ h => by have := h.2; omega
  have hnext : kept H (i + 1) w = keptValueOn (fun e => (InTruncationWindow H i e ∧ ¬ tot e ≤ 0) ∧ tot e ≤ H i) w :=
    keptValueOn_congr fun e he => by rw [inTruncationWindow_succ_tot h he, not_le, and_assoc]
  refine ⟨z, ?_⟩
  rw [hnext, kept, keptValueOn_split fun e => tot e ≤ 0, hz,
    keptValueOn_split (P := fun e => InTruncationWindow H i e ∧ ¬ tot e ≤ 0) fun e => tot e ≤ H i]
  have hle : nrm D w / 2 ^ (c + s) ≤ 1 / 2 ^ s := by
    rw [pow_add, ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).2 hn) (by positivity)
  have hq : |keptValueOn (fun e => (InTruncationWindow H i e ∧ ¬ tot e ≤ 0) ∧ ¬ tot e ≤ H i) w| ≤ 1 / 2 ^ s := by
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    exact hsmall.trans hle
  convert hq using 2
  rw [neg_zero, zpow_zero]
  ring

lemma EvaluatesAtHalf.refl (w : WeightRing) : EvaluatesAtHalf i w w := fun _ _ _ => rfl
lemma EvaluatesAtHalf.mul {a' b' : WeightRing} (h : EvaluatesAtHalf i a' a) (h' : EvaluatesAtHalf i b' b) : EvaluatesAtHalf i (a' * b') (a * b) := fun P hP L => by
  rw [← mul_assoc, h' P hP, mul_right_comm, h P hP, mul_assoc, mul_comm b]
lemma EvaluatesAtHalf.sum {s : Finset ι} {f f' : ι → WeightRing} (h : ∀ k ∈ s, EvaluatesAtHalf i (f' k) (f k)) :
    EvaluatesAtHalf i (∑ k ∈ s, f' k) (∑ k ∈ s, f k) := fun P hP L => by
  rw [mul_sum, mul_sum, keptValueOn_sum, keptValueOn_sum]
  exact sum_congr rfl fun k hk => h k hk P hP L
lemma EvaluatesAtHalf.prod {s : Finset ι} {f f' : ι → WeightRing} (h : ∀ k ∈ s, EvaluatesAtHalf i (f' k) (f k)) :
    EvaluatesAtHalf i (∏ k ∈ s, f' k) (∏ k ∈ s, f k) := by
  induction s using Finset.induction_on with
  | empty => exact EvaluatesAtHalf.refl _
  | insert k s hk ih =>
    rw [prod_insert hk, prod_insert hk]
    exact (h k (mem_insert_self _ _)).mul (ih fun l hl => h l (mem_insert_of_mem hl))
lemma EvaluatesAtHalf.kept {a' : WeightRing} (h : EvaluatesAtHalf i a' a) (L : WeightRing) : kept H i (L * a') = kept H i (L * a) :=
  h _ (fun e k => inTruncationWindow_shift le_rfl e k) L
private lemma exists_bits : ∀ {c n : ℕ}, n < 2 ^ c → ∃ b : Fin c → SignType, (n : ℤ) = ∑ k, (b k : ℤ) * 2 ^ k.1
  | 0, n, h => ⟨Fin.elim0, by simpa using h⟩
  | c + 1, n, h => by
    by_cases hn : n < 2 ^ c
    · obtain ⟨b, hb⟩ := exists_bits hn
      exact ⟨Fin.snoc (α := fun _ => SignType) b 0, by simp [Fin.sum_univ_castSucc, hb]⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hn)
      obtain ⟨b, hb⟩ := exists_bits (c := c) (n := m) (by rw [pow_succ] at h; omega)
      exact ⟨Fin.snoc (α := fun _ => SignType) b 1, by simp [Fin.sum_univ_castSucc, hb]⟩
lemma exists_digits {c : ℕ} {z : ℤ} (h : |z| ≤ 2 ^ c) :
    ∃ b : Fin (c + 1) → SignType, z = ∑ k, (b k : ℤ) * 2 ^ k.1 := by
  have hlt : z.natAbs < 2 ^ (c + 1) := by
    have : z.natAbs ≤ 2 ^ c := by exact_mod_cast (Int.natCast_natAbs z).trans_le h
    exact this.trans_lt (Nat.pow_lt_pow_succ one_lt_two)
  obtain ⟨b, hb⟩ := exists_bits hlt
  rcases Int.natAbs_eq z with e | e
  · exact ⟨b, e.trans hb⟩
  · exact ⟨fun k => -b k, by rw [e, hb]; simp⟩
def exOf {R : Type} [Fintype R] (v : R → ℕ) (d : ℕ) (n : R → ℕ) : ExponentVector := ∑ k, Finsupp.single (v k) ((n k : ℤ) - d)
section exOf
variable {R : Type} [Fintype R] {v : R → ℕ} {d : ℕ}
private lemma exOf_apply (hv : v.Injective) (n : R → ℕ) (r : R) : exOf v d n (v r) = (n r : ℤ) - d := by
  rw [exOf, Finsupp.finsetSum_apply, Fintype.sum_eq_single r fun r' hr => Finsupp.single_eq_of_ne (hv.ne hr).symm,
    Finsupp.single_eq_same]
private lemma exOf_apply_of_notMem (n : R → ℕ) (hj : j ∉ Set.range v) : exOf v d n j = 0 := by
  rw [exOf, Finsupp.finsetSum_apply]
  exact sum_eq_zero fun r _ => Finsupp.single_eq_of_ne fun e => hj ⟨r, e.symm⟩
private lemma exOf_injective (hv : v.Injective) {N : ℕ} :
    Function.Injective fun n : R → Fin N => exOf v d fun r => n r := fun n n' h => by
  ext r
  have := congrArg (fun e : ExponentVector => e (v r)) h
  simp only [exOf_apply hv] at this
  omega
private lemma exists_exOf (hv : v.Injective) {e : ExponentVector} (hl : len e ≤ d) (he : ∀ j ∈ e.support, j ∈ Set.range v) :
    ∃ n : R → Fin (2 * d + 1), (exOf v d fun r => n r) = e := by
  have hb : ∀ r, (e (v r)).natAbs ≤ d := fun r => (natAbs_le_len e _).trans hl
  refine ⟨fun r => ⟨(e (v r) + d).toNat, by have := hb r; omega⟩, Finsupp.ext fun j => ?_⟩
  by_cases hj : j ∈ Set.range v
  · obtain ⟨r, rfl⟩ := hj
    have := hb r
    simp only [exOf_apply hv]
    omega
  · rw [exOf_apply_of_notMem _ hj, Finsupp.notMem_support_iff.1 (mt (he j) hj)]
end exOf

private lemma evaluatesAtHalf_signed_digit (s : SignType) (k : ℕ) : EvaluatesAtHalf i (mono i (s, -(k : ℤ))) (((s : ℤ) * 2 ^ k : ℤ) : WeightRing) :=
  fun P hP L => by
    rw [keptValueOn_mul_of_variablesInRange hP (epochs_mono _ le_rfl (Nat.lt_succ_self i)), ev_mono, mul_comm L, keptValueOn_intCast_mul, mul_comm]
    simp

theorem digits {R : Type} [Fintype R] {v : R → ℕ} (hv : v.Injective) {c : ℕ} (hD : 0 < D) (h : nrm D w ≤ 2 ^ c)
    (hw : ∀ e ∈ w.coeff.support, ∀ j ∈ e.support, j ∈ Set.range v) :
    ∃ b : (R → Fin (2 * (D * c) + 1)) → Fin (c + 1) → SignType,
      EvaluatesAtHalf i (∑ n, ∑ k, xp (exOf v (D * c) fun r => n r) * mono i (b n k, -(k.1 : ℤ))) w := by
  set ex : (R → Fin (2 * (D * c) + 1)) → ExponentVector := fun n => exOf v (D * c) fun r => n r with hex
  choose b hb using fun n => exists_digits (coeff_le h (ex n))
  refine ⟨b, ?_⟩
  have hsupp : w.coeff.support ⊆ univ.image ex := fun e he => by
    obtain ⟨n, hn⟩ := exists_exOf hv (len_le hD h he) (hw e he)
    exact mem_image.2 ⟨n, mem_univ _, hn⟩
  have hsum : ∑ n, ∑ k, xp (ex n) * (((b n k : ℤ) * 2 ^ k.1 : ℤ) : WeightRing) = w := by
    conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single w,
      Finsupp.sum_of_support_subset _ hsupp _ fun _ _ => AddMonoidAlgebra.single_zero _,
      sum_image (exOf_injective hv).injOn]
    refine sum_congr rfl fun n _ => ?_
    rw [← mul_sum, ← Int.cast_sum, ← hb n, intCast_eq, xp, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
  rw [← hsum]
  exact EvaluatesAtHalf.sum fun n _ => EvaluatesAtHalf.sum fun k _ => (EvaluatesAtHalf.refl _).mul (evaluatesAtHalf_signed_digit _ _)

end
end AbcFoundations.Diagonal
