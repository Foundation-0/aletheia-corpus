import Erdos1183.TerminalPeaks
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A bounded residue kernel gives both the small sweep moves
and equal-residue groups for refining a progression step. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {X : Finset α} {wt : α → ℕ}
variable {e Q u v : ℕ}

/-- Any finite set admits a nested choice of each initial size. -/
theorem subset_chain (X : Finset α) :
    ∃ f : ℕ → Finset α, Monotone f ∧ ∀ i ≤ X.card, f i ⊆ X ∧ (f i).card = i := by
  induction X using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => ∅,fun _ _ _ => le_rfl,?_⟩
    intro i hi
    simp at hi
    simp [hi]
  | @insert a X ha ih =>
    obtain ⟨f,hmono,hf⟩ := ih
    let k : ℕ → Finset α
      | 0 => ∅
      | i+1 => insert a (f i)
    refine ⟨k,?_,?_⟩
    · intro i j hij
      cases i with
      | zero => exact empty_subset _
      | succ i =>
        cases j with
        | zero => omega
        | succ j => exact insert_subset_insert a (hmono (Nat.le_of_succ_le_succ hij))
    · intro i hi
      rw [card_insert_of_notMem ha] at hi
      cases i with
      | zero => exact ⟨empty_subset _,rfl⟩
      | succ i =>
        obtain ⟨hs,hc⟩ := hf i (Nat.le_of_succ_le_succ hi)
        have hn : a ∉ f i := fun h => ha (hs h)
        exact ⟨insert_subset_insert a hs,by simp [k,card_insert_of_notMem hn,hc]⟩

def tag (e Q u : ℕ) : ℕ := Q*u/e % Q

theorem tag_eq (hQ : 0 < Q) (hu : e ∣ Q*u) (hv : e ∣ Q*v)
    (h : tag e Q u = tag e Q v) : u ≡ v [MOD e] := by
  have h' : Q*u/e ≡ Q*v/e [MOD Q] := h
  have h'' := h'.mul_left' e
  rw [Nat.mul_div_cancel' hu,Nat.mul_div_cancel' hv,Nat.mul_comm e Q] at h''
  exact Nat.ModEq.mul_left_cancel' hQ.ne' h''

omit [DecidableEq α] in
theorem div_weight (hw : ∀ x ∈ X, e ∣ Q*wt x) : e ∣ Q * weight wt X := by
  rw [weight,Finset.mul_sum]
  exact Finset.dvd_sum hw

/-- Q+1 prefix sums in a kernel of size ≤Q must repeat. Their
difference is a nonempty admissible group of at most Q items. -/
theorem zero_group (hQ : 0 < Q) (hw : ∀ x ∈ X, e ∣ Q * wt x) (hx : Q ≤ X.card) :
    ∃ Z ⊆ X, Z.Nonempty ∧ Z.card ≤ Q ∧ e ∣ weight wt Z := by
  obtain ⟨f,hm,hf⟩ := subset_chain X
  let c := fun i => tag e Q (weight wt (f i))
  have hc : (range Q).card < (range (Q+1)).card := by simp
  have hmap : Set.MapsTo c ↑(range (Q+1)) ↑(range Q) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hQ)
  have hpair : ∃ i j, i < j ∧ j ≤ Q ∧ c i = c j := by
    obtain ⟨i,hi,j,hj,hij,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc hmap
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i,j,h,Nat.le_of_lt_succ (mem_range.mp hj),he⟩
    · exact ⟨j,i,h,Nat.le_of_lt_succ (mem_range.mp hi),he.symm⟩
  obtain ⟨i,j,hij,hj,heq⟩ := hpair
  obtain ⟨hs,hi⟩ := hf i (by omega)
  obtain ⟨ht,ht'⟩ := hf j (by omega)
  have hsub : f i ⊆ f j := hm hij.le
  have hd := tag_eq hQ (div_weight (X := f i) fun x hx => hw x (hs hx))
    (div_weight (X := f j) fun x hx => hw x (ht hx)) heq
  have hk := card_sdiff_add_card_eq_card hsub
  have ht'' := weight_sdiff_add wt hsub
  refine ⟨f j \ f i,sdiff_subset.trans ht,card_pos.mp (by omega),by omega,?_⟩
  rw [show weight wt (f j \ f i) = weight wt (f j) - weight wt (f i) by omega]
  exact hd.dvd'


theorem equal_group (hQ : 0 < Q) (hw : ∀ x ∈ X, e ∣ Q * wt x) (hx : Q*Q ≤ X.card) :
    ∃ u ∈ X, ∃ Z ⊆ X, Z.card = Q ∧ ∀ x ∈ Z, wt x ≡ wt u [MOD e] := by
  let B := fun j => X.filter fun x => tag e Q (wt x) = j
  have hn := card_pos.mp ((Nat.mul_pos hQ hQ).trans_le hx)
  have hc : ∀ x ∈ X, ∃ j ∈ range Q, x ∈ B j := by
    intro x hx
    exact ⟨tag e Q (wt x),mem_range.mpr (Nat.mod_lt _ hQ),mem_filter.mpr ⟨hx,rfl⟩⟩
  obtain ⟨j,_,hb,hs⟩ := large_branch X (range Q) B hn hc
  rw [card_range] at hs
  obtain ⟨u,hu⟩ := hb
  obtain ⟨Z,hZ,he⟩ := exists_subset_card_eq (Nat.le_of_mul_le_mul_left (hx.trans hs) hQ)
  have hsub : Z ⊆ X := hZ.trans (filter_subset _ _)
  refine ⟨u,(mem_filter.mp hu).1,Z,hsub,he,?_⟩
  intro x hx
  exact tag_eq hQ (hw x (hsub hx)) (hw u (mem_filter.mp hu).1)
    ((mem_filter.mp (hZ hx)).2.trans (mem_filter.mp hu).2.symm)

theorem uniform_sum (hw : ∀ x ∈ X, wt x ≡ u [MOD e]) :
    weight wt X ≡ X.card * u [MOD e] := by
  induction X using Finset.induction_on with
  | empty => simp [weight,Nat.ModEq]
  | @insert a X ha ih =>
    rw [card_insert_of_notMem ha,Nat.succ_mul,Nat.add_comm (X.card * u)]
    rw [weight,sum_insert ha]
    exact (hw a (mem_insert_self _ _)).add (ih fun x hx => hw _ (mem_insert_of_mem hx))

theorem lift_multiple (hQ : 0 < Q) (hu : e ∣ Q*u) (hv : Nat.gcd e u ∣ v) :
    ∃ j < Q, j*u ≡ v [MOD e] := by
  obtain ⟨z,hz,hz'⟩ := Nat.chineseRemainder' (Nat.modEq_zero_iff_dvd.mpr hv)
  obtain ⟨t,ht⟩ := Nat.modEq_zero_iff_dvd.mp hz'
  refine ⟨t % Q, Nat.mod_lt _ hQ, ?_⟩
  have h := ((Nat.mod_modEq t Q).mul_right' u).of_dvd hu
  rw [ht,Nat.mul_comm u t] at hz
  exact h.trans hz

theorem divisor_refine {d : ℕ} (he : d ∣ Q*e) (hu : d ∣ Q*u) :
    d ∣ Q * Nat.gcd e u := by
  rw [← Nat.gcd_mul_left]
  exact Nat.dvd_gcd he hu

/-- The common overlap of old anchor translates has step gcd(e,u). -/
theorem represents_steps (hQ : 0 < Q) (hu : e ∣ Q*u) (hx : Q ≤ X.card)
    (hw : ∀ x ∈ X, wt x ≡ u [MOD e]) (hv : Nat.gcd e u ∣ v) :
    ∃ Z ⊆ X, weight wt Z ≡ v [MOD e] := by
  obtain ⟨i,hi,he⟩ := lift_multiple hQ hu hv
  obtain ⟨Z,hz,hz'⟩ := exists_subset_card_eq (hi.le.trans hx)
  refine ⟨Z,hz,?_⟩
  rw [← hz'] at he
  exact (uniform_sum (X := Z) fun x hx => hw x (hz hx)).trans he

end Erdos1183.Terminal
