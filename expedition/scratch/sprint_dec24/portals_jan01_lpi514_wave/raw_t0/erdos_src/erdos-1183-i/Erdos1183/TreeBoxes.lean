import Erdos1183.TreeMark

/-! Uniform cells in a 512-ary hierarchy and trace counts of the fixed
items whose optional intervals contain the entire cell. -/

namespace Erdos1183.Tree.Nest
open Finset Block
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {d D t u i j k m : ℕ} {x : α} {S X : Finset α}

def left (d t : ℕ) := d*(t/d)
def right (d t : ℕ) := left d t + d

theorem bounds (hd : 0 < d) (t : ℕ) : left d t ≤ t ∧ t < right d t :=
  cell_bounds (t := t) hd rfl

theorem contained (hd : 0 < d) (hD : 0 < D) (h : d ∣ D) (t : ℕ) :
    left D t ≤ left d t ∧ right d t ≤ right D t := by
  have h1 : d ∣ left D t := h.trans (dvd_mul_right _ _)
  have h2 : d ∣ left d t := dvd_mul_right _ _
  have h3 : d ∣ right D t := dvd_add h1 h
  have h4 : d ∣ right d t := dvd_add h2 (dvd_refl _)
  obtain ⟨h5,h6⟩ := bounds hd t
  obtain ⟨h7,h8⟩ := bounds hD t
  constructor
  · by_contra! hl
    exact h6.not_ge ((periods_gap h2 h1 hl).trans h7)
  · by_contra! hr
    have := periods_gap h3 h4 hr
    unfold right at *
    omega

def Contains (x : α) (d t : ℕ) : Prop :=
  first x ≤ left d t ∧ right d t ≤ last x + 1

def Inside (x : α) (d t : ℕ) : Prop :=
  left d t ≤ first x ∧ last x + 1 ≤ right d t

omit [DecidableEq α] in
theorem Contains.down (hx : Contains x D t) (hd : 0 < d) (hD : 0 < D) (h : d ∣ D) :
    Contains x d t :=
  ⟨hx.1.trans (contained hd hD h t).1,(contained hd hD h t).2.trans hx.2⟩

omit [DecidableEq α] in
theorem Inside.up (hx : Inside x d t) (hd : 0 < d) (hD : 0 < D) (h : d ∣ D) :
    Inside x D t :=
  ⟨(contained hd hD h t).1.trans hx.1,hx.2.trans (contained hd hD h t).2⟩

omit [DecidableEq α] in
theorem Contains.congr (h : t/d = u/d) : Contains x d t ↔ Contains x d u := by
  simp only [Contains,left,right,h]

omit [DecidableEq α] in
theorem Inside.congr (h : t/d = u/d) : Inside x d t ↔ Inside x d u := by
  simp only [Inside,left,right,h]

noncomputable def core (S : Finset α) (d t : ℕ) : Finset α :=
  S.filter fun x => Contains x d t

noncomputable def R (S : Finset α) (d t : ℕ) : ℕ := (traces (core S d t)).card

omit [DecidableEq α] in
@[simp] theorem mem_core : x ∈ core S d t ↔ x ∈ S ∧ Contains x d t := mem_filter

omit [DecidableEq α] in
theorem core_congr (S : Finset α) (h : t/d = u/d) : core S d t = core S d u := by
  ext x
  rw [mem_core,mem_core,Contains.congr h]

theorem R_congr (S : Finset α) (h : t/d = u/d) : R S d t = R S d u := by
  rw [R,R,core_congr _ h]

theorem R_pos (S : Finset α) (d t : ℕ) : 0 < R S d t :=
  card_pos.mpr (trace_nonempty _)

omit [DecidableEq α] in
theorem core_mono (S : Finset α) (hd : 0 < d) (hD : 0 < D) (h : d ∣ D) (t : ℕ) :
    core S D t ⊆ core S d t :=
  fun _ hx => mem_core.mpr ⟨(mem_core.mp hx).1,(mem_core.mp hx).2.down hd hD h⟩

theorem R_mono (S : Finset α) (hd : 0 < d) (hD : 0 < D) (h : d ∣ D) (t : ℕ) :
    R S D t ≤ R S d t := trace_card_mono (core_mono S hd hD h t)

omit [DecidableEq α] in
theorem independent (S : Finset α) (hx : Inside x D t) (hn : ¬Contains x D t)
    {y : α} (hy : y ∈ core S D t) : ¬ y ≤ x ∧ ¬ x ≤ y := by
  have he : x ≠ y := fun e => hn (e.symm ▸ (mem_core.mp hy).2)
  obtain ⟨hf,hl⟩ := (mem_core.mp hy).2
  obtain ⟨hf',hl'⟩ := hx
  constructor
  · intro h
    have := last_strict (lt_of_le_of_ne h he.symm)
    omega
  · intro h
    have := first_strict (lt_of_le_of_ne h he)
    omega

theorem R_double (hd : 0 < d) (hD : 0 < D) (h : d ∣ D)
    (hx : x ∈ core S d t) (ha : Inside x D t) (hn : ¬ Contains x D t) :
    2 * R S D t ≤ R S d t := by
  apply trace_double (core_mono S hd hD h t) hx
  intro y z hy hz
  obtain rfl := mem_singleton.mp hz
  exact independent _ ha hn hy

theorem traces_ge_card (X : Finset α) : X.card ≤ (traces X).card := by
  apply card_le_card_of_injOn (fun x => down x ∩ X)
  · exact fun x _ => trace_of_ideal X (down_ideal x)
  · intro x hx y hy he
    dsimp at he
    have h1 : x ∈ down y ∩ X := he ▸ mem_inter.mpr ⟨mem_down.mpr le_rfl,hx⟩
    have h2 : y ∈ down x ∩ X := he.symm ▸ mem_inter.mpr ⟨mem_down.mpr le_rfl,hy⟩
    exact le_antisymm (mem_down.mp (mem_inter.mp h1).1) (mem_down.mp (mem_inter.mp h2).1)

theorem R_many (hd : 0 < d) (hD : 0 < D) (h : d ∣ D)
    (hx : X ⊆ core S d t) (ha : ∀ x ∈ X, Inside x D t ∧ ¬ Contains x D t) :
    R S D t * X.card ≤ R S d t := by
  have hp : Apart (core S D t) X :=
    fun _ _ hy hx => independent _ (ha _ hx).1 (ha _ hx).2 hy
  refine le_trans (Nat.mul_le_mul_left _ (traces_ge_card X)) ?_
  unfold R
  rw [← hp.card_traces]
  exact trace_card_mono (union_subset (core_mono S hd hD h t) hx)



/-- Indexed by depth, including the root at zero and the final children at N. -/
structure Rows where
  D : ℕ → ℕ
  N : ℕ
  pos : ∀ i, i ≤ N → 0 < D i
  step : ∀ i < N, D i = D (i+1) * 512

namespace Rows

variable (r : Rows)

theorem expand (h : j ≤ k) (hk : k ≤ r.N) : r.D j = r.D k * 512^(k-j) := by
  induction k with
  | zero => simp [show j = 0 by omega]
  | succ k ih =>
    by_cases hj : j = k+1
    · simp [hj]
    have h1 : j ≤ k := by omega
    rw [ih h1 (by omega),r.step k (by omega),Nat.succ_sub h1,pow_succ',mul_assoc]

theorem divides (h : j ≤ k) (hk : k ≤ r.N) : r.D k ∣ r.D j :=
  ⟨_,r.expand h hk⟩

theorem subcell (h : j ≤ k) (hk : k ≤ r.N) (t : ℕ) :
    left (r.D j) t ≤ left (r.D k) t ∧ right (r.D k) t ≤ right (r.D j) t :=
  contained (r.pos _ hk) (r.pos _ (h.trans hk)) (r.divides h hk) t

omit [DecidableEq α] in
theorem core_grows (S : Finset α) (h : j ≤ k) (hk : k ≤ r.N) (t : ℕ) :
    core S (r.D j) t ⊆ core S (r.D k) t :=
  core_mono S (r.pos _ hk) (r.pos _ (h.trans hk)) (r.divides h hk) t

theorem grows (S : Finset α) (h : j ≤ k) (hk : k ≤ r.N) (t : ℕ) :
    R S (r.D j) t ≤ R S (r.D k) t :=
  trace_card_mono (r.core_grows S h hk t)

def Paid (S : Finset α) (i t : ℕ) : Prop :=
  ∃ x ∈ S, Contains x (r.D (i+1)) t ∧ ¬ Contains x (r.D i) t

def Costly (S : Finset α) (i t : ℕ) : Prop :=
  ∃ j ≤ i, 2^(i+1-j) * R S (r.D j) t ^ 8 ≤ R S (r.D (i+1)) t ^ 8

def Cheap (S : Finset α) (i t : ℕ) : Prop := r.Paid S i t ∧ ¬r.Costly S i t

omit [DecidableEq α] in
theorem paid_congr (S : Finset α) (hi : i < r.N) (h : t/r.D (i+1) = u/r.D (i+1)) :
    r.Paid S i t ↔ r.Paid S i u := by
  have h' := coarser (r.divides (Nat.le_succ i) hi) h
  simp only [Paid,Contains.congr h,Contains.congr h']

theorem costly_congr (S : Finset α) (hi : i < r.N) (h : t/r.D (i+1) = u/r.D (i+1)) :
    r.Costly S i t ↔ r.Costly S i u := by
  unfold Costly
  apply exists_congr
  intro j
  apply and_congr_right
  intro hj
  rw [R_congr S h,R_congr S (coarser (r.divides (Nat.le_succ_of_le hj) hi) h)]

theorem cheap_congr (S : Finset α) (hi : i < r.N) (h : t/r.D (i+1) = u/r.D (i+1)) :
    r.Cheap S i t ↔ r.Cheap S i u :=
  and_congr (r.paid_congr S hi h) (not_congr (r.costly_congr S hi h))

end Rows
end Erdos1183.Tree.Nest


