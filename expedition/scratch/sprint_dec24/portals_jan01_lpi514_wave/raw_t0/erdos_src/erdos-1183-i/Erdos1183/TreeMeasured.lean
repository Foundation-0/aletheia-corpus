import Erdos1183.TreePanel
import Erdos1183.TreeLive

/-! Partial-copy charges. A local incidence test can pay proportionally
to the number of eligible points in a family of copies. Only deeper
descendants use padding after a single strict hit. -/

namespace Erdos1183.Tree
open Finset Segment Erdos1183.Tree.Dyadic
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {P Q : Node α} {wt : α → ℕ} {V : Finset α} {Z : Finset ℕ}
    {T t A z d : ℕ} {U : Tile} {C : Tests T}
    {c a p b : ℝ} {R : Finset α → ℕ → Prop}

namespace Node

noncomputable def lit (Q : Node α) (wt : α → ℕ)
    (R : Finset α → ℕ → Prop) (V : Finset α) :=
  (interval (Q.start wt V) (Q.length wt)).filter (R V)

def Measured (Q : Node α) (wt : α → ℕ) (c a : ℝ) (R : Finset α → ℕ → Prop) : Prop :=
  c * Q.copies ≤ a * ∑ V ∈ traces Q.carry, ((Q.lit wt R V).card : ℝ)

omit [PartialOrder α] [Fintype α] [DecidableEq α] in
theorem mem_copy : z ∈ interval (Q.start wt V) (Q.length wt) ↔ Q.Copy wt V z := by
  simp [Copy,interval]

omit [PartialOrder α] [Fintype α] [DecidableEq α] in
theorem mem_lit : z ∈ Q.lit wt R V ↔ Q.Copy wt V z ∧ R V z :=
  mem_filter.trans (and_congr_left' mem_copy)

theorem Measured.zero (Q : Node α) (wt : α → ℕ)
    (ha : 0 ≤ a) (R : Finset α → ℕ → Prop) :
    Q.Measured wt 0 a R := by
  unfold Measured
  rw [zero_mul]
  exact mul_nonneg ha (sum_nonneg fun _ _ => Nat.cast_nonneg _)

theorem Measured.mono (h : Q.Measured wt c a R) (hb : a ≤ b) :
    Q.Measured wt c b R :=
  le_trans h (mul_le_mul_of_nonneg_right hb (sum_nonneg fun _ _ => Nat.cast_nonneg _))

theorem Measured.of_many {F : Finset (Finset α)}
    (hb : 0 ≤ b) (hp : 0 ≤ p) (hs : F ⊆ traces Q.carry)
    (hr : ∀ V ∈ F, d ≤ (Q.lit wt R V).card)
    (hc : c ≤ b*d) (hu : (Q.copies:ℝ) ≤ p * F.card) :
    Q.Measured wt c (b*p) R := by
  have hh : (d:ℝ) * F.card ≤ ∑ V ∈ traces Q.carry, ((Q.lit wt R V).card : ℝ) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (f := fun V => ((Q.lit wt R V).card : ℝ)) hs (fun _ _ _ => Nat.cast_nonneg _))
    rw [show (d:ℝ) * F.card = ∑ _V ∈ F, (d:ℝ) by simp [mul_comm]]
    exact sum_le_sum (fun V hv => Nat.cast_le.mpr (hr V hv))
  unfold Measured
  calc
    _ ≤ b*d*Q.copies := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
    _ ≤ b*d*(p*F.card) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = b*p*((d:ℝ)*F.card) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)

theorem Measured.of_class {F : Finset (Finset ↥Q.carry)}
    (hb : 0 ≤ b) (hp : 0 ≤ p) (hs : F ⊆ ideals ↥Q.carry)
    (hr : ∀ I ∈ F, ∃ X : Finset ℕ, d ≤ X.card ∧
      ∀ z ∈ X, Q.Copy wt (extend I) z ∧ R (extend I) z)
    (hc : c ≤ b*d) (hu : ((ideals ↥Q.carry).card:ℝ) ≤ p * F.card) :
    Q.Measured wt c (b*p) R := by
  refine of_many (F := F.image extend) hb hp ?_ ?_ hc ?_
  · intro V hv
    obtain ⟨I,hi,rfl⟩ := mem_image.mp hv
    exact extend_ideal (mem_ideals.mp (hs hi))
  · intro V hv
    obtain ⟨I,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨X,hx,hh⟩ := hr I hi
    exact hx.trans (card_le_card fun z hz => mem_lit.mpr (hh z hz))
  · have hin : Function.Injective (@extend α _ Q.carry) := by
      intro I J he
      simpa using congrArg (restrict Q.carry) he
    rw [copies,card_traces_ideals,card_image_of_injective _ hin]
    exact hu

theorem Measured.sum {ι : Type*} {A : Finset ι} {cost rate : ι → ℝ}
    (h : ∀ i ∈ A, Q.Measured wt (cost i) (rate i) R) :
    Q.Measured wt (∑ i ∈ A, cost i) (∑ i ∈ A, rate i) R := by
  unfold Measured
  rw [sum_mul,sum_mul]
  exact sum_le_sum h

theorem Measured.average (h : Q.Measured wt c a R) (ha : 0 ≤ a)
    (hr : ∀ V ∈ traces Q.carry, ∀ z, Q.Copy wt V z → R V z → z ∈ Z) :
    c ≤ a * Q.average wt (mark Z) := by
  rw [Node.average,expect_eq_sum_div_card,← mul_div_assoc,
    le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr (trace_nonempty _)))]
  refine le_trans h (mul_le_mul_of_nonneg_left (sum_le_sum fun V hv => ?_) ha)
  have hm : ∑ z ∈ Q.lit wt R V, mark Z z = ((Q.lit wt R V).card : ℝ) := by
    have he : ∀ z ∈ Q.lit wt R V, mark Z z = 1 :=
      fun z hz => ite_eq_left (hr V hv z (mem_lit.mp hz).1 (mem_lit.mp hz).2)
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul,mul_one]
  rw [← hm]
  have hs : Q.lit wt R V ⊆ interval (Q.start wt V) (Q.length wt) := filter_subset _ _
  refine le_trans (sum_le_sum_of_subset_of_nonneg hs (fun z _ _ => mark_nn _ _)) ?_
  rw [interval,sum_image (fun _ _ _ _ he => Nat.add_left_cancel he)]
  exact le_rfl

def Point (P : Node α) (wt : α → ℕ) (C : Tests T) (t : ℕ)
    (V : Finset α) (z : ℕ) : Prop :=
  P.projWt wt T t V ∈ C.names (groupAt (P.subwt wt) T t) ∧
  C.relaxed (groupAt (P.subwt wt) T t) (P.projWt wt T t V) z

theorem Backed.measured (h : Q.Backed c a (Q.length wt) (P.Direct Q wt C t)) (ha : 0 ≤ a) :
    Q.Measured wt c a (P.Point wt C t) := by
  obtain ⟨F,hs,hr,hc⟩ := h
  rw [mul_assoc] at hc
  unfold Measured
  refine hc.trans (mul_le_mul_of_nonneg_left ?_ ha)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (f := fun V => ((Q.lit wt (P.Point wt C t) V).card : ℝ)) hs
    (fun _ _ _ => Nat.cast_nonneg _))
  rw [show (F.card:ℝ) * Q.length wt = ∑ _V ∈ F,(Q.length wt:ℝ) by simp]
  refine sum_le_sum fun V hv => Nat.cast_le.mpr ?_
  rw [← interval_card (Q.start wt V) (Q.length wt)]
  refine card_le_card fun z hz => mem_lit.mpr ?_
  exact ⟨mem_copy.mp hz,(hr V hv).1,(hr V hv).2 z (mem_copy.mp hz)⟩

end Node

theorem Parent.point (h : Parent (P.child wt U) Q wt)
    (hu : (P.child wt U).length wt < T) (hT : 0 < T)
    (hc : U.Clean ↥P.active) (hw : U.Whole ↥P.active) (ha : Cap ↥P.active A)
    (hv : V ∈ traces Q.carry) (hz : Q.Copy wt V z) (hd : P.Point wt C U.b V z) :
    z ∈ C.sites (axis (P.subwt wt) T) P.base A :=
  Tests.mem_sites (U.ordered.trans hw) hd.1 (h.inside hu hT hc hw ha hv hz)
    (Nat.le_add_right _ _) (Nat.le_add_right _ _) hd.2

end Erdos1183.Tree
