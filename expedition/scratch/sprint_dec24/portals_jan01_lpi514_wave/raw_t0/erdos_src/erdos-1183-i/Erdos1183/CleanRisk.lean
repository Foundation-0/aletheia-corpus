import Erdos1183.CleanGate

/-!
Unconditional current-copy estimates valid for every eligible history.
The entering support, incoming comparison and error counts are fixed.
No provisional success is conditioned on inside an estimate.
-/
namespace Erdos1183.Near.Test
open Finset Law
open scoped Classical
noncomputable section

variable {K : Type*} [Fintype K] [DecidableEq K] {s m n b L T : ℕ}
  {p e u : ℝ} {key : Fin s → K} {I : Sites s} {w z : Word s} {q : State s}

theorem active_bound (hp : p ∈ Set.Icc (0:ℝ) 1) (E : Prop) (r : Test K)
    (hu : 0 ≤ u) (h : E → r.demand hp ≤ u) :
    (r.active E).demand hp ≤ u := by
  by_cases he : E
  · refine le_trans ?_ (h he)
    exact (toss K hp).P_mono (fun _ hx => hx.2)
  · rw [demand, inactive he]
    simpa [P,Law.E,ind,cut] using hu

theorem demand_shortage (hp : p ∈ Set.Icc (0:ℝ) 1) (hk : Double key)
    (he : 0 ≤ e) (he' : e ≤ 1)
    (hu : u ≤ I.card*p) (hb : (b : ℝ) ≤ (1-e)*u) :
    (shortage key I w z b L).demand hp ≤ Real.exp (-(e^2)*u/8) := by
  refine draw_lower hp hk he he' hu ?_
  intro x hx
  have h₀ : (I ∩ draw key x).card < b := hx.1
  exact (Nat.cast_le.mpr h₀.le).trans hb

theorem demand_settle (hp : p ∈ Set.Icc (0:ℝ) 1) (hp' : p ≤ 1/2)
    (hk : Double key) (hu : u ≤ I.card*p) (hm : (m : ℝ) ≤ u/2) :
    (settle key I w z m).demand hp ≤ Real.exp (-u/32) := by
  have h : -(1/2 : ℝ)^2*u/8 = -u/32 := by ring
  rw [← h]
  refine mismatch_lower hp hp' hk w z (by norm_num) (by norm_num) hu ?_
  intro x hx
  have h₀ : (errors (flip w (I ∩ draw key x)) z).card ≤ m := hx
  exact (Nat.cast_le.mpr h₀).trans (by linarith only [hm])

private theorem exp_half : Real.exp (1/2) ≤ 2 := by
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-(1/2:ℝ)))
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  linarith only [Real.add_one_le_exp (-(1/2:ℝ))]

theorem lost (hp : p ∈ Set.Icc (0:ℝ) 1) (hk : Double key)
    (D : Sites s) (hd : n < D.card)
    (hgap : 16 * ((n:ℝ)+1) * p ≤ (n:ℝ)+1-m)
    {B : Set (K → Bool)}
    (hb : ∀ x ∈ B, (D \ draw key x).card ≤ m) :
    (toss K hp).P B ≤ Real.exp (-((n:ℝ)+1-m)/8) := by
  obtain ⟨J,hj,hcard⟩ := exists_subset_card_eq (n := n+1) hd
  have hhit : ∀ x ∈ B, ((n:ℝ)+1-m) ≤ ((J ∩ draw key x).card : ℝ) := by
    intro x hx
    have he : J \ draw key x ⊆ D \ draw key x := by
      intro i hi
      exact mem_sdiff.mpr ⟨hj (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩
    have h' := (card_le_card he).trans (hb x hx)
    have h'' : n+1 ≤ m + (J ∩ draw key x).card :=
      hcard.symm.le.trans (cut_cost_right.trans (Nat.add_le_add_right h' _))
    rw [sub_le_iff_le_add', ← Nat.cast_one, ← Nat.cast_add]
    exact_mod_cast h''
  refine (draw_upper hp hk (by norm_num : (0:ℝ) ≤ 1/4) hhit).trans ?_
  rw [Real.exp_le_exp, hcard, Nat.cast_add, Nat.cast_one, show (1/4:ℝ)*2=1/2 by norm_num]
  have he := mul_le_mul_of_nonneg_right exp_half
    (mul_nonneg (by positivity : 0 ≤ (n:ℝ)+1) hp.1)
  linarith only [hgap,he]

theorem demand_erase (hp : p ∈ Set.Icc (0:ℝ) 1) (hk : Double key)
    (hprev : q.Good z n) (hgap : 16 * ((n:ℝ)+1) * p ≤ (n:ℝ)+1-m) (live : Bool) :
    (erase key I q z m live T).demand hp ≤ Real.exp (-((n:ℝ)+1-m)/8) := by
  refine lost hp hk (q.openErrors z) hprev hgap ?_
  intro x hx
  have he : q.openErrors z \ draw key x ⊆ q.openErrors z \ (I ∩ draw key x) := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨h₁, fun hm => h₂ (mem_inter.mp hm).2⟩
  exact (card_le_card he).trans hx.2

theorem demand_same (hp : p ∈ Set.Icc (0:ℝ) 1) (hk : Double key)
    (hprev : q.Good z n) (hgap : 16 * ((n:ℝ)+1) * p ≤ (n:ℝ)+1-m) :
    (settle key I q.word z m).demand hp ≤ Real.exp (-((n:ℝ)+1-m)/8) := by
  refine lost hp hk (errors q.word z) hprev.actual hgap ?_
  intro x hx
  have he : errors q.word z \ draw key x ⊆ errors (flip q.word (I ∩ draw key x)) z := by
    rw [← errors_off q.word z (show I ∩ draw key x ⊆ draw key x from inter_subset_right)]
    exact sdiff_subset
  exact (card_le_card he).trans hx

theorem demand_promotion (hp : p ∈ Set.Icc (0:ℝ) 1) (hp' : p ≤ 1/2)
    (hk : Double key) {g : Step s} (h : g.promotes q) (h₀ : g.last ≤ q.level+1)
    (hm : (m : ℝ) ≤ g.threshold*p/2) :
    (settle key (g.masks.through (g.last-1)) q.word z m).demand hp ≤
      Real.exp (-(g.threshold*p)/32) := by
  apply demand_settle hp hp' hk _ hm
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (g.promoted_support h h₀)) hp.1

end
end Erdos1183.Near.Test
