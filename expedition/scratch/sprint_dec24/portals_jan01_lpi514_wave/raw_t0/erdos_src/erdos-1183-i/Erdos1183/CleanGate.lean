import Erdos1183.CleanDraw
import Erdos1183.CleanView
import Erdos1183.LocalLemma

/-!
A finite table is drawn once at each gate, subject to all active tests.
A test only sees the values on its named row. The entire scope is charged
even when its current eligibility has already failed.
-/
namespace Erdos1183.Near
open Finset Law
open scoped Classical
noncomputable section

structure Test (K : Type*) where
  length : ℕ
  key : Fin length → K
  rejects : Sites length → Prop

namespace Test

variable {K : Type*} {s : ℕ}

def bad (r : Test K) : Set (K → Bool) :=
  {x | r.rejects (draw r.key x)}

def scope [DecidableEq K] (r : Test K) := univ.image r.key

def active (eligible : Prop) (r : Test K) : Test K :=
  {r with rejects := fun g => eligible ∧ r.rejects g}

theorem inactive {E : Prop} (h : ¬E) (r : Test K) : (r.active E).bad = ∅ := by
  ext x
  simp [bad, active, h]

def shortage (key : Fin s → K) (I : Sites s) (w z : Word s) (b L : ℕ) : Test K :=
  ⟨s,key,fun G => (I ∩ G).card < b ∧ (errors w z \ (I ∩ G)).card ≤ L⟩

def settle (key : Fin s → K) (I : Sites s) (w z : Word s) (m : ℕ) : Test K :=
  ⟨s,key,fun G => (errors (flip w (I ∩ G)) z).card ≤ m⟩

def erase (key : Fin s → K) (I : Sites s) (q : State s) (z : Word s)
    (m : ℕ) (live : Bool) (T : ℕ) : Test K :=
  ⟨s,key,fun G => (live = true → (I ∩ G).card < T) ∧
    (q.openErrors z \ (I ∩ G)).card ≤ m⟩

theorem no_shortage {key : Fin s → K} {I : Sites s} {w z : Word s} {b L : ℕ}
    {x : K → Bool} (h : x ∉ (shortage key I w z b L).bad) :
    b ≤ (I ∩ draw key x).card ∨ L < (errors w z \ (I ∩ draw key x)).card := by
  change ¬ (_ ∧ _) at h
  exact or_iff_not_imp_left.mpr fun he => lt_of_not_ge fun he' => h ⟨lt_of_not_ge he,he'⟩

theorem settled {key : Fin s → K} {I : Sites s} {w z : Word s} {m : ℕ}
    {x : K → Bool} (h : x ∉ (settle key I w z m).bad) :
    m < (errors (flip w (I ∩ draw key x)) z).card := lt_of_not_ge h

theorem apply_erase {key : Fin s → K} {q : State s} {z : Word s} {m : ℕ}
    {g : Step s} {x : K → Bool} (hpos : 0 < q.level) (h₀ : q.level ≤ g.last)
    (hg : g.masks.trial q.level = draw key x) (he : ¬g.refresh q)
    (h : x ∉ (erase key (g.masks.through (q.level-1)) q z m g.live g.threshold).bad) :
    (g.evolve q).Good z m := by
  rw [g.erase_good he h₀]
  apply lt_of_not_ge
  intro hb
  have hu := g.short_if_live he h₀
  rw [g.masks.extend_eq hpos, hg] at hb hu
  exact h ⟨hu,hb⟩

theorem apply_refresh {key : Fin s → K} {q : State s} {z : Word s} {m : ℕ}
    {g : Step s} {x : K → Bool} (hp : 0 < g.last)
    (hg : g.masks.trial g.last = draw key x) (hr : g.refresh q)
    (h : x ∉ (settle key (g.masks.through (g.last-1)) q.word z m).bad) :
    (g.evolve q).Good z m := by
  rw [g.evolve_refresh hr, State.Good, State.clear_errors, Step.edit, g.masks.extend_eq hp, hg]
  exact settled h

variable [DecidableEq K]

theorem reads_bad (r : Test K) :
    Reads (κ := fun _ : K => Bool) r.scope (fun x => x ∈ r.bad) := by
  intro x y he
  have h := draw_read r.key univ (x := x) (y := y)
    (fun i _ => he (r.key i) (mem_image_of_mem _ (mem_univ _)))
  rw [univ_inter, univ_inter] at h
  exact congrArg r.rejects h

theorem reads_ind (r : Test K) :
    Reads (κ := fun _ : K => Bool) r.scope (ind r.bad) := by
  intro x y he
  have h : (x ∈ r.bad) = (y ∈ r.bad) := r.reads_bad x y he
  by_cases hx : x ∈ r.bad
  · rw [ind_of_mem hx, ind_of_mem (h.mp hx)]
  · rw [ind_of_notMem hx, ind_of_notMem (fun hy => hx (h.mpr hy))]

theorem scope_card (r : Test K) : r.scope.card ≤ r.length :=
  card_image_le.trans (by simp)

theorem scope_pos (r : Test K) (h : 0 < r.length) : r.scope.Nonempty :=
  ⟨_,mem_image_of_mem r.key (mem_univ ⟨0,h⟩)⟩

private theorem easy_price {x y : ℝ} (hx : 0 ≤ x) (hs : x ≤ 1/8) (hy : y ≤ 1/2) :
    Real.exp y * x ≤ 1 - Real.exp (-(4*x)) := by
  have h₂ : Real.exp y ≤ 2 := by
    apply le_of_mul_le_mul_right _ (Real.exp_pos (-y))
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    linarith only [Real.add_one_le_exp (-y),hy]
  have hq := exp_neg_quad (show 0 ≤ (4:ℝ)*x by positivity)
  nlinarith only [hq, mul_le_mul_of_nonneg_right h₂ hx, mul_le_mul_of_nonneg_right hs hx]

variable [Fintype K] {p δ : ℝ}

def demand (hp : p ∈ Set.Icc (0:ℝ) 1) (r : Test K) := (toss K hp).P r.bad

theorem solve {R : Type*} [DecidableEq R] (hp : p ∈ Set.Icc (0:ℝ) 1)
    (rs : Finset R) (test : R → Test K) (hd : 0 ≤ δ) (hδ : δ ≤ 1/2)
    (hs : ∀ j ∈ rs, 0 < (test j).length ∧ δ*(test j).length ≤ (1:ℝ)/2)
    (hl : ∀ k, ∑ j ∈ rs with k ∈ (test j).scope, (test j).demand hp ≤ δ/4) :
    ∃ μ : Law (K → Bool),
      (∀ x, 0 < μ.mass x → ∀ j ∈ rs, x ∉ (test j).bad) ∧
      (∀ (q : Finset K) (f : (K → Bool) → ℝ), Reads q f → (∀ x, 0 ≤ f x) →
        μ.E f ≤ Real.exp (δ*q.card) * (toss K hp).E f) := by
  let d := fun j => 4*(test j).demand hp
  have hn : ∀ j ∈ rs, 0 ≤ d j :=
    fun _ _ => mul_nonneg (by norm_num) ((toss K hp).P_nn _)
  have hload : Load rs (fun j => (test j).scope) d δ := by
    intro k
    unfold d
    rw [← mul_sum]
    linarith only [hl k]
  refine localLemma (p := fun _ => coin p hp)
    (fun j _ => (test j).reads_bad) hn hload ?_
  intro j hj
  have hc := hs j hj
  obtain ⟨k,hk⟩ := (test j).scope_pos hc.1
  have hu : (test j).demand hp ≤ δ/4 := by
    refine le_trans ?_ (hl k)
    exact single_le_sum (f := fun j => (test j).demand hp)
      (fun j _ => (toss K hp).P_nn _) (mem_filter.mpr ⟨hj,hk⟩)
  apply basicRisk (test j).reads_ind
  apply easy_price ((toss K hp).P_nn _)
  · change (test j).demand hp ≤ 1/8
    linarith only [hu,hδ]
  · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (test j).scope_card) hd).trans hc.2

end Test
end
end Erdos1183.Near
