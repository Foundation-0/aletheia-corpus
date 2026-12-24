import Conjectures.Asides.Xkcd2529Lines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Straight edges between consecutive points on graph lines

This and the next modules prove the rich-line bound for the approximation.
Only elementary order and counting are needed for the planar edge bound.
-/

namespace MarbleWalk.Drawing
open Finset
noncomputable section

abbrev Pt := ℝ × ℝ
abbrev Graph := ℝ × ℝ

def val (g : Graph) (x : ℝ) := g.1*x + g.2
def onGraph (g : Graph) (p : Pt) := val g p.1 = p.2

structure Edge where
  a : Pt
  b : Pt
  g : Graph

def Edge.y (e : Edge) := val e.g
def Edge.inside (e : Edge) (x : ℝ) := e.a.1 < x ∧ x < e.b.1

structure Valid (S : Finset Pt) (e : Edge) : Prop where
  left : e.a ∈ S
  right : e.b ∈ S
  lt : e.a.1 < e.b.1
  start : e.y e.a.1 = e.a.2
  finish : e.y e.b.1 = e.b.2
  clear : ∀ p ∈ S, e.inside p.1 → e.y p.1 ≠ p.2

def Cross (e f : Edge) : Prop :=
  e.g ≠ f.g ∧ ∃ x, e.inside x ∧ f.inside x ∧ e.y x = f.y x

structure Plane (S : Finset Pt) (E : Finset Edge) : Prop where
  valid : ∀ e ∈ E, Valid S e
  apart : ∀ e ∈ E, ∀ f ∈ E, ¬Cross e f

variable {S : Finset Pt} {E : Finset Edge} {e f : Edge} {x y : ℝ}

theorem same_slope {g l : Graph} (he : val g x = val l x) (hs : g.1 = l.1) : g = l := by
  unfold val at he
  rw [hs] at he
  exact Prod.ext hs (add_left_cancel he)

theorem two_points {g l : Graph} (hx : val g x = val l x) (hy : val g y = val l y)
    (hne : x ≠ y) : g = l := by
  apply same_slope hx
  apply sub_eq_zero.mp
  apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
  unfold val at *
  linear_combination hx - hy

theorem Cross.symm (h : Cross e f) : Cross f e := by
  obtain ⟨hg,x,a,b,c⟩ := h
  exact ⟨hg.symm,x,b,a,c.symm⟩

theorem Cross.slope (h : Cross e f) : e.g.1 ≠ f.g.1 := by
  obtain ⟨hg,_,_,_,he⟩ := h
  exact fun hs => hg (same_slope he hs)

theorem same_edge (he : Valid S e) (hf : Valid S f) (hg : e.g = f.g)
    (h₁ : e.a.1 < f.b.1) (h₂ : f.a.1 < e.b.1) : e = f := by
  have hy : e.y = f.y := congrArg val hg
  have ha : e.a.1 = f.a.1 := by
    rcases lt_trichotomy e.a.1 f.a.1 with h | h | h
    · exact (he.clear _ hf.left ⟨h,h₂⟩ (by rw [hy,hf.start])).elim
    · exact h
    · exact (hf.clear _ he.left ⟨h,h₁⟩ (by rw [← hy,he.start])).elim
  have hb : e.b.1 = f.b.1 := by
    rcases lt_trichotomy e.b.1 f.b.1 with h | h | h
    · exact (hf.clear _ he.right ⟨h₂,h⟩ (by rw [← hy,he.finish])).elim
    · exact h
    · exact (he.clear _ hf.right ⟨h₁,h⟩ (by rw [hy,hf.finish])).elim
  have a := Prod.ext ha (show e.a.2 = f.a.2 by rw [← he.start,← hf.start,ha,hy])
  have b := Prod.ext hb (show e.b.2 = f.b.2 by rw [← he.finish,← hf.finish,hb,hy])
  cases e; cases f; simp_all

theorem plane_eq (H : Plane S E) (he : e ∈ E) (hf : f ∈ E)
    (hx : e.inside x) (hy : f.inside x) (h : e.y x = f.y x) : e = f := by
  have hg : e.g = f.g := by
    by_contra hn
    exact H.apart _ he _ hf ⟨hn,x,hx,hy,h⟩
  exact same_edge (H.valid _ he) (H.valid _ hf) hg (hx.1.trans hy.2) (hy.1.trans hx.2)

theorem stay_le (H : Plane S E) (he : e ∈ E) (hf : f ∈ E)
    (ea : e.a.1 ≤ x) (fa : f.a.1 ≤ x) (eb : y ≤ e.b.1) (fb : y ≤ f.b.1)
    (hxy : x < y) (hx : e.y x < f.y x) : e.y y ≤ f.y y := by
  by_contra! hy
  unfold Edge.y val at hx hy
  have m : 0 < e.g.1-f.g.1 := pos_of_mul_pos_left
    (show 0 < (e.g.1-f.g.1)*(y-x) by linarith) (sub_nonneg.mpr hxy.le)
  let u := (f.g.2-e.g.2)/(e.g.1-f.g.1)
  have xl : x < u := (lt_div_iff₀ m).mpr (by linarith)
  have yl : u < y := (div_lt_iff₀ m).mpr (by linarith)
  apply H.apart _ he _ hf
  refine ⟨fun h => m.ne (by rw [h,sub_self]),u,⟨ea.trans_lt xl,yl.trans_le eb⟩,
    ⟨fa.trans_lt xl,yl.trans_le fb⟩,?_⟩
  unfold Edge.y val
  have h : (e.g.1-f.g.1)*u = f.g.2-e.g.2 := mul_div_cancel₀ _ m.ne'
  linarith

theorem stay_lt (H : Plane S E) (he : e ∈ E) (hf : f ∈ E)
    (ea : e.a.1 ≤ x) (fa : f.a.1 ≤ x) (eb : y < e.b.1) (fb : y < f.b.1)
    (hxy : x < y) (hx : e.y x < f.y x) : e.y y < f.y y := by
  refine lt_of_le_of_ne (stay_le H he hf ea fa eb.le fb.le hxy hx) fun h => ?_
  have e' := plane_eq H he hf ⟨ea.trans_lt hxy,eb⟩ ⟨fa.trans_lt hxy,fb⟩ h
  exact hx.ne (by rw [e'])

end
end MarbleWalk.Drawing
