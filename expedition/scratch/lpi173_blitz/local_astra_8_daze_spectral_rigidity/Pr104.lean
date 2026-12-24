prelude
import Bands
import Flow
import Helicoid

namespace PrimeBands
open Lean.Grind Std Circle Bands Census Flow Helicoid

variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

/-- Cayley phase (p+i)/(p-i). -/
def phase (p : F) : C F := ((p^2-1)/(p^2+1),2*p/(p^2+1))

def turn (z : C F) : Mat F := ⟨z.1,-z.2,z.2,z.1⟩

theorem phase_eq (p : F) :
    (phase p).1*(p^2+1) = p^2-1 ∧ (phase p).2*(p^2+1) = 2*p := by
  have := OrderedRing.sq_nonneg (a:=p)
  have hd : p^2+1 ≠ 0 := by grind
  exact ⟨Field.div_mul_cancel hd,Field.div_mul_cancel hd⟩

theorem phase_unit (p : F) : norm (phase p) = 1 := by
  obtain ⟨hx,hy⟩ := phase_eq p
  have := OrderedRing.sq_nonneg (a:=p)
  have hp := OrderedRing.sq_pos (show p^2+1 ≠ 0 by grind)
  have hz := zero_product (show (norm (phase p)-1)*(p^2+1)^2 = 0 by unfold norm; grind)
  rcases hz with h|h
  · grind
  rw [h] at hp
  grind

theorem closed_turns (p q s : F) :
    det (loop (turn (phase p)) (turn (phase q)) s) = 1 := by
  have aux : ∀ t : F, det (turn (phase t)) = 1 := by
    intro t
    have := phase_unit t
    simp only [det,turn,norm] at *
    grind
  exact det_loop (aux p) (aux q) s

def readout (p q s : F) := tr (loop (turn (phase p)) (turn (phase q)) s)

theorem trace_gaps (p q s : F) :
    let D := (p^2+1)*(q^2+1)
    (2+readout p q s)*D = 4*((p*q-1)^2-p*q*s^2) ∧
    (2-readout p q s)*D = 4*((p+q)^2+p*q*s^2) := by
  obtain ⟨hx,hy⟩ := phase_eq p
  obtain ⟨hu,hv⟩ := phase_eq q
  have h₁ : (phase p).1*(phase q).1*((p^2+1)*(q^2+1)) = (p^2-1)*(q^2-1) := by
    rw [← hx,← hu]
    grind
  have h₂ : (phase p).2*(phase q).2*((p^2+1)*(q^2+1)) = 2*p*(2*q) := by
    rw [← hy,← hv]
    grind
  unfold readout
  rw [trace_law]
  simp only [tr, mul, slope, turn]
  grind

def Fits (r s : F) : Prop := r*s^2 ≤ (r-1)^2

theorem pair_test (p q s : F) (h : 1 ≤ p*q) :
    PSD (readout p q s) ↔ Fits (p*q) s := by
  have hd := OrderedRing.mul_pos
    (show 0 < p^2+1 by have := OrderedRing.sq_nonneg (a:=p); grind)
    (show 0 < q^2+1 by have := OrderedRing.sq_nonneg (a:=q); grind)
  have he := OrderedRing.mul_nonneg (show 0 ≤ p*q by grind) (OrderedRing.sq_nonneg (a:=s))
  have := OrderedRing.sq_nonneg (a:=p+q)
  obtain ⟨h₁,h₂⟩ := trace_gaps p q s
  have hlo := OrderedRing.mul_nonneg_iff (a:=2+readout p q s) (b:=(p^2+1)*(q^2+1))
  have hhi := OrderedRing.mul_nonneg_iff (a:=2-readout p q s) (b:=(p^2+1)*(q^2+1))
  rw [h₁] at hlo
  rw [h₂] at hhi
  rw [psd_iff]
  unfold Fits
  grind

theorem monotone {x y s : F} (hx : 1 ≤ x) (hy : x ≤ y) (hf : Fits x s) : Fits y s := by
  have hxy : 0 ≤ x*y-1 := by
    have := OrderedRing.mul_nonneg (show 0 ≤ x by grind) (show 0 ≤ y-1 by grind)
    have : x*(y-1) = x*y-x := by grind
    grind
  have h := OrderedRing.mul_nonneg (show 0 ≤ y-x by grind) hxy
  have id : (y-x)*(x*y-1) = x*(y-1)^2 - y*(x-1)^2 := by grind
  rw [id] at h
  have hi := OrderedRing.mul_le_mul_of_nonneg_left hf (show 0 ≤ y by grind)
  rw [show y*(x*s^2) = x*(y*s^2) by grind] at hi
  have hn : 0 ≤ x*((y-1)^2-y*s^2) := by
    rw [show x*((y-1)^2-y*s^2) = x*(y-1)^2 - x*(y*s^2) by grind]
    grind
  rw [OrderedRing.mul_nonneg_iff] at hn
  unfold Fits
  grind

theorem bottleneck (pairs : List (F × F)) (p q s : F)
    (mem : (p,q) ∈ pairs) (hp : 1 ≤ p*q) (least : ∀ w ∈ pairs, p*q ≤ w.1*w.2) :
    (∀ w ∈ pairs, PSD (readout w.1 w.2 s)) ↔ Fits (p*q) s := by
  constructor
  · intro h
    exact (pair_test p q s hp).mp (h _ mem)
  · intro h w hw
    have := least w hw
    exact (pair_test _ _ _ (by grind)).mpr (monotone hp this h)

