import Init

open Lean.Grind Std

namespace M

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

def sumL : List K → K
  | [] => 0
  | a :: t => a + sumL t

theorem sumL_nonneg (l : List K) (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ sumL l := by
  induction l with
  | nil => simp only [sumL]; grind
  | cons a t ih =>
    simp only [sumL]
    have ha : 0 ≤ a := h a (by simp)
    have ht : 0 ≤ sumL t := ih (fun x hx => h x (by simp [hx]))
    grind

theorem sumL_map_add (l : List K) (f g : K → K) :
    sumL (l.map (fun x => f x + g x)) = sumL (l.map f) + sumL (l.map g) := by
  induction l with
  | nil => simp only [List.map_nil, sumL]; grind
  | cons a t ih =>
    simp only [List.map_cons, sumL] at ih ⊢
    grind

theorem sumL_map_scale (l : List K) (c : K) (f : K → K) :
    sumL (l.map (fun x => c * f x)) = c * sumL (l.map f) := by
  induction l with
  | nil => simp only [List.map_nil, sumL]; grind
  | cons a t ih =>
    simp only [List.map_cons, sumL] at ih ⊢
    grind

theorem sqNonneg (x : K) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact OrderedRing.mul_nonneg h h
  · have hn : 0 ≤ -x := by grind
    have hh := OrderedRing.mul_nonneg hn hn
    have e : (-x) * (-x) = x * x := by grind
    rw [← e]; exact hh

def wt (p : K × K) : K := p.1
def atomVal (p : K × K) : K := p.2

def mom (μ : List (K × K)) (k : Nat) : K :=
  sumL (μ.map (fun p => p.1 * p.2 ^ k))

def IsLaw (μ : List (K × K)) : Prop :=
  (∀ p ∈ μ, 0 ≤ p.1) ∧
  (∀ p ∈ μ, -1 ≤ p.2 ∧ p.2 ≤ 3) ∧
  mom μ 0 = 1

def q2 (μ : List (K × K)) (a b : K) : K :=
  sumL (μ.map (fun p => p.1 * (a + b * p.2) ^ 2))

theorem q2_nonneg (μ : List (K × K)) (hμ : IsLaw μ) (a b : K) : 0 ≤ q2 μ a b := by
  unfold q2
  apply sumL_nonneg
  intro x hx
  rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
  have hw : 0 ≤ p.1 := hμ.1 p hp
  have hs : 0 ≤ (a + b * p.2) * (a + b * p.2) := sqNonneg _
  have hpow : (a + b * p.2) ^ 2 = (a + b * p.2) * (a + b * p.2) := by grind
  rw [hpow]
  exact OrderedRing.mul_nonneg hw hs

theorem q2_expand (μ : List (K × K)) (a b : K) :
    q2 μ a b = a^2 * mom μ 0 + 2*a*b * mom μ 1 + b^2 * mom μ 2 := by
  unfold q2 mom
  have h1 : μ.map (fun p => p.1 * (a + b * p.2) * (a + b * p.2)) =
      μ.map (fun p => (a*a) * (p.1 * p.2^0) + (2*a*b) * (p.1 * p.2^1) + (b*b) * (p.1 * p.2^2)) := by
    apply List.map_congr_left
    intro p hp
    grind
  have hp : (fun p : K × K => p.1 * (a + b * p.2) ^ 2) =
      (fun p : K × K => p.1 * (a + b * p.2) * (a + b * p.2)) := by
    funext p; grind
  rw [hp, h1]
  -- now sum of (f+g+h)
  induction μ with
  | nil => simp only [List.map_nil, sumL]; grind
  | cons p t ih =>
    simp only [List.map_cons, sumL] at ih ⊢
    grind

end M
