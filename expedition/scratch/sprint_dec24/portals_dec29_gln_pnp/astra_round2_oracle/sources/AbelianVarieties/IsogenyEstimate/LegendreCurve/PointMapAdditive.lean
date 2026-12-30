import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.C.LegendreFrameCoordinates

open WeierstrassCurve.Affine

variable {F K : Type*} [Field F] [Field K]
  {W1 : WeierstrassCurve.Affine F} {W2 : WeierstrassCurve.Affine K}

def mapPt (X : F → K) (Y : F → F → K)
    (ns : ∀ x y, W1.Nonsingular x y → W2.Nonsingular (X x) (Y x y)) : W1.Point → W2.Point
  | .zero => 0
  | .some x y h => .some (X x) (Y x y) (ns x y h)

theorem mapPt_zero (X : F → K) (Y : F → F → K)
    (ns : ∀ x y, W1.Nonsingular x y → W2.Nonsingular (X x) (Y x y)) :
    mapPt X Y ns 0 = 0 := rfl

theorem mapPt_some (X : F → K) (Y : F → F → K)
    (ns : ∀ x y, W1.Nonsingular x y → W2.Nonsingular (X x) (Y x y)) (x y : F)
    (h : W1.Nonsingular x y) : mapPt X Y ns (.some x y h) = .some (X x) (Y x y) (ns x y h) := rfl

theorem mapPt_add [DecidableEq F] [DecidableEq K] (X : F → K) (Y : F → F → K) (L : F → K)
    (ns : ∀ x y, W1.Nonsingular x y → W2.Nonsingular (X x) (Y x y))
    (hneg : ∀ x y, Y x (W1.negY x y) = W2.negY (X x) (Y x y))
    (injX : Function.Injective X) (injY : ∀ x, Function.Injective (Y x))
    (hslope : ∀ x1 x2 y1 y2, W1.Equation x1 y1 → W1.Equation x2 y2 →
      ¬(x1 = x2 ∧ y1 = W1.negY x2 y2) →
      W2.slope (X x1) (X x2) (Y x1 y1) (Y x2 y2) = L (W1.slope x1 x2 y1 y2))
    (haddX : ∀ x1 x2 l, X (W1.addX x1 x2 l) = W2.addX (X x1) (X x2) (L l))
    (haddY : ∀ x1 x2 y1 l,
      Y (W1.addX x1 x2 l) (W1.addY x1 x2 y1 l) = W2.addY (X x1) (X x2) (Y x1 y1) (L l))
    (P Q : W1.Point) : mapPt X Y ns (P + Q) = mapPt X Y ns P + mapPt X Y ns Q := by
  rcases P with _ | ⟨x1, y1, h1⟩ <;> rcases Q with _ | ⟨x2, y2, h2⟩
  · rfl
  · rfl
  · rfl
  · by_cases hxy : x1 = x2 ∧ y1 = W1.negY x2 y2
    · rw [Point.add_of_Y_eq hxy.1 hxy.2, mapPt_some, mapPt_some,
        Point.add_of_Y_eq (congrArg X hxy.1) (by rw [hxy.2, hxy.1, hneg])]
      rfl
    · have hxy' : ¬(X x1 = X x2 ∧ Y x1 y1 = W2.negY (X x2) (Y x2 y2)) := by
        rintro ⟨hx, hy⟩
        have hx' := injX hx
        subst hx'
        exact hxy ⟨rfl, injY x1 (by rw [hy, hneg])⟩
      rw [Point.add_some hxy, mapPt_some, mapPt_some, mapPt_some, Point.add_some hxy']
      simp only [Point.some.injEq]
      rw [hslope x1 x2 y1 y2 h1.1 h2.1 hxy, haddX, haddY]
      exact ⟨rfl, rfl⟩

theorem mapPt_injective (X : F → K) (Y : F → F → K)
    (ns : ∀ x y, W1.Nonsingular x y → W2.Nonsingular (X x) (Y x y))
    (injX : Function.Injective X) (injY : ∀ x, Function.Injective (Y x)) :
    Function.Injective (mapPt X Y ns) := by
  rintro (_ | ⟨x1, y1, h1⟩) (_ | ⟨x2, y2, h2⟩) h
  · rfl
  · exact absurd h.symm (Point.some_ne_zero _)
  · exact absurd h (Point.some_ne_zero _)
  · simp only [mapPt_some, Point.some.injEq] at h
    have hx := injX h.1
    subst hx
    have hy := injY x1 h.2
    subst hy
    rfl

end IsogenyEstimate.C.LegendreFrameCoordinates
