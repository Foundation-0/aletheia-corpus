module
public import AbcConjecture.NumberFields.SharpDiscriminant.BoundedFrames.SharpInequality
public import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.Defs

@[expose] public section

namespace AbcNumberFields.SharpDiscriminant.SharpDiscriminantExplicitBounds

def symbolCount (d : ℕ) : ℕ := 6 * d * d.factorial ^ 2

def frameCount (d : ℕ) : ℕ := (symbolCount d + 1) ^ d

def symbolIndexCount (d : ℕ) : ℕ := 2 * (d + 2 * symbolCount d + 2 * d + d * d + 1 + 3 * frameCount d)

def frameSize (b : ℕ) : ℕ :=
  (b + 2) ^ (b + 2) * (2 + 2 * symbolIndexCount b + frameCount b) + symbolIndexCount b + frameCount b + 2 * b

def tower : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 ^ tower k

def stateBound (b : ℕ) : ℕ := tower (b + 16)

def framesBound (kap : ℕ → ℕ) (b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (b + 1), (kap (frameSize i) + stateBound i + 100 * (i + 1) ^ 5)

def sharpRecursionBound (G : ℕ → ℕ) (thr : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, b => G b
  | s + 1, b => thr (G b) (2 * sharpRecursionBound G thr s (G^[4] b)) + 4 * sharpRecursionBound G thr s (G^[4] b) + 2 * G (G b)

def sharpConstOfBound (G : ℕ → ℕ) (thr : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ := sharpRecursionBound G thr d (d + 2 * n + 5)

def sharpExplicitConst (kap : ℕ → ℕ) (thr : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ :=
  sharpConstOfBound (framesBound kap) (fun b m => 2 * AbcNumberFields.SharpDiscriminant.With.liftThreshold frameSize thr b m) d n

open AbcNumberFields.SharpDiscriminant.StateDescentLemmas in
def SharpInequalityWithConst : Prop :=
  ∀ (d : ℕ) (G : ℕ → ℕ) (thr : ℕ → ℕ → ℕ), Monotone G → (∀ b, 100 * (b + 1) ^ 5 ≤ G b) →
    StateDescent G → StateZero G → StateHeight G → DataStage G → FramesWith d G thr → PlaceSum → SymbolFixed →
    ∀ n : ℕ, AbcVojtaHyperbolicity.AtSharp d (1 / (n + 1)) (sharpConstOfBound G thr d n)

def Above (G₀ : ℕ → ℕ) (P : (ℕ → ℕ) → Prop) : Prop := ∀ G : ℕ → ℕ, Monotone G → (∀ b, G₀ b ≤ G b) → P G

end AbcNumberFields.SharpDiscriminant.SharpDiscriminantExplicitBounds
