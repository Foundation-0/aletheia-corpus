module
public import AbcConjecture.NumberFields.SharpDiscriminant.ExplicitBounds.DescentBounds

@[expose] public section

namespace AbcNumberFields.SharpDiscriminant.SharpDiscriminantExplicitBounds

def expTower (k b : ℕ) : ℕ := (fun x => 2 ^ x)^[k] (b + 1)

def leafBound (b : ℕ) : ℕ := expTower 3 b
def modelBound (b : ℕ) : ℕ := expTower 8 b
def dataBound (b : ℕ) : ℕ := expTower 60 b
def shearBound (b : ℕ) : ℕ := expTower 4 b

def framesBoundFull (kap : ℕ → ℕ) (b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (b + 1), (kap (frameSize i) + dataBound i + shearBound i + stateBound i + 100 * (i + 1) ^ 5)

def sharpLayeredConst (kap : ℕ → ℕ) (thr : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ :=
  sharpConstOfBound (framesBoundFull kap) (fun b m => 2 * AbcNumberFields.SharpDiscriminant.With.liftThreshold frameSize thr b m) d n

end AbcNumberFields.SharpDiscriminant.SharpDiscriminantExplicitBounds
