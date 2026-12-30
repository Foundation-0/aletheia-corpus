module
public import AbcConjecture.NumberFields.SharpDiscriminant.BoundedFrames.ProductFormulas
public import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.Defs

@[expose] public section

namespace AbcNumberFields.SharpDiscriminant.With
open AbcNumberFields.SharpDiscriminant.Core AbcNumberFields.SharpDiscriminant.StateDescentLemmas

def FramesWithOf (size : ℕ → ℕ) : Prop :=
  ∀ (kap : ℕ → ℕ) (thr : ℕ → ℕ → ℕ), FrameInequalityWith kap thr → ∀ (d : ℕ) (G : ℕ → ℕ), (∀ b, kap (size b) ≤ G b) →
    FramesWith d G fun b m => 2 * liftThreshold size thr b m

theorem atSharp_of {kap size G : ℕ → ℕ} {thr : ℕ → ℕ → ℕ} (hV : FrameInequalityWith kap thr) (hF : FramesWithOf size)
    (hS : SharpFromStages) (hG : Monotone G) (h₅ : ∀ b, 100 * (b + 1) ^ 5 ≤ G b) (hk : ∀ b, kap (size b) ≤ G b)
    (hD : StateDescent G) (hZ : StateZero G) (hH : StateHeight G) (hA : DataStage G) (hP : PlaceSum)
    (hX : SymbolFixed) (hM : StateMono) (d n : ℕ) :
    AbcVojtaHyperbolicity.AtSharp d (1 / (n + 1)) (sharpConst G (fun b m => 2 * liftThreshold size thr b m) d n) :=
  hS d G _ hG h₅ hD hZ hH hA (hF kap thr hV d G hk) hP hX hM n

end AbcNumberFields.SharpDiscriminant.With
