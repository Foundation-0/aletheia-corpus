import AbcConjecture.NumberFields.Effective.LiftsAtScale
import AbcConjecture.NumberFields.Effective.ScaleStructure.Statement

namespace AbcNumberFields.E.LiftsP

def liftOrder (n : ℕ) : ℕ := (108 * n + 72) * (n + 1) + mW 2000 n + 10
def heightOrder (n : ℕ) : ℕ := 530 + 224 * n
def scaleOrder (n : ℕ) : ℕ := 2 * (liftOrder n * heightOrder n) + 10 * (liftOrder n + 30)

open AbcFoundations in
def PolyLifts : Prop := ∀ {A : Arith} (d : Degree A), d.HeightLaws 2000 → ∀ (n : ℕ) (J t : ℝ), 0 < n →
  10 ^ 6 * ((mW 2000 n : ℝ) + 1) ^ 3 ≤ t → t ^ (liftOrder n * heightOrder n) ≤ J → Real.log J ≤ t →
  LiftsT.LiftsAt d (fun p _ _ _ 𝒥 => WittJets.HasExact (p := p) 𝒥) n 10 2 (liftOrder n) (liftOrder n * heightOrder n) J t

end AbcNumberFields.E.LiftsP
