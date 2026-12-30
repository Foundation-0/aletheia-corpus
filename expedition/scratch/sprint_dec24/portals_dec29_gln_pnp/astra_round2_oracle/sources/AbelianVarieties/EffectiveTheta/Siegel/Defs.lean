import AbelianVarieties.EffectiveTheta.Tangent.Defs

namespace ThetaBound

open AnalyticThetaSeries.K Matrix Complex

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

def inBasis (U : GL ν ℤ) (Y : Matrix ν ν ℝ) : Matrix ν ν ℝ :=
  ((U : Matrix ν ν ℤ).map (↑))ᵀ * Y * (U : Matrix ν ν ℤ).map (↑)

noncomputable def imForm (Ω : Matrix ν ν ℂ) (x : ν → ℝ) : ℝ := x ⬝ᵥ Ω.map im *ᵥ x

noncomputable def imTrace (Ω : Matrix ν ν ℂ) : ℝ := ∑ i, (Ω i i).im

def Above (K : ℕ) (Ω : Matrix ν ν ℂ) : Prop := ∀ x : ν → ℝ, ∑ i, x i ^ 2 ≤ K * imForm Ω x

def IsWeight (p : (ν → ℝ) → ℂ) : Prop := ∀ x, ‖p x‖ ≤ Real.exp (∑ i, |x i|)

noncomputable def gaussian (Ω : Matrix ν ν ℂ) (s x : ν → ℝ) : ℂ := ex (cx x ⬝ᵥ Ω *ᵥ cx x + 2 * (cx x ⬝ᵥ cx s))

noncomputable def cosetSum (N : ℕ) (Ω : Matrix ν ν ℂ) (s v : ν → ℝ) (p : (ν → ℝ) → ℂ) : ℂ :=
  ∑' n : ν → ℤ, p (fun i => v i + N * n i) * gaussian Ω s fun i => v i + N * n i

noncomputable def moment (Ω : Matrix ν ν ℂ) (a : V ν) (p : (ν → ℝ) → ℂ) : ℂ :=
  ex (-(cx a.1 ⬝ᵥ cx a.2)) * cosetSum 1 Ω a.2 a.1 p

end

variable {g : ℕ}

noncomputable def schurComplement (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) : Matrix (Fin g) (Fin g) ℝ :=
  of fun i j => Y i.succ j.succ - Y 0 i.succ * Y 0 j.succ / Y 0 0

structure HermiteReduced (Y : Matrix (Fin g) (Fin g) ℝ) : Prop where
  size : ∀ i j, |Y i j| ≤ g * Y j j
  form : ∀ x : Fin g → ℝ, ∑ i, Y i i * x i ^ 2 ≤ (g + 1).factorial * (x ⬝ᵥ Y *ᵥ x)

structure Reduced (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop where
  symm : Ω.IsSymm
  re_le : ∀ i j, |(Ω i j).re| ≤ 1 / 2
  half_le : ∀ i, 1 / 2 ≤ (Ω i i).im
  hermite : HermiteReduced (Ω.map im)

def siegelLevel (g : ℕ) : ℕ := 2 ^ (g + 4) * (g + 2).factorial

end ThetaBound
