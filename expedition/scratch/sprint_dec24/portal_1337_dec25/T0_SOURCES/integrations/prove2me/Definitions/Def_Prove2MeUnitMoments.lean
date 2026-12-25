import Definitions.Def_Prove2MeUnitPlane

open MeasureTheory Prove2MeUnitPlane

noncomputable section

namespace Prove2MeUnitMoments

def pairCount (n : ℕ) := n.choose 2

def weight (n : ℕ) : ℕ := (72 * n^2 + 1)^2

def power (n : ℕ) : ℕ := 2*n + 2

def exponent (n : ℕ) : ℕ :=
  1 + 3^(2*n) * (4 * pairCount n)^(2*n)

def base (n : ℕ) : ℕ :=
  let b := 2*n
  let m := pairCount n
  let D := 4*m
  let S := (1 + weight n)^m
  let T := b*(D-1) + D + 1
  let w := D^b
  let R := exponent n
  let C := (D+1) * (2*S + b + 1)
  let H := (2*w * C^(T+1))^R
  let J := 8*H * (4*H*S)^R
  let U := J*S
  let K := 2^m * (4*H)^(R+1)
  let L := 4*H*D*S
  1 + U^(power n) + L^b * K^(power n)

def scaled {n : ℕ} (x : Config n) (e : Fin n × Fin n) : ℝ :=
  (3 * (n : ℝ))^2 * sq (x e.1) (x e.2)

def integrand {n : ℕ} (x : Config n) : ℝ :=
  (∏ e ∈ pairs n, scaled x e)^(exponent n + 1) *
    ∏ e ∈ pairs n, ∑ j ∈ Finset.range (base n),
      (1 - (scaled x e - 1)^2 / (weight n : ℝ))^j

def moment (n a : ℕ) : ℝ :=
  ∫ x in Set.Icc (0 : Config n) 1, integrand x ^ a

def logarithm (n : ℕ) (z : ℝ) : ℝ := Real.log z / Real.log (base n)

end Prove2MeUnitMoments
