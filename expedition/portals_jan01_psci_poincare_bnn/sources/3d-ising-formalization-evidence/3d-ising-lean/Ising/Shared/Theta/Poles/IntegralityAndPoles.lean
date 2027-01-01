import Ising.Shared.Theta.Poles.Pole
import Ising.Shared.Theta.Integrality.Main

/-!
# Stage C4 of Theorem 6.4: integrality and high poles (locked statements)

Proposition 6.3 of the article: each cleared jet `S_j = artTower_S j` is integral over `F₂[y]`,
and for `N = 2ⁿ = 8d`, `d ≥ 4`, some `S_j` has a pole above the base bound at `y = ∞`. The
integrality is `artTowerC4I_S_integral` (`ArtTowerC4IntMain.lean`); the high pole statement is
`artTowerC4_high_pole` (`ArtTowerC4Pole.lean`, from the stage C3 statements).
-/

open PowerSeries

namespace Ising3D

/-- **Stage C4 (Proposition 6.3, integrality).** Each `S_j` is integral over `F₂[y]`. -/
theorem artIndep_S_integral (j : ℕ) :
    ∃ Q : Polynomial (Polynomial (ZMod 2)), Q.Monic ∧
      Q.eval₂ ((algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))).comp
        (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)))) (artTower_S j) = 0 :=
  artTowerC4I_S_integral j

/-- **Stage C4' (Proposition 6.3, high poles).** For `N = 2ⁿ = 8d` with `d ≥ 4`, some
`1 ≤ j < N` has `pole_∞(S_j) > (4d + 3) j`, in norm form `deg N_{L_N/F₂(y)}(S_j) > (4d+3) j N`. -/
theorem artIndep_high_pole (n : ℕ) (hn : 5 ≤ n) :
    ∃ j : ℕ, 1 ≤ j ∧ j < 2 ^ n ∧ ∀ hS : artTower_S j ∈ artTower_Ly n,
      (((4 * 2 ^ (n - 3) + 3) * j * 2 ^ n : ℕ) : ℤ) <
        (Algebra.norm (RatFunc (ZMod 2)) (⟨_, hS⟩ : artTower_Ly n)).intDegree :=
  artTowerC4_high_pole n hn

end Ising3D
