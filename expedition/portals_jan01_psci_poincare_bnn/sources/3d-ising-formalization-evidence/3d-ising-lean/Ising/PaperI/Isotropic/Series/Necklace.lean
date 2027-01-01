import Ising.Shared.Foundations.CollectedResults
import Ising.PaperI.Isotropic.Series.NecklaceWords
import Ising.PaperI.Isotropic.Series.NecklaceEuler

/-!
# The necklace Euler product of the lattice return product

The closed-walk part of the proof of Proposition `prop:det` of
`manuscript/ising_obstructions_combined.tex` (l.1424-1436). A word `w : Fin ℓ → Fin 3 × Bool`
in the six unit steps of `ℤ³` is *balanced* if its total displacement vanishes and *primitive*
if no rotation `w ∘ (finRotate ℓ)^k`, `0 < k < ℓ`, equals `w` (`combR_primWords ℓ`); equivalently
its period under rotation is `ℓ` (`combR_primWords_eq`). With `u_j = cubicReturn j` the number
of closed walks of length `j` and `b_ℓ = |prim_ℓ| / ℓ` the number of primitive balanced
necklaces:

* `combR_primWords_dvd`: `ℓ ∣ |prim_ℓ|`, since the rotation classes of primitive words have
  exactly `ℓ` elements, so `b_ℓ` counts necklaces;
* `combR_return_divisors`: `u_j = Σ_{ℓ ∣ j} |prim_ℓ| = Σ_{ℓ ∣ j} ℓ b_ℓ` for `j ≥ 1`, because a
  balanced word of period `ℓ` is the `j/ℓ`-th power of its primitive balanced prefix of
  length `ℓ`;
* `combR_phi_euler_product`: the Euler product `Φ(t) = Π_{ℓ ≥ 1} (1 - t^ℓ)^{b_ℓ}`, i.e. for
  `n ≤ N` the coefficient of `t^n` in `Φ` equals that in `Π_{1 ≤ ℓ ≤ N} (1 - t^ℓ)^{b_ℓ}`; both
  sides solve `t F' = -(Σ_{m ≥ 1} u_m t^m) F` below order `N + 1`.

The combinatorics of words is in `CombRNecklaceWords.lean`, the logarithmic derivative of the
finite Euler product in `CombRNecklaceEuler.lean`.
-/

open scoped PowerSeries Polynomial LaurentSeries
open Filter Topology

namespace Ising3D

noncomputable section

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)
local notation "𝔸" => Polynomial (ZMod 2)

open Classical in
/-- The primitive balanced words of length `ℓ` in the six unit steps: zero total displacement and
not fixed by any nontrivial rotation. -/
def combR_primWords (ℓ : ℕ) : Finset (Fin ℓ → Fin 3 × Bool) :=
  Finset.univ.filter fun w ↦ (∑ j, cubicReturnStep (w j) = 0) ∧
    ∀ k ∈ Finset.Ioo 0 ℓ, w ∘ ⇑((finRotate ℓ) ^ k) ≠ w

/-- A word of length `ℓ ≥ 1` is a primitive balanced word iff it has total displacement zero and
period `ℓ` under rotation. -/
theorem combR_primWords_eq {ℓ : ℕ} (hℓ : 0 < ℓ) :
    combR_primWords ℓ = Finset.univ.filter fun w : Fin ℓ → Fin 3 × Bool ↦
      ∑ j, cubicReturnStep (w j) = 0 ∧ Function.minimalPeriod (combR_neckRot ℓ) w = ℓ := by
  ext w
  simp only [combR_primWords, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [combR_neck_period_eq_iff hℓ]

/-- **Necklaces** (l.1426): the primitive balanced words of length `ℓ ≥ 1` fall into rotation
classes of size `ℓ`; the number of primitive balanced necklaces is `b_ℓ = |prim_ℓ| / ℓ`. -/
theorem combR_primWords_dvd (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : ℓ ∣ (combR_primWords ℓ).card := by
  rw [combR_primWords_eq hℓ]
  refine combR_neck_card_dvd hℓ (fun w ↦ ∑ j, cubicReturnStep (w j) = 0) fun w hw ↦ ?_
  exact (Equiv.sum_comp (finRotate ℓ) fun j ↦ cubicReturnStep (w j)).trans hw

/-- **`CT L^j = Σ_{ℓ ∣ j} ℓ b_ℓ`** (l.1427): the closed walks of length `j ≥ 1` on `ℤ³` are the
powers of primitive balanced words of lengths dividing `j`. -/
theorem combR_return_divisors (j : ℕ) (hj : 1 ≤ j) :
    cubicReturn j = ∑ ℓ ∈ j.divisors, (combR_primWords ℓ).card := by
  rw [cubicReturn, combR_neck_card_balanced cubicReturnStep hj]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  rw [combR_primWords_eq (Nat.pos_of_mem_divisors hℓ)]

/-- **The Euler product `Φ(t) = Π_{ℓ ≥ 1} (1 - t^ℓ)^{b_ℓ}`** (l.1427-1436), coefficientwise: the
coefficients of `Φ` up to order `N` are those of the finite product over `ℓ ≤ N`. -/
theorem combR_phi_euler_product (N n : ℕ) (hn : n ≤ N) :
    PowerSeries.coeff n cubicPhi = PowerSeries.coeff n
      (∏ ℓ ∈ Finset.Icc 1 N, (1 - PowerSeries.X ^ ℓ : PowerSeries ℤ) ^
        ((combR_primWords ℓ).card / ℓ)) := by
  refine combR_neck_euler (fun ℓ ↦ (combR_primWords ℓ).card / ℓ) (fun m hm ↦ ?_) N n hn
  rw [combR_return_divisors m hm]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  exact (Nat.mul_div_cancel' (combR_primWords_dvd ℓ (Nat.pos_of_mem_divisors hℓ))).symm

end

end Ising3D
