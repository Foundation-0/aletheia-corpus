import Ising.PaperI.Arithmetic.Ramification.Artin
import Ising.PaperI.Arithmetic.Ramification.FiniteSplit
import Ising.PaperI.Arithmetic.Ramification.FiniteAway

/-!
# The finite places of `K_d/𝔽₂(x)` and `L_d/𝔽₂(y)` are unramified (`lem:diff`)

First clause of Lemma `lem:diff` (tex l.1911) at the finite places, with the proofs of
Appendix D.2 (l.3099-3103: units at the finite places away from zero, a unit derivative at each
quadratic step, complete splitting above zero) and l.1926 for `L_d`.

Locked statements:
* `combRD_unram_of_split_zero`: if `F ≤ Ω` has `[F : 𝔽]` embeddings over `𝔽` into
  `Ω = 𝔽₂((x))` (complete splitting of `x = 0`), every place above `x = 0` is unramified;
* `combRD_unram_of_split_twist`: the same at `y = 1`, for embeddings over `r ↦ α(r)`,
  `α(y) = 1 + y`;
* `combRD_Kx_unram_away`: the places of `K_d` not above `x = 0` are unramified;
* `combRD_Ly_unram_away`: the places of `L_d` not above `y = 0, 1` are unramified.

Complete glue: `combRD_Kx_finite`, `combRD_Ly_finite` (every finite place is unramified).

Proofs (all through one criterion, `combRD_finite_unram_of_radical` in `CombRDFiniteUnram.lean`:
if `t` is a prime polynomial and `tB` is a radical ideal of `B = combRD_Bfin F`, every place
`P ∋ t` has `e(P | t) = 1`, hence is unramified since the residue fields are finite).
Split (`CombRDFiniteSplit.lean`), without completions: the `[F:𝔽]` embeddings `g_i` give
`Tr_{F/𝔽}(y) = Σ_i g_i(y)` (they exhaust the embeddings into an algebraic closure), so for
`c = b/t` with `b² ∈ tB` all `g_i(c)` are power series and `Tr(c^k b') ∈ 𝔽₂[[x]] ∩ t^{-k}𝔽₂[x]
= 𝔽₂[x]` for integral `b'`; the trace-dual basis then makes `c` integral, so `tB` is radical.
The twist uses `t = 1 + y` and `α(1 + y) = y`.
Away from the branch points (`CombRDFiniteAway.lean`), elementary: by the integral bases
`O_{2d} = O_d ⊕ O_d w_n` over `𝔽₂[x, x⁻¹]` (`combR_Kx_int_basis`) and over `𝔽₂[y, 1/(y(1+y))]`
(from the involution `w_n ↦ w_n + 1`, which preserves integrality), induction along the
Artin–Schreier tower shows that `tc, tc²` integral away from `π` forces `c` integral away
from `π` (`π = x`, resp. `y(1 + y)`) for every prime `t ∤ π`; this makes `tB` radical.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)
local notation "𝔸" => Polynomial (ZMod 2)

open IsDedekindDomain

/-- **Complete splitting of `x = 0` implies unramified above `x = 0`** (l.3103). -/
theorem combRD_unram_of_split_zero (F : IntermediateField 𝔽 Ω) [FiniteDimensional 𝔽 ↥F]
    [Algebra.IsSeparable 𝔽 ↥F] (hsplit : Nat.card (↥F →ₐ[𝔽] Ω) = Module.finrank 𝔽 ↥F)
    (P : HeightOneSpectrum ↥(combRD_Bfin ↥F))
    (hP : algebraMap 𝔸 ↥(combRD_Bfin ↥F) Polynomial.X ∈ P.asIdeal) :
    Algebra.IsUnramifiedAt 𝔸 P.asIdeal :=
  combRD_finite_split_zero F hsplit P hP

/-- **Complete splitting of `y = 1` implies unramified above `y = 1`** (l.1926): embeddings
over `r ↦ α(r)` with `α(y) = 1 + y` into `𝔽₂((t))` (the completion at `y = 1`). -/
theorem combRD_unram_of_split_twist (F : IntermediateField 𝔽 Ω) [FiniteDimensional 𝔽 ↥F]
    [Algebra.IsSeparable 𝔽 ↥F] (α : 𝔽 →+* 𝔽) (hα : α RatFunc.X = 1 + RatFunc.X) {ι : Type*}
    (g : ι → (↥F →+* Ω)) (hg : Function.Injective g) (hcard : Nat.card ι = Module.finrank 𝔽 ↥F)
    (hcomm : ∀ i (r : 𝔽), g i (algebraMap 𝔽 ↥F r) = algebraMap 𝔽 Ω (α r))
    (P : HeightOneSpectrum ↥(combRD_Bfin ↥F))
    (hP : algebraMap 𝔸 ↥(combRD_Bfin ↥F) (Polynomial.X + 1) ∈ P.asIdeal) :
    Algebra.IsUnramifiedAt 𝔸 P.asIdeal :=
  combRD_finite_split_twist F α hα g hg hcard hcomm P hP

/-- **The places of `K_d` away from `x = 0` are unramified** (l.3099-3103). -/
theorem combRD_Kx_unram_away (n : ℕ)
    (P : HeightOneSpectrum ↥(combRD_Bfin ↥(thetaTowerField combI2_q0 n)))
    (hP : algebraMap 𝔸 _ Polynomial.X ∉ P.asIdeal) : Algebra.IsUnramifiedAt 𝔸 P.asIdeal :=
  combRD_finite_Kx_away n P hP

/-- **The places of `L_d` away from `y = 0, 1` are unramified** (l.1926). -/
theorem combRD_Ly_unram_away (n : ℕ) (P : HeightOneSpectrum ↥(combRD_Bfin ↥(artTower_Ly n)))
    (hP0 : algebraMap 𝔸 _ Polynomial.X ∉ P.asIdeal)
    (hP1 : algebraMap 𝔸 _ (Polynomial.X + 1) ∉ P.asIdeal) :
    Algebra.IsUnramifiedAt 𝔸 P.asIdeal :=
  combRD_finite_Ly_away n P hP0 hP1

/-- **Lemma `lem:diff`, finite places of `K_d/𝔽₂(x)`** (l.1911): every finite place is
unramified. -/
theorem combRD_Kx_finite (n : ℕ) : combRD_FiniteUnram ↥(thetaTowerField combI2_q0 n) := by
  intro P
  by_cases hP : algebraMap 𝔸 _ Polynomial.X ∈ P.asIdeal
  · exact combRD_unram_of_split_zero _ (by rw [combR_Kx_split_zero, combR_Kx_finrank]) P hP
  · exact combRD_Kx_unram_away n P hP

/-- **Lemma `lem:diff`, finite places of `L_d/𝔽₂(y)`** (l.1911, l.1926): every finite place is
unramified. -/
theorem combRD_Ly_finite (n : ℕ) : combRD_FiniteUnram ↥(artTower_Ly n) := by
  intro P
  by_cases hP0 : algebraMap 𝔸 _ Polynomial.X ∈ P.asIdeal
  · exact combRD_unram_of_split_zero _
      (by rw [combI2_diff_split_zero_aux, (artIndep_S_basis n).1]) P hP0
  by_cases hP1 : algebraMap 𝔸 _ (Polynomial.X + 1) ∈ P.asIdeal
  · obtain ⟨hcard, f, hf, hcomm⟩ := combI2_diff_split_one_aux n
    exact combRD_unram_of_split_twist _ artTowerC4I_alpha artTowerC4I_alpha_X f hf
      (by rw [hcard, (artIndep_S_basis n).1]) hcomm P hP1
  · exact combRD_Ly_unram_away n P hP0 hP1

end

end Ising3D
