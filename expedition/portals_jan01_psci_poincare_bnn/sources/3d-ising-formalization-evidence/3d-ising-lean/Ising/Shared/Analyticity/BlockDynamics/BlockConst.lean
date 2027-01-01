import Ising.Shared.Foundations.CriticalPoint

/-!
# The constants of the Ott route, in their order of choice (definitions)

Everything is an explicit function of the coupling `β = β₀` (through the susceptibility
`χ = Σ_x ⟨σ_0 σ_x⟩_β`) and of the parameters chosen before it. Order of choice:

1. `ottConst_l β`: block radius, with `θ = 6 χ / (2 l + 1) ≤ 1/8` (`ottConst_blockOK`);
   `ottConst_b l = (2 l + 1)³` (block volume), `ottConst_m l = (4 l + 5)³` (exclusion volume),
   `ottConst_q l = 1 / (2 m)` (activity probability of a centre).
2. `ottConst_thr β k = e^{β k} / (2 cosh β k)`: heat-bath probability of a plus spin when the
   neighbours sum to `k`; `ottConst_codeWeight β j`: weight of the code `j : Fin 14`;
   `ottConst_delta β = ottConst_thr β (-6)`: smallest heat-bath probability of a plus spin.
3. `ottConst_S β l`: number of sweeps per block update, with
   `ε_S = (1 - δ^b)^S ≤ 1 / (16 (2 l + 3)³)` (`ottConst_epsS`, `ottConst_sweepOK`).
4. `ottConst_lam l = 1 - b q / 4`: contraction factor per step.
5. Scale `L` and slab height `K`: `ottConst_eps l L K` bounds the probability of a bad box,
   `ottConst_p = ε^{1/375}`, `ottConst_c = -log (12800 p)`, `ottConst_cL = c / 125` (tail rate of
   the clusters), `ottConst_aL = c + 44`. The constant `12800 = 2 · 80²` comes from the
   lattice-animal bound `Δ^{2(n-1)}` of `OttPolymerAnimal` in the coarse space-time lattice
   (`Δ = 80`).
6. `ottConst_K l L`: the slab height `K(L)` with `λ^K ≤ e^{-L}`; `ottConst_scaleOK l L`: the
   requirements on `L` (with `K = K(L)`); `ottConst_L β`: the least admissible `L`.
7. `ottConst_epsz l L K`: radius in the complex coupling; `ottConst_M N = N³ + 3`: number of
   slabs, the only constant depending on the number `N³` of coarse blocks.
-/

namespace Ising3D

/-- The susceptibility `χ(β) = Σ_x ⟨σ_0 σ_x⟩_β` (a junk `0` if the sum diverges). -/
noncomputable def ottConst_chi (β : ℝ) : ℝ := ∑' x : Site, twoPoint β x

/-- The block radius `l = ⌈24 χ⌉`, so that `6 χ / (2 l + 1) ≤ 1/8`. -/
noncomputable def ottConst_l (β : ℝ) : ℕ := ⌈24 * ottConst_chi β⌉₊

/-- The number `b = (2 l + 1)³` of sites of a block. -/
def ottConst_b (l : ℕ) : ℕ := (2 * l + 1) ^ 3

/-- The number `m = (4 l + 5)³` of centres within sup-distance `2 l + 2` of a centre. -/
def ottConst_m (l : ℕ) : ℕ := (4 * l + 5) ^ 3

/-- The probability `q = 1 / (2 m)` that the activity coin of a centre is heads. -/
noncomputable def ottConst_q (l : ℕ) : ℝ := 1 / (2 * (ottConst_m l : ℝ))

/-- The requirement on the block radius: `β > 0`, finite susceptibility, and
`48 χ ≤ 2 l + 1`, that is `θ = 6 χ / (2 l + 1) ≤ 1/8`. -/
def ottConst_blockOK (β : ℝ) (l : ℕ) : Prop :=
  0 < β ∧ Summable (twoPoint β) ∧ 48 * ottConst_chi β ≤ 2 * (l : ℝ) + 1

/-- The heat-bath threshold `p(k) = e^{β k} / (2 cosh β k)`, the conditional probability of a
plus spin given that the neighbouring spins sum to `k`; extended by `p(k) = 0` for `k ≤ -7` and
`p(k) = 1` for `k ≥ 7`. -/
noncomputable def ottConst_thr (β : ℝ) (k : ℤ) : ℝ :=
  if k ≤ -7 then 0 else if 7 ≤ k then 1 else Real.exp (β * k) / (2 * Real.cosh (β * k))

/-- The weight `p(j - 6) - p(j - 7)` of the heat-bath code `j : Fin 14`: the code is at most
`k + 6` with probability `p(k)`. -/
noncomputable def ottConst_codeWeight (β : ℝ) (j : Fin 14) : ℝ :=
  ottConst_thr β ((j : ℤ) - 6) - ottConst_thr β ((j : ℤ) - 7)

/-- `δ = p(-6) = e^{-6β} / (2 cosh 6β)`, the weight of the code `0`, which makes a spin plus
whatever its neighbours. -/
noncomputable def ottConst_delta (β : ℝ) : ℝ := ottConst_thr β (-6)

/-- `ε_S = (1 - δ^b)^S`: the probability that `S` sweeps of a block do not coalesce. -/
noncomputable def ottConst_epsS (β : ℝ) (l S : ℕ) : ℝ :=
  (1 - ottConst_delta β ^ ottConst_b l) ^ S

/-- The requirement on the number of sweeps: `ε_S ≤ 1 / (16 (2 l + 3)³)`. -/
def ottConst_sweepOK (β : ℝ) (l S : ℕ) : Prop :=
  ottConst_epsS β l S ≤ 1 / (16 * (2 * (l : ℝ) + 3) ^ 3)

/-- The number of sweeps `S = ⌈log (16 (2 l + 3)³) / δ^b⌉`. -/
noncomputable def ottConst_S (β : ℝ) (l : ℕ) : ℕ :=
  ⌈Real.log (16 * (2 * (l : ℝ) + 3) ^ 3) / ottConst_delta β ^ ottConst_b l⌉₊

/-- The contraction factor `λ = 1 - b q / 4` of one step of the dynamics. -/
noncomputable def ottConst_lam (l : ℕ) : ℝ := 1 - (ottConst_b l : ℝ) * ottConst_q l / 4

/-- `ε(l, L, K) = (3 L + 1)³ K (λ^K + 4 λ^{⌊L/2⌋ / (2 l + 2) - 2})`: the bound on the probability
that a space-time box with slabs of height `K` is bad (natural-number arithmetic in the
exponent). -/
noncomputable def ottConst_eps (l L K : ℕ) : ℝ :=
  (3 * (L : ℝ) + 1) ^ 3 * K * (ottConst_lam l ^ K + 4 * ottConst_lam l ^ (L / 2 / (2 * l + 2) - 2))

/-- `p = ε^{1/375}`: the Peierls weight of a bad box (`375 = 5³ · 3` boxes can depend on a given
one). -/
noncomputable def ottConst_p (l L K : ℕ) : ℝ := ottConst_eps l L K ^ ((1 : ℝ) / 375)

/-- `c = -log (12800 p)`. -/
noncomputable def ottConst_c (l L K : ℕ) : ℝ := -Real.log (12800 * ottConst_p l L K)

/-- `c_L = c / 125`: the exponential rate of the volume tails of the clusters. -/
noncomputable def ottConst_cL (l L K : ℕ) : ℝ := ottConst_c l L K / 125

/-- `a_L = c + 44`: the cost per seed in the volume tails of the clusters. -/
noncomputable def ottConst_aL (l L K : ℕ) : ℝ := ottConst_c l L K + 44

/-- The slab height `K(L) = ⌈L / (-log λ)⌉ + 1`, so that `K ≥ 1` and `λ^K ≤ e^{-L}`. -/
noncomputable def ottConst_K (l L : ℕ) : ℕ := ⌈(L : ℝ) / -Real.log (ottConst_lam l)⌉₊ + 1

/-- The requirements on the scale `L` (with `K = K(L)`): the geometric margin `L ≥ 3 l + 2`,
`c ≥ log 2`, and the smallness `2 e^{-c_L} · 26² · e^{27} ≤ 1/2` needed by Dobrushin's criterion
for polymers in the coarse lattice (`26` neighbours). -/
def ottConst_scaleOK (l L : ℕ) : Prop :=
  3 * l + 2 ≤ L ∧ Real.log 2 ≤ ottConst_c l L (ottConst_K l L) ∧
    2 * Real.exp (-ottConst_cL l L (ottConst_K l L)) * 26 ^ 2 * Real.exp 27 ≤ 1 / 2

/-- The scale `L`: the least `L` satisfying `ottConst_scaleOK` (for `l = ottConst_l β`). -/
noncomputable def ottConst_L (β : ℝ) : ℕ := sInf {L : ℕ | ottConst_scaleOK (ottConst_l β) L}

/-- The radius `ε_z = log (1 + e^{-a_L}) / (3 (2 L + 1)³)` in the complex coupling: for
`‖z‖ ≤ ε_z` the local factors satisfy `‖e^{z H_v} - 1‖ ≤ e^{-a_L}`. -/
noncomputable def ottConst_epsz (l L K : ℕ) : ℝ :=
  Real.log (1 + Real.exp (-ottConst_aL l L K)) / (3 * (2 * (L : ℝ) + 1) ^ 3)

/-- The number of slabs `M = N³ + 3` for the cube of `N³` coarse blocks. -/
def ottConst_M (N : ℕ) : ℕ := N ^ 3 + 3

end Ising3D
