import Ising.PaperII.Moments.Tori.Main

/-!
# The self-avoiding-walk tree recursion for the moment polynomials `q_m`: definitions

Task of 3 December 2026: replace the rank recursion of the computational note
(`evidence/compnote_2026_12_03/`), which has `8^{m(m-1)/2}` terminal states at order `m`, by a
recursion whose calls are indexed by the self-avoiding walks of length less than `n` from the
origin, and prove that it returns the moment polynomials `q_m = exAE_q m`, `1 ≤ m ≤ n`, of
(ons:local-moment).

Variables. The paper's polynomial is `Q_V^mag(y, t) = Σ_{S ⊆ V} t^{|S|} y^{3|S| - e(S)}`
(`exAH_QV`). Here the lattice-gas variables `z = t y³` (activity) and `Y = 1/y` (bond weight)
are used: `Ξ_V(z, Y) = Σ_{S ⊆ V} z^{|S|} Y^{e(S)}`, so that every object is a series in `z`
with coefficients in `ℤ[Y]`: the ring `(ℤ[X])⟦X⟧`, inner variable `Y`, outer variable `z`. The
coefficient of `t^m` of a series of the paper is the reflection `Y^k ↦ y^{3m - k}` of the
coefficient of `z^m`.

The recursion. A state is a set `P` of removed sites (the walk so far) and a function
`d : Site → ℕ` (the boosts); the activity of a site `v` is `z Y^{d v}`. For a site `u ∉ P`
with neighbours `u_1, …, u_k ∉ P`, taken in the order of `sawT_dirs`, the occupation ratio

`R_{ℤ³ ∖ P}(u; d) = (weight of the configurations with `u` down) / (weight of those with `u` up)`

satisfies

`R(u; P, d) = z Y^{d u} ∏_{i=1}^{k} (1 + Y R_i) / (1 + R_i)`,
`R_i = R(u_i; P ∪ {u}, d + 1_{u_1} + ⋯ + 1_{u_{i-1}})`,

and `R_i = O(z)`, so `R` modulo `z^{r+1}` only needs the `R_i` modulo `z^r`: the recursion
`sawT_R r` has depth `r`. The density of down spins at the origin is `ρ = R/(1 + R)`
(`sawT_rho`), and `q_m(y) = -y^{3m} [z^m] ρ(z, 1/y)`.

This file fixes the objects; the proofs are in stage `SawT`.

* `sawT_dirs`: the six lattice steps in a fixed order.
* `sawT_factor R = (1 + Y R)/(1 + R)`, `sawT_act k = z Y^k`.
* `sawT_step`, `sawT_R r P d u`: the recursion, as an exact series.
* `sawT_Rt r P d u`: the recursion as it is run, every value truncated (`sawT_cut`).
* `sawT_rho n`, `sawT_rhot n`: the density `R/(1 + R)` at the origin from `sawT_R n`,
  `sawT_Rt n`.
-/

set_option autoImplicit false

open Polynomial
open scoped PowerSeries

namespace Ising3D

noncomputable section

/-- The six lattice steps `e_0, -e_0, e_1, -e_1, e_2, -e_2`, in the order in which the recursion
visits the neighbours of a site. -/
def sawT_dirs : List Site :=
  [unitVec 0, -unitVec 0, unitVec 1, -unitVec 1, unitVec 2, -unitVec 2]

/-- The bond weight `Y`, a constant of the series ring `(ℤ[Y])⟦z⟧`. -/
def sawT_Y : (ℤ[X])⟦X⟧ := PowerSeries.C (X : ℤ[X])

/-- The activity `z Y^k` of a site with `k` boosts. -/
def sawT_act (k : ℕ) : (ℤ[X])⟦X⟧ := PowerSeries.X * PowerSeries.C ((X : ℤ[X]) ^ k)

/-- The factor `(1 + Y R)/(1 + R)` contributed by a neighbour with occupation ratio `R`; the
inverse is that of a series with constant term one when `R` has constant term zero. -/
def sawT_factor (R : (ℤ[X])⟦X⟧) : (ℤ[X])⟦X⟧ :=
  (1 + sawT_Y * R) * PowerSeries.invOfUnit (1 + R) 1

/-- One level of the recursion at the site `u`, for the removed set `P` and the boosts `d`,
given the function `child` that solves the subproblems. The neighbours `u + δ` outside
`P ∪ {u}` are visited in the order of `sawT_dirs`; the state of the fold is the pair (boosts,
product): each visited neighbour contributes the factor of its occupation ratio in the lattice
without `P ∪ {u}`, for the boosts current at that moment, and is then boosted by one. -/
def sawT_step (child : Finset Site → (Site → ℕ) → Site → (ℤ[X])⟦X⟧)
    (P : Finset Site) (d : Site → ℕ) (u : Site) : (ℤ[X])⟦X⟧ :=
  sawT_act (d u) *
    (sawT_dirs.foldl
      (fun (st : (Site → ℕ) × (ℤ[X])⟦X⟧) (δ : Site) ↦
        if u + δ ∈ insert u P then st
        else (Function.update st.1 (u + δ) (st.1 (u + δ) + 1),
          st.2 * sawT_factor (child (insert u P) st.1 (u + δ))))
      (d, 1)).2

/-- The recursion with budget `r`: `sawT_R r P d u` is the occupation ratio of the site `u` in
the lattice without `P`, for the activities `z Y^{d v}`, exact modulo `z^{r+1}`. Budget zero
returns zero. -/
def sawT_R : ℕ → Finset Site → (Site → ℕ) → Site → (ℤ[X])⟦X⟧
  | 0 => fun _ _ _ ↦ 0
  | r + 1 => sawT_step (sawT_R r)

/-- Truncation of a series to the degrees below `k`. -/
def sawT_cut (k : ℕ) (f : (ℤ[X])⟦X⟧) : (ℤ[X])⟦X⟧ :=
  ((PowerSeries.trunc k f : (ℤ[X])[X]) : (ℤ[X])⟦X⟧)

/-- The recursion as it is run: the value with budget `r` is truncated to the degrees at most
`r`. -/
def sawT_Rt : ℕ → Finset Site → (Site → ℕ) → Site → (ℤ[X])⟦X⟧
  | 0 => fun _ _ _ ↦ 0
  | r + 1 => fun P d u ↦ sawT_cut (r + 2) (sawT_step (sawT_Rt r) P d u)

/-- The density of down spins at the origin, `ρ = R/(1 + R)`, from the recursion with budget
`n`, nothing removed and no boosts. -/
def sawT_rho (n : ℕ) : (ℤ[X])⟦X⟧ :=
  sawT_R n ∅ (fun _ ↦ 0) 0 * PowerSeries.invOfUnit (1 + sawT_R n ∅ (fun _ ↦ 0) 0) 1

/-- The density of down spins at the origin from the truncated recursion with budget `n`. -/
def sawT_rhot (n : ℕ) : (ℤ[X])⟦X⟧ :=
  sawT_Rt n ∅ (fun _ ↦ 0) 0 * PowerSeries.invOfUnit (1 + sawT_Rt n ∅ (fun _ ↦ 0) 0) 1

end

end Ising3D
