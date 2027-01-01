import Ising.Shared.Strips.Bonds.InversionHom
import Ising.Shared.Strips.Bonds.BondFactor
import Ising.Shared.Lattice.Clusters.BoxFormula

/-!
# The convolution inverse of the transfer kernel

The kernel `τ(S Δ S')` of the per-bond strip is a convolution operator on the functions on sets
of sites: `(A_s h)(S') = Σ_{B ⊆ 𝔅} s^{|B|} (∏_{b ∈ B} w_b) h(S' Δ ∂B)` (`bondInvConv`), where `∂B`
is the set of odd sites of `B`; `s = 1` is the kernel and `s = -1` is its image under the
inversion `w ↦ -w`. As `A_s = ∏_b (1 + s w_b X_b)` with `X_b` the flip of the two ends of `b` and
`X_b² = 1`, the two are inverse up to the factor `∏_b (1 - w_b²)`:
`A_1 (A_{-1} h) = ∏_{b ∈ 𝔅} (1 - w_b²) · h` (`bondInvConv_one_bondInvConv_neg_one`).

When every bond of `𝔅` has both ends in `Ω`, the sum over the even states of `Ω` of the kernel
against a function is `A_1` (`sum_bondSource_symmDiff_mul`).
-/

open Finset

namespace Ising3D

/-- The convolution operator `(A_s h)(S') = Σ_{B ⊆ 𝔅} s^{|B|} (∏_{b ∈ B} w_b) h(S' Δ ∂B)` on the
functions on sets of sites. -/
noncomputable def bondInvConv (s : BondSeries) (𝔅 : Finset Bond)
    (h : Finset Site → BondSeries) (S' : Finset Site) : BondSeries :=
  ∑ B ∈ 𝔅.powerset, s ^ B.card * bondMonomial B * h (symmDiff S' (oddSites B))

/-- `A_s` for the empty bond set is the identity. -/
theorem bondInvConv_empty (s : BondSeries) (h : Finset Site → BondSeries) (S' : Finset Site) :
    bondInvConv s ∅ h S' = h S' := by
  rw [bondInvConv, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero,
    bondMonomial, Finset.prod_empty, oddSites_empty, one_mul, one_mul,
    show symmDiff S' ∅ = S' from symmDiff_bot S']

/-- Adding a bond: `A_s^{𝔅 ∪ {b}} = (1 + s w_b X_b) A_s^𝔅`, where `X_b` flips the two ends of
`b`. -/
theorem bondInvConv_insert (s : BondSeries) {𝔅 : Finset Bond} {b : Bond} (hb : b ∉ 𝔅)
    (h : Finset Site → BondSeries) (S' : Finset Site) :
    bondInvConv s (insert b 𝔅) h S' =
      bondInvConv s 𝔅 h S' +
        s * MvPowerSeries.X b * bondInvConv s 𝔅 h (symmDiff S' {b.1, b.1 + unitVec b.2}) := by
  rw [bondInvConv, Finset.sum_powerset_insert hb, bondInvConv, bondInvConv, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  have hbB : b ∉ B := fun hm ↦ hb (Finset.mem_powerset.mp hB hm)
  rw [Finset.card_insert_of_notMem hbB, bondMonomial, Finset.prod_insert hbB, ← bondMonomial,
    oddSites_insert B b hbB, symmDiff_comm (oddSites B), ← symmDiff_assoc]
  ring

/-- `A_s` is additive, and linear over the series. -/
theorem bondInvConv_add_mul (s : BondSeries) (𝔅 : Finset Bond) (g g' : Finset Site → BondSeries)
    (c : BondSeries) (S' : Finset Site) :
    bondInvConv s 𝔅 (fun S ↦ g S + c * g' S) S' =
      bondInvConv s 𝔅 g S' + c * bondInvConv s 𝔅 g' S' := by
  simp only [bondInvConv, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun B _ ↦ by ring

/-- `A_s` commutes with multiplication by a series. -/
theorem bondInvConv_mul_left (s : BondSeries) (𝔅 : Finset Bond) (g : Finset Site → BondSeries)
    (c : BondSeries) (S' : Finset Site) :
    bondInvConv s 𝔅 (fun S ↦ c * g S) S' = c * bondInvConv s 𝔅 g S' := by
  simp only [bondInvConv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun B _ ↦ by ring

/-- `A_s` commutes with the translations `S ↦ S Δ D`. -/
theorem bondInvConv_symmDiff (s : BondSeries) (𝔅 : Finset Bond) (g : Finset Site → BondSeries)
    (D S' : Finset Site) :
    bondInvConv s 𝔅 (fun S ↦ g (symmDiff S D)) S' = bondInvConv s 𝔅 g (symmDiff S' D) := by
  simp only [bondInvConv]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [symmDiff_assoc, symmDiff_comm (oddSites B) D, ← symmDiff_assoc]

/-- **The convolution inverse.** `A_1 (A_{-1} h) = ∏_{b ∈ 𝔅} (1 - w_b²) · h`. -/
theorem bondInvConv_one_bondInvConv_neg_one (𝔅 : Finset Bond) (h : Finset Site → BondSeries)
    (S' : Finset Site) :
    bondInvConv 1 𝔅 (bondInvConv (-1) 𝔅 h) S' =
      (∏ b ∈ 𝔅, (1 - MvPowerSeries.X b ^ 2)) * h S' := by
  classical
  induction 𝔅 using Finset.induction_on generalizing S' with
  | empty => rw [bondInvConv_empty, bondInvConv_empty, Finset.prod_empty, one_mul]
  | insert b 𝔅 hb ih =>
    have hG : bondInvConv (-1) (insert b 𝔅) h = fun S ↦ bondInvConv (-1) 𝔅 h S +
        (-1 * MvPowerSeries.X b) *
          (fun T ↦ bondInvConv (-1) 𝔅 h (symmDiff T {b.1, b.1 + unitVec b.2})) S := by
      funext S
      rw [bondInvConv_insert _ hb]
    have hstep : ∀ T : Finset Site, bondInvConv 1 𝔅 (bondInvConv (-1) (insert b 𝔅) h) T =
        (∏ b ∈ 𝔅, (1 - MvPowerSeries.X b ^ 2)) * h T +
          (-1 * MvPowerSeries.X b) * ((∏ b ∈ 𝔅, (1 - MvPowerSeries.X b ^ 2)) *
            h (symmDiff T {b.1, b.1 + unitVec b.2})) := by
      intro T
      rw [hG, bondInvConv_add_mul, bondInvConv_symmDiff, ih, ih]
    rw [bondInvConv_insert _ hb, hstep, hstep, symmDiff_symmDiff_cancel_right,
      Finset.prod_insert hb]
    ring

/-! ### The kernel as a convolution -/

/-- The odd sites of a set of bonds of `Ω` lie in `Ω`. -/
theorem oddSites_subset_of_subset_bonds {Ω : Finset Site} {B : Finset Bond}
    (hB : B ⊆ bonds Ω) : oddSites B ⊆ Ω := fun x hx ↦
  subset_bonds_iff.mp hB x (oddSites_subset_sitesOf B hx)

/-- The even states of `Ω` are stable under `S ↦ S Δ ∂B` for the sets `B` of bonds of `Ω`. -/
theorem symmDiff_oddSites_mem_evenStates {Ω S : Finset Site} {B : Finset Bond}
    (hB : B ⊆ bonds Ω) (hS : S ∈ evenStates Ω) : symmDiff S (oddSites B) ∈ evenStates Ω := by
  rw [mem_evenStates] at hS ⊢
  refine ⟨Finset.symmDiff_subset_union.trans
    (Finset.union_subset hS.1 (oddSites_subset_of_subset_bonds hB)), ?_⟩
  have hc := card_symmDiff_add_two_mul_card_inter S (oddSites B)
  have h1 := hS.2
  have h2 := even_card_oddSites B
  rw [Nat.even_iff] at h1 h2 ⊢
  omega

/-- On the even states of `Ω`, `A_s h` only depends on the values of `h` at the even states
(for a set `𝔅` of bonds of `Ω`). -/
theorem bondInvConv_congr {Ω : Finset Site} {𝔅 : Finset Bond} (h𝔅 : 𝔅 ⊆ bonds Ω)
    (s : BondSeries) {g g' : Finset Site → BondSeries} (hg : ∀ S ∈ evenStates Ω, g S = g' S)
    {S' : Finset Site} (hS' : S' ∈ evenStates Ω) :
    bondInvConv s 𝔅 g S' = bondInvConv s 𝔅 g' S' := by
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  rw [hg _ (symmDiff_oddSites_mem_evenStates ((Finset.mem_powerset.mp hB).trans h𝔅) hS')]

/-- The kernel is the convolution `A_1`: for a set `𝔅` of bonds of `Ω` and an even state `S'`,
`Σ_S τ(S Δ S') g(S) = Σ_{B ⊆ 𝔅} (∏_{b ∈ B} w_b) g(S' Δ ∂B)`, the sum over the even states `S`
of `Ω`. -/
theorem sum_bondSource_symmDiff_mul {Ω : Finset Site} {𝔅 : Finset Bond} (h𝔅 : 𝔅 ⊆ bonds Ω)
    (g : Finset Site → BondSeries) {S' : Finset Site} (hS' : S' ∈ evenStates Ω) :
    ∑ S ∈ evenStates Ω, bondSource 𝔅 (symmDiff S S') * g S = bondInvConv 1 𝔅 g S' := by
  classical
  simp only [bondSource, bondInvConv, Finset.sum_filter, Finset.sum_mul, one_pow, one_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  have hmem := symmDiff_oddSites_mem_evenStates ((Finset.mem_powerset.mp hB).trans h𝔅) hS'
  rw [Finset.sum_eq_single_of_mem _ hmem]
  · have hc : oddSites B = symmDiff (symmDiff S' (oddSites B)) S' := by
      rw [symmDiff_comm S' (oddSites B), symmDiff_symmDiff_cancel_right]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
  · intro S _ hne
    have hc : ¬ oddSites B = symmDiff S S' := by
      intro h
      apply hne
      rw [h, symmDiff_comm S S', symmDiff_symmDiff_cancel_left]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc), zero_mul]

end Ising3D
