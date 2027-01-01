import Ising.Shared.Criticality.BubbleDivergence.Average
import Ising.Shared.Foundations.PressureSeries
import Ising.Shared.Criticality.InfraredBounds.Definitions
import Ising.Shared.Criticality.Magnetization.MagContinuity

/-!
# Paper II, revision `fc27c1f`: new claims of the appendices (file `P2FCEven`)

Statements designed on 17 December 2026 from the appendices of revision `fc27c1f`; see the
section comment below for the source lines and the proof route.
-/

open Polynomial Filter Topology Asymptotics MeasureTheory
open scoped PowerSeries

set_option autoImplicit false

noncomputable section

namespace Ising3D

/-! ## Statements (appendix C, l.63-65)

Route: for even `L` the parity of `Σ_i (x i).val` flips along every bond (also across the seam
`L - 1 → 0`), so each bond has exactly one end in the even sublattice; double counting gives
`|J| = Σ_{x even} deg_J x`, a sum of even numbers. Moderate. -/

/-- Sublattice parity of a site of the torus of even side. -/
private def p2FC_aux_ev_par (L : ℕ) (hL : Even L) (x : InfraSite L) : ZMod 2 :=
  ∑ i, ZMod.castHom (even_iff_two_dvd.mp hL) (ZMod 2) (x i)

/-- The sublattice parity flips along every bond. -/
private theorem p2FC_aux_ev_par_step (L : ℕ) (hL : Even L) (x : InfraSite L) (i : Fin 3) :
    p2FC_aux_ev_par L hL (x + infraUnit L i) = p2FC_aux_ev_par L hL x + 1 := by
  unfold p2FC_aux_ev_par infraUnit
  simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same, map_one]
  · intro j _ hj; simp [hj]
  · simp

/-- **(C:63-65)** "We may take periodic cubes of even side. Each such subgraph has an even number
of edges, since the sum of degrees on one sublattice counts every edge once": on the torus
`(ℤ/L)³` with `L` even, every set `J` of bonds `{x, x + e_i}` in which every site has even degree
has an even number of bonds. (The paper takes `L > 4`; evenness of `L` suffices.) -/
theorem p2FC_even_torus (L : ℕ) [NeZero L] (hL : Even L) (J : Finset (InfraSite L × Fin 3))
    (hJ : ∀ x : InfraSite L, Even ((J.filter fun b ↦ b.1 = x).card +
      (J.filter fun b ↦ b.1 + infraUnit L b.2 = x).card)) :
    Even J.card := by
  classical
  set E : Finset (InfraSite L) := Finset.univ.filter fun x ↦ p2FC_aux_ev_par L hL x = 0
  have h1 : (J.filter fun b ↦ p2FC_aux_ev_par L hL b.1 = 0).card =
      ∑ x ∈ E, (J.filter fun b ↦ b.1 = x).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := E)]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.filter_filter]
      congr 1
      refine Finset.filter_congr fun b _ ↦ ?_
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      constructor
      · exact fun h ↦ h.2
      · intro h; exact ⟨h ▸ hx, h⟩
    · intro b hb
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hb
      simp [E, hb.2]
  have h2 : (J.filter fun b ↦ ¬ p2FC_aux_ev_par L hL b.1 = 0).card =
      ∑ x ∈ E, (J.filter fun b ↦ b.1 + infraUnit L b.2 = x).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun b ↦ b.1 + infraUnit L b.2) (t := E)]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.filter_filter]
      congr 1
      refine Finset.filter_congr fun b _ ↦ ?_
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      constructor
      · exact fun h ↦ h.2
      · intro h
        refine ⟨?_, h⟩
        rw [← h, p2FC_aux_ev_par_step] at hx
        intro h0; rw [h0] at hx; exact absurd hx (by decide)
    · intro b hb
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hb
      simp only [E, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        p2FC_aux_ev_par_step]
      obtain ⟨-, hb⟩ := hb
      generalize p2FC_aux_ev_par L hL b.1 = a at hb
      revert a; decide
  have key : J.card = ∑ x ∈ E, ((J.filter fun b ↦ b.1 = x).card +
      (J.filter fun b ↦ b.1 + infraUnit L b.2 = x).card) := by
    rw [Finset.sum_add_distrib, ← h1, ← h2, Finset.card_filter_add_card_filter_not]
  rw [key]
  exact Finset.even_sum _ fun x _ ↦ hJ x

end Ising3D

end
