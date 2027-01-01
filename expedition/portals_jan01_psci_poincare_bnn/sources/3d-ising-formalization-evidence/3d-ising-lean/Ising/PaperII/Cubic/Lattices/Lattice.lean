import Ising.PaperII.Cubic.Lattices.Box
import Ising.Shared.Criticality.InfraredBounds.Definitions

/-!
# The lattices `𝕃_d`, boxes, tori and lattice multiplicities: basic facts (stage AB)

`manuscript/cubic_ising_ams.tex`, tex 103-115 and 173-194.

* `cubAB_mem_latEdges`: the edges of `𝕃_d` are the pairs `{v, v + e_i}`.
* `cubAB_mem_boxEdges`: the edges of `C_ℓ` are the lattice edges with both ends in the box (the
  induced subgraph).
* `cubAB_torus_edge_injective`: for `L ≥ 3` the torus edge `{v, v + e_i}` determines `(v, i)`, so
  every torus edge has a unique direction; `cubAB_torusEdges_three`: for `d = 3` the torus edge set
  is the library's `infraEdges L`.
* `cubAB_coeff_logP_toEdge`: `λ(ν) = [x^ν] log P_G(x)` for every finite graph `G` containing the
  support of `ν`.
* `cubAB_isEven_iff`: evenness of a lattice multiplicity in bond form.
* `cubAB_finite_CEClasses`: the sum defining each coefficient of `Φ_d` is over a finite set.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset

/-- The edges of `𝕃_d` are exactly the pairs `{v, v + e_i}`. -/
theorem cubAB_mem_latEdges {d : ℕ} (e : Sym2 (Fin d → ℤ)) :
    e ∈ cubAB_latEdges d ↔ ∃ (v : Fin d → ℤ) (i : Fin d), e = s(v, v + Pi.single i 1) := by
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b.1, b.2, rfl⟩
  · rintro ⟨v, i, rfl⟩
    exact ⟨(v, i), rfl⟩

/-- The edges of the box `C_ℓ` are the lattice edges with both ends in `∏_i {0, …, ℓ_i - 1}`:
`C_ℓ` is the induced subgraph. -/
theorem cubAB_mem_boxEdges {d : ℕ} (ℓ : Fin d → ℕ) (e : Sym2 (Fin d → ℤ)) :
    e ∈ cubAB_boxEdges d ℓ ↔ e ∈ cubAB_latEdges d ∧ ∀ v ∈ e, v ∈ cubAB_box d ℓ := by
  constructor
  · intro he
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 he
    have hb' := Finset.mem_filter.1 hb
    refine ⟨⟨b, rfl⟩, fun v hv ↦ ?_⟩
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · exact (Finset.mem_product.1 hb'.1).1
    · exact hb'.2
  · rintro ⟨⟨b, rfl⟩, h⟩
    refine Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨Finset.mem_product.2
      ⟨h _ (Sym2.mem_mk_left _ _), Finset.mem_univ _⟩, h _ (Sym2.mem_mk_right _ _)⟩, rfl⟩

/-- `(k : ZMod L) ≠ 0` for `0 < k < L`. -/
theorem cubAB_zmod_ne_zero {L k : ℕ} (hk1 : 0 < k) (hk2 : k < L) :
    (k : ZMod L) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact absurd (Nat.le_of_dvd hk1 h) (by omega)

/-- **Torus edges have a direction**: for `L ≥ 3` the map `(v, i) ↦ {v, v + e_i}` on
`(ℤ/Lℤ)^d × {1, …, d}` is injective. -/
theorem cubAB_torus_edge_injective {d L : ℕ} (hL : 3 ≤ L) :
    Function.Injective fun p : (Fin d → ZMod L) × Fin d ↦ s(p.1, p.1 + Pi.single p.2 1) := by
  have h1 : (1 : ZMod L) ≠ 0 := by exact_mod_cast cubAB_zmod_ne_zero one_pos (by omega)
  have h2 : (2 : ZMod L) ≠ 0 := by exact_mod_cast cubAB_zmod_ne_zero two_pos (by omega)
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  rcases Sym2.eq_iff.1 h with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · simp only at e1 e2
    subst e1
    have h3 := congrFun (add_left_cancel e2) i
    by_cases hij : i = j
    · rw [hij]
    · simp [hij] at h3
      exact absurd h3 h1
  · simp only at e1 e2
    have h3 := congrFun (show x + Pi.single i 1 + Pi.single j 1 = x by rw [e2, e1]) i
    by_cases hij : i = j
    · subst hij
      simp only [Pi.add_apply, Pi.single_eq_same, add_assoc, add_eq_left] at h3
      exact (h2 (by rw [← one_add_one_eq_two]; exact h3)).elim
    · simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero,
        add_eq_left] at h3
      exact (h1 h3).elim

/-- For `d = 3` the torus edges are the library's `infraEdges L`. -/
theorem cubAB_torusEdges_three (L : ℕ) [NeZero L] : cubAB_torusEdges 3 L = infraEdges L := rfl

/-- `λ(ν) = [x^ν] log P_G(x)` for every finite graph `G ⊇ supp ν` (tex 182-191). -/
theorem cubAB_coeff_logP_toEdge {d : ℕ} (ν : cubAB_Bond d →₀ ℕ) {E : Finset (Sym2 (Fin d → ℤ))}
    (hE : (cubAB_toEdge ν).support ⊆ E) :
    MvPowerSeries.coeff (cubAB_toEdge ν) (cubAA_logP E) = cubAB_lam ν :=
  cubAA_coeff_logP_eq_lam hE

/-- The support of a lattice multiplicity on edges consists of lattice edges. -/
theorem cubAB_support_toEdge_subset {d : ℕ} (ν : cubAB_Bond d →₀ ℕ) :
    ((cubAB_toEdge ν).support : Set (Sym2 (Fin d → ℤ))) ⊆ cubAB_latEdges d := by
  intro e he
  rw [Finset.mem_coe, cubAB_support_toEdge] at he
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 he
  exact ⟨b, rfl⟩

/-- Evenness in bond form: `Σ_{e ∋ v} ν_e` is even at every vertex `v`. -/
theorem cubAB_isEven_iff {d : ℕ} (ν : cubAB_Bond d →₀ ℕ) :
    cubAB_IsEven ν ↔ ∀ v : Fin d → ℤ,
      Even (∑ b ∈ ν.support, if v ∈ cubAB_edge b then ν b else 0) := by
  refine forall_congr' fun v ↦ ?_
  rw [cubAB_sp_mult_deg]

/-- The classes of nonempty connected even multiplicities with `α([ν]) = α` form a finite set, so
each coefficient of `Φ_d` is a finite sum (tex 264-266). -/
theorem cubAB_finite_CEClasses (d : ℕ) (α : Fin d →₀ ℕ) :
    {c : cubAB_Orbit d | cubAB_IsCEClass c ∧ cubAB_orbitAlpha c = α}.Finite := by
  refine (cubAB_finite_classes d α.degree).subset ?_
  rintro c ⟨⟨ν, rfl, hν, hc, -⟩, hα⟩
  exact ⟨ν, rfl, hν, hc, by rw [← cubAB_degree_alpha, ← cubAB_orbitAlpha_mk, hα]⟩

end

end Ising3D
