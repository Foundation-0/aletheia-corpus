import Ising.Shared.Lattice.CurrentResponse.Definitions

/-!
# Random-current responses: automorphisms and the symmetry of the cube

Finite spin-side symmetry statements for the claim P2-CUBE-PAIRING-v1 of the upstream package.

* `curResp_corr_map`: correlations are invariant under automorphisms of the weighted graph.
* `curResp_cubeEdges_valid`: the cube bonds are non-diagonal.
* `curResp_cube_corr_pair`: all six pairs of alternating terminals of the cube `{0,1}³` have the
  same correlation at constant coupling; the cube automorphisms (signed coordinate permutations,
  vertices numbered `4x + 2y + z`) are given by explicit tables.

The helpers carry the prefix `curResp_cubeSym_`.
-/

open Filter Topology

namespace Ising3D

noncomputable section

variable {V : Type*} [DecidableEq V]

/-- Relabelling a configuration by a bijection `φ`: `σ_{φ(S)}(φ x) = σ_S(x)`. -/
theorem curResp_cubeSym_spin_map (φ : V ≃ V) (S : Finset V) (x : V) :
    spin (S.map φ.toEmbedding) (φ x) = spin S x := by
  simp [spin]

/-- Relabelling a configuration by a bijection `φ`: `σ_{φ(S)}(φ e) = σ_S(e)` on bonds. -/
theorem curResp_cubeSym_pairSpin_map (φ : V ≃ V) (S : Finset V) (e : Sym2 V) :
    pairSpin (S.map φ.toEmbedding) (Sym2.map φ e) = pairSpin S e := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Sym2.map_mk, pairSpin, Sym2.lift_mk, curResp_cubeSym_spin_map]

/-- Correlations are invariant under automorphisms of the weighted graph: relabel the
configurations by `S ↦ φ(S)` and the bonds by `e ↦ φ(e)`. -/
theorem curResp_corr_map (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (φ : V ≃ V)
    (hVs : Vs.map φ.toEmbedding = Vs) (hEφ : E.image (Sym2.map φ) = E)
    (hJφ : ∀ e ∈ E, J (Sym2.map φ e) = J e) (A : Finset V) :
    curResp_corr Vs E J (A.map φ.toEmbedding) = curResp_corr Vs E J A := by
  have hw : ∀ S : Finset V, ∑ e ∈ E, J e * pairSpin (S.map φ.toEmbedding) e =
      ∑ e ∈ E, J e * pairSpin S e := by
    intro S
    calc ∑ e ∈ E, J e * pairSpin (S.map φ.toEmbedding) e
        = ∑ e ∈ E.image (Sym2.map φ), J e * pairSpin (S.map φ.toEmbedding) e := by rw [hEφ]
      _ = ∑ e ∈ E, J (Sym2.map φ e) * pairSpin (S.map φ.toEmbedding) (Sym2.map φ e) :=
          Finset.sum_image fun x _ y _ h ↦ Sym2.map.injective φ.injective h
      _ = ∑ e ∈ E, J e * pairSpin S e :=
          Finset.sum_congr rfl fun e he ↦ by rw [hJφ e he, curResp_cubeSym_pairSpin_map]
  have hVs' : Vs.map φ.symm.toEmbedding = Vs := by
    conv_lhs => rw [← hVs]
    rw [Finset.map_map]
    simp
  unfold curResp_corr graphGibbs
  congr 1
  symm
  refine Finset.sum_nbij' (fun S ↦ S.map φ.toEmbedding) (fun S ↦ S.map φ.symm.toEmbedding)
    ?_ ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powerset] at hS ⊢
    rw [← hVs]
    exact Finset.map_subset_map.2 hS
  · intro S hS
    rw [Finset.mem_powerset] at hS ⊢
    rw [← hVs']
    exact Finset.map_subset_map.2 hS
  · intro S _
    simp [Finset.map_map]
  · intro S _
    simp [Finset.map_map]
  · intro S _
    beta_reduce
    rw [hw, Finset.prod_map]
    congr 1
    exact Finset.prod_congr rfl fun x _ ↦ (curResp_cubeSym_spin_map φ S x).symm

/-- The cube bonds are non-diagonal (ends trivially in `univ`). -/
theorem curResp_cubeEdges_valid :
    ∀ e ∈ curResp_cubeEdges, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ (Finset.univ : Finset (Fin 8)) := by
  have h : ∀ e ∈ curResp_cubeEdges, ¬ e.IsDiag := by decide
  exact fun e he ↦ ⟨h e he, fun v _ ↦ Finset.mem_univ v⟩

/-- For every pair of distinct alternating terminals of the cube there is a cube automorphism
carrying the pair `{(0,0,0), (1,1,0)}` to it; the automorphisms are signed coordinate
permutations, given by their tables on the vertices `4x + 2y + z`. -/
theorem curResp_cubeSym_exists (i j : Fin 4) (hij : i ≠ j) :
    ∃ φ : Fin 8 ≃ Fin 8, curResp_cubeEdges.image (Sym2.map φ) = curResp_cubeEdges ∧
      ({curResp_cubeTerm 0, curResp_cubeTerm 1} : Finset (Fin 8)).map φ.toEmbedding =
        {curResp_cubeTerm i, curResp_cubeTerm j} := by
  have key : ∀ f g : Fin 8 → Fin 8, (∀ x, g (f x) = x) → (∀ x, f (g x) = x) →
      curResp_cubeEdges.image (Sym2.map f) = curResp_cubeEdges →
      ({curResp_cubeTerm 0, curResp_cubeTerm 1} : Finset (Fin 8)).image f =
        {curResp_cubeTerm i, curResp_cubeTerm j} →
      ∃ φ : Fin 8 ≃ Fin 8, curResp_cubeEdges.image (Sym2.map φ) = curResp_cubeEdges ∧
        ({curResp_cubeTerm 0, curResp_cubeTerm 1} : Finset (Fin 8)).map φ.toEmbedding =
          {curResp_cubeTerm i, curResp_cubeTerm j} := by
    intro f g hl hr he hm
    refine ⟨⟨f, g, hl, hr⟩, he, ?_⟩
    rw [Finset.map_eq_image]
    exact hm
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact key ![0, 1, 2, 3, 4, 5, 6, 7] ![0, 1, 2, 3, 4, 5, 6, 7] (by decide) (by decide)
      (by decide) (by decide)
  · exact key ![0, 2, 1, 3, 4, 6, 5, 7] ![0, 2, 1, 3, 4, 6, 5, 7] (by decide) (by decide)
      (by decide) (by decide)
  · exact key ![0, 4, 1, 5, 2, 6, 3, 7] ![0, 2, 4, 6, 1, 3, 5, 7] (by decide) (by decide)
      (by decide) (by decide)
  · exact key ![0, 1, 2, 3, 4, 5, 6, 7] ![0, 1, 2, 3, 4, 5, 6, 7] (by decide) (by decide)
      (by decide) (by decide)
  · exact absurd rfl hij
  · exact key ![5, 1, 4, 0, 7, 3, 6, 2] ![3, 1, 7, 5, 2, 0, 6, 4] (by decide) (by decide)
      (by decide) (by decide)
  · exact key ![3, 1, 2, 0, 7, 5, 6, 4] ![3, 1, 2, 0, 7, 5, 6, 4] (by decide) (by decide)
      (by decide) (by decide)
  · exact key ![0, 2, 1, 3, 4, 6, 5, 7] ![0, 2, 1, 3, 4, 6, 5, 7] (by decide) (by decide)
      (by decide) (by decide)
  · exact key ![5, 1, 4, 0, 7, 3, 6, 2] ![3, 1, 7, 5, 2, 0, 6, 4] (by decide) (by decide)
      (by decide) (by decide)
  · exact absurd rfl hij
  · exact key ![3, 2, 1, 0, 7, 6, 5, 4] ![3, 2, 1, 0, 7, 6, 5, 4] (by decide) (by decide)
      (by decide) (by decide)
  · exact key ![0, 4, 1, 5, 2, 6, 3, 7] ![0, 2, 4, 6, 1, 3, 5, 7] (by decide) (by decide)
      (by decide) (by decide)
  · exact key ![3, 1, 2, 0, 7, 5, 6, 4] ![3, 1, 2, 0, 7, 5, 6, 4] (by decide) (by decide)
      (by decide) (by decide)
  · exact key ![3, 2, 1, 0, 7, 6, 5, 4] ![3, 2, 1, 0, 7, 6, 5, 4] (by decide) (by decide)
      (by decide) (by decide)
  · exact absurd rfl hij

/-- All six pairs of alternating terminals of the cube have the same correlation. -/
theorem curResp_cube_corr_pair (J : Sym2 (Fin 8) → ℝ) (hJ : ∀ e, J e = J s(0, 1)) (i j : Fin 4)
    (hij : i ≠ j) :
    curResp_corr Finset.univ curResp_cubeEdges J {curResp_cubeTerm i, curResp_cubeTerm j} =
      curResp_corr Finset.univ curResp_cubeEdges J {curResp_cubeTerm 0, curResp_cubeTerm 1} := by
  obtain ⟨φ, hE, hA⟩ := curResp_cubeSym_exists i j hij
  rw [← hA]
  exact curResp_corr_map _ _ J φ (Finset.map_univ_equiv φ) hE
    (fun e _ ↦ by rw [hJ, hJ e]) _

end

end Ising3D
