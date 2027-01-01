import Ising.PaperII.Cubic.BoundaryRecursion.Graph
import Ising.PaperII.Cubic.BoundaryRecursion.Cut

/-!
# The boundary-source recursion (stage AD)

`manuscript/cubic_ising_ams.tex`, Theorem 3.3 (`bulk:boundary-recursion`, tex 552-593):

* `cubAD_rename_N_subcube`: the source polynomial of a translated cube is `N_L` of the
  translated source set (directional weights are translation invariant);
* `cubAD_boundary_recursion`: `N_{2L}(S) = Σ_{F ⊆ J_L} t^F ∏_ε N_L(S_ε(F, S))` for
  `S ⊆ B_{2L}`;
* `cubAD_boundary_initial`: `N_1(∅) = 1`, `N_1({0}) = 0`;
* `cubAD_boundary_determines`: these identities determine every boundary-source polynomial at
  every dyadic side length.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset

/-- The directional source polynomial of a translated cube `C_{L,k} = Lk + C_L` with source set
`T` is `N_L(T - Lk)`. -/
theorem cubAD_rename_N_subcube (L : ℕ) {q : ℕ} (k : Fin 3 → Fin q) (T : Finset Site) :
    MvPolynomial.rename cubAA_dir (cubAA_N (latticeEdges (cubAD_subcube L k)) T) =
      cubAD_N L (T.image (· - cubAD_shift L k)) := by
  set a := cubAD_shift L k
  have hT : (T.image (· - a)).image (· + a) = T := by
    rw [Finset.image_image]
    ext x
    simp
  have hf : Set.InjOn (· + a)
      ↑(cubAA_verts (latticeEdges (cubAD_cube L)) ∪ T.image (· - a)) :=
    (add_left_injective a).injOn
  have h := cubAD_N_image (· + a) hf
  rw [hT, ← cubAD_latticeEdges_image_add] at h
  rw [cubAD_subcube, h, MvPolynomial.rename_rename, cubAD_N,
    show (cubAA_dir ∘ Sym2.map fun x ↦ x + a) = cubAA_dir from funext (cubAD_dir_map_add a)]

/-- The boundary-source recursion (Theorem 3.3, eq. `bulk:boundary-recursion-eq`,
tex 552-559): for `L ≥ 1` and `S ⊆ B_{2L}`,
`N_{2L}(S) = Σ_{F ⊆ J_L} t^F ∏_{ε ∈ {0,1}³} N_L(S_ε(F, S))`. -/
theorem cubAD_boundary_recursion (L : ℕ) (hL : 1 ≤ L) (S : Finset Site)
    (hS : S ⊆ cubAD_bdryCube (2 * L)) :
    cubAD_N (2 * L) S = ∑ F ∈ (cubAD_cut L).powerset,
      cubAD_tPow F * ∏ ε : Fin 3 → Fin 2, cubAD_N L (cubAD_childSource L ε F S) := by
  have _hL := hL
  obtain ⟨hE, hdisj⟩ := cubAD_latticeEdges_double L
  rw [cubAD_N, hE, cubAD_N_union_split hdisj, map_sum]
  refine Finset.sum_congr rfl fun F hF ↦ ?_
  have hFE : F ⊆ latticeEdges (cubAD_cube (2 * L)) :=
    (Finset.mem_powerset.1 hF).trans (Finset.filter_subset _ _)
  rw [map_mul, map_prod]
  congr 1
  · simp only [MvPolynomial.rename_X, cubAD_tPow]
  · have hsub : symmDiff S (cubAA_bdry F) ⊆
        Finset.univ.biUnion fun ε : Fin 3 → Fin 2 ↦ cubAD_subcube L ε := by
      rw [cubAD_biUnion_subcube]
      refine Finset.symmDiff_subset_union.trans (Finset.union_subset ?_ ?_)
      · exact hS.trans (cubAD_bdryCube_subset _)
      · exact (cubAA_bdry_subset_verts F).trans ((cubAA_verts_mono hFE).trans
          (cubAD_verts_latticeEdges_subset _))
    have hW : ((Finset.univ : Finset (Fin 3 → Fin 2)) : Set (Fin 3 → Fin 2)).PairwiseDisjoint
        fun ε ↦ cubAD_subcube L ε :=
      fun ε _ ε' _ h ↦ cubAD_subcube_disjoint h
    rw [cubAD_tileEdges, cubAD_N_biUnion_sep _ _ _ hW
      (fun ε _ ↦ cubAD_verts_latticeEdges_subset _) hsub, map_prod]
    refine Finset.prod_congr rfl fun ε _ ↦ ?_
    rw [cubAD_rename_N_subcube, cubAD_childSource, inf_symmDiff_distrib_right]

/-- The initial values (eq. `bulk:boundary-initial`, tex 560-563): `N_1(∅) = 1`,
`N_1({0}) = 0`. -/
theorem cubAD_boundary_initial : cubAD_N 1 ∅ = 1 ∧ cubAD_N 1 {0} = 0 := by
  simp only [cubAD_N, cubAD_latticeEdges_cube_one, cubAA_N, Finset.powerset_empty,
    Finset.filter_singleton, cubAA_bdry_empty]
  have h0 : (∅ : Finset Site) ≠ {0} := (Finset.singleton_nonempty 0).ne_empty.symm
  simp [h0]

/-- The recursion and the initial values determine all boundary-source polynomials at every
dyadic side length (tex 564-565, 590-592): any array `M` satisfying them agrees with
`N_{2^k}(S)` for every `k` and every `S ⊆ B_{2^k}`. -/
theorem cubAD_boundary_determines (M : ℕ → Finset Site → MvPolynomial (Fin 3) ℤ)
    (h0 : M 1 ∅ = 1) (h1 : M 1 {0} = 0)
    (hrec : ∀ k : ℕ, ∀ S ⊆ cubAD_bdryCube (2 * 2 ^ k), M (2 * 2 ^ k) S =
      ∑ F ∈ (cubAD_cut (2 ^ k)).powerset,
        cubAD_tPow F * ∏ ε : Fin 3 → Fin 2, M (2 ^ k) (cubAD_childSource (2 ^ k) ε F S)) :
    ∀ k : ℕ, ∀ S ⊆ cubAD_bdryCube (2 ^ k), M (2 ^ k) S = cubAD_N (2 ^ k) S := by
  intro k
  induction k with
  | zero =>
    intro S hS
    rw [pow_zero, cubAD_bdryCube_one, Finset.subset_singleton_iff] at hS
    rw [pow_zero]
    rcases hS with rfl | rfl
    · rw [h0, cubAD_boundary_initial.1]
    · rw [h1, cubAD_boundary_initial.2]
  | succ k ih =>
    intro S hS
    have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have e : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    rw [e] at hS ⊢
    rw [hrec k S hS, cubAD_boundary_recursion _ hk S hS]
    refine Finset.sum_congr rfl fun F hF ↦ congrArg (cubAD_tPow F * ·) ?_
    exact Finset.prod_congr rfl fun ε _ ↦
      ih _ (cubAD_childSource_subset hk ε (Finset.mem_powerset.1 hF) hS)

end

end Ising3D
