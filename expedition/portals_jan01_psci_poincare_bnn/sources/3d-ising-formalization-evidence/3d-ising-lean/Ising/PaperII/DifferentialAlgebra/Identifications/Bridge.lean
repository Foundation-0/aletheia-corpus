import Ising.PaperII.Arithmetic.TraceFormula.Definitions
import Ising.PaperII.Planar.TransferMatrices.Derivatives
import Ising.PaperII.Supplements.Sections.ClausesH
import Ising.PaperII.Arithmetic.Kernels.Graphs
import Ising.PaperII.Arithmetic.CyclotomicNorms.Fixed

set_option autoImplicit false

/-!
# Paper II: links between the challenge file and the library

Field models, the torus graph, the projector and the index of a matrix: the definitions of
`IsingGaloisPressure/Challenge.lean` and those of the library.

Statements and proofs by the auditor of 2026-12-17 who compared the challenge file with the
library theorem by theorem.
-/

open Polynomial

namespace Ising3D

/-- (C2, C5, C6, C7, C9; 03:366-409, 04:43-79) the field `K(x)` written as `FractionRing K[x]` with
the quotient-rule derivation `p2A_fracDer derivative'` is the library's `RatFunc K` with
`cubAX_abs_ratDeriv`, compatibly with any isomorphism of the coefficient fields. -/
theorem p2I_fractionRing_ratFunc {K K' : Type*} [Field K] [Field K'] (φ : K ≃+* K') :
    ∃ e : FractionRing K[X] ≃+* RatFunc K',
      (∀ p : K[X], e (algebraMap K[X] (FractionRing K[X]) p) =
        algebraMap K'[X] (RatFunc K') (p.map (φ : K →+* K'))) ∧
      ∀ x : FractionRing K[X],
        e (p2A_fracDer (Polynomial.derivative' (R := K)) x) = cubAX_abs_ratDeriv K' (e x) := by
  let e : FractionRing K[X] ≃+* RatFunc K' :=
    IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv φ)
  have he : ∀ p : K[X], e (algebraMap K[X] (FractionRing K[X]) p) =
      algebraMap K'[X] (RatFunc K') (p.map (φ : K →+* K')) := fun p ↦ by
    simp [e]
  refine ⟨e, he, fun x ↦ ?_⟩
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective K[X] x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbm : b.map (φ : K →+* K') ≠ 0 := by
    rwa [Ne, Polynomial.map_eq_zero_iff φ.injective]
  have hbm' : algebraMap K'[X] (RatFunc K') (b.map (φ : K →+* K')) ≠ 0 :=
    RatFunc.algebraMap_ne_zero hbm
  change e (p2A_fracDerFun _ _) = _
  rw [p2A_fracDerFun_div _ a b hb0, map_div₀, map_sub, map_mul, map_mul, map_pow, he, he, he, he,
    map_div₀, he, he, Derivation.leibniz_div, cubAX_abs_ratDeriv_algebraMap,
    cubAX_abs_ratDeriv_algebraMap, Polynomial.derivative'_apply, Polynomial.derivative'_apply,
    Polynomial.derivative_map, Polynomial.derivative_map, smul_eq_mul, smul_eq_mul]
  ring

/-- The coordinate form of the torus adjacency: `x` and `y` agree off `i` and `y i = x i + 1`
exactly when `y = x + e_i`. -/
theorem p2I_aux_coord {L : ℕ} (x y : InfraSite L) (i : Fin 3) :
    ((∀ j, j ≠ i → x j = y j) ∧ y i = x i + 1) ↔ y = x + infraUnit L i := by
  constructor
  · rintro ⟨h1, h2⟩
    funext j
    by_cases hj : j = i
    · subst hj
      simp [infraUnit, h2]
    · simp [infraUnit, hj, h1 j hj]
  · rintro rfl
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · simp [infraUnit, hj]
    · simp [infraUnit]

/-- The edges of a graph inside `S`, counted as edges whose two ends lie in `S`, are the library's
`p2B_edgesIn`. -/
theorem p2I_aux_edgesIn {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (S : Finset W) :
    (G.edgeFinset.filter fun e ↦ e.toFinset ⊆ S).card = p2B_edgesIn G S := by
  rw [p2B_edgesIn]
  congr 1
  ext e
  simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Finset.mem_sym2_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun a ha ↦ h2 (Sym2.mem_toFinset.2 ha), h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, fun a ha ↦ h1 a (Sym2.mem_toFinset.1 ha)⟩

/-- (C3, C4, C6, C7, C8, C10-C13; 02:32-60, 02:180) the torus graph defined by coordinates (two
coordinates agree, the third differs by `+1` in one direction) is the library's torus graph, and
for `L ≥ 3` its polynomial `Σ_S C(y^{3|S| - e(S)}) t^{|S|}` and its partition function over `σ :
Λ → ℤˣ` and the edge set are `exAH_Q L` and `exAH_Z L K h`. -/
theorem p2I_coordinate_torus (L : ℕ) :
    SimpleGraph.fromRel (fun x y : InfraSite L ↦ ∃ i : Fin 3, (∀ j, j ≠ i → x j = y j) ∧
        y i = x i + 1) = p2G_torusGraph L ∧
    ∀ [NeZero L], 3 ≤ L → ∀ (G : SimpleGraph (InfraSite L)) [DecidableRel G.Adj],
      G = SimpleGraph.fromRel (fun x y : InfraSite L ↦ ∃ i : Fin 3, (∀ j, j ≠ i → x j = y j) ∧
        y i = x i + 1) →
      (∑ S : Finset (InfraSite L), (C ((X : ℤ[X]) ^ (3 * S.card -
          (G.edgeFinset.filter fun e ↦ e.toFinset ⊆ S).card)) : (ℤ[X])[X]) *
            (X : (ℤ[X])[X]) ^ S.card) = exAH_Q L ∧
      ∀ K h : ℝ, (∑ σ : InfraSite L → ℤˣ, Real.exp (K * ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun i j ↦ ((σ i : ℤ) : ℝ) * ((σ j : ℤ) : ℝ), fun _ _ ↦ mul_comm _ _⟩ e +
            h * ∑ i, ((σ i : ℤ) : ℝ))) = exAH_Z L K h := by
  have hG : SimpleGraph.fromRel (fun x y : InfraSite L ↦ ∃ i : Fin 3,
      (∀ j, j ≠ i → x j = y j) ∧ y i = x i + 1) = p2G_torusGraph L := by
    rw [← p2W_torus_eq L, p2J_torus]
    congr 1
    funext x y
    simp only [exAH_cAdj, p2I_aux_coord]
  refine ⟨hG, fun hL G _ hGe ↦ ?_⟩
  rw [hG] at hGe
  subst hGe
  have hE : ∀ S : Finset (InfraSite L),
      ((p2G_torusGraph L).edgeFinset.filter fun e ↦ e.toFinset ⊆ S).card =
        (exAH_torusBonds L S).card := fun S ↦ by
    rw [← p2G_torus_edgesIn L hL S, ← p2I_aux_edgesIn]
    congr 2
    ext e
    simp only [SimpleGraph.mem_edgeFinset]
  refine ⟨?_, fun K h ↦ ?_⟩
  · rw [exAH_Q]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [hE, ← Polynomial.C_mul_X_pow_eq_monomial]
  · rw [p2Y_partition_spins]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← (p2Y_edge_set_hamiltonian L hL).1 σ]
    congr 3
    exact Finset.sum_congr (Finset.ext fun e ↦ by simp only [SimpleGraph.mem_edgeFinset])
      fun _ _ ↦ rfl

/-- (C1; 03:230-246) the differential projector written as the list product, over
`Finset.univ.toList`, of the commuting operators `Π_v(δ_v)` is the library's `p2A_projector`. -/
theorem p2I_projector_list (k : Type*) [Field k] {Λ : Type*} [Fintype Λ] (d : Λ → ℕ) :
    ((Finset.univ : Finset Λ).toList.map fun v ↦
      Polynomial.aeval (p2A_deltaK k v : Module.End k (p2A_L k Λ)) (p2A_Pi k (d v))).prod =
      p2A_projector k d := by
  rw [p2A_projector]
  unfold Finset.noncommProd
  have h : (Finset.univ : Finset Λ).val = ((Finset.univ : Finset Λ).toList : Multiset Λ) :=
    (Finset.coe_toList _).symm
  simp only [h, Multiset.map_coe, Multiset.noncommProd_coe]
  rfl

/-- Reindexing a Picard–Vessiot system along a bijection of the index types. -/
theorem p2I_aux_reindex {ι m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L] (δ : ι → Derivation ℤ L L)
    (A : ι → Matrix n n F) (e : m ≃ n) (h : p2PV_IsPicardVessiot F δ A) :
    p2PV_IsPicardVessiot F δ (fun i ↦ (A i).submatrix e e) := by
  refine ⟨h.stable, ?_, h.no_new_constants⟩
  obtain ⟨Y, hdet, hY, hadj⟩ := h.fund
  refine ⟨Y.submatrix e e, by rwa [Matrix.det_submatrix_equiv_self], fun i ↦ ?_, ?_⟩
  · rw [← Matrix.submatrix_map, hY i, ← Matrix.submatrix_map, Matrix.submatrix_mul_equiv]
  · rw [← hadj]
    congr 1
    ext x
    simp only [Set.mem_range, Prod.exists, Matrix.submatrix_apply]
    constructor
    · rintro ⟨a, b, rfl⟩
      exact ⟨e a, e b, rfl⟩
    · rintro ⟨a, b, rfl⟩
      exact ⟨e.symm a, e.symm b, by simp⟩

/-- (C5; 04:79-96) the Picard–Vessiot clause of `thm:fixed` with the coefficient matrix of
(eq:magnetic-pv) indexed by `Fin 1` (the library states it for the index type `Unit`). -/
theorem p2I_pv_fin_one :
    p2PV_IsPicardVessiot (p2B_xiField p2B_yc) (fun _ : Unit ↦ p2B_dxi p2B_yc)
      (fun _ : Unit ↦ (Matrix.of fun _ _ ↦ p2B_pvCoeff p2B_yc : Matrix (Fin 1) (Fin 1) _)) := by
  have h := p2I_aux_reindex (p2B_xiField p2B_yc) (fun _ : Unit ↦ p2B_dxi p2B_yc)
    (fun _ : Unit ↦ Matrix.of fun _ _ : Unit ↦ p2B_pvCoeff p2B_yc)
    (Equiv.ofUnique (Fin 1) Unit) p2B_fixed_paper.2.2.2.2.2.2.1
  exact h

end Ising3D
