/- Reading edition
Characterizes membership of paired vectors in extended graph subspaces as lying in the
base subspace with second coordinate its image, and uses this toward a graph transport
statement.
-/

import P.PureShimura.P.ProductDomainsAndBlockMatrices
import P.PureShimura.A.ArithmeticActionsOnLieDomains

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.LinearGroup.SubmoduleModel
open Matrix Module PureShimura2.L PureShimura2.Datum2
variable {D D' E : Datum2} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {α : weights5 D'.n D.n ℚ} {U : RationalSubspace D.n}

theorem mem_graph_extend_iff {G : RationalSubspace E.n} (g : IsMatrixGraph e U α G) {x : Vec2 D.n firstCoordsSubmodule} {x' : Vec2 D'.n firstCoordsSubmodule} :
    prob e x x' ∈ hStab2 G ↔ x ∈ hStab2 U ∧ x' = ratMatrixToAlgebra α *ᵥ x := by
  have k : ∀ φ : firstCoordsSubmodule →ₗ[ℚ] ℚ, φ ∘ prob e x x' ∈ G ↔ φ ∘ x ∈ U ∧ φ ∘ x' = φ ∘ (ratMatrixToAlgebra α *ᵥ x) := fun φ => by
    rw [comp_baseChangePointMap, g, dual_comp_ratEmbed_mulVec]
    exact ⟨fun ⟨_, a, b⟩ => by rw [(baseChangePointMap_inj.1 b).1, (baseChangePointMap_inj.1 b).2]; exact ⟨a, rfl⟩, fun ⟨a, b⟩ => ⟨_, a, by rw [b]⟩⟩
  exact ⟨fun h => ⟨fun φ => ((k φ).1 (h φ)).1, sector_and_auxiliary_inputs fun φ => ((k φ).1 (h φ)).2⟩, fun h φ => (k φ).2 ⟨h.1 φ, by rw [h.2]⟩⟩

theorem evalGraphClosure (m0 : FrobeniusNorm) (height_bound_of_offdiag : MinimalLieDomainGaloisTransport) (hx : LinearLeafMapIntoTarget) (productCompatibility_holds : ProductCompatibility3) : PairedLeafTransport := by
  rintro D D' T T' σ U α y y' u y₁ hY v ⟨E, e, P, h, i, co⟩ r m m'
  obtain ⟨g1, g2, hGSpec⟩ := productCompatibility_holds D D' E e h
  obtain ⟨G, g⟩ := g1 U α
  obtain ⟨u', w, -⟩ := (m0 D T σ y y' u m).1
  obtain ⟨v', w', -⟩ := (m0 D' T' σ y₁ hY v m').1
  have mp := (i σ _ _ fun N => shiftedVertexProduct e (u N) (v N)).2 ⟨y, y', u, y₁, hY, v, m, m', rfl, rfl, fun _ _ => congr_refl2⟩
  obtain ⟨G', t, c, f, -, k⟩ := height_bound_of_offdiag E P σ _ _ _ G co mp (((hGSpec U α G g).2.2 y y₁).2 r)
  rw [mapsSubspace_iff_baseChange (P.wf _ _ _ _ mp).2.2.2.1, seq_block_diag_comm] at c
  have c' := (eq_of_comp_equiv_symm_eq (g' := shiftedVertexProduct e (smooth_hypersurfaces_result u') (smooth_hypersurfaces_result v')) (by rw [block_diag_mul, w.i, w'.i, block_diag_one]) c f.le).1
  obtain ⟨U', β, g'⟩ := g2 G' fun x a => by
    have := c' _ (ratEmbed_mem_baseChange_iff.2 a)
    rw [show auxWidth (prob e 0 x) = prob e (auxWidth 0) (auxWidth x) from comp_baseChangePointMap (algebraMap ℚ firstCoordsSubmodule), block_diagonal_mulVec_pair, map_zero, mulVec_zero, mem_graph_extend_iff g,
      mulVec_zero] at this
    exact ratVecEmbed_injective (by rw [← w'.nonsing_inv_mul_eq_one (auxWidth x), this.2, mulVec_zero, map_zero])
  have s : ∀ z ∈ hStab2 U, smooth_hypersurfaces_result u *ᵥ z ∈ hStab2 U' ∧ smooth_hypersurfaces_result v *ᵥ ratMatrixToAlgebra α *ᵥ z = ratMatrixToAlgebra β *ᵥ smooth_hypersurfaces_result u *ᵥ z := fun z a => by
    rw [← mem_graph_extend_iff g', ← block_diagonal_mulVec_pair]; exact c _ ((mem_graph_extend_iff g).2 ⟨a, rfl⟩)
  refine ⟨U', β, ((hGSpec U' β G' g').2.2 _ _).1 t, (mapsSubspace_iff_baseChange w.c).2 fun z a => (s z a).1,
    (hGSpec U' β G' g').1.symm.trans (f.trans (hGSpec U α G g).1), (intertwinerOn_iff_baseChange w.c w'.c).2 fun z a => (s z a).2, fun N p x a => ?_⟩
  obtain ⟨z₀, b₀, w₁, n, q₀⟩ := k (prob e x (y₁ + realMatrix α *ᵥ (x - y))) ⟨(h.2.1 _ _).2 ⟨a.1, hx D D' U α y y₁ r x a⟩, by
    rw [baseChangePointMap_sub, add_sub_cancel_left]; exact ((hGSpec U α G g).2.1 _ _).2 ⟨a.2, rfl⟩⟩
  obtain ⟨γ, l, o, q⟩ := q₀ N p
  obtain ⟨z, b, rfl⟩ := o.symm.subset b₀
  obtain ⟨x', x₁, rfl⟩ := exists_paired_vector e z
  have n' := ((m0 E P σ _ _ _ n).2.2.1 _ (inv_mem l)).1
  have q' := sameValueAt_mul2 (congr_refl2 (A := γ⁻¹.1)) q
  rw [← mul_assoc, γ.inv_mul, one_mul] at q'
  rw [← PrimeFiltrationFamily.arithmeticAction_mul_apply, inv_mul_cancel, PrimeFiltrationFamily.arithmeticAction_one_apply] at n'
  have b' := b.2
  rw [baseChangePointMap_sub, (hGSpec U' β G' g').2.1] at b'
  refine ⟨x', ⟨((h.2.1 _ _).1 b.1).1, b'.1⟩, ?_⟩
  rw [← b'.2, add_sub_cancel]
  exact product_conj_split (w := fun N => shiftedVertexProduct e (u N) (v N)) i p congr_refl2 ⟨_, n', q'⟩

end PureShimura2.LinearGroup.SubmoduleModel
