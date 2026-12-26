/- Reading edition
Defines injective rational Lie algebra embeddings and the block diagonal algebra map on
matrices, showing it respects transposes and the symplectic form and building integral
lattice maps for product data.
-/

import P.Shimura.M.MixedShimuraInputPackages
import P.PureShimura.L.LevelStructureIntertwiningCorrespondence
import P.PureShimura.P.ProductDatumBlockConstructions
import P.PureShimura.C.CellProjectionsAndSlTwoFrames

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.T
open Matrix PureShimura2 PureShimura2.L PureShimura2.LinearGroup PureShimura2.LinearGroup.isChartPlace PureShimura2.LinearGroup.ResidueSubspaceFamily
open Siegel2 (MatrixFamily CoordinateFamily SymplecticIndex IsInfinitesimallySymplectic SubFamily siegelProof)

section
variable {E F : Datum2} {α : Matrix (Fin F.n) (Fin E.n) ℚ} {U : RationalSubspace E.n} {y : Vec2 E.n ℝ} {z : Vec2 F.n ℝ}
structure BoundedEntries2 (E F : Datum2) (α : Matrix (Fin F.n) (Fin E.n) ℚ) : Prop where
  inj : Function.Injective (realMatrix α).mulVecLin
  monoElt : ∀ a b, α *ᵥ (ad E.L ℚ a *ᵥ b) = ad F.L ℚ (α *ᵥ a) *ᵥ (α *ᵥ b)
variable (h : BoundedEntries2 E F α)
include h
theorem BoundedEntries2.mem_hom_iff_intertwines : realMatrix α *ᵥ y ∈ project2 (U.map α.mulVecLin) ↔ y ∈ project2 U := by
  rw [map_real_span_mem]
  exact ⟨fun ⟨_, a, e⟩ => h.inj e ▸ a, fun a => ⟨y, a, rfl⟩⟩
theorem BoundedEntries2.sub2 : F.Sub (U.map α.mulVecLin) ↔ E.Sub U :=
  ⟨fun s a u b v => by
    rw [← cast_mem_realSpan_iff, ← h.mem_hom_iff_intertwines, realMatrix_mulVec_cast, cast_mem_realSpan_iff, h.monoElt]
    exact s _ ⟨a, u, rfl⟩ _ ⟨b, v, rfl⟩, by
    rintro s _ ⟨a, u, rfl⟩ _ ⟨b, v, rfl⟩
    exact ⟨_, s a u b v, h.monoElt a b⟩⟩
variable (r : ∀ w, ad F.L ℝ z *ᵥ (realMatrix α *ᵥ w) = realMatrix α *ᵥ (ad E.L ℝ y *ᵥ w)) (hz : z ∈ F.X)
include r hz
theorem BoundedEntries2.left_combined_of_linear_input (o : E.TorsionMatrixCompatibility U y) : F.TorsionMatrixCompatibility (U.map α.mulVecLin) z := ⟨hz, h.sub2.2 o.2.1, by
  rintro _ ⟨a, u, rfl⟩
  rw [mulVecLin_apply, ← realMatrix_mulVec_cast, r]
  exact h.mem_hom_iff_intertwines.2 (o.2.2 a u)⟩
theorem BoundedEntries2.hFinMod : F.hFinMod (U.map α.mulVecLin) z = E.hFinMod U y := by
  have : project2 (U.map α.mulVecLin) ⊓ F.pp z = (project2 U ⊓ E.pp y).map (realMatrix α).mulVecLin := by
    rw [map_real_span_mem]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨⟨w, a, rfl⟩, b⟩
      refine ⟨w, ⟨a, -(ad E.L ℝ y *ᵥ w), h.inj ?_⟩, rfl⟩
      have := ad_sq_on_pp_eq_neg hz b
      rw [mulVecLin_apply, r, r] at this
      simp only [mulVecLin_apply, mulVec_neg, this, neg_neg]
    · rintro _ ⟨_, ⟨a, w, rfl⟩, rfl⟩
      exact ⟨⟨_, a, rfl⟩, _, r w⟩
  rw [Datum2.hFinMod, this, ← (Submodule.equivMapOfInjective _ h.inj _).finrank_eq]
  rfl
end

variable {g : ℕ}
section
variable {R : Type} [CommRing R]
variable (R g) in
def hOrderAux : (MatrixFamily g R × MatrixFamily g R) →ₐ[R] MatrixFamily (g + g) R := (reindexAlgEquiv R R (MixedShimura2.e3 g g)).toAlgHom.comp (AlgHom.ofLinearMap
  ⟨⟨fun p => fromBlocks p.1 0 0 p.2, fun p q => by simp [fromBlocks_add]⟩, fun c p => by simp [fromBlocks_smul]⟩
  fromBlocks_one fun p q => by simp [fromBlocks_multiply])
theorem blockDiag_apply (p : MatrixFamily g R × MatrixFamily g R) : hOrderAux g R p = reindex (MixedShimura2.e3 g g) (MixedShimura2.e3 g g) (fromBlocks p.1 0 0 p.2) := rfl
theorem eq_blockDiag_of_entries {A : MatrixFamily (g + g) R} {p : MatrixFamily g R × MatrixFamily g R}
    (h : ∀ u v, A (MixedShimura2.e3 g g u) (MixedShimura2.e3 g g v) = fromBlocks p.1 0 0 p.2 u v) : A = hOrderAux g R p :=
  Matrix.ext fun a b => by rw [blockDiag_apply, reindex_apply, submatrix_apply, ← h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
theorem block_sum_injective2 : Function.Injective (hOrderAux g R) := fun _ _ h =>
  have := fromBlocks_inj.1 ((reindex _ _).injective h)
  Prod.ext this.1 this.2.2.2
theorem map_block_sum {S : Type} [CommRing S] (f : R → S) (h : f 0 = 0) (A B : MatrixFamily g R) :
    (hOrderAux g R (A, B)).map f = hOrderAux g S (A.map f, B.map f) := by
  simp only [blockDiag_apply, reindex_apply, ← submatrix_map, fromBlocks_map, Matrix.map_zero f h]
theorem blockDiag_transpose2 (A B : MatrixFamily g R) : (hOrderAux g R (A, B))ᵀ = hOrderAux g R (Aᵀ, Bᵀ) := by
  simp only [blockDiag_apply, transpose_reindex, fromBlocks_transpose, transpose_zero]
theorem symplecticJ_eq_blockDiag : J (Fin (g + g)) R = hOrderAux g R (J (Fin g) R, J (Fin g) R) := eq_blockDiag_of_entries fun u v => by
  rcases u with ((a | a) | (a | a)) <;> rcases v with ((b | b) | (b | b)) <;>
    simp [MixedShimura2.e3, Matrix.J, one_apply, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]
theorem infSymplectic_blockDiag {A B : MatrixFamily g R} (a : IsInfinitesimallySymplectic A) (b : IsInfinitesimallySymplectic B) : IsInfinitesimallySymplectic (hOrderAux g R (A, B)) := by
  rw [IsInfinitesimallySymplectic, symplecticJ_eq_blockDiag, blockDiag_transpose2, ← map_mul, ← map_mul, ← map_add, ← map_zero (hOrderAux g R)]
  exact congrArg _ (Prod.ext a b)
theorem taggedRows_append {n n' m : ℕ} (e : Fin n ⊕ Fin n' ≃ Fin m) (c : Fin n → MatrixFamily g ℤ) (c' : Fin n' → MatrixFamily g ℤ) (x : Vec2 n R) (x' : Vec2 n' R) :
    taggedConsistencyRows R (hJT e c c') (hJT e x x') = taggedConsistencyRows R c x + taggedConsistencyRows R c' x' := by
  simp only [latticeMap_apply, ← e.sum_comp, concat_apply_equiv, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
end
theorem glCast_append_mulVec {n n' m : ℕ} (e : Fin n ⊕ Fin n' ≃ Fin m) (γ : IntGL n) (δ : IntGL n') (x : Vec2 n ℚ) (x' : Vec2 n' ℚ) :
    castMap2 (pair2 e γ δ) *ᵥ hJT e x x' = hJT e (castMap2 γ *ᵥ x) (castMap2 δ *ᵥ x') := by rw [castMap2, pair_map_intCast, block_diag_mulVec_concat]; rfl

variable {B B' : MixedDatum g} {B₂ : MixedDatum (g + g)} {E₂ : Datum2} (e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n)
  (e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n) (b : Fin B.IsDirectSumDecomposition.n → MatrixFamily g ℤ) (b' : Fin B'.IsDirectSumDecomposition.n → MatrixFamily g ℤ) (b₂ : Fin B₂.IsDirectSumDecomposition.n → MatrixFamily (g + g) ℤ)
structure RationalPeriodMap (Λ : Matrix (Fin B₂.E.n) (Fin E₂.n) ℤ) : Prop where
  (p : IsProductDatum e) (p₂ : IsProductDatum e₂) (m : termModel B.IsDirectSumDecomposition b B.π) (m' : termModel B'.IsDirectSumDecomposition b' B'.π) (m₂ : termModel B₂.IsDirectSumDecomposition b₂ B₂.π)
  ex : ∀ (R : Type) [CommRing R] a d a' d', ∃ s, Λ.map (Int.cast : ℤ → R) *ᵥ hJT e₂ (hJT B.e a d) (hJT B'.e a' d') =
    hJT B₂.e s (hJT e d d') ∧ taggedConsistencyRows R b₂ s = hOrderAux g R (taggedConsistencyRows R b a, taggedConsistencyRows R b' a')
variable {e e₂ b b' b₂}
theorem exists_product_lattice_map (p : IsProductDatum e) (p₂ : IsProductDatum e₂) (m : termModel B.IsDirectSumDecomposition b B.π) (m' : termModel B'.IsDirectSumDecomposition b' B'.π) (m₂ : termModel B₂.IsDirectSumDecomposition b₂ B₂.π) :
    ∃ Λ, RationalPeriodMap e e₂ b b' b₂ Λ := by
  have z : ∀ n, IsInfinitesimallySymplectic (0 : MatrixFamily n ℤ) := fun n => (symplecticLieAlgebra n ℤ).zero_mem
  choose u hu using fun i => m₂.hSurj13 (hJT e₂ (hJT B.e (fun i => hOrderAux g ℤ (b i, 0)) 0) (hJT B'.e (fun i => hOrderAux g ℤ (0, b' i)) 0) i) (by
    obtain ⟨i | i, rfl⟩ := e₂.surjective i
    · obtain ⟨i | i, rfl⟩ := B.e.surjective i <;> rw [concat_apply_equiv, Sum.elim_inl, concat_apply_equiv]
      exacts [infSymplectic_blockDiag (m.sp i) (z _), z _]
    · obtain ⟨i | i, rfl⟩ := B'.e.surjective i <;> rw [concat_apply_equiv, Sum.elim_inr, concat_apply_equiv]
      exacts [infSymplectic_blockDiag (z _) (m'.sp i), z _])
  refine ⟨Matrix.of (hJT B₂.e (fun i k => u k i) (hJT e (fun i => Pi.single (e₂ (.inl (B.e (.inr i)))) 1)
    fun i => Pi.single (e₂ (.inr (B'.e (.inr i)))) 1)), p, p₂, m, m', m₂, fun R _ a d a' d' => ?_⟩
  generalize hw : hJT e₂ (hJT B.e a d) (hJT B'.e a' d') = w
  refine ⟨∑ k, w k • (Int.castRingHom R ∘ u k), (map_concat_comp _ _ fun v : Vec2 E₂.n ℤ => (fun j => (v j : R)) ⬝ᵥ w).trans
    ((concat_inj_iff _ _ _ _).2 ⟨funext fun i => by simp [dotProduct, mul_comm], (map_concat_comp _ _ fun v : Vec2 E₂.n ℤ => (fun j => (v j : R)) ⬝ᵥ w).trans
      ((concat_inj_iff _ _ _ _).2 ⟨funext fun i => ?_, funext fun i => ?_⟩)⟩), ?_⟩
  · simp [dotProduct, Pi.single_apply, ← hw, concat_apply_equiv]
  · simp [dotProduct, Pi.single_apply, ← hw, concat_apply_equiv]
  · simp only [map_sum, map_smul, ← basisCombination_map, hu]
    refine (latticeMap_apply w).symm.trans ?_
    rw [← hw, taggedRows_append, taggedRows_append, taggedRows_append]
    simp only [latticeMap_apply, map_block_sum (Int.cast : ℤ → R) Int.cast_zero, Pi.zero_apply, Matrix.map_zero (Int.cast : ℤ → R) Int.cast_zero, smul_zero, Finset.sum_const_zero,
      add_zero, ← map_smul, ← map_sum, ← map_add]
    exact congrArg _ (Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum]))
theorem jet_block_map_eq_top {R : Type} (w : Vec2 E₂.n R) : ∃ a d a' d', w = hJT e₂ (hJT B.e a d) (hJT B'.e a' d') := by
  obtain ⟨u, v, rfl⟩ := exists_concat_eq e₂ w
  obtain ⟨a, d, rfl⟩ := exists_concat_eq B.e u
  obtain ⟨a', d', rfl⟩ := exists_concat_eq B'.e v
  exact ⟨a, d, a', d', rfl⟩
variable {Λ : Matrix (Fin B₂.E.n) (Fin E₂.n) ℤ}
theorem ratCast_intMatrix_eq {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) : realMatrix (A.map (Int.cast : ℤ → ℚ)) = A.map (Int.cast : ℤ → ℝ) :=
  Matrix.ext fun _ _ => Rat.cast_intCast _
variable (h : RationalPeriodMap e e₂ b b' b₂ Λ)
include h
section
variable {R : Type} [Field R] [CharZero R]
theorem RationalPeriodMap.iff {a d a' d' s t} : Λ.map (Int.cast : ℤ → R) *ᵥ hJT e₂ (hJT B.e a d) (hJT B'.e a' d') = hJT B₂.e s t ↔
    taggedConsistencyRows R b₂ s = hOrderAux g R (taggedConsistencyRows R b a, taggedConsistencyRows R b' a') ∧ t = hJT e d d' := by
  obtain ⟨s', u, v⟩ := h.ex R a d a' d'
  rw [u, ← v, concat_inj_iff, h.m₂.basisCombination_injective.eq_iff, eq_comm, eq_comm (a := t)]
theorem RationalPeriodMap.inj : Function.Injective (Λ.map (Int.cast : ℤ → R)).mulVecLin := (injective_iff_map_eq_zero _).2 fun w z => by
  obtain ⟨a, d, a', d', rfl⟩ := jet_block_map_eq_top (e₂ := e₂) w
  obtain ⟨u, v⟩ := h.iff.1 (z.trans concat_zero.symm)
  have u := block_sum_injective2 ((map_zero (hOrderAux g R)).trans ((map_zero _).symm.trans u))
  obtain ⟨rfl, rfl⟩ := (concat_inj_iff _ _ _ _).1 (concat_zero.trans v)
  rw [← h.m.basisCombination_injective ((map_zero _).trans (congrArg Prod.fst u)), ← h.m'.basisCombination_injective ((map_zero _).trans (congrArg Prod.snd u)), concat_zero, concat_zero,
    concat_zero]
theorem RationalPeriodMap.monoElt (v w : Vec2 E₂.n R) : Λ.map (Int.cast : ℤ → R) *ᵥ (ad E₂.L R v *ᵥ w) =
    ad B₂.E.L R (Λ.map Int.cast *ᵥ v) *ᵥ (Λ.map Int.cast *ᵥ w) := by
  obtain ⟨a, d, a', d', rfl⟩ := jet_block_map_eq_top (e₂ := e₂) v
  obtain ⟨c, f, c', f', rfl⟩ := jet_block_map_eq_top (e₂ := e₂) w
  obtain ⟨s, u, v⟩ := h.ex R a d a' d'
  obtain ⟨t, u', v'⟩ := h.ex R c f c' f'
  rw [u, u', ad_concat_mulVec h.p₂, ad_concat_mulVec B.levelPowerOperator_prod, ad_concat_mulVec B'.levelPowerOperator_prod, ad_concat_mulVec B₂.levelPowerOperator_prod, h.iff, h.m₂.monoElt, h.m.monoElt, h.m'.monoElt, v, v', ← map_mul, ← map_mul,
    ← map_sub]
  exact ⟨rfl, ad_concat_mulVec h.p ..⟩
end
theorem RationalPeriodMap.hIdentity5 : BoundedEntries2 E₂ B₂.E (Λ.map Int.cast) := ⟨by rw [ratCast_intMatrix_eq]; exact h.inj, h.monoElt⟩
theorem RationalPeriodMap.isAut_unipotent_real (l1 : Siegel2.coefficientNorm2) (routing_lower_bound : Siegel2.GramDeterminantBounds) (lv : F.CanonicalHeights2) {γ} (m : γ ∈ E₂.level2 3) : ∃ η, PureShimura2.IsAut2 B₂.E.L B₂.E.y₀ η ∧
    ∀ w, castMap2 η *ᵥ (Λ.map Int.cast *ᵥ w) = Λ.map Int.cast *ᵥ (castMap2 γ *ᵥ w) := by
  obtain ⟨_, u, _, u', rfl⟩ := (mem_congruence_product_iff h.p₂ lv dvd_rfl γ).1 m
  obtain ⟨α, v, δ, t, rfl⟩ := (mem_congruence_product_iff B.levelPowerOperator_prod lv dvd_rfl _).1 u
  obtain ⟨α', v', δ', t', rfl⟩ := (mem_congruence_product_iff B'.levelPowerOperator_prod lv dvd_rfl _).1 u'
  obtain ⟨β, q⟩ := h.m.exists_symplectic_of_aut routing_lower_bound l1 (((lv _ 3).1 _).1 v).1
  obtain ⟨β', q'⟩ := h.m'.exists_symplectic_of_aut routing_lower_bound l1 (((lv _ 3).1 _).1 v').1
  let β₂ : SubFamily (g + g) := ⟨hOrderAux g ℤ (β.1, β'.1), by
    rw [SymplecticGroup.mem_iff, symplecticJ_eq_blockDiag, blockDiag_transpose2, ← map_mul, ← map_mul]
    exact congrArg _ (Prod.ext β.2 β'.2)⟩
  obtain ⟨α₂, s, q₂⟩ := h.m₂.exists_aut_of_symplectic routing_lower_bound β₂
  refine ⟨pair2 B₂.e α₂ (pair2 e δ δ'), (isAut_pair_iff B₂.levelPowerOperator_prod _ _).2 ⟨s, (isAut_pair_iff h.p _ _).2
    ⟨(((lv _ 3).1 _).1 t).1, (((lv _ 3).1 _).1 t').1⟩⟩, fun w => ?_⟩
  obtain ⟨a, d, a', d', rfl⟩ := jet_block_map_eq_top (e₂ := e₂) w
  obtain ⟨c, k, k'⟩ := h.ex ℚ a d a' d'
  have i : β₂.1.map (Int.castRingHom ℚ) * β₂⁻¹.1.map (Int.castRingHom ℚ) = 1 := by
    rw [← Matrix.map_mul, Siegel2.CongruenceAndGaloisLifting.symplectic_val_mul_inv]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  simp only [k, glCast_append_mulVec]
  refine (h.iff.2 ⟨evaluation_eq_and_mem_of_height_bounds i ((q₂.map (Int.castRingHom ℚ) c).symm.trans ?_), rfl⟩).symm
  rw [k', show β₂.1.map (Int.castRingHom ℚ) = _ from map_block_sum _ (map_zero _) _ _, ← map_mul, ← map_mul]
  exact congrArg _ (Prod.ext (q.map (Int.castRingHom ℚ) a) (q'.map (Int.castRingHom ℚ) a'))
end MixedShimura3.T
