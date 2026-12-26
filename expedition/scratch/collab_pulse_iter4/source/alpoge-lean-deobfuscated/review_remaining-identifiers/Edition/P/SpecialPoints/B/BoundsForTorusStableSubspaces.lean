/- Reading edition
Combines bounds for rescaled common eigenvectors and rational spans to control the size
and number of subspaces satisfying the torus stability conditions.
-/

import P.SpecialPoints.A.AlgebraicHeightBoundsForLieOperations
import P.SpecialPoints.N.NumberFieldIntegralityStatements
import P.PureShimura.T.TorusEigenbasesAndDiagonalTorsion

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimuraBounds2.LatticeExpressionJoinBound.AdjointSeparation
open PureShimura2 Matrix PureShimura2.LT PureShimura2.LT.A PureShimura2.L Complex Submodule PureShimura2.normProduct.RealRootApproximation PureShimura2.Lattice3.TorusWeightDecomposition
variable {F G : Sc} {R : ℕ} {D : Datum2} {c : Vec2 D.n ℝ} {𝔱 U : RationalSubspace D.n}

theorem centralizer_eq_of_self_centralizing (a : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0) : D.lieCenter 𝔱 = 𝔱 := Submodule.ext fun x => by
  rw [a x, Datum2.lieCenter]
  simp only [mem_iInf, LinearMap.mem_ker, mulVecLin_apply]
  exact forall₂_congr fun b _ => by rw [ad_mul_vec_antisymm, neg_eq_zero]

theorem cast_zero2 : ratVecToComplex (0 : Vec2 D.n ℚ) = 0 := funext fun _ => Rat.cast_zero
theorem auxWidth (x y : Vec2 D.n ℚ) : ratVecToComplex (x + y) = ratVecToComplex x + ratVecToComplex y := funext fun _ => Rat.cast_add _ _
theorem cast_smul (t : ℚ) (x : Vec2 D.n ℚ) : ratVecToComplex (t • x) = (t : ℂ) • ratVecToComplex x := funext fun _ => Rat.cast_mul _ _
theorem complex_span_le_bounded_span (h : hasBoundedSpanningSet R U) : degreeBlock U ≤ span ℂ {x ∈ degreeBlock U | IsIrreducibleClosed R x} := degreeBlock_le_iff2.2 fun u m => by
  replace m := h m
  induction m using span_induction with
  | mem x p => exact subset_span ⟨cast_mem_complexSpan_iff.2 p.1, fun i => height_bound_map (Rat.castHom ℂ) (p.2 i)⟩
  | zero => rw [cast_zero2]; exact zero_mem _
  | add x y _ _ p q => rw [auxWidth]; exact add_mem p q
  | smul t x _ p => rw [cast_smul]; exact smul_mem _ _ p

theorem degreeBlock_mono {V : RationalSubspace D.n} (h : U ≤ V) : degreeBlock U ≤ degreeBlock V := degreeBlock_le_iff2.2 fun _ m => cast_mem_complexSpan_iff.2 (h m)

theorem joinedRays (r : EigenvectorHeightBound F) (sl : BoxRow R D.L) (b : normProduct.IsAdaptedSelfCentralizingSubspace D c 𝔱) (hSignSq : hasBoundedSpanningSet R 𝔱) {x : Vec2 D.n ℂ} (n : x ∉ degreeBlock 𝔱)
    (e : ∀ h ∈ degreeBlock 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ x = l • x) : ∃ s : ℂ, s ≠ 0 ∧ IsIrreducibleClosed (F R) (s • x) := by
  choose! l hl using e
  exact (r D R 𝔱 c (fun t => l (ratVecToComplex t)) x ⊤ sl b.1 (centralizer_eq_of_self_centralizing b.2.1) hSignSq n fun t m =>
    ⟨hl _ (cast_mem_complexSpan_iff.2 m), IntermediateField.mem_top⟩).2.imp fun s p => ⟨p.1, p.2.1⟩

theorem bounded_and_finite_subspaces (g : DominatesIterates F G) (r : EigenvectorHeightBound F) (hSignSq : tripleNormLimit F) (b : boundedPointAndTorus R D c 𝔱) :
    (∀ U, normProduct.isAdaptedTripleBlock c 𝔱 U → hasBoundedSpanningSet (G R) U) ∧ {U | normProduct.isAdaptedTripleBlock c 𝔱 U}.encard ≤ G R := by
  classical
  obtain ⟨sd, b, st, -⟩ := b
  have sl : BoxRow R D.L := ⟨sd.1, sd.2.1⟩
  have h := b.1
  have a := b.2.1
  obtain ⟨I, _, β, χ, e, s⟩ := exists_simultaneous_eigenbasis h a
  have y := ofReal_mem_rationalSpan_iff.2 h.2.2
  have hBasisMemU : ∀ U, normProduct.isAdaptedTripleBlock c 𝔱 U → ∀ y ∈ degreeBlock U, ∀ j, β.repr y j ≠ 0 → β j ∉ degreeBlock 𝔱 → β j ∈ degreeBlock U := fun U u y m j d n =>
    representativeOrZero β (fun k f => ((s j).resolve_left n k f).elim fun t g => ⟨_, _, e t, g, fun _ => bracket_mem_of_complexSpan
      (fun r r' w w' => rat_cast_ad_mulVec (L := D.L) r w ▸ cast_mem_complexSpan_iff.2 (u.2.1 r r' w w')) t.2⟩) m d
  refine ⟨fun U u => ?_, ?_⟩
  · obtain ⟨V, v0, v1⟩ : ∃ V : RationalSubspace D.n, (∀ t ∈ 𝔱, ∀ x ∈ U, ad D.L ℚ t *ᵥ x ∈ V) ∧
        ∀ W : RationalSubspace D.n, (∀ t ∈ 𝔱, ∀ x ∈ U, ad D.L ℚ t *ᵥ x ∈ W) → V ≤ W :=
      ⟨sInf {W | ∀ t ∈ 𝔱, ∀ x ∈ U, ad D.L ℚ t *ᵥ x ∈ W}, fun t p x q => mem_sInf.2 fun W w => w t p x q, fun W w => sInf_le w⟩
    have hUCondition := u.1.1.2.1
    have hUConsequence := v1 U u.2.1
    have v2 : ∀ {t x}, t ∈ degreeBlock 𝔱 → x ∈ degreeBlock U → B D.L t x ∈ degreeBlock V :=
      bracket_mem_of_complexSpan fun r r' w w' => rat_cast_ad_mulVec (L := D.L) r w ▸ cast_mem_complexSpan_iff.2 (v0 r r' w w')
    have hBasisMemV : ∀ y ∈ degreeBlock U, ∀ j, β.repr y j ≠ 0 → β j ∉ degreeBlock 𝔱 → β j ∈ degreeBlock V := fun y m j d n => by
      by_contra z
      refine n (mem_of_bilinear_eq_zero a fun t p => ?_)
      have k := v2 (cast_mem_complexSpan_iff.2 p) (hBasisMemU U u y m j d n)
      have k' := e ⟨_, cast_mem_complexSpan_iff.2 p⟩ j
      rw [k'] at k ⊢
      rw [of_not_not fun o => z ((smul_mem_iff _ o).1 k), zero_smul]
    have s1 : hasBoundedSpanningSet (F (F R)) V := (hSignSq D _ V V (sl.mono (self_le_ground g.1 R))).1 (degreeBlock_le_iff2.2 (v1
      { carrier := {x | ratVecToComplex x ∈ span ℂ {x ∈ degreeBlock V | IsIrreducibleClosed (F R) x}}
        zero_mem' := by rw [Set.mem_setOf_eq, cast_zero2]; exact zero_mem _
        add_mem' := fun p q => by rw [Set.mem_setOf_eq, auxWidth]; exact add_mem p q
        smul_mem' := fun t _ p => by rw [Set.mem_setOf_eq, cast_smul]; exact smul_mem _ _ p }
      fun t p x q => show ratVecToComplex (ad D.L ℚ t *ᵥ x) ∈ span ℂ {x ∈ degreeBlock V | IsIrreducibleClosed (F R) x} from mem_of_basis_support_mem β fun j d => by
        have n : β j ∉ degreeBlock 𝔱 := fun z => d (by
          rw [rat_cast_ad_mulVec, co β (e ⟨_, cast_mem_complexSpan_iff.2 p⟩), (smul_eq_zero.1 ((e ⟨_, cast_mem_complexSpan_iff.2 p⟩ j).symm.trans
            (bilinear_eq_zero_of_mem a (cast_mem_complexSpan_iff.2 p) z))).resolve_right (β.ne_zero j), zero_mul])
        obtain ⟨k, hK6, k1_2⟩ := joinedRays r sl b st n fun t m => ⟨_, e ⟨t, m⟩ j⟩
        exact (smul_mem_iff _ hK6).1 (subset_span ⟨smul_mem _ _ (hBasisMemV _ (cast_mem_complexSpan_iff.2 (u.2.1 t p x q)) j d n), k1_2⟩)))
    have s2 := ((hSignSq D _ V V (sl.mono (up g.1 R 0 2))).2.2.2 s1).2.2.1
    have du : D.shiftDerivation V ≤ U := span_le.2 (by rintro _ ⟨x, p, x', q, rfl⟩; exact hUCondition x (hUConsequence p) x' (hUConsequence q))
    have hAdMulVecMemSup : ∀ x ∈ U, ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ V ⊔ D.shiftDerivation V := fun x p v q => by
      obtain ⟨w, w', t, t', rfl⟩ := mem_sup.1 ((cast_mem_complexSpan_iff (U := V ⊔ 𝔱)).1 (mem_of_basis_support_mem β fun j d => (em (β j ∈ degreeBlock 𝔱)).elim
        (degreeBlock_mono le_sup_right ·) fun n => degreeBlock_mono le_sup_left (hBasisMemV _ (cast_mem_complexSpan_iff.2 p) j d n)))
      rw [ad_add, add_mulVec]
      exact add_mem (mem_sup_right (subset_span ⟨w, w', v, q, rfl⟩)) (mem_sup_left (v0 t t' v (hUConsequence q)))
    have hULeSup : U ≤ V ⊔ D.shiftDerivation V := u.1.2 _ (fun x p => sup_le (c := (V ⊔ D.shiftDerivation V).comap (ad D.L ℚ x).mulVecLin)
      (hAdMulVecMemSup x (sup_le hUConsequence du p)) (span_le.2 (by
        rintro _ ⟨v, q, w, q', rfl⟩
        show ad D.L ℚ x *ᵥ ad D.L ℚ v *ᵥ w ∈ V ⊔ D.shiftDerivation V
        rw [base_scale_input, ad_mul_vec_antisymm v]
        exact add_mem (hAdMulVecMemSup _ (hUCondition x (sup_le hUConsequence du p) v (hUConsequence q)) w q') (neg_mem (hAdMulVecMemSup _ (hUCondition x (sup_le hUConsequence du p) w (hUConsequence q')) v q)))))
      fun w p => by
        rw [← neg_mem_iff, ← ad_sq_on_pp_eq_neg h.1 p.2, ← ofReal_mem_rationalSpan_iff, ofReal_ad_mulVec]
        exact degreeBlock_mono le_sup_left (v2 y (ofReal_mem_rationalSpan_iff.2 (ad_mulVec_mem_of_generators u.1.1.2.2 w p.1)))
    exact hULeSup.trans (sup_le (le_trans s1 (span_mono fun x p => ⟨hUConsequence p.1, p.2.mono (g.iterate_le_dominating_scale R 2)⟩))
      (le_trans s2 (span_mono fun x p => ⟨du p.1, p.2.mono (g.iterate_le_dominating_scale R 3)⟩)))
  · have k : ∀ U U', normProduct.isAdaptedTripleBlock c 𝔱 U → normProduct.isAdaptedTripleBlock c 𝔱 U' → {j | β j ∈ degreeBlock U} = {j | β j ∈ degreeBlock U'} → U ≤ U' :=
      fun U U' u u' q => u.1.2 U' u'.1.1.2.1 fun w b => by
        rw [← neg_mem_iff, ← ad_sq_on_pp_eq_neg h.1 b.2, ← ofReal_mem_rationalSpan_iff, ofReal_ad_mulVec]
        refine mem_comap.1 (mem_of_basis_support_mem β fun j d => mem_comap.2 ((em (β j ∈ degreeBlock 𝔱)).elim (fun z => bilinear_eq_zero_of_mem a y z ▸ zero_mem _) fun z => ?_))
        exact e ⟨_, y⟩ j ▸ smul_mem _ _ (q.le (hBasisMemU U u _ (ofReal_mem_rationalSpan_iff.2 (ad_mulVec_mem_of_generators u.1.1.2.2 w b.1)) j d z))
    refine (Set.encard_le_encard_of_injOn (f := fun U => {j | β j ∈ degreeBlock U}) (Set.mapsTo_univ _ _) fun U u U' u' q =>
      (k U U' u u' q).antisymm (k U' U u' u q.symm)).trans ?_
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_set, ← Module.finrank_eq_card_basis β, Module.finrank_fin_fun]
    exact Nat.cast_le.2 ((AlgebraicHeight.twice_pow_le (Nat.le_add_left _ _) (sl.2.1.trans (Nat.le_add_right _ _))).trans
      ((tensor_pow_iterate_le_growth (k := 1) g.1 sl.1).trans (g.iterate_le_dominating_scale R 1)))

theorem stable_subspace_bounds_of_root_bounds (g : DominatesIterates F G) (r : EigenvectorHeightBound F) (hSignSq : tripleNormLimit F) : BoundedSubspaceCount G := by
  refine ⟨fun D c 𝔱 R b => ⟨(bounded_and_finite_subspaces g r hSignSq b).1, ENat.toNat_le_of_le_coe (bounded_and_finite_subspaces g r hSignSq b).2, ?_⟩,
    fun D c 𝔱 R b => (bounded_and_finite_subspaces g r hSignSq b).2⟩
  obtain ⟨sd, b, st, -⟩ := b
  obtain ⟨-, -, β, -, e⟩ := progression2 D c 𝔱 b
  obtain ⟨f, f1, f2, hSpanEq⟩ := exists_fun_fin_finrank_span_eq ℂ {z : Vec2 D.n ℂ | IsIrreducibleClosed (G R) z ∧
    (∀ h ∈ degreeBlock 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ z = l • z) ∧ ∀ g : SquareMatrix D.n ℂ, harm D.L g → (∀ h ∈ degreeBlock 𝔱, g *ᵥ h = h) → ∃ l : ℂ, g *ᵥ z = l • z}
  generalize hG : {z : Vec2 D.n ℂ | _} = H at f f1 f2 hSpanEq
  have t : ⊤ ≤ span ℂ H := fun y _ => mem_of_basis_support_mem β fun j _ => (em (β j ∈ degreeBlock 𝔱)).elim (fun z => span_mono (fun x p => hG.le
    ⟨p.2.mono (g.iterate_le_dominating_scale R 0), fun t m => ⟨0, (bilinear_eq_zero_of_mem b.2.1 m p.1).trans (zero_smul _ _).symm⟩,
      fun g _ m => ⟨1, (m _ p.1).trans (one_smul _ _).symm⟩⟩) (complex_span_le_bounded_span st z)) fun z => by
    obtain ⟨k, hK6, k1_2⟩ := joinedRays r ⟨sd.1, sd.2.1⟩ b st z (e j).1
    exact (smul_mem_iff _ hK6).1 (subset_span (hG.le ⟨k1_2.mono (g.iterate_le_dominating_scale R 1), fun t m => ((e j).1 t m).imp fun l o => by
      rw [mulVec_smul, o, smul_comm], fun g g1 g2 => ((e j).2 g g1 g2).imp fun l o => by rw [mulVec_smul, o, smul_comm]⟩))
  subst hG
  refine ⟨(Module.Basis.mk hSpanEq (t.trans f2.ge)).reindex (finCongr (by rw [eq_top_iff.2 t, finrank_top, Module.finrank_fin_fun])),
    fun i => ?_, fun i => ?_⟩ <;> rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]
  exacts [(f1 _).1, (f1 _).2]
end PureShimuraBounds2.LatticeExpressionJoinBound.AdjointSeparation
