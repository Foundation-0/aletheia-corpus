/- Reading edition
Develops generalized weight spans for ad of an element, the commutative algebra generated
by a torus, reality of its finite order elements, and transfer of weight membership
through projections.
-/

import P.PureShimura.E.EmbeddingUniquenessAndFieldDescent
import P.PureShimura.W.WeightGradingAndKillingForm

set_option autoImplicit false
noncomputable section
namespace PureShimura2.E7
open Matrix PureShimura2.L PureShimura2.GeometricPointStabilizers PureShimura2.E PureShimura2.E.Estimates31 PureShimura2.Top.U Module NumberField Polynomial
open PureShimura2.LinearGroup (weights5)
open PureShimura2.LT.A.K (FrameworkConditions mem_weightSum_of_eigen weightSum_le_of_eigen weightSum_mono mem_fullWeight_iff)
open W (AdmissibleExtension reindexRat isIrreducibleDatum)
open Algebra (adjoin)
section
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] {h v : Vec2 n K} {p : ℤ → Prop} {g g' A M : SquareMatrix n K}
theorem conj_mem_adjoin (i : g * g' = 1) (m : M ∈ adjoin K {A}) : g * M * g' ∈ adjoin K {g * A * g'} := by
  induction m using Algebra.adjoin_induction with
  | mem g m => exact Algebra.subset_adjoin (m ▸ rfl)
  | algebraMap c => rw [← Algebra.commutes, mul_assoc _ g, i, mul_one]; exact Subalgebra.algebraMap_mem _ c
  | add a b _ _ p q => rw [mul_add, add_mul]; exact add_mem p q
  | mul a b _ _ p q =>
    have := mul_mem p q
    rwa [mul_assoc (g * a), ← mul_assoc g', ← mul_assoc g', mul_eq_one_comm.1 i, one_mul, ← mul_assoc (g * a), mul_assoc g a] at this
variable [CharZero K]
theorem mem_weightSpan_iff2 : v ∈ FrameworkConditions L h p ↔ ∃ s : Finset ℤ, (∀ i ∈ s, p i) ∧ aeval (ad L K h) (∏ i ∈ s, (X - C i) : ℤ[X]) *ᵥ v = 0 := by
  have e : ∀ (i : ℤ) w, aeval (ad L K h) (X - C i : ℤ[X]) *ᵥ w = ad L K h *ᵥ w - (i : K) • w := fun i w => by
    rw [map_sub, aeval_X, aeval_C, sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, Int.cast_smul_eq_zsmul]
  have d : ∀ s t : Finset ℤ, s ⊆ t → ∀ w, aeval (ad L K h) (∏ i ∈ s, (X - C i) : ℤ[X]) *ᵥ w = 0 →
      aeval (ad L K h) (∏ i ∈ t, (X - C i) : ℤ[X]) *ᵥ w = 0 := fun s t u w z => by
    rw [← Finset.prod_sdiff u, map_mul, ← mulVec_mulVec, z, mulVec_zero]
  refine ⟨weightSum_le_of_eigen ⟨⟨⟨{v | ∃ s : Finset ℤ, (∀ i ∈ s, p i) ∧ aeval (ad L K h) (∏ i ∈ s, (X - C i) : ℤ[X]) *ᵥ v = 0},
    fun ⟨s, a, b⟩ ⟨t, a', b'⟩ => ⟨s ∪ t, fun i u => (Finset.mem_union.1 u).elim (a i) (a' i), by
      rw [mulVec_add, d _ _ Finset.subset_union_left _ b, d _ _ Finset.subset_union_right _ b', add_zero]⟩⟩, ∅, by simp, mulVec_zero _⟩,
    fun c _ ⟨s, a, b⟩ => ⟨s, a, by rw [mulVec_smul, b, smul_zero]⟩⟩ fun i u w z => ⟨{i}, by simpa using u, by
      rw [Finset.prod_singleton, e, z, sub_self]⟩, ?_⟩
  rintro ⟨s, a, b⟩
  refine weightSum_mono a ?_
  clear a
  induction s using Finset.induction_on generalizing v with
  | empty =>
    rw [Finset.prod_empty, map_one, one_mulVec] at b
    exact b ▸ zero_mem _
  | insert i s u ih =>
    rw [Finset.prod_insert u, mul_comm, map_mul, ← mulVec_mulVec] at b
    obtain ⟨w, m, q⟩ := weightSum_le_of_eigen ((FrameworkConditions L h (· ∈ s)).map (aeval (ad L K h) (X - C i : ℤ[X])).mulVecLin) (fun j r w z =>
      ⟨((j : K) - i)⁻¹ • w, Submodule.smul_mem _ _ (mem_weightSum_of_eigen r z), by
        rw [map_smul, mulVecLin_apply, e, z, ← sub_smul, inv_smul_smul₀ (sub_ne_zero.2 fun q => u ((Int.cast_injective (α := K) q : j = i) ▸ r))]⟩) (ih b)
    rw [← sub_add_cancel v w]
    refine add_mem (mem_weightSum_of_eigen (Finset.mem_insert_self i s) (sub_eq_zero.1 ?_)) (weightSum_mono (fun _ => Finset.mem_insert_of_mem) m)
    rw [← e, mulVec_sub, ← q, mulVecLin_apply, sub_self]
theorem eq_zero_of_zero_and_positive_weight (a : v ∈ wt L h 0) (b : v ∈ FrameworkConditions L h (· > 0)) : v = 0 := by
  obtain ⟨M, -, q⟩ := LT.A.K.consequence_of_common_and_shared L h (· = 0)
  have e1 := weightSum_le_of_eigen ⊥ (fun i k => absurd k.2 k.1.ne') (q _ v b).1
  have e2 := weightSum_le_of_eigen ⊥ (fun i k => absurd k.1 k.2) (q (· = 0) v (mem_weightSum_of_eigen rfl (End.mem_eigenspace_iff.1 a))).2
  rwa [(Submodule.mem_bot K).1 e1, sub_zero] at e2
omit [CharZero K] in
theorem mem_weightSpace_zero_iff : v ∈ wt L h 0 ↔ ad L K h *ᵥ v = 0 := End.mem_eigenspace_iff.trans (by simp)
variable {D : Datum2} (𝔱 : RationalSubspace D.n) (K)
def adjoinAdImage : Subalgebra K (SquareMatrix D.n K) := adjoin K (ad D.L K '' (padicVal K '' (𝔱 : Set _)))
variable {𝔱 K} {M N : SquareMatrix D.n K}
theorem ad_mem_torusAlgebra {b} (m : b ∈ Submodule.span K (padicVal K '' (𝔱 : Set _))) : ad D.L K b ∈ adjoinAdImage K 𝔱 :=
  Algebra.span_le_adjoin _ _ (Submodule.apply_mem_span_image_of_mem_span (adLinear D.L K) m)
theorem map_mem_torusAlgebra {K' : Type} [Field K'] [CharZero K'] (f : K →+* K') (m : M ∈ adjoinAdImage K 𝔱) : M.map f ∈ adjoinAdImage K' 𝔱 := by
  induction m using Algebra.adjoin_induction with
  | mem g m =>
    obtain ⟨_, ⟨t, u, rfl⟩, rfl⟩ := m
    exact Algebra.subset_adjoin ⟨_, ⟨t, u, rfl⟩, by rw [ad_map_ringHom, map_ratVec]⟩
  | algebraMap c =>
    rw [show (algebraMap K (SquareMatrix D.n K) c).map f = algebraMap K' _ (f c) from diagonal_map (map_zero f)]
    exact Subalgebra.algebraMap_mem _ _
  | add a b _ _ p q => rw [Matrix.map_add _ (map_add f)]; exact add_mem p q
  | mul a b _ _ p q => rw [Matrix.map_mul]; exact mul_mem p q
theorem torusAlgebra_commute (c : D.lieCenter 𝔱 = 𝔱) (m : M ∈ adjoinAdImage K 𝔱) (m' : N ∈ adjoinAdImage K 𝔱) : Commute M N := by
  refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute m' fun _ ⟨_, ⟨t, u, e⟩, e'⟩ =>
    (Algebra.commute_of_mem_adjoin_of_forall_mem_commute m fun _ ⟨_, ⟨t', u', f⟩, f'⟩ => sub_eq_zero.1 ?_).symm
  rw [← e', ← e, ← f', ← f, ← ad_bracket_eq_commutator, ad_ratCast_eq_ratCastMatrix_ad, ratCastMatrix_mulVec, mem_centralizer_iff2.1 (c.ge u') t u, ad_ratCast_eq_ratCastMatrix_ad, ad_zero, ratCastMatrix_zero]
theorem torusAlgebra_entries_real (re : NormalizerConjugation) {x} (p : D.IsAdmissibleExtension 𝔱 x) (c : D.lieCenter 𝔱 = 𝔱) (m : M ∈ adjoinAdImage K 𝔱) (a : Lie.isAutomorphismMatrix D.L M) (o : IsOfFinOrder M)
    (τ : K ≃+* ℂ) (i j) : star (τ (M i j)) = τ (M i j) := by
  have m' := map_mem_torusAlgebra τ.toRingHom m
  have a' := isAutomorphismMatrix_map τ.toRingHom a
  refine congrFun₂ (re _ D.L x (connectedComponentIn_subset _ _ p.1) _ (harm.killingMatrix2 a'.2 (isAutomorphismMatrix_inv a').1) (torusAlgebra_commute c m' ?_)
    (torusAlgebra_commute c m' (map_mem_torusAlgebra (starRingEnd ℂ) m')) (τ.toRingHom.mapMatrix.toMonoidHom.isOfFinOrder o)) i j
  rw [ad_complexify]
  exact map_mem_torusAlgebra Complex.ofRealHom (ad_mem_torusAlgebra p.2.2)
theorem idempotent_endo_entries_real (re : NormalizerConjugation) (c : M ∈ adCentralizer D.L K) (d : M * M = M) (τ : K ≃+* ℂ) (i j) : star (τ (M i j)) = τ (M i j) := by
  have c' := sub_mem (one_mem _) (add_mem (map_mem_centralizer τ.toRingHom c) (map_mem_centralizer τ.toRingHom c))
  have d' : M.map τ.toRingHom * M.map τ.toRingHom = M.map τ.toRingHom := by rw [← Matrix.map_mul, d]
  have q : ∀ s, s = 1 - (M.map τ.toRingHom + M.map τ.toRingHom) → s * s = 1 := fun s e => by
    simp only [e, mul_sub, sub_mul, mul_add, add_mul, d', mul_one, one_mul]
    abel
  have := congrFun₂ (re _ D.L _ D.mem _ (matrix_ext_of_dot_mul_vec fun u v => by
    rw [mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, killingForm_centralizer_symm c', mulVec_mulVec v, q _ rfl, one_mulVec])
    (mem_centralizer_iff3.1 c' _) (adCentralizer_mul_comm D.mem c' (map_mem_centralizer (starRingEnd ℂ) c')) (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, (sq _).trans (q _ rfl)⟩)) i j
  simp only [map_apply, Matrix.sub_apply, Matrix.add_apply, star_sub, star_add, one_apply, apply_ite star, star_one, star_zero,
    sub_right_inj] at this
  rw [← two_mul, ← two_mul] at this
  exact mul_left_cancel₀ two_ne_zero this
end
variable {F : Type} [Field F] [NumberField F] {D₀ D : Datum2} {l : ℕ} [Fact l.Prime] {ι : SymplecticGrowth D₀ D} {ω : F →+* SquareMatrix D.n ℚ} {e : SquareMatrix D₀.n F}
  {P : weights5 D₀.n D.n F} {i : F →+* isPrimrecApproximation l} {ε : SquareMatrix D.n ℚ_[l]} {a b : Vec2 D.n ℚ_[l]} {p : ℤ → Prop}
namespace pairConsistencyIndicator
variable (h : pairConsistencyIndicator ι ω e P)
include h
theorem ev (Q : ℤ[X]) : ∀ b, selectByKeyOrder P i (aeval (ad D.L ℚ_[l] a) Q *ᵥ b) = aeval (ad D₀.L _ (selectByKeyOrder P i a)) Q *ᵥ selectByKeyOrder P i b := by
  induction Q using Polynomial.induction_on with
  | C c =>
    intro b
    simp only [aeval_C, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, map_zsmul]
  | add p q u v => exact fun b => by rw [map_add, map_add, add_mulVec, map_add, u, v, add_mulVec]
  | monomial k c u =>
    intro b
    rw [pow_succ, ← mul_assoc, map_mul, map_mul _ _ X, aeval_X, aeval_X, ← mulVec_mulVec, u, h.monoElt, mulVec_mulVec]
theorem projection_mem_weightSpan (m : b ∈ FrameworkConditions D.L a p) : selectByKeyOrder P i b ∈ FrameworkConditions D₀.L (selectByKeyOrder P i a) p :=
  mem_weightSpan_iff2.2 ((mem_weightSpan_iff2.1 m).imp fun _ q => ⟨q.1, (h.ev _ b).symm.trans ((congrArg (selectByKeyOrder P i) q.2).trans (map_zero _))⟩)
theorem aeval_ad_mulVec_eq_zero (t : FieldInequalityAt P i ε) (u : ε *ᵥ b = b) {Q : ℤ[X]} (z : aeval (ad D₀.L _ (selectByKeyOrder P i a)) Q *ᵥ selectByKeyOrder P i b = 0) :
    aeval (ad D.L ℚ_[l] a) Q *ᵥ b = 0 := by
  have := (t.ker _).1 ((h.ev Q b).trans z)
  rwa [mulVec_mulVec, (Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton ℤ _) (mem_centralizer_iff3.1 t.c a)).eq,
    ← mulVec_mulVec, u] at this
theorem mem_weightSpan_of_projection (t : FieldInequalityAt P i ε) (u : ε *ᵥ b = b) (m : selectByKeyOrder P i b ∈ FrameworkConditions D₀.L (selectByKeyOrder P i a) p) : b ∈ FrameworkConditions D.L a p :=
  mem_weightSpan_iff2.2 ((mem_weightSpan_iff2.1 m).imp fun _ q => ⟨q.1, h.aeval_ad_mulVec_eq_zero t u q.2⟩)
theorem ext_fixes_invariant (t : FieldInequalityAt P i ε) (u : ε *ᵥ a = a) (m : integerAdjointEigenspaceSum D₀.L (selectByKeyOrder P i a) = ⊤) : integerAdjointEigenspaceSum D.L a = ⊤ := Submodule.eq_top_iff'.2 fun b => by
  rw [← add_sub_cancel (ε *ᵥ b) b, mem_fullWeight_iff]
  refine add_mem (h.mem_weightSpan_of_projection t (by rw [mulVec_mulVec, t.id]) (mem_fullWeight_iff.1 (m.ge trivial))) (LT.A.K.mem_of_ad_kernel trivial ?_)
  rw [mulVec_sub, ← ad_endo_mulVec_comm t.c, u, sub_self]
theorem empty2 (t : FieldInequalityAt P i ε) (u : ε *ᵥ a = a) (m : IsNilpotent (ad D₀.L _ (selectByKeyOrder P i a))) : IsNilpotent (ad D.L ℚ_[l] a) :=
  m.elim fun k q => ⟨k + 1, ext_iff_mulVec.2 fun b => by
    have := h.aeval_ad_mulVec_eq_zero (a := a) (Q := X ^ k) t (show ε *ᵥ ad D.L _ a *ᵥ b = _ by rw [mulVec_ad_comm t.c, ← ad_endo_mulVec_comm t.c, u]) (by
      rw [aeval_X_pow, q, zero_mulVec])
    rwa [aeval_X_pow, mulVec_mulVec, ← pow_succ, ← zero_mulVec b] at this⟩
theorem select_ex_mulVec (x : CentralizerExtensionData ι) {g} (u : g ∈ linearCombo D₀.L ℚ_[l]) : ∀ b, selectByKeyOrder P i (x.ex _ g *ᵥ b) = g.map (padicAlgebraMap l) *ᵥ selectByKeyOrder P i b :=
  x.top (V := LinearMap.eqLocus (selectByKeyOrder P i ∘ₗ (x.ex _ g).mulVecLin) ((g.map (padicAlgebraMap l)).mulVecLin.restrictScalars ℚ_[l] ∘ₗ selectByKeyOrder P i))
    fun X c b => show selectByKeyOrder P i (x.ex _ g *ᵥ _) = g.map (padicAlgebraMap l) *ᵥ selectByKeyOrder P i _ by
      rw [mulVec_mulVec, mem_filtration_iff2.1 (x.ex_mem_centralizer u) _ (ratCastMatrix_mem_adCentralizer c), ← mulVec_mulVec, mulVec_mulVec b, x.ex_mul_embedding_eq u, ← mulVec_mulVec]
      obtain ⟨f, rfl⟩ := h.lieCenter.ge (mem_centralizer_iff3.1 c)
      rw [h.select_mulVec_eq_smul, h.select_mulVec_eq_smul, h.stack, h.stack, mulVec_smul, mapMatrix_mulVec, mulVec_mulVec, mulVec_mulVec, mem_filtration_iff2.1 (map_mem_centralizer2 (padicAlgebraMap l) u) _ h.map_mem_and_idempotent.1]
omit [Fact l.Prime] in
theorem activeTorusProduct {s : SquareMatrix D₀.n F} (c : s * e = e * s) (a : harm D₀.L s) (o : IsOfFinOrder s) {𝔱 : RationalSubspace D₀.n} {x} (p : D₀.IsAdmissibleExtension 𝔱 x)
    (f : ∀ b ∈ 𝔱, s *ᵥ padicVal F b = padicVal F b) : ∃ t, P * hqMem3 F t = s * P ∧ D.Hom D t ∧ IsOfFinOrder t ∧ t ∈ linearCombo D.L ℚ ∧
      ∀ b ∈ 𝔱, t *ᵥ ι *ᵥ b = ι *ᵥ b := by
  obtain ⟨t, q⟩ := h.lt.exists_uniform_period_probe (s * P)
  rw [← Matrix.mul_assoc, ← c, Matrix.mul_assoc, h.lt.perm_apply_eq_of_fixes_torsion] at q
  obtain ⟨N, hNPos, o⟩ := isOfFinOrder_iff_pow_eq_one.1 o
  have o' : t ^ N = 1 := h.lt.eq_of_proj_mul_ratCastMatrix_eq (by
    rw [castMatrix_one4, Matrix.mul_one, ← Matrix.one_mul P, ← o, Matrix.mul_assoc, o, Matrix.one_mul, ← o]
    clear o hNPos
    induction N with
    | zero => rw [pow_zero, pow_zero, castMatrix_one4, Matrix.mul_one, Matrix.one_mul]
    | succ N ih => rw [pow_succ, castMatrix_mul6, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, q, pow_succ, Matrix.mul_assoc])
  have f' : ∀ b ∈ 𝔱, t *ᵥ ι *ᵥ b = ι *ᵥ b := fun b u => h.lt.eq_of_proj_mulVec_eq (by
    rw [← ratCastMatrix_mulVec, ← ratCastMatrix_mulVec, mulVec_mulVec, q, mulVec_mulVec, Matrix.mul_assoc, mulVec_mulVec, h.io, c, ← mulVec_mulVec, f b u])
  obtain ⟨X, quarterMin⟩ := h.quarterMin
  have m := quarterMin.2.2.2.1 x p.1
  refine ⟨t, q, hom_of_preserves_domain (fun z => h.lt.eq_of_proj_mul_ratCastMatrix_eq ?_) ((mul_pow_sub_one hNPos.ne' t).trans o') m ?_, isOfFinOrder_iff_pow_eq_one.2 ⟨N, hNPos, o'⟩,
    mem_rat_centralizer_iff.2 fun X c => h.lt.eq_of_proj_mul_ratCastMatrix_eq ?_, f'⟩
  · rw [castMatrix_mul6, castMatrix_mul6, ← Matrix.mul_assoc, ← Matrix.mul_assoc, q, ← ad_ratCast_eq_ratCastMatrix_ad, ← ad_ratCast_eq_ratCastMatrix_ad, h.ad_intertwine, Matrix.mul_assoc, h.ad_intertwine, Matrix.mul_assoc, q,
      ← Matrix.mul_assoc, a, ← ratCastMatrix_mulVec, mulVec_mulVec, mulVec_mulVec, q, Matrix.mul_assoc]
  · rwa [← reindexRat_mul, show reindexRat (t * ι) x = reindexRat ι x from (realSpan_le_iff (W := LinearMap.eqLocus (realMatrix (t * ι)).mulVecLin (realMatrix ι).mulVecLin)).2
      (fun b u => (realMatrix_mulVec_cast _ b).trans ((congrArg countable_algebraicClosure_rat ((mulVec_mulVec _ _ _).symm.trans (f' b u))).trans (realMatrix_mulVec_cast _ b).symm)) p.2.2]
  · obtain ⟨f, rfl⟩ := h.lieCenter.ge c
    rw [castMatrix_mul6, castMatrix_mul6, ← Matrix.mul_assoc, ← Matrix.mul_assoc, q, h.om, Matrix.mul_assoc, h.om, Matrix.smul_mul, q, Matrix.mul_smul]
theorem exists_iterated_contraction (t : FieldInequalityAt P i ε) {h₁ : Vec2 D₀.n (isPrimrecApproximation l)} {s : Finset (Vec2 D₀.n (isPrimrecApproximation l))} (f : integerAdjointEigenspaceSum D₀.L h₁ = ⊤)
    (u : ∀ w ∈ insert h₁ (s : Set _), ∃ b, ε *ᵥ b = b ∧ selectByKeyOrder P i b = w)
    (v : ∀ a ∈ s, integerAdjointEigenspaceSum D₀.L a = ⊤ ∧ ∀ b, Lie.monoElt D₀.L _ h₁ b = 0 → Lie.monoElt D₀.L _ a b = 0)
    (w : ∀ b ∈ LinearMap.range (e.map i).mulVecLin, Lie.monoElt D₀.L _ h₁ b = 0 → b ∈ Submodule.span (isPrimrecApproximation l) (s : Set _)) : IteratedContraction D ε := by
  obtain ⟨a, a1, rfl⟩ := u h₁ (.inl rfl)
  have z : ∀ b, Lie.monoElt D.L _ a b = 0 → Lie.monoElt D₀.L _ (selectByKeyOrder P i a) (selectByKeyOrder P i b) = 0 := fun b q =>
    (h.monoElt a b).symm.trans ((congrArg _ q).trans (map_zero _))
  refine ⟨a, a1, h.ext_fixes_invariant t a1 f, fun b hBEq hTagCapacity => hBEq ▸ h.change_support_weight_bound t (fun f v m => ?_) (Submodule.span_mono (fun c m => ?_) (w _ ⟨_, h.mulVec_select b⟩ (z b hTagCapacity)))⟩
  · rw [← mulVecLin_apply, ← Submodule.mem_comap]
    refine Submodule.span_le.2 ?_ m
    rintro _ ⟨X, c, s, s1, s2, hSEq, rfl⟩
    exact Submodule.subset_span ⟨_, mem_centralizer_iff3.1 (mul_mem (h.mem_centralizer f) (mem_centralizer_iff3.2 c)), s, s1, s2, hSEq, (mulVec_mulVec _ _ _).trans
      (congrArg (· *ᵥ s) (castMatrix_mul6 _ _).symm)⟩
  · obtain ⟨c, c1, rfl⟩ := u c (.inr m)
    have k : ∀ b, Lie.monoElt D.L _ a b = 0 → Lie.monoElt D.L _ c b = 0 := fun b q => by
      have := (t.ker _).1 ((h.monoElt c b).trans ((v _ m).2 _ (z b q)))
      rwa [mulVec_ad_comm t.c, ← ad_endo_mulVec_comm t.c, c1] at this
    exact ⟨c, Submodule.subset_span ⟨1, mem_centralizer_iff3.1 (one_mem _), c, h.ext_fixes_invariant t c1 (v _ m).1, LT.A.K.ad_swap_eq_zero (k a (ad_mulVec_self a)), k,
      ((congrArg (· *ᵥ c) castMatrix_one4).trans (one_mulVec c)).symm⟩, rfl⟩
end pairConsistencyIndicator
end PureShimura2.E7
