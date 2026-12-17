/- Reading edition
Proves rational Lie algebra homomorphisms intertwine adjoint actions over ℚ and ℝ,
preserve operator models and stable subspaces, compose, invert, and transport matchings
between domains.
-/

import P.PureShimura.S.ScalarExtensionToSequenceQuotientRing
import P.PureShimura.L.LieDomainTransportUnderIsomorphism
import P.PureShimura.A.ArithmeticActionsOnLieDomains

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.LinearGroup.SubmoduleModel
open Matrix Module PureShimura2.L PureShimura2.Datum2
variable {D D' E : Datum2} {α : weights5 D'.n D.n ℚ} {U : RationalSubspace D.n}

theorem real_cast_hom_ad (h : IsAdjointIntertwiner D D' α) (x : Vec2 D.n ℝ) : realMatrix α * ad D.L ℝ x = ad D'.L ℝ (realMatrix α *ᵥ x) * realMatrix α := by
  induction (mem_realSpan_top : x ∈ _) using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, -, rfl⟩ := a
    rw [realMatrix_mulVec_cast, ad_rat_cast_real, ad_rat_cast_real, ← ratMatrixToReal_mul, h, ratMatrixToReal_mul]
  | zero => simp [ad_zero]
  | add x z _ _ a b => rw [mulVec_add, ad_add, ad_add, Matrix.mul_add, Matrix.add_mul, a, b]
  | smul c x _ a => rw [mulVec_smul, ad_smul, ad_smul, Matrix.mul_smul, Matrix.smul_mul, a]
theorem hom_ad_mul_vec (h : IsAdjointIntertwiner D D' α) (x x' : Vec2 D.n ℚ) : α *ᵥ ad D.L ℚ x *ᵥ x' = ad D'.L ℚ (α *ᵥ x) *ᵥ α *ᵥ x' := by
  rw [mulVec_mulVec, h, mulVec_mulVec]
theorem hom_ad_real_rational (h : IsAdjointIntertwiner D D' α) (y : Vec2 D.n ℝ) (x : Vec2 D.n ℚ) :
    ad D'.L ℝ (realMatrix α *ᵥ y) *ᵥ countable_algebraicClosure_rat (α *ᵥ x) = realMatrix α *ᵥ ad D.L ℝ y *ᵥ countable_algebraicClosure_rat x := by
  rw [← realMatrix_mulVec_cast, mulVec_mulVec, ← real_cast_hom_ad h, mulVec_mulVec]
theorem operator_model_map_hom (h : IsAdjointIntertwiner D D' α) {y : Vec2 D.n ℝ} {x : Vec2 D.n ℚ} (a : IsKilledByAd D y x) : IsKilledByAd D' (realMatrix α *ᵥ y) (α *ᵥ x) := by
  rw [IsKilledByAd, hom_ad_real_rational h, show _ *ᵥ countable_algebraicClosure_rat x = 0 from a, mulVec_zero]
theorem mul_comp3 {β : weights5 E.n D'.n ℚ} (h : IsAdjointIntertwiner D D' α) (h' : IsAdjointIntertwiner D' E β) : IsAdjointIntertwiner D E (β * α) := fun x => by
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, h', mulVec_mulVec, Matrix.mul_assoc]
theorem lie_hom_inverse {β : weights5 D.n D'.n ℚ} (h : IsAdjointIntertwiner D D' α) (i : α * β = 1) (i' : β * α = 1) : IsAdjointIntertwiner D' D β := fun x => by
  have := congrArg (fun A => β * A * β) (h (β *ᵥ x))
  simp only [mulVec_mulVec, i, one_mulVec] at this
  rw [← Matrix.mul_assoc, i', Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc, i, Matrix.mul_one] at this
  exact this.symm
theorem hom_map_shift_stable (h : IsAdjointIntertwiner D D' α) (d : D.shiftDerivation U = U) : D'.shiftDerivation (U.map α.mulVecLin) = U.map α.mulVecLin := by
  refine .trans ?_ (congrArg _ d)
  rw [Datum2.shiftDerivation, Datum2.shiftDerivation, Submodule.map_span]
  refine congrArg _ (Set.ext fun z => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨x, a, rfl⟩, _, ⟨x', b, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, a, x', b, rfl⟩, hom_ad_mul_vec h x x'⟩
  · rintro ⟨_, ⟨x, a, x', b, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, a, rfl⟩, _, ⟨x', b, rfl⟩, hom_ad_mul_vec h x x'⟩
theorem exists_inverse_of_rank_eq {n n' : ℕ} {β : weights5 n' n ℚ} (h : β.rank = n) (e : n = n') : ∃ β' : weights5 n n' ℚ, β * β' = 1 ∧ β' * β = 1 := by
  subst e
  obtain ⟨u, rfl⟩ := mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq
    (h.trans (finrank_fin_fun ℚ).symm)))
  exact ⟨_, u.mul_inv, u.inv_mul⟩

variable {T : GaloisCorrespondence2 D} {T' : GaloisCorrespondence2 D'} {σ : ℂ ≃+* ℂ} {y y' : Vec2 D.n ℝ} {y'' : Vec2 D'.n ℝ} {u : ℕ → SquareMatrix D.n ℤ} {v : ℕ → SquareMatrix D'.n ℤ}
theorem share_channel_self_of_annihilated (m : T.GaloisCompatibleData σ y y' u) {a : Vec2 D.n ℚ} (h : ∀ x ∈ D.X, IsKilledByAd D x a) : shareChannel u a a := by
  obtain ⟨d, A, -, p, e, -⟩ := exists_common_denominator_vec a a
  refine ⟨d, A, A, p, e, e, fun N q => ((T.wf _ _ _ _ m).2.2.2.2 N q A).2 fun x s => ?_⟩
  rw [e, show countable_algebraicClosure_rat ((d : ℚ) • a) = (d : ℝ) • countable_algebraicClosure_rat a from funext fun i => by simp [countable_algebraicClosure_rat], mulVec_smul, show _ *ᵥ countable_algebraicClosure_rat a = 0 from h x s,
    smul_zero]
theorem exists_transported_adjoint_intertwiner (m0 : FrobeniusNorm) (pair_matching_compatibility : MatrixTransportAxioms) (hx : LinearLeafMapIntoTarget) (inducedMap : PairedLeafTransport) (pa : Pair T T') (h : D.Hom D' α) (m : T.GaloisCompatibleData σ y y' u)
    (m' : T'.GaloisCompatibleData σ (realMatrix α *ᵥ y) y'' v) (c : IsCompl U (D.lieCenter U)) (c' : ∀ a, a ∈ D.lieCenter U ↔ ∀ x ∈ D.X, IsKilledByAd D x a)
    (t : ∀ y ∈ D.X, D.IsMinimalLie U y ∧ y ∈ project2 U ∧ ∀ V, D.IsMinimalLie V y → V ≤ U) (s : ∀ a ∈ D.lieCenter U, ∃ b, shareChannel v (α *ᵥ a) b) :
    ∃ β, IsAdjointIntertwiner D D' β ∧ β.rank = α.rank ∧ IsRationallyIntertwined u v α β ∧ IsModularlyIntertwined u U U ∧ (∀ x ∈ U, IsKilledByAd D' (y'' - realMatrix β *ᵥ y') (β *ᵥ x)) ∧
      (y'' = realMatrix β *ᵥ y' → D.Hom D' β ∧ ∀ N, 0 < N → ∀ x ∈ D.X, ∃ x', T.IsConjugateAtLevel σ u N x x' ∧ T'.IsConjugateAtLevel σ v N (realMatrix α *ᵥ x) (realMatrix β *ᵥ x')) := by
  obtain ⟨u', w, -⟩ := (m0 D T σ y y' u m).1
  obtain ⟨v', w', -⟩ := (m0 D' T' σ _ _ v m').1
  obtain ⟨a, a', -⟩ := T.wf _ _ _ _ m
  obtain ⟨U', β, r, k, f, l, q⟩ := inducedMap D D' T T' σ U α y y' u (realMatrix α *ᵥ y) _ v pa
    ⟨(t y a).1, h.2 y a, fun x _ => ⟨fun x' _ => hom_ad_mul_vec h.1 x x', hom_ad_real_rational h.1 y x⟩⟩ m m'
  obtain rfl := Submodule.eq_of_le_of_finrank_eq ((t y' a').2.2 U' r.1) f
  obtain ⟨β₁, li, b⟩ := ((pair_matching_compatibility D D' u u' v v' α w w').2 _ _ β l k).2 _ c c fun a p => ⟨share_channel_self_of_annihilated m ((c' a).1 p), s a p⟩
  obtain ⟨rk, hRank⟩ := (pair_matching_compatibility D D' u u' v v' α w w').1 β₁ li
  have b' : ∀ x ∈ project2 U', realMatrix β *ᵥ x = realMatrix β₁ *ᵥ x := (realSpan_le_iff (W := LinearMap.eqLocus (realMatrix β).mulVecLin (realMatrix β₁).mulVecLin)).2
    fun x p => show realMatrix β *ᵥ countable_algebraicClosure_rat x = realMatrix β₁ *ᵥ countable_algebraicClosure_rat x by rw [realMatrix_mulVec_cast, realMatrix_mulVec_cast, b x p]
  have ws : ∀ x ∈ D.X, ∀ z ∈ D.X, x ∈ D.subspaceSlice U' z := fun x p z p' => ⟨p, sub_mem (t x p).2.1 (t z p').2.1⟩
  refine ⟨β₁, hRank h.1, rk, li, k, fun x p => ?_, fun e => ?_⟩
  · rw [IsKilledByAd, ad_sub, sub_mulVec, hom_ad_real_rational (hRank h.1), b x p, (r.2.2 x p).2, b' _ (r.1.1.2.2 x p), sub_self]
  · have e' : ∀ x ∈ D.subspaceSlice U' y', y'' + realMatrix β *ᵥ (x - y') = realMatrix β₁ *ᵥ x := fun x p => by
      rw [b' _ p.2, e, mulVec_sub, add_sub_cancel]
    refine ⟨⟨hRank h.1, fun x p => ?_⟩, fun N p x b => ?_⟩
    · have := hx D D' U' β y' y'' r x (ws x p _ a')
      rwa [e' x (ws x p _ a')] at this
    · obtain ⟨x', i, j⟩ := q N p x (ws x b _ a)
      rw [e' x' i, mulVec_sub, add_sub_cancel] at j
      exact ⟨x', j⟩

end PureShimura2.LinearGroup.SubmoduleModel
