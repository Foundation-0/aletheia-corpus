/- Reading edition
Proves a bounded equivalence statement for embedded simple Lie algebras by combining a
monomial criterion with a defining matrix height bound, under the stated auxiliary
hypotheses.
-/

import P.PureShimura.S.SimpleSubalgebraNormalizerComparison

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LT
open Matrix PureShimura2.Lie LieAlgebra LieModule LieSubalgebra Finset
open PureShimura2.E (lieCentralizer extensionCandidates)

theorem bounded_equiv_of_indep_specialization (hCriterion3 : MinusculeAbelianDichotomy) (hFinMod : DefiningMatrixHeightBound) : E.ClassificationStatement := by
  intro 𝔤 _ _ _ _ H r b 𝔰 _ _ _ _ H' r' b' f 𝓜 hIsometry hHDetermined hM ⟨x₀, m₀, c₀⟩ hInit
  classical
  have hIso := injective_of_simple_ne_zero hIsometry
  replace hHDetermined : ∀ z ∈ H', f z ∈ H := fun z m => hHDetermined ⟨z, m, rfl⟩
  have := b.isLieAbelian_cartan
  have hBracketZero : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0 := fun x u y v => congrArg Subtype.val (trivial_lie_zero H H ⟨x, u⟩ ⟨y, v⟩)
  obtain ⟨I, _, B, w, W⟩ := exists_weightBasis b
  obtain ⟨J, _, B', w', W'⟩ := exists_weightBasis b'
  choose z a using fun x : 𝓜 => exists_comparison_of_normalizer (b' := b') hIso (hM _ x.2).2.2 fun z m => hBracketZero _ (hM _ x.2).1 _ (hHDetermined z m)
  choose q cartanForm_map_one complement_mul_add using fun x => (a x).min (b' := b') hIso (hM _ x.2).2.1
  choose p p1 p2 using fun x : 𝓜 => IntertwinesBracket.min (b' := b) (f := LieHom.id) (z := ⟨x, (hM _ x.2).1⟩) (fun _ _ => id) (fun _ => rfl)
    (hM _ x.2).2.1
  replace hInit : ¬ Ab b'.A (Set.range q) := fun ⟨ϖ, m, t⟩ => hInit ⟨ϖ, m, fun μ ⟨x, k, l⟩ => t μ ⟨⟨x, k⟩, funext fun i =>
    Int.cast_injective (smul_left_injective ℂ ((map_ne_zero_iff f hIso).2 (b'.sl2 i).e_ne_zero) ((cartanForm_map_one ⟨x, k⟩ i ▸ ((a ⟨x, k⟩).hEq6 i).1
      :).symm.trans ((l i).trans (Int.cast_smul_eq_zsmul ℂ _ _).symm)))⟩⟩
  have q0 : q ⟨x₀, m₀⟩ ≠ 0 := fun e => c₀ (mem_centralizer_iff2.2 fun y => (a ⟨x₀, m₀⟩ y).trans (by
    simp [W'.model_hom_ext_of_projection (x := z ⟨x₀, m₀⟩) fun i => by simp [cartanForm_map_one _ i, e]]))
  have p0 : p ⟨x₀, m₀⟩ ≠ 0 := fun e => c₀ ((show x₀ = 0 from congrArg Subtype.val (W.model_hom_ext_of_projection (x := ⟨x₀, (hM _ m₀).1⟩) fun i =>
    (p1 ⟨x₀, m₀⟩ i).trans (by simp [e]))) ▸ zero_mem _)
  have T' := hasActiveRole ((hCriterion3 _ _ _ (eligible_cartanMatrix b') (Set.forall_mem_range.2 complement_mul_add) ⟨_, ⟨_, rfl⟩, q0⟩).resolve_left hInit)
  obtain ⟨N', h'⟩ := exists_dualPairing (eligible_cartanMatrix b') T'.1
  have key : ∀ ϖ, isNonzeroMinuscule b.A ϖ → ∃ x, q x ≠ 0 ∧ ¬ ExplicitAbc b.A ϖ (p x) := fun ϖ m => by_contra fun n => by
    obtain ⟨hSlot, l, k⟩ := upper_companion (b' := b') hIso hFinMod hHDetermined (T'.2.1.choose 0) m
    have : ∀ x, ExplicitAbc b'.A hSlot (q x) := fun x => (em (q x = 0)).elim (fun e _ _ _ _ => by simp [e]) fun e =>
      k _ _ _ _ (a x) (p1 x) (cartanForm_map_one x) (by_contra fun t => n ⟨x, e, t⟩)
    exact hInit ⟨hSlot, ⟨l, h'.minuscule_transpose_of_not_special (this _) q0⟩, Set.forall_mem_range.2 this⟩
  have hNotAb : ¬ Ab b.A (Set.range p) := fun ⟨ϖ, m, t⟩ => (key ϖ m).elim fun x k => k.2 (t _ ⟨x, rfl⟩)
  have T := hasActiveRole ((hCriterion3 _ _ _ (eligible_cartanMatrix b) (Set.forall_mem_range.2 p2) ⟨_, ⟨_, rfl⟩, p0⟩).resolve_left hNotAb)
  obtain ⟨N, h⟩ := exists_dualPairing (eligible_cartanMatrix b) T.1
  obtain ⟨x, n, o⟩ : ∃ x, q x ≠ 0 ∧ (N (p x) (p x) = 1 ∨ (N (p x) (p x) ≤ 3 / 2 ∧ ∀ q, N q q ≤ 1 → q = 0) ∧
      Fintype.card (Fin r) ≤ 7 ∧ (b.A.map (Int.cast : ℤ → ZMod 2)).rank ≤ 6) := by
    obtain ⟨y, ϖ, e, e'⟩ | ⟨l, t, k⟩ := T.2.2.2
    · have u := h.mem_roots_map_of_eval_eq_zero y ϖ
      rw [e, e', map_smul, LinearMap.smul_apply, two_smul] at u
      replace u : N ϖ ϖ = 1 := by push_cast at u; linarith
      exact (key ϖ ⟨fun z => by simp [z] at u, T.1.symm ▸ h.of_norm_lt_two (u.trans_lt one_lt_two)⟩).imp fun x k =>
        ⟨k.1, .inl (h.norm_eq_one_of_not_explicit u (p2 x) k.2)⟩
    · refine ⟨_, q0, .inr ⟨⟨(h.norm_eq_zero_or_bounds t (p2 _)).elim (fun e => by linarith) fun e => ?_, fun v u => h.topPath
        ((h.norm_eq_zero_or_bounds t (h.of_norm_lt_two (u.trans_lt one_lt_two))).elim Eq.le fun e => ?_)⟩, l, k⟩⟩ <;> push_cast at e <;> linarith [e.1, e.2]
  obtain ⟨⟨S, s1, s2⟩, y, hYProp, y2⟩ := h'.exists_roots_pairing_one T' (complement_mul_add x) n
  obtain ⟨F, E, e⟩ := copyIndex hIso h h' hHDetermined W (a x) (p1 x) (cartanForm_map_one x) hYProp y2 (o.imp_right And.left)
  have hSixLe : 6 ≤ Module.finrank ℂ ↥(f.range.toSubmodule ⊓ Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 x) 1) := by
    refine (s1.trans (card_le_card_of_surjOn (s := {j | w' j ⬝ᵥ q x = 1}) w' fun v m => (W'.ex (s2 v m).1).elim fun j e =>
      ⟨j, mem_filter.2 ⟨mem_univ j, e ▸ (s2 v m).2⟩, e⟩)).trans ?_
    rw [← Fintype.card_subtype, ← finrank_span_eq_card ((B'.linearIndependent.comp _ Subtype.val_injective).map' f.toLinearMap
      (LinearMap.ker_eq_bot.2 hIso))]
    exact Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ⟨f.mem_range_self _,
      Module.End.mem_eigenspace_iff.2 ((a x _).trans ((congrArg f (W'.norm_charpoly_root_le _ j)).trans (by
        rw [(cartanForm_map_one x).sum2, j.2, map_smul, Int.cast_one]; rfl)))⟩))
  refine ⟨T.1, (h'.admissible_has_many_roots T').1.trans (finrank_cartan_eq_card b').ge, fun y m => (hProd5 hIso h h' W E fun i => hBracketZero _ (hHDetermined _ (b'.h' i).2) _ m).1,
    fun y k => (hProd5 hIso h h' W E fun i => k _ (b'.h' i).2).2, x, x.2, ?_⟩
  rcases o with o | o
  · obtain ⟨⟨t, k⟩, ν, m, l, l'⟩ := scaledBound3 hIso h h' W E (p1 x) o (fun z => n (funext fun i => Int.cast_injective (α := ℂ)
      ((cartanForm_map_one x i).symm.trans (z ▸ E.ac _ _ _ (a x) (p1 x) i)))) (e o)
    refine ⟨ν, m, l, (Submodule.finrank_eq_zero.2 (eq_bot_iff.2 fun y u => ?_)).trans_lt (hSixLe.trans_lt' (by omega)), .inl ⟨⟨t, k⟩, l'⟩⟩
    exact (one_smul ℂ y).symm.trans ((Module.End.mem_eigenspace_iff.1 u.2).symm.trans (k ▸ (Submodule.mem_iInf _).1 u.1 t :))
  · obtain ⟨k, ν, m, l, l'⟩ := scaleVar hIso h h' W E T' o.2.1 o.1.2 o.2.2 (p1 x)
    exact ⟨ν, m, l, k.trans_le hSixLe, .inr ⟨l', (finrank_cartan_eq_card b).trans_le o.2.1⟩⟩

end PureShimura2.LT
