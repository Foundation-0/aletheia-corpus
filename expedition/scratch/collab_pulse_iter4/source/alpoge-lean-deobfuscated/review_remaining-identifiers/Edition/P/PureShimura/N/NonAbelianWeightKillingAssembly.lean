/- Reading edition
Assembles a basis realization and earlier minuscule weight lemmas to prove that a
non-abelian weight set of a subalgebra yields a nonzero Killing subalgebra normalized by
it inside a generalized eigenspace.
-/

import P.PureShimura.M.MinusculeWeightsExceptionalRealization
import P.PureShimura.C.CartanWeightBasesAndKillingForm
import P.PureShimura.M.MinusculeWeightOrbitBounds
import P.PureShimura.M.MinusculeWeightsClassicalTypes

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LT.R
open Matrix PureShimura2.Lie LieAlgebra Finset

theorem nonabelian_weight_set_killing : NormalizedKillingSubalgebraExists := fun 𝔤 _ _ _ _ H r b 𝔥 red ne ⟨μ, m, m0⟩ hHyp => by
  obtain ⟨κ, _, B, w, W⟩ := exists_weightBasis b
  obtain ⟨R, rfl, va⟩ := exists_root_realization_of_basis b B W.norm_charpoly_root_le W.tor W.inj (fun i => W.ex (isRoot_single i)) (exists_cartan_with_root_values b) fun _ => W.model_hom_ext_of_projection
  have hB := eligible_cartanMatrix b
  have hRootMem := fun x => family_iff_of_roots_eq_range (x := x) W.mem_roots_map_of_eval_eq_zero fun _ => W.ex
  have hBranchMem : ∀ x ∈ realizedDominantWeights b 𝔥, x ∈ R.T 𝔥 := fun x ⟨_, z, a, p⟩ => show R.cartanEmbedding x ∈ 𝔥 from Set.mem_of_eq_of_mem (va ⟨z, a.2⟩ x fun i =>
    smul_left_injective ℂ (b.sl2 i).e_ne_zero ((b.baseSupp_apply_smul_e i _).trans
      ((p i).trans (Int.cast_smul_eq_zsmul ℂ _ _).symm))) a.1
  have key : ∀ {N}, CartanDualPairing b.A N → ∀ i j, b.A i j = -1 → ∃ k, R.ω k ≠ 0 ∧ R.ω k ⬝ᵥ μ = 0 := fun pairing2 i j q => by
    obtain ⟨v, v1, v2⟩ : ∃ v, LocalChartData3 b.A v ∧ v ⬝ᵥ μ = 0 := by
      by_contra! c
      have p := m.1 _ (isRoot_reflect (isRoot_single i) j)
      have := c _ (isRoot_reflect (isRoot_single i) j)
      have := c _ (isRoot_single i); have := c _ (isRoot_single j); have := abs_coord_le_one_of_minuscule m.1 i; have := abs_coord_le_one_of_minuscule m.1 j
      simp only [dot_reflection_swap, single_one_vecMul, row_apply, q, single_dotProduct, abs_le] at *
      omega
    obtain ⟨k, rfl⟩ := W.ex v1
    exact ⟨k, fun z => by simpa [z] using pairing2.norm_eq_two_of_isRoot v1, v2⟩
  have core := fun {N} (pairing2 : CartanDualPairing b.A N) i j q => firstRadius.hasSemisimpleEigenWitness_of_bounded_orthogonal (R := R) red.1 (fun z a c => red.2.1 z a fun y k => by
    rw [← lie_skew, c y k, neg_zero]) (fun I _ s => (IsSimple.eq_bot_or_eq_top (⟨I, fun {x z} a => s x trivial z a⟩ : LieIdeal ℂ 𝔤)).imp
      (congrArg LieSubmodule.toSubmodule) fun z _ _ => z.ge trivial) ne ⟨hBranchMem μ m, (hRootMem μ).2 m.1, m0⟩ (key pairing2 i j q).choose_spec
  have nm : ∀ {N}, CartanDualPairing b.A N → IsPositiveCartanRootData b.A (LocalChartData3 b.A) := fun pairing2 => ⟨hB.two, pairing2.pos, ⟨pairing2.norm_eq_two_of_isRoot, pairing2.isRoot_of_norm_eq_two⟩⟩
  have rc : ∀ P : (Fin r → ℤ) → Prop, (∀ i, P (Pi.single i 1)) → (∀ v i, P v → P (v - Pi.single i ((v ᵥ* b.A) i))) →
      ∀ v, LocalChartData3 b.A v → P v := fun P a c v => isRoot_induction a c
  have is : ∀ {n} {M : Matrix (Fin n) (Fin n) ℤ}, Is b.A M → Mᵀ = M → ∃ e : Fin r ≃ Fin n, b.A = M.submatrix e e ∧
      #{k | R.ω k = 0} = n ∧ ∃ N, CartanDualPairing b.A N := fun ⟨e, q⟩ s =>
    have q' := (reindex e e).eq_symm_apply.2 q
    ⟨e, q', W.card.trans ((Fintype.card_congr e).trans (Fintype.card_fin _)), exists_dualPairing hB (by rw [q']; exact congrArg (submatrix · e e) s)⟩
  obtain q | q | ⟨l, q⟩ := (minuscule_abelian_dichotomy r b.A _ hB (fun _ a => a.1) ⟨μ, m, m0⟩).resolve_left hHyp
  · obtain ⟨e, q, c, N, pairing2⟩ := is q (by decide)
    exact core pairing2 (e.symm 0) (e.symm 2) (by rw [q, submatrix_apply, e.apply_symm_apply, e.apply_symm_apply]; rfl) (.inl ⟨_, _,
      exponent_vector_of_e6_e7_data e6_weight_system.1 e (by rw [← q]; exact nm pairing2) (by rw [← q]; exact rc) W.mem_roots_map_of_eval_eq_zero (fun _ => W.ex) W.inj c
      (.inl ⟨rfl, rfl, by rw [e6_weight_system.2]⟩)⟩)
  · obtain ⟨e, q, c, N, pairing2⟩ := is q (by decide)
    exact core pairing2 (e.symm 0) (e.symm 2) (by rw [q, submatrix_apply, e.apply_symm_apply, e.apply_symm_apply]; rfl) (.inl ⟨_, _,
      exponent_vector_of_e6_e7_data e7_weight_system.1 e (by rw [← q]; exact nm pairing2) (by rw [← q]; exact rc) W.mem_roots_map_of_eval_eq_zero (fun _ => W.ex) W.inj c
      (.inr ⟨rfl, rfl, by rw [e7_weight_system.2]⟩)⟩)
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 + 3 := ⟨r - 4, by omega⟩
  obtain ⟨d, hD⟩ := cartanD_factorization (n + 1)
  generalize normProduct (n + 1) = M₀ at d hD
  obtain ⟨e, q, -, N, pairing2⟩ := is q (by rw [d, transpose_mul, transpose_transpose])
  refine core pairing2 (e.symm 0) (e.symm 1) (by simp [q, CartanMatrix.D]) (.inr ?_)
  have q' : b.A = M₀.submatrix e id * (M₀.submatrix e id)ᵀ := by rw [q, d]; rfl
  have hVecMulSubmatrix : ∀ v, (v ∘ e) ᵥ* M₀.submatrix e id = v ᵥ* M₀ := fun v => by
    rw [submatrix_vecMul_equiv, Function.comp_assoc, e.self_comp_symm]; rfl
  obtain ⟨P, p1, p2, hTwoPowLe, ⟨ϖ, hResidueLift, hQuintic⟩, hQuinticImage⟩ := exists_int_mul_isIntegral (M := M₀.submatrix e id) (ρ := LocalChartData3 b.A) (O := IsInvariantFamily b.A) (fun P ϖ m o a c => by
    rw [← q'] at c
    induction o with
    | z => exact a
    | s m i _ h => exact c m i h) (by rw [← q']; exact nm pairing2) 0 fun i j => let ⟨⟨v, a⟩, w, c⟩ := hD i j
      ⟨⟨_, (hVecMulSubmatrix v).trans a⟩, _, (hVecMulSubmatrix w).trans c⟩
  have hGramSymm : ∀ {ϖ}, ϖ ≠ 0 ∧ BoundedByRoots (LocalChartData3 b.A) ϖ → isNonzeroMinuscule b.A ϖ := fun a => ⟨a.1, pairing2.sym.symm ▸ a.2⟩
  obtain ⟨x, x1, hNotAbc2⟩ : ∃ x ∈ realizedDominantWeights b 𝔥, ¬ ExplicitAbc b.A _ x := by_contra fun c => hHyp ⟨_, hGramSymm hTwoPowLe, fun x a => by_contra fun n => c ⟨x, a, n⟩⟩
  obtain ⟨x', hXMem, hNotAbc⟩ : ∃ x ∈ realizedDominantWeights b 𝔥, ¬ ExplicitAbc b.A _ x := by_contra fun c => hHyp ⟨_, hGramSymm hResidueLift, fun x a => by_contra fun n => c ⟨x, a, n⟩⟩
  refine ⟨{x | x ∈ R.T 𝔥 ∧ IsBoundedVector R.ω x ∧ Even (P 0 ⬝ᵥ x)}, fun _ a => a.1, ⟨x, ⟨hBranchMem x x1, (hRootMem x).2 x1.1, (hQuinticImage x x1.1).1 hNotAbc2⟩,
    fun z => hNotAbc2 fun _ _ _ _ => by simp [z]⟩, fun _ a => a.2.1, fun v y ⟨e, f, t⟩ x a c => ⟨sub_mem a.1 (zsmul_mem t.pairsIntegrally.1 _), c, ?_⟩,
    cartan_le_of_span_cover p1 (fun x a => ⟨a.1, (hQuinticImage x ((hRootMem x).1 a.2.1)).2 a.2.2⟩) (hBranchMem x' hXMem) (hQuintic x' hXMem.1 hNotAbc)⟩
  obtain ⟨s, ρ, s1, s2, hSpec⟩ := M.defining_matrix_height_bound6 𝔤 H _ b _ (hGramSymm hTwoPowLe)
  rw [dotProduct_sub, dotProduct_smul]
  refine a.2.2.sub (Even.mul_left (even_pairing_of_sl2_triple p1 p2 s2 (h := b.h) (fun v => ?_) (o := Pi.single ⟨0, (s1 0).2 .z⟩ 1) (by simp)
    (fun j => ?_) t.t) _)
  · rw [← q', va _ _ (rootValues_sum_smul_coroot (b := b) v), AddSubmonoidClass.coe_finset_sum]; rfl
  rw [← (b.sl2 j).lie_e_f, s2, (hSpec j).2, (hSpec j).1]
  refine (congrArg (· *ᵥ _) (M.raising_bracket_self_diagonal hB.two (fun m o i => (s1 _).2 (.s m i ((s1 _).1 o)))
    (fun m o => M.abs_coord_le_one (hGramSymm hTwoPowLe).2 ((s1 _).1 o)) j)).trans ?_
  rw [diagonal_mulVec_single, zero_vecMul, sub_zero, ← Pi.single_smul, smul_eq_mul]

end PureShimura2.LT.R
