/- Reading edition
Constructs bounded subspaces in doubled data, defines paired admissibility witnesses, and
proves that the distinguished locus and its dimension remain constant along vertical
fibers.
-/

import P.Shimura.P.ProductSquaringOfApproximationData
import P.MixedShimura.B.BoundedLieAlgebrasForCornerTranslates
import P.PureShimura.C.CellProjectionsAndSlTwoFrames

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.J
open PureShimura2 PureShimura2.L MixedShimura3.L MixedDatum Matrix Polynomial
open PureShimura2.LinearGroup.isChartPlace (hJT concatLinear pair2 action_pair_concat mem_congruence_product_iff exists_concat_eq concat_inj_iff concat_add cast_append concat_mem_domain_iff)
open PureShimura2.LinearGroup.HeightBoundedSubspaces (exists_eval_le_pow mono indicator2)
open MixedShimura2 (reindexedBlockDiagonal modular_uniform_below_budget FixesLowVectors)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {E E₂ : Datum2} {e : Fin E.n ⊕ Fin E.n ≃ Fin E₂.n} (q : LinearGroup.IsProductDatum e)
include q
theorem exists_bounded_normalizer_pair {U : RationalSubspace E.n} (s : E.Sub U) {X : ℕ} (h : LinearGroup.SpannedByBounded U X) (h' : LinearGroup.SpannedByBounded (LinearGroup.commutatorPreimage E U U) X) : ∃ G, E₂.Sub G ∧ LinearGroup.SpannedByBounded G X ∧
    ∀ a b, hJT e a b ∈ project2 G ↔ (∀ x ∈ U, ad E.L ℝ b *ᵥ countable_algebraicClosure_rat x ∈ project2 U) ∧ a - b ∈ project2 U := by
  let G := scaledBoxBudget (e ∘ .inr) (norm2 E U U) ⊓ U.comap (LinearMap.funLeft ℚ ℚ (e ∘ .inl) - LinearMap.funLeft ℚ ℚ (e ∘ .inr))
  have m : ∀ a b, hJT e a b ∈ G ↔ b ∈ norm2 E U U ∧ a - b ∈ U := fun a b => by
    show LinearGroup.prob e a b ∘ (e ∘ .inr) ∈ norm2 E U U ∧ LinearGroup.prob e a b ∘ (e ∘ .inl) - LinearGroup.prob e a b ∘ (e ∘ .inr) ∈ U ↔ _
    rw [paired_vector_comp_left, paired_vector_comp_right]
  have t : LinearGroup.commutatorPreimage E U U = norm2 E U U := Submodule.ext fun a => by
    simp only [LinearGroup.commutatorPreimage, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply]
    exact forall₂_congr fun x _ => by rw [ad_mul_vec_antisymm, neg_mem_iff]
  rw [t] at h'
  refine ⟨G, fun a u b v => ?_, fun z u => ?_, fun a b => ?_⟩
  · obtain ⟨⟨a, a', rfl⟩, b, b', rfl⟩ := And.intro (exists_concat_eq e a) (exists_concat_eq e b)
    rw [m] at u v
    rw [LinearGroup.isChartPlace.ad_concat_mulVec q, m]
    refine ⟨transporter_sub_of_le le_rfl _ u.1 _ v.1, ?_⟩
    convert add_mem (s _ u.2 _ v.2) (sub_mem (u.1 _ v.2) (v.1 _ u.2)) using 1
    rw [ad_mul_vec_antisymm b']
    simp only [ad_sub, sub_mulVec, mulVec_sub]; abel
  · obtain ⟨a, b, rfl⟩ := exists_concat_eq e z
    rw [m] at u
    rw [show hJT e a b = hJT e (a - b) 0 + hJT e b b by rw [concat_add, sub_add_cancel, zero_add]]
    let W := Submodule.span ℚ {x ∈ G | ∃ a, x = matrixCentralizer a ∧ ∀ i, |a i| ≤ X}
    exact W.add_mem (indicator2 (W := W.comap (concatLinear ℚ e ∘ₗ LinearMap.inl ℚ _ _)) h (fun c k o => Submodule.subset_span
        ⟨(m _ _).2 ⟨zero_mem _, by simpa using k⟩, hJT e c 0, by rw [cast_append]; rfl, N.forall_sumCombine_iff (P := (|·| ≤ (X : ℤ))) o (by simp)⟩) u.2)
      (indicator2 (W := W.comap (concatLinear ℚ e ∘ₗ LinearMap.id.prod LinearMap.id)) h' (fun c k o => Submodule.subset_span
        ⟨(m _ _).2 ⟨k, by simp⟩, hJT e c c, by rw [cast_append]; rfl, N.forall_sumCombine_iff (P := (|·| ≤ (X : ℤ))) o o⟩) u.1)
  · rw [← mem_realSpan_transporter_iff]
    simp only [mem_real_span_iff_rho_add_central, ← forall_and]
    refine forall_congr' fun φ => ?_
    rw [show φ ∘ hJT e a b = hJT e (φ ∘ a) (φ ∘ b) from comp_paired_vector φ, m, show φ ∘ (a - b) = φ ∘ a - φ ∘ b from funext fun i => φ.map_sub _ _]
theorem exists_polynomial_pair_bound (x : LieAndAnalyticInputs) (scaleChain : LinearGroup.BlockStatementFamily) : ∃ c : ℕ, ∀ (N : ℕ) y y', levelPowerOperator E N y y' → ∃ G, E₂.IsAdmissibleExtension G (hJT e y' y) ∧ (∃ N' ≤ (N + 2) ^ c, E₂.PrimePowerOrbitLocalSpec G N') ∧
    ∀ w, E₂.IsAdmissibleExtension G (hJT e y' w) → w ∈ E.subspaceSlice (E.partner y) y := by
  obtain ⟨c, PP, hc, R⟩ := x.red E
  obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro (scaleChain E) (scaleChain E₂)
  choose C1 h1 using fun P : IntGL E.n => LinearGroup.EffectiveHeightBounds4.exists_cell_projection_bound x.exists_cell_projection_bound P hc
  obtain ⟨k, hk⟩ := exists_eval_le_pow (((C (PP.sup C1) * .X ^ 2 + 2) ^ a + C (PP.sup C1) * .X ^ 2 + 2) ^ b)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at hk
  refine ⟨k, ?_⟩
  rintro N y _ ⟨U, n, ⟨o, -⟩, hm, d, nN, η, hη, v, m, rfl⟩
  obtain ⟨γ, hγ, P, hP, r⟩ := R y o.1
  have g := (((x.lv E 3).1 γ).1 hγ).1
  obtain ⟨o', t, -⟩ := PrimeFiltrationFamily.translateWitt x.lv x.map_arithmeticAction2 g o
  have l := Finset.le_sup (f := C1) hP
  have s1 := mono (Y := PP.sup C1 * N ^ 2) (h1 P _ _ n r o' (PrimeFiltrationFamily.projection_level_map_aut g d)).1 (by gcongr; exact_mod_cast nN)
  obtain ⟨G, g1, g2, hComp10⟩ := exists_bounded_normalizer_pair q o'.2.1 (mono s1 (Nat.le_add_left _ _)) (mono ((ha _ _ s1).2 _ s1).2 (Nat.le_add_right _ _))
  have m' := t.le ⟨v, m, rfl⟩
  have ad : E₂.IsAdmissibleExtension G (hJT e (act2 γ v) (act2 γ y)) := ⟨(concat_mem_domain_iff q _ _).2 ⟨m'.1, o'.1⟩, g1, (hComp10 _ _).2 ⟨o'.2.2, m'.2⟩⟩
  obtain ⟨N', nb, hNb⟩ := (hb _ _ g2).1 _ (compatible_of_admissible ad)
  have p := (((x.lv E₂ 3).1 _).1 ((mem_congruence_product_iff q x.lv dvd_rfl _).2 ⟨_, mul_mem hη (inv_mem hγ), _, inv_mem hγ, rfl⟩)).1
  have e1 : act2 (pair2 e (η * γ⁻¹) γ⁻¹) (hJT e (act2 γ v) (act2 γ y)) = hJT e (act2 η v) y := by
    rw [action_pair_concat, ← PrimeFiltrationFamily.arithmeticAction_mul_apply, ← PrimeFiltrationFamily.arithmeticAction_mul_apply, inv_mul_cancel_right, inv_mul_cancel, PrimeFiltrationFamily.arithmeticAction_one_apply]
  have neg_one_zpow_mul_self3 := (PrimeFiltrationFamily.translateWitt x.lv x.map_arithmeticAction2 p (compatible_of_admissible ad)).1
  refine ⟨_, e1 ▸ ⟨neg_one_zpow_mul_self3.1, neg_one_zpow_mul_self3.2.1, PrimeFiltrationFamily.arithmetic_action_mem_mapped_span ad.2.2⟩, ⟨N', nb.trans (hk _), PrimeFiltrationFamily.projection_level_map_aut p hNb⟩, fun w u => ?_⟩
  have u1 := PrimeFiltrationFamily.arithmetic_action_mem_mapped_span (γ := (pair2 e (η * γ⁻¹) γ⁻¹)⁻¹) u.2.2
  have e2 : hJT e (act2 η v) w = act2 (pair2 e (η * γ⁻¹) γ⁻¹) (hJT e (act2 γ v) (act2 γ w)) := by
    rw [action_pair_concat, ← PrimeFiltrationFamily.arithmeticAction_mul_apply, ← PrimeFiltrationFamily.arithmeticAction_mul_apply, inv_mul_cancel_right, inv_mul_cancel, PrimeFiltrationFamily.arithmeticAction_one_apply]
  rw [map_inverse_map_eq_self, e2, ← PrimeFiltrationFamily.arithmeticAction_mul_apply, inv_mul_cancel, PrimeFiltrationFamily.arithmeticAction_one_apply] at u1
  have hWidthBound := ((concat_mem_domain_iff q _ _).1 u.1).2
  obtain ⟨w', periodVector3, hWPrime⟩ := t.ge (show act2 γ w ∈ _ from ⟨PrimeFiltrationFamily.arithmetic_action_mem_domain g hWidthBound, by simpa using sub_mem m'.2 ((hComp10 _ _).1 u1).2⟩)
  have := congrArg (act2 γ⁻¹) hWPrime
  rw [← PrimeFiltrationFamily.arithmeticAction_mul_apply, ← PrimeFiltrationFamily.arithmeticAction_mul_apply, inv_mul_cancel, PrimeFiltrationFamily.arithmeticAction_one_apply, PrimeFiltrationFamily.arithmeticAction_one_apply] at this
  exact locus_mono hm (this ▸ periodVector3)
end
variable {g r M : ℕ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} {p z : B.P r} (a : OptimalSubvarietyInputs) (l1 : SpecialSubvarietyAxioms) (hyPolar : MixedShimura2.Special2.depth4 𝔲)
theorem mono7 {l : B.L r} {N N' : ℕ} (h : SizeAtMost2 l N) (u : N ≤ N') : SizeAtMost2 l N' := ⟨MixedShimura2.budget_mono2 h.1 u, h.2.imp fun _ v => ⟨v.1.trans u, v.2⟩⟩
def hasBoundedPairWitness {B₂ : MixedDatum (g + g)} (e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n) (𝔲 : MixedShimura2.Sub r) (s : B.P r) (N : ℕ) (p : B.P r) : Prop :=
  ∃ l, IsAdmissibleExtension l (blockDiagonalPair e s p) ∧ SizeAtMost2 l N ∧ ∀ z ∈ B.X r, IsAdmissibleExtension l (blockDiagonalPair e s z) → z ∈ pairedLocus (specialHull 𝔲 p) p
include a l1 hyPolar
theorem target_matches (h : p ∈ B.X r) (u : z ∈ pairedLocus (specialHull 𝔲 p) p) (m : hFinMod (specialHull 𝔲 p) p ≤ hFinMod (specialHull 𝔲 z) z) : pairedLocus (specialHull 𝔲 p) p = pairedLocus (specialHull 𝔲 z) z := by
  have L := (l1 g r B).2
  obtain ⟨n, k⟩ := (L _ p).1 ((l1 g r B).1 𝔲 hyPolar p h).1
  obtain ⟨n1, neg_one_zpow_mul_self3, hSubLe7, -⟩ := ((L _ p).2 n).2.2.1 z u
  have le := canonical_le_of_admissible (𝔲 := 𝔲) a ((k z).1 u) le_sup_right
  rw [← neg_one_zpow_mul_self3]
  exact ((((L _ z).2 n1).2.2.2 _ ((L _ z).1 ((l1 g r B).1 𝔲 hyPolar z (((L _ p).2 n).2.1 u)).1).1).2.2.2.2
    (by rwa [inf_eq_right.2 le, hSubLe7])).antisymm (slice_mono2 le)
theorem vertical_locus_preserves_hull_and_dim (h : p ∈ B.X r) (u : z ∈ pairedLocus (modular_uniform_below_budget g 𝔲, ⊥) p) : z ∈ B.X r ∧ pairedLocus (specialHull 𝔲 z) z = pairedLocus (specialHull 𝔲 p) p ∧
    hFinMod (specialHull 𝔲 z) z = hFinMod (specialHull 𝔲 p) p := by
  have L := (l1 g r B).2
  have k : ∀ p ∈ B.X r, ∀ z ∈ pairedLocus (modular_uniform_below_budget g 𝔲, ⊥) p, z ∈ pairedLocus (specialHull 𝔲 p) p ∧ specialHull 𝔲 z ≤ specialHull 𝔲 p := fun p h z u =>
    (and_iff_left_of_imp fun v => canonical_le_of_admissible a ((((L _ p).1 ((l1 g r B).1 𝔲 hyPolar p h).1).2 z).1 v) le_sup_right).2
      (slice_mono2 ⟨le_sup_right, bot_le⟩ u)
  obtain ⟨n1, neg_one_zpow_mul_self3, hSubLe7, -⟩ := (L _ p).2 ((l1 g r B).1 𝔲 hyPolar p h).2.1
  rw [(k p h z u).2.antisymm (k z (neg_one_zpow_mul_self3 u) p ((hSubLe7 z u).2.1.ge n1)).2]
  obtain ⟨-, hZCond, hZBound, -⟩ := ((L _ p).2 ((L _ p).1 ((l1 g r B).1 𝔲 hyPolar p h).1).1).2.2.1 z (k p h z u).1
  exact ⟨neg_one_zpow_mul_self3 u, hZCond, hZBound⟩
theorem exists_degree_bound (x : LieAndAnalyticInputs) (y : AuxiliaryConstructionInputs) (trace_mul_neg : frameTransportUnderBasisChange) (two : ProductCompatibility4) {B₂ : MixedDatum (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (q : LinearGroup.IsProductDatum e) :
    ∃ c : ℕ, ∀ (N : ℕ), ∀ s ∈ B.X r, ∀ p ∈ B.X r, MixedShimura2.Special2.smallAdmissibleCorrespondence 𝔲 N s.1 p.1 → levelPowerOperator B.E N (B.flipFirstBlock p) (B.flipFirstBlock s) → ∀ z ∈ pairedLocus (modular_uniform_below_budget g 𝔲, ⊥) p,
      ∀ γ₁ γ, FixesLowVectors γ₁ → FixesLowVectors γ → ∀ δ₁ ∈ B.D.level2 3, ∀ δ ∈ B.D.level2 3, hasBoundedPairWitness e 𝔲 (modularAction γ₁ δ₁ s) ((N + 2) ^ c) (modularAction γ δ z) := by
  obtain ⟨E₂, e₂, q₂⟩ := y.pd B.E B.E
  obtain ⟨c, hc⟩ := exists_polynomial_pair_bound q₂ x y.scaleChain
  obtain ⟨-, c', hCPrime⟩ := two g r B B B₂ e E₂ e₂ q q₂
  obtain ⟨N₀, hNZero⟩ := MixedShimura2.N.exists_bounded_lie_for_blockSum_translates (g := g) a.G a.l hyPolar g r
  obtain ⟨k, hk⟩ := exists_eval_le_pow (((.X + 2) ^ c + 2) ^ c' + (.X + C N₀))
  simp only [eval_add, eval_pow, eval_C, eval_X, eval_ofNat] at hk
  refine ⟨k, ?_⟩
  rintro N s hs p hp ⟨𝔮, n, nN, a1, a2, a3⟩ nb z hz γ₁ γ i₁ i δ₁ d₁ δ d
  obtain ⟨G, g1, ⟨n', g2, hComp10⟩, hGSpec⟩ := hc N _ _ nb
  obtain ⟨U, u1, hUSpec⟩ := hCPrime G
  obtain ⟨n₂, hN2, u4⟩ := u1 _ _ (compatible_of_admissible g1) hComp10
  obtain ⟨𝔥, h1, h2⟩ := hNZero 𝔮 _ n a1 a2
  obtain ⟨hA, hB, -⟩ := vertical_locus_preserves_hull_and_dim a l1 hyPolar hp hz
  have hMem : IsAdmissibleExtension (𝔥, U) (blockDiagonalPair e s z) := (hUSpec 𝔥 s z).2 ⟨(h2 _ hs.1 _ hA.1).2 ⟨p.1, ⟨hp.1, by simpa using neg_mem hz.1.2⟩, a1⟩,
    by rwa [sub_eq_zero.1 (real_span_bot.le hz.2.2)]⟩
  have hBound : SizeAtMost2 (B := B₂) (𝔥, U) ((N + 2) ^ k) := ⟨MixedShimura2.budget_mono2 h1 (((Nat.add_le_add_right (by exact_mod_cast nN) _).trans le_add_self).trans (hk N)),
    n₂, ((hN2.trans (by gcongr)).trans le_self_add).trans (hk N), u4⟩
  obtain ⟨γ₂, i₂, -, e1⟩ := (a.l.orbitEquiv g r g r).2.1 γ₁ γ i₁ i
  have e2 : ∀ w ∈ B.X r, modularAction γ₂ (pair2 e δ₁ δ) (blockDiagonalPair e s w) = blockDiagonalPair e (modularAction γ₁ δ₁ s) (modularAction γ δ w) := fun w h =>
    Prod.ext (e1 _ hs.1 _ h.1) (action_pair_concat _ _ _ _)
  obtain ⟨_, -, -, -, t⟩ := (trace_mul_neg _ (r + r) B₂).1 γ₂ i₂ _ ((mem_congruence_product_iff q x.lv dvd_rfl _).2 ⟨_, d₁, _, d, rfl⟩)
  obtain ⟨l, -, -, t1, t2⟩ := t (𝔥, U)
  have L := (l1 _ (r + r) B₂).2
  obtain ⟨n1, neg_one_zpow_mul_self3⟩ := (L _ _).1 hMem
  obtain ⟨-, hT2, hT3, -⟩ := t2 _ n1
  refine ⟨l, e2 z hA ▸ hT2 hMem, t1 _ hBound, fun w h u => ?_⟩
  have hWidthBound := (modular_action_preserves_canonical trace_mul_neg l1 hyPolar (MixedShimura2.fixes_low_inv a.l i) (inv_mem d) h).1
  have periodVector3 := action_inv_cancel4 a (MixedShimura2.fixes_low_inv a.l i) δ⁻¹ h
  rw [inv_inv, inv_inv] at periodVector3
  obtain ⟨v, v1, v2⟩ := hT3.ge ((((L _ _).1 (hT2 hMem)).2 _).2 u)
  have v3 := congrArg (modularAction γ₂⁻¹ (pair2 e δ₁ δ)⁻¹) v2
  rw [action_inv_cancel4 a i₂ _ (((L _ _).2 n1).2.1 v1), ← periodVector3, ← e2 _ hWidthBound, action_inv_cancel4 a i₂ _ ⟨((a.l.orbitEquiv g r g r).1 _ _).1.2 ⟨hs.1, hWidthBound.1⟩,
    (concat_mem_domain_iff q _ _).2 ⟨hs.2, hWidthBound.2⟩⟩] at v3
  obtain ⟨hV1, hV2⟩ := (hUSpec 𝔥 s _).1 (v3 ▸ (neg_one_zpow_mul_self3 v).1 v1)
  obtain ⟨T, v6, hT⟩ := (h2 _ hs.1 _ hWidthBound.1).1 hV1
  refine (modular_action_preserves_canonical trace_mul_neg l1 hyPolar i d hA).2.1.le ⟨_, hB.ge ⟨⟨hWidthBound.1, ?_⟩, hGSpec _ hV2⟩, periodVector3⟩
  simpa [specialHull] using sub_mem (a3 _ (MixedShimura2.mem_own_lie_domain _ hs.1) T v6.1 hT).2 (MixedShimura2.complex_lie_span_mono le_sup_right v6.2)
end MixedShimura3.J
