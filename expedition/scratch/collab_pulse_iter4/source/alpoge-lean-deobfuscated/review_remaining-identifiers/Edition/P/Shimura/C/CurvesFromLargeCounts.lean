/- Reading edition
Defines a hypothesis producing analytic curves with transcendence bounds whenever too many
points satisfy given equations, and derives it from product approximation data via the
doubled embedding.
-/

import P.Shimura.P.PairedLocusWitnessesAndFiberInvariance

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.J
open PureShimura2 MixedShimura3.L MixedDatum Siegel2.F Matrix Metric MvPolynomial
open PureShimura2.LinearGroup.isChartPlace (concat_left_part concat_right_part concat_mem_domain_iff co_base_concat concat_apply_equiv)
open Siegel2 (NonzeroScalarProportional IsHolomorphicAtIdentity HasTranscendenceDegreeAtMost)
open MixedShimura2 (reindexedBlockDiagonal modular_uniform_below_budget FixesLowVectors blockIndexEquiv EventuallyOnPositiveMultiples.mono EventuallyOnPositiveMultiples.conj2 toFiltration_smul2)
open MixedShimura2.N (subset_of_closed6 mem_closed_of_proportional projectively_equivalent_symm)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} {κ S : Type}

theorem mono6 {f : ℂ → κ → ℂ} {m n : ℕ} (h : HasTranscendenceDegreeAtMost m f) (u : m ≤ n) : HasTranscendenceDegreeAtMost n f := fun j =>
  let ⟨P, a, b⟩ := h (j ∘ Fin.castLE (Nat.succ_le_succ u))
  ⟨rename (Fin.castLE (Nat.succ_le_succ u)) P, fun e => a (rename_injective _ (Fin.castLE_injective _) (e.trans (map_zero _).symm)),
    fun t m => (eval_rename _ _ _).trans (b t m)⟩
theorem countable_group_pairs : Countable (Siegel2.SubFamily (g + r) × IntGL B.D.n) :=
  have : Countable (Siegel2.MatrixFamily (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  have : Countable (SquareMatrix B.D.n ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  have : Countable (IntGL B.D.n) := Units.val_injective.countable
  inferInstance
def densityProperty (Θ : B.P r → κ → ℂ) (𝔲 : MixedShimura2.Sub r) (PP : Finset (IntGL B.D.n)) (c : ℝ) (Q : S → ℕ → B.P r → Prop) : Prop :=
  ∀ (f : Finset (MvPolynomial κ ℂ)) (ε : ℝ), (∀ P ∈ f, ∃ e, P.IsHomogeneous e) → 0 < ε → ∃ C : ℝ, ∀ s (k N : ℕ) (F : Finset (B.P r)),
    1 ≤ N → (∀ p ∈ F, LevelFunction PP c p ∧ (∀ P ∈ f, eval (Θ p) P = 0) ∧ hFinMod (specialHull 𝔲 p) p = k ∧ Q s N p) → C * (N : ℝ) ^ ε < F.card →
    ∃ x : ℂ → B.P r, LocalModelGrowth x ∧ x 0 ∈ F ∧ (∀ t ∈ ball (0 : ℂ) 1, ∀ P ∈ f, eval (Θ (x t)) P = 0) ∧
      ∀ l, TorsionMatrixCompatibility l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ pairedLocus l (x 0)) → HasTranscendenceDegreeAtMost (1 + hFinMod (l ⊓ specialHull 𝔲 (x 0)) (x 0)) fun t => lexKey (x t)
theorem LevelFunction.mem_hom_iff_intertwines {PP c} {p : B.P r} (h : LevelFunction PP c p) : p ∈ B.X r := ⟨h.1.1, h.2.elim fun _ u => u.2.1⟩
variable (a : OptimalSubvarietyInputs) (x₀ : LieAndAnalyticInputs) (trace_mul_neg : frameTransportUnderBasisChange) (l1 : SpecialSubvarietyAxioms) (hyPolar : MixedShimura2.Special2.depth4 𝔲) {PP : Finset (IntGL B.D.n)} {c : ℝ}
include a l1 hyPolar
theorem curveFromCount_of_localApprox {Θ : B.P r → κ → ℂ} (h : ∀ (β : Type) [Fintype β] δ ε, 0 < ε → HasZeroEstimate Θ β δ ε {p | LevelFunction PP c p}) :
    densityProperty Θ 𝔲 PP c fun (_ : Unit) N p => ∃ l, IsAdmissibleExtension l p ∧ SizeAtMost2 l N ∧ pairedLocus l p ⊆ pairedLocus (specialHull 𝔲 p) p := fun f ε hf hε => by
  choose e he using fun P : f => hf P P.2
  obtain ⟨δ, hδ⟩ := Finite.exists_le e
  refine (h f δ ε hε).imp fun C h _ k N F n1 hF hc => ?_
  choose! l b1 b2 first_index_card_le_two_pow_T using fun p m => (hF p m).2.2.2
  obtain ⟨_, m, p', m', u, x, u1, rfl, hLeMul3, hEvalIff2⟩ := h N F l (↑) n1 (fun P => ⟨_, hδ P, he P⟩)
    (fun p m => ⟨(hF p m).1, b1 p m, b2 p m, fun P => (hF p m).2.1 P P.2⟩) hc
  have L := (l1 g r B).2
  obtain ⟨neg_one_zpow_mul_self3, hSubLe7, -⟩ := ((L _ _).2 ((L _ _).1 (b1 p' m')).1).2.2.1 _ u
  refine ⟨x, u1, m, fun t w P v => hLeMul3 t w ⟨P, v⟩, fun k v w => mono6 (hEvalIff2 k v w) (Nat.add_le_add_left ?_ 1)⟩
  obtain ⟨⟨v1, v2⟩, v3, hScaleEq22⟩ := And.intro (inf_compatible_and_locus_inter a v neg_one_zpow_mul_self3) (inf_compatible_and_locus_inter a v ((L _ _).1 ((l1 g r B).1 𝔲 hyPolar _ (hF _ m).1.mem_hom_iff_intertwines).1).1)
  refine dim_le_of_slice_subset l1 v1 v3 ?_
  rw [v2, hScaleEq22, hSubLe7, ← target_matches a l1 hyPolar (hF _ m').1.mem_hom_iff_intertwines (first_index_card_le_two_pow_T p' m' u) ((hF _ m').2.2.1.trans (hF _ m).2.2.1.symm).le]
  exact Set.inter_subset_inter_right _ (first_index_card_le_two_pow_T p' m')
omit l1 hyPolar
variable {B₂ : MixedDatum (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (q : LinearGroup.IsProductDatum e) [Fintype κ] {θ : Vec2 B.D.n ℝ → κ → ℂ} {𝒯 blockFamily2}
omit a in
theorem pairEmbed_injective {s p s' p' : B.P r} (h : blockDiagonalPair e s p = blockDiagonalPair e s' p') : s = s' ∧ p = p' :=
  let ⟨u, v⟩ := pair_injective (congrArg Prod.fst h)
  let ⟨u', v'⟩ := (LinearGroup.isChartPlace.concat_inj_iff _ _ _ _).1 (congrArg Prod.snd h)
  ⟨Prod.ext u u', Prod.ext v v'⟩
include q
theorem frameEquations {α : Type} [Fintype α] {η : Siegel2.CoordinateFamily (g + r) → α → ℂ} (n1 : ∀ T ∈ MixedShimura2.siegelBlockMatrices g r, η T ≠ 0) (s1 : ∀ T ∈ MixedShimura2.siegelBlockMatrices g r,
    ∀ T' ∈ MixedShimura2.siegelBlockMatrices g r, NonzeroScalarProportional (η T) (η T') → ∃ γ ∈ MixedShimura2.degree_closure_realization g r M, T' = Siegel2.act2 γ.1 T) (hb : B.D.Base M θ blockFamily2) {f : Finset (MvPolynomial (α × κ) ℂ)} (hf : ∀ P ∈ f, ∃ e, P.IsHomogeneous e) :
    ∃ (β : Type) (_ : Fintype β) (δ : ℕ), ∀ s ∈ B.X r, ∃ f₂ : β → MvPolynomial _ ℂ, (∀ k, ∃ e ≤ δ, (f₂ k).IsHomogeneous e) ∧
      (∀ p, (∀ P ∈ f, eval (stateAt η θ p) P = 0) → ∀ k, eval (stateAt (productTheta η) (LinearGroup.stateAt e θ θ) (blockDiagonalPair e s p)) (f₂ k) = 0) ∧
      ∀ z ∈ B₂.X (r + r), (∀ k, eval (stateAt (productTheta η) (LinearGroup.stateAt e θ θ) z) (f₂ k) = 0) → ∃ s' ∈ B.X r, ∃ p ∈ B.X r, z = blockDiagonalPair e s' p ∧
        (∃ γ : Siegel2.SubFamily (g + r) × IntGL B.D.n, modularAction γ.1 γ.2 s = s') ∧ ∀ P ∈ f, eval (stateAt η θ p) P = 0 := by
  choose d hd using fun P : f => hf P P.2
  obtain ⟨δ, hδ⟩ := Finite.exists_le d
  obtain ⟨ι, e1⟩ : ∃ ι : α × κ → α × κ → _, ∀ (s p : B.P r) i j, stateAt (productTheta η) (LinearGroup.stateAt e θ θ) (blockDiagonalPair e s p) (ι i j) =
      stateAt η θ s i * stateAt η θ p j := ⟨fun i j => (some (i.1, j.1), i.2, j.2), fun s p i j => by
    simp only [stateAt, blockDiagonalPair, productTheta, firstBlock_blockDiag, secondBlock_blockDiag, LinearGroup.stateAt, paired_vector_apply_left, paired_vector_apply_right, Option.elim]
    ring⟩
  have e2 : ∀ (s p : B.P r) i (P : f), eval (stateAt (productTheta η) (LinearGroup.stateAt e θ θ) (blockDiagonalPair e s p)) (rename (ι i) P.1) =
      stateAt η θ s i ^ d P * eval (stateAt η θ p) P.1 := fun s p i P => by
    rw [eval_rename, show stateAt (productTheta η) (LinearGroup.stateAt e θ θ) (blockDiagonalPair e s p) ∘ ι i = stateAt η θ s i • stateAt η θ p from funext (e1 s p i), toFiltration_smul2 (hd P)]
  have n0 : ∀ p ∈ B.X r, ∃ i, stateAt η θ p i ≠ 0 := fun p h =>
    let ⟨i, u⟩ := Function.ne_iff.1 (n1 _ h.1); let ⟨j, v⟩ := Function.ne_iff.1 (hb.model.ne _ h.2); ⟨(i, j), mul_ne_zero u v⟩
  refine ⟨(κ × κ) ⊕ ((α × κ) × f) ⊕ (α × κ) × (α × κ) × α × κ, inferInstance, δ + 1, fun s hs => ⟨Sum.elim (fun j => X (none, j)) (Sum.elim
      (fun i => rename (ι i.1) i.2.1) fun i => C (stateAt η θ s i.1) * X (ι i.2.1 i.2.2) - C (stateAt η θ s i.2.1) * X (ι i.1 i.2.2)),
    ?_, fun p m => ?_, ?_⟩⟩
  · rintro (j | i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr]
    exacts [⟨1, le_add_self, isHomogeneous_X _ _⟩, ⟨_, (hδ i.2).trans le_self_add, (hd i.2).rename_isHomogeneous⟩,
      ⟨1, le_add_self, (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)⟩]
  · rintro (j | i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr, map_sub, map_mul, eval_C, eval_X, e1]
    · simp only [stateAt, productTheta, blockDiagonalPair, firstBlock_blockDiag, secondBlock_blockDiag, Option.elim, if_true, zero_mul]
    · rw [e2, m _ i.2.2, mul_zero]
    · ring
  rintro ⟨T, y⟩ w u
  obtain ⟨y, y', rfl⟩ := exists_paired_vector e y
  obtain ⟨v2, v3⟩ := (q.2.1 _ _).1 w.2
  obtain ⟨T, T', rfl⟩ : ∃ s p, T = reindexedBlockDiagonal s p := ⟨_, _, by_contra fun v => by
    obtain ⟨⟨i, hScaleEq22⟩, j, hCoordNe6⟩ := And.intro (Function.ne_iff.1 (hb.model.ne _ v2)) (Function.ne_iff.1 (hb.model.ne _ v3))
    have := u (.inl (i, j))
    rw [Sum.elim_inl, eval_X, stateAt, productTheta, Option.elim, if_neg v, one_mul] at this
    simp only [LinearGroup.stateAt, paired_vector_apply_left, paired_vector_apply_right] at this
    exact mul_ne_zero hScaleEq22 hCoordNe6 this⟩
  obtain ⟨hLeftComponent, hMemRight5⟩ := ((a.l.orbitEquiv g r g r).1 _ _).1.1 w.1
  change ∀ k, eval (stateAt _ _ (blockDiagonalPair e (T, y) (T', y'))) _ = 0 at u
  obtain ⟨⟨i, v1⟩, ⟨i', v6⟩, j, hJNe4⟩ := And.intro (n0 s hs) (And.intro (n0 (T, y) ⟨hLeftComponent, v2⟩) (n0 (T', y') ⟨hMemRight5, v3⟩))
  refine ⟨(T, y), ⟨hLeftComponent, v2⟩, (T', y'), ⟨hMemRight5, v3⟩, rfl, ?_, fun P m => ?_⟩
  · have hScaleEq22 : stateAt η θ (T, y) = (stateAt η θ (T, y) i / stateAt η θ s i) • stateAt η θ s := funext fun k => by
      have := u (.inr (.inr (i, k, j)))
      simp only [Sum.elim_inr, map_sub, map_mul, eval_C, eval_X, e1] at this
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff v1]
      exact mul_right_cancel₀ hJNe4 (by linear_combination this)
    obtain ⟨v6, hCoordNe6⟩ := orthogonal_of_tensor (u := η s.1) (v := θ s.2) ⟨_, fun v => v6 (by rw [hScaleEq22, v, zero_smul]; rfl), hScaleEq22⟩ (n1 _ hLeftComponent)
      (hb.model.ne _ v2)
    obtain ⟨⟨γ, -, hMemRight5⟩, γ', -, hJNe4⟩ := And.intro (s1 _ hs.1 _ hLeftComponent v6) ((hb.sep _ hs.2 _ v2).1 hCoordNe6)
    exact ⟨(γ, γ'), Prod.ext hMemRight5.symm hJNe4.symm⟩
  · have := u (.inr (.inl (i', ⟨P, m⟩)))
    rw [Sum.elim_inr, Sum.elim_inl, e2] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ v6)
include x₀
omit a in
theorem hAngle {z : ℂ → B₂.P (r + r)} (u : LocalModelGrowth z) {s p : B.P r} (u0 : z 0 = blockDiagonalPair e s p) {Q : B.P r → Prop} (h : ∀ t ∈ ball (0 : ℂ) 1,
    ∃ s' ∈ B.X r, ∃ p ∈ B.X r, z t = blockDiagonalPair e s' p ∧ (∃ γ : Siegel2.SubFamily (g + r) × IntGL B.D.n, modularAction γ.1 γ.2 s = s') ∧ Q p) : ∃ x : ℂ → B.P r, LocalModelGrowth x ∧
      p = x 0 ∧ (∀ t ∈ ball (0 : ℂ) 1, z t = blockDiagonalPair e s (x t) ∧ Q (x t)) ∧ ∀ n, HasTranscendenceDegreeAtMost n (fun t => lexKey (z t)) → HasTranscendenceDegreeAtMost n fun t => lexKey (x t) := by
  obtain ⟨φ, φ', k⟩ : ∃ φ φ' : _ → _, ∀ s ∈ B.X r, ∀ p ∈ B.X r, ∀ i, lexKey s i = lexKey (blockDiagonalPair e s p) (φ i) ∧ lexKey p i = lexKey (blockDiagonalPair e s p) (φ' i) :=
    ⟨Sum.map (Prod.map (blockIndexEquiv g r g r ∘ .inl) (blockIndexEquiv g r g r ∘ .inl)) (e ∘ .inl),
      Sum.map (Prod.map (blockIndexEquiv g r g r ∘ .inr) (blockIndexEquiv g r g r ∘ .inr)) (e ∘ .inr), fun s u p v => Sum.rec
        (fun i => ⟨congrFun₂ (firstBlock_blockDiag s.1 p.1).symm i.1 i.2, congrFun₂ (secondBlock_blockDiag s.1 p.1).symm i.1 i.2⟩) fun i =>
          ⟨((congrFun (co_base_concat q x₀.ch u.2 v.2) _).trans (concat_apply_equiv _ _ (.inl i))).symm,
            ((congrFun (co_base_concat q x₀.ch u.2 v.2) _).trans (concat_apply_equiv _ _ (.inr i))).symm⟩⟩
  choose! w hWidthBound x x1 d1 d2 d3 using h
  replace k : ∀ t ∈ ball (0 : ℂ) 1, ∀ i, lexKey (w t) i = lexKey (z t) (φ i) ∧ lexKey (x t) i = lexKey (z t) (φ' i) := fun t m => by
    rw [d1 t m]; exact k _ (hWidthBound t m) _ (x1 t m)
  have hLexKeyW : IsHolomorphicAtIdentity fun t => lexKey (w t) := fun i => (growth_coords_holomorphic u _).congr fun t m => (k t m i).1
  have hLexKeyX : IsHolomorphicAtIdentity fun t => lexKey (x t) := fun i => (growth_coords_holomorphic u _).congr fun t m => (k t m i).2
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  obtain ⟨hFirstEq, hSecondEq⟩ := pairEmbed_injective (u0.symm.trans (d1 0 z0))
  have := countable_group_pairs (B := B) (r := r)
  have hZEqOnBall : ∀ t ∈ ball (0 : ℂ) 1, z t = blockDiagonalPair e s (x t) := fun t m => by
    rw [d1 t m, eq_of_coords_eq2 x₀ (hWidthBound t m) (hWidthBound 0 z0) (funext fun i =>
      (Set.countable_range fun γ : Siegel2.SubFamily (g + r) × IntGL B.D.n => lexKey (modularAction γ.1 γ.2 s) i).isTotallyDisconnected _
        (Set.image_subset_iff.2 fun t w => (d2 t w).imp fun _ e => congrArg (lexKey · i) e)
        ((convex_ball _ _).isPreconnected.image _ (hLexKeyW i).continuousOn) ⟨t, m, rfl⟩ ⟨0, z0, rfl⟩), ← hFirstEq]
  exact ⟨x, ⟨⟨fun i => hLexKeyX (.inl i), fun t m => (x1 t m).1⟩, fun i => hLexKeyX (.inr i), fun t m => (x1 t m).2,
    u.2.2.2.imp fun t m => ⟨m.1, fun v => m.2 (by rw [hZEqOnBall t m.1, v, hZEqOnBall 0 z0])⟩⟩, hSecondEq, fun t m => ⟨hZEqOnBall t m, d3 t m⟩,
    fun n v j => (v (φ' ∘ j)).imp fun P o => ⟨o.1, fun t m => (congrArg (eval · P) (funext fun i => (k t m (j i)).2)).trans (o.2 t m)⟩⟩
include l1 hyPolar
theorem curveFromCount_of_product_approx (y₀ : AuxiliaryConstructionInputs) (two : ProductCompatibility4) (blockSumEmbedding : MixedShimura2.ThetaFamilyStructure g r M 𝒯) (hb : B.D.Base M θ blockFamily2) (h : ∀ (β : Type) [Fintype β] δ ε, 0 < ε →
      HasZeroEstimate (stateAt (productTheta (MixedShimura2.co M)) (LinearGroup.stateAt e θ θ)) β δ ε {z | ∃ s p : B.P r, LevelFunction PP c s ∧ LevelFunction PP c p ∧ z = blockDiagonalPair e s p}) :
    densityProperty (stateAt (MixedShimura2.co M) θ) 𝔲 PP c fun (s : {s : B.P r // LevelFunction PP c s}) => hasBoundedPairWitness e 𝔲 s.1 := fun f ε hf hε => by
  classical
  obtain ⟨E₂, e₂, q₂⟩ := y₀.pd B.E B.E
  obtain ⟨hTwoLeft, -⟩ := two g r B B B₂ e E₂ e₂ q q₂
  obtain ⟨β, _, δ, k⟩ := frameEquations a q (fun T h => let ⟨i, u⟩ := (blockSumEmbedding.off T h).2 none; Function.ne_iff.2 ⟨_, u⟩) blockSumEmbedding.sep hb hf
  refine (h β δ ε hε).imp fun C h ⟨s, hs⟩ _ N F hN hF hc => ?_
  obtain ⟨f₂, f1, f2, hFSpec⟩ := k s hs.mem_hom_iff_intertwines
  choose! l b1 b2 first_index_card_le_two_pow_T using fun p m => (hF p m).2.2.2
  have hMapInjective : Function.Injective (blockDiagonalPair e s) := fun _ _ v => (pairEmbed_injective v).2
  obtain ⟨π, e2⟩ := hMapInjective.hasLeftInverse
  obtain ⟨_, m₁, _, m₂, u, z, u1, u0, hLeMul3, hEvalIff2⟩ := h N (F.image (blockDiagonalPair e s)) (l ∘ π) f₂ hN f1 (Finset.forall_mem_image.2 fun p m => by
      rw [Function.comp_apply, e2]
      exact ⟨⟨s, p, hs, (hF p m).1, rfl⟩, b1 p m, b2 p m, f2 p (hF p m).2.1⟩) (by rwa [Finset.card_image_of_injective _ hMapInjective])
  obtain ⟨⟨p, m, rfl⟩, p', m', rfl⟩ := And.intro (Finset.mem_image.1 m₁) (Finset.mem_image.1 m₂)
  rw [Function.comp_apply, e2] at u hEvalIff2
  obtain ⟨x, x1, rfl, hXBound, hXSpec⟩ := hAngle x₀ q u1 u0 fun t w => hFSpec _ (mem_X2 u1 t w) (hLeMul3 t w)
  refine ⟨x, x1, m, fun t w => (hXBound t w).2, fun k v w => ?_⟩
  have L := (l1 _ (r + r) B₂).2
  have ad := (((L _ _).1 (b1 p' m')).2 _).1 u
  obtain ⟨neg_one_zpow_mul_self3, hSubLe7⟩ := (L _ _).1 ad
  obtain ⟨v3, hScaleEq22⟩ := inf_compatible_and_locus_inter a v (((l1 g r B).2 _ _).1 ((l1 g r B).1 𝔲 hyPolar _ (hF _ m).1.mem_hom_iff_intertwines).1).1
  obtain ⟨⟨k₂, hKTwoLower, hKTwoAddTwo, -⟩, k₃, hKThreeLower, hFirstTerm, hMulLe⟩ := And.intro (hTwoLeft s hs.mem_hom_iff_intertwines k _ v) (hTwoLeft s hs.mem_hom_iff_intertwines _ _ v3)
  obtain ⟨v1, v2⟩ := inf_compatible_and_locus_inter a hKTwoLower neg_one_zpow_mul_self3
  refine mono6 (hXSpec _ (hEvalIff2 k₂ hKTwoLower fun t o => hKTwoAddTwo.ge ⟨_, w t o, (hXBound t o).1.symm⟩)) (Nat.add_le_add_left ((dim_le_of_slice_subset l1 v1 hKThreeLower ?_).trans hMulLe.le) 1)
  rw [v2, hKTwoAddTwo, hFirstTerm, hScaleEq22, ← target_matches a l1 hyPolar (hF _ m').1.mem_hom_iff_intertwines (first_index_card_le_two_pow_T p' m' _ (hF _ m).1.mem_hom_iff_intertwines ad) ((hF _ m').2.2.1.trans (hF _ m).2.2.1.symm).le]
  rintro _ ⟨⟨o, hoMem, rfl⟩, hImageMem⟩
  exact ⟨o, ⟨hoMem, first_index_card_le_two_pow_T p' m' o ((((l1 g r B).2 _ _).2 v).2.1 hoMem) ((hSubLe7 _).1 hImageMem)⟩, rfl⟩
end MixedShimura3.J
