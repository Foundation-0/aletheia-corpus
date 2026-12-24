/- Reading edition
Deduces degree stability from semistability of semiabelian models. Taking
an infimum in the height estimates gives an explicit Ackermann bound.
-/

import P.Arithmetic.S.SemistableValuationAndCountingInputsPart2
import P.AbelianHeights.A.AbelianHeightAndReductionStatements

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semiabelian2
open NumberField Neron2 Module ArithmeticCore.AbelianHeights2.Dual Semistable2 ArithmeticCore.Effective ArithmeticCore.Effective.DualAssembly ArithmeticCore.Effective.SemistableCounting

theorem model_height_iff_regular_form_height {L : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField L] {A : AbelianVariety2 L} {g : ℕ}
    (hg : A.dim = g) (m : ImportedTopFormModel L A.functionField2 g) (hm : m.Regular2) {𝒢 𝒩 : ImportedSmoothModel A (𝓞 L)}
    (h : IsSemistable2 𝒢) (hN : 𝒩.IsNeron2 ∨ 𝒩 = 𝒢) (H : ℝ) :
    DegreeBelow2 m (𝒩.multiplierSet (m.formIn2 L A.functionField2)) H ↔ formIdealHeightBound m H := by
  subst hg
  obtain hN | rfl := hN
  swap
  · exact semistable_counting_estimates L A m 𝒩 hm (.inl h) H
  obtain ⟨F, _, _, ψ, hψ, hPsiSpec, bound⟩ := semistable_model_estimate L A m hm
  have : IsLocalization (⊥ : Submonoid (𝓞 L)) (𝓞 L) := IsLocalization.self bot_le
  obtain ⟨B, -⟩ := DifferentialFormIntegrality.exists_kaehler_basis_of_trdeg _ m.isTranscendenceBasis.1
    (IntermediateField.isAlgebraic_adjoin_iff_top.2 m.isTranscendenceBasis.isAlgebraic)
  have rank : finrank A.functionField2 Ω[A.functionField2⁄L] = A.dim := by
    rw [finrank_eq_card_basis B, Fintype.card_fin]
  rw [TwoPoleHeights.equivariant_lift_exists L (𝓞 L) ⊥ A 𝒩 (.inl hN) _ rank]
  have ne := model_comparison_consequence L _ F _ ψ hψ _ m hPsiSpec
  refine ⟨normalized_model_bound_input _ L _ m _ H (dual_points_reduction_bound L _ F _ ψ hψ _ m hPsiSpec) ne subset_rfl, fun st => ?_⟩
  let 𝔞 : Submodule (𝓞 L) L :=
    { carrier := smoothMultipliers2 L (𝓞 L) (m.formIn2 L A.functionField2)
      zero_mem' := fun _ _ _ => by rw [map_zero, zero_smul]; exact heightBoundOfLocalArchBounds.regular_on_zero _
      add_mem' := fun ha hb O s r => by
        rw [map_add, add_smul]; exact heightBoundOfLocalArchBounds.add5 (ha O s r) (hb O s r)
      smul_mem' := fun r c hc O s hR => by
        rw [Algebra.smul_def, map_mul, mul_smul]
        exact heightBoundOfLocalArchBounds.smul_of_mem (fun _ hx _ hy => O.mul_mem hx hy) (hR r) (hc O s hR) }
  refine normalized_model_counting_input L _ F _ ψ hψ _ m 𝔞 H ((Submodule.ne_bot_iff _).2 ne)
    (fun c hc => bound 𝒢 (.inl h) c fun z => ?_) st
  obtain ⟨O, hO, e, hR⟩ := local_rings_smooth L (𝓞 L) ⊥ A 𝒢 z
  rw [e]
  exact regular_top_form_local_global L _ _ O _ rank hO fun O' hOMem le => hc O' hOMem fun r => le (hR r)

theorem degree_stability_of_semistable_model_bound (q : SemistableOfSemiabelianReduction) : DegreeIsStable2 := by
  intro K L _ _ A m b A' _ hm hC 𝒢 𝒩 hG hN
  let _ : Algebra K L := b.toAlgebra
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  obtain ⟨-, m₀, hm₀, -⟩ := importedAllVarietiesOccurInFamilies L A'
  obtain ⟨F, _, _, ψ, hψ, -⟩ := semistable_model_estimate L A' m₀ hm₀
  set φ := algebraMap A.functionField2 A'.functionField2 with hφ
  have low := dual_points_consequence K _ F _ _ (formHeightBaseChangeInvariant.isCompositum_trans hC hψ) _ m.coeff fun j => m.coord j
  have high := dual_points_consequence L _ F _ ψ hψ _ (φ m.coeff) fun j => φ (m.coord j)
  obtain ⟨hLow, hHigh⟩ := (dual_points_input K _ _).1 m
  have bL := high.1.2 (low.1.1 hLow)
  have c₀ : (m.coeff : A.functionField2) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  have c₁ := (map_ne_zero φ).2 c₀
  obtain ⟨m', hf, hx⟩ := ((dual_points_input L _ _).2 _ _ bL c₁).1
  have hs (s : L →+* ℂ) : m'.archSqNorm2 s = m.archSqNorm2 (s.comp b) := by
    let _ := s.toAlgebra
    obtain ⟨σ, e⟩ : ∃ σ : AlgebraicClosure ℚ →+* ℂ, σ.comp (algebraMap L _) = s :=
      ⟨_, (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[L] ℂ).comp_algebraMap⟩
    rw [← hHigh, ← ((dual_points_input L _ _).1 m').2, hf, funext hx, ← e]
    exact (high.2 bL c₁ σ).symm.trans (low.2 hLow c₀ σ)
  have form (L' E : Type) [Field L'] [Field E] [Algebra L' E] [Algebra A.functionField2 E] [Algebra A'.functionField2 E]
      (h : ∀ x, algebraMap _ E (φ x) = algebraMap _ E x) : m'.formIn2 L' E = m.formIn2 L' E := by
    simp only [ImportedTopFormModel.formIn2, hf, hx, h]
  have deg (L' : Type) [Field L'] [NumberField L'] (s : Set L') (H : ℝ) : DegreeBelow2 m' s H ↔ DegreeBelow2 m s H := by
    unfold DegreeBelow2
    simp only [hs]
    rw [← formHeightBaseChangeInvariant.avg_sum_embeddings_comp_eq (L := L) fun t => Real.log (m.archSqNorm2 t).toReal / 2]
    rfl
  have dim : A'.dim = A.dim := by simpa using m₀.isTranscendenceBasis.cardinalMk_eq m'.isTranscendenceBasis
  have key (H : ℝ) : DegreeBelow2 m (𝒩.multiplierSet (m.formIn2 L A'.functionField2)) H ↔ formIdealHeightBound m H := by
    rw [← deg, ← form L _ fun _ => rfl, model_height_iff_regular_form_height dim m' (fun s => hs s ▸ hm _) (q L A' 𝒢 hG) hN]
    refine ⟨(formHeight_baseChange_invariant _ K L _ _ φ m m' hC hx hf hs).2 H, fun ⟨L₁, _, _, a, h⟩ => ?_⟩
    obtain ⟨L₂, _, _, i, i₁, hi⟩ := formHeightBaseChangeInvariant.exists_common_support (K := K) (L := L) a
    refine ⟨L₂, inferInstance, inferInstance, i, fun L' E _ _ _ _ _ c hc => ?_⟩
    let _ : Algebra A.functionField2 E := ((algebraMap A'.functionField2 E).comp φ).toAlgebra
    have := formHeightBaseChangeInvariant.isCompositum_trans hC hc
    rw [RingHom.comp_assoc, show i.comp b = _ from hi, ← RingHom.comp_assoc] at this
    exact (deg _ _ _).2 (form L' E (fun _ => rfl) ▸ h L' E (c.comp i₁) this)
  obtain ⟨S, hS⟩ := (importedAllVarietiesOccurInFamilies K A).1
  obtain ⟨I, I₀, hI, -⟩ := (key _).2 (ack_bound_explicit 0 K A S hS m hm)
  have ici : ∃ d, ∀ H, DegreeBelow2 m (𝒩.multiplierSet (m.formIn2 L A'.functionField2)) H ↔ d ≤ H :=
    ⟨_, fun H => ⟨fun ⟨_, _, e, h⟩ => SetLike.coe_injective (e.trans hI.symm) ▸ h, fun h => ⟨I, I₀, hI, h⟩⟩⟩
  obtain ⟨d, hd⟩ := ici
  have : stableHeight2 m = d := (congrArg sInf (Set.ext fun H => (key H).symm.trans (hd H))).trans csInf_Ici
  exact this ▸ hd

theorem importedStableHeightBound : StableHeightWith2 fun g n d => ack 28 (g + n + d + 5) := fun n K _ A S hS m hm =>
  have h := ack_bound_explicit n K A S hS m hm
  have hGLB : IsGLB (bounds2 m) _ := isGLB_csInf ⟨_, h⟩ ((dual_bound_holds K A m hm).imp fun _ h => h.2)
  ⟨hGLB, hGLB.1 h⟩

end ArithmeticCore.AbelianHeights2.Semiabelian2
