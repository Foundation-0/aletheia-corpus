/- Reading edition
Proves basic facts about compatible Galois lifts, including composition, construction from
injective Lie embeddings, rational ranges as subalgebras, and inclusion and projection
identities for block decompositions.
-/

import P.PureShimura.I.InvariantSubspaceProductDecomposition
import P.PureShimura.G.GaloisConjugateFrameTransport

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.Top.U
open Matrix Module PureShimura2.L
variable {m : ℕ} {D G H : Datum2} {y z : Vec2 D.n ℝ} {E : TriBits}

theorem shiftDerivation_eq_bot_iff : D.shiftDerivation (D.partner z) = ⊥ ↔ ∀ φ ψ : ℝ →ₗ[ℚ] ℚ, ad D.L ℚ (φ ∘ z) *ᵥ (ψ ∘ z) = 0 := by
  refine Submodule.span_eq_bot.trans ⟨fun h φ ψ => ?_, fun h => ?_⟩
  · have := mem_real_span_iff_rho_add_central.1 (mem_realSpan_sInf_iff.2 fun _ => And.right : z ∈ project2 (D.partner z))
    exact h _ ⟨_, this φ, _, this ψ, rfl⟩
  · have a : ∀ x, (∀ ψ : ℝ →ₗ[ℚ] ℚ, ad D.L ℚ x *ᵥ (ψ ∘ z) = 0) →
        ∀ v ∈ Submodule.span ℚ (Set.range fun φ : ℝ →ₗ[ℚ] ℚ => φ ∘ z), ad D.L ℚ x *ᵥ v = 0 := fun x b v c =>
      Submodule.span_le (p := LinearMap.ker (ad D.L ℚ x).mulVecLin).2 (Set.range_subset_iff.2 b) c
    have b := fun x c => a x fun ψ => by rw [ad_mul_vec_antisymm, a _ (h ψ) x c, neg_zero]
    have c : D.partner z ≤ Submodule.span ℚ (Set.range fun φ : ℝ →ₗ[ℚ] ℚ => φ ∘ z) :=
      sInf_le ⟨fun x u v w => (b x u v w).symm ▸ zero_mem _, mem_real_span_iff_rho_add_central.2 fun φ => Submodule.subset_span ⟨φ, rfl⟩⟩
    rintro _ ⟨x, u, v, w, rfl⟩
    exact b x (c u) v (c w)
theorem comp_zero_vec {n : ℕ} (φ : ℝ →ₗ[ℚ] ℚ) : φ ∘ (0 : Vec2 n ℝ) = 0 := funext fun _ => φ.map_zero
theorem map_filter_compl {κ : Type} {k : κ → ℕ} {β : ∀ i, Matrix (Fin (k i)) (Fin D.n) ℚ} (hy : y ∈ D.X)
    (h : ∀ x, (∀ i, β i *ᵥ x = 0) → ad D.L ℝ y *ᵥ countable_algebraicClosure_rat x = 0) {v} (a : ∀ i, realMatrix (β i) *ᵥ ad D.L ℝ y *ᵥ v = 0) : ad D.L ℝ y *ᵥ v = 0 := by
  have : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v = 0 := ad_mulVec_mem_of_generators (W := ⊥) (U := ⨅ i, LinearMap.ker (β i).mulVecLin)
    (fun x b => h x ((Submodule.mem_iInf _).1 b)) _ (mem_real_span_iff_rho_add_central.2 fun φ => (Submodule.mem_iInf _).2 fun i =>
      (functional_comp_realMatrix_mulVec φ _ _).symm.trans (by rw [a, comp_zero_vec]))
  have b := ad_sq_on_pp_eq_neg hy (x := ad D.L ℝ y *ᵥ v) ⟨v, rfl⟩
  rw [this, mulVec_zero] at b
  exact neg_eq_zero.1 b.symm
theorem isLieHom_realCast {n n' : ℕ} {L : LieLattice2 n} {L' : LieLattice2 n'} {α} (h : IsAdjointIntertwiner L L' α) : IsAdjointIntertwiner L L' (realMatrix α) := h.splitting_map ℝ
theorem compatibleLift_comp {α z β z'} (a : HasCompatibleGaloisLift D G α z) (b : HasCompatibleGaloisLift G H β z') : HasCompatibleGaloisLift D H (β * α) (realMatrix β *ᵥ z + z') := by
  refine ⟨IsAdjointIntertwiner.mul a.lie b.lie, ⟨?_, shiftDerivation_eq_bot_iff.2 fun φ ψ => ?_⟩, fun y h => ?_, fun x e y h =>
    map_filter_compl (κ := Unit) (β := fun _ => α) h (fun x c => a.ker x (c ()) y h) fun _ => ?_⟩
  · rw [ratMatrixToReal_mul, ← Matrix.mul_assoc, ad_add, Matrix.add_mul, b.lieCenter.1, add_zero, ← isLieHom_realCast b.lie, Matrix.mul_assoc, a.lieCenter.1,
      Matrix.mul_zero]
  · have c : ∀ (ψ : ℝ →ₗ[ℚ] ℚ) x, ad H.L ℚ (ψ ∘ z') *ᵥ β *ᵥ x = 0 := fun ψ x => by
      rw [← functional_comp_ad_mulVec, ← realMatrix_mulVec_cast, mulVec_mulVec, b.lieCenter.1, zero_mulVec, comp_zero_vec]
    have d : ∀ ψ : ℝ →ₗ[ℚ] ℚ, ψ ∘ (realMatrix β *ᵥ z + z') = β *ᵥ (ψ ∘ z) + ψ ∘ z' := fun ψ => by
      rw [← functional_comp_realMatrix_mulVec]; exact funext fun _ => ψ.map_add _ _
    rw [d, d, ad_add, add_mulVec, mulVec_add, mulVec_add, c, ← IsAdjointIntertwiner.monoElt b.lie, shiftDerivation_eq_bot_iff.1 a.lieCenter.2, shiftDerivation_eq_bot_iff.1 b.lieCenter.2, ad_mul_vec_antisymm, c]
    simp
  · rw [ratMatrixToReal_mul, ← mulVec_mulVec, ← add_assoc, ← mulVec_add]
    exact b.mem _ (a.mem y h)
  · have := b.ker (α *ᵥ x) (by rwa [mulVec_mulVec]) _ (a.mem y h)
    rwa [← realMatrix_mulVec_cast, ad_add, add_mulVec, mulVec_mulVec (countable_algebraicClosure_rat x) (ad G.L ℝ z), a.lieCenter.1, zero_mulVec, add_zero, ← (isLieHom_realCast a.lie).monoElt] at this
theorem compatibleLift_of_injective (hc : Lie.Comparison2) {α J} (h : IsAdjointIntertwiner D.L G.L α) (i : Function.Injective α.mulVec) (a : J ∈ D.X) (b : realMatrix α *ᵥ J ∈ periodPoints2 G.L)
    (c : G.y₀ ∈ hermitianDomain2 G.L (realMatrix α *ᵥ J)) : HasCompatibleGaloisLift D G α 0 := by
  refine ⟨h, ⟨by rw [ad_zero, Matrix.zero_mul], shiftDerivation_eq_bot_iff.2 fun φ ψ => by rw [comp_zero_vec ψ, mulVec_zero]⟩, fun y u => ?_, fun x e y _ => ?_⟩
  · rw [add_zero]
    exact (connectedComponentIn_eq c).le ((isLieHom_realCast h).complexDimension2 hc b ((connectedComponentIn_eq a).le u))
  · rw [i (e.trans (mulVec_zero α).symm), show countable_algebraicClosure_rat (0 : Vec2 D.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]
theorem sub_range_of_lieHom {α} (h : IsAdjointIntertwiner G.L D.L α) : D.Sub (LinearMap.range α.mulVecLin) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact ⟨_, h.monoElt x y⟩

namespace IsDirectSumDecomposition
variable {F : Fin m → Datum2} {ι : ∀ j, Matrix (Fin D.n) (Fin (F j).n) ℚ} {π : ∀ j, Matrix (Fin (F j).n) (Fin D.n) ℚ} (d : IsDirectSumDecomposition D F ι π)
include d
theorem sum_inclusion_projection : ∑ j, realMatrix (ι j) * realMatrix (π j) = 1 := by
  simp only [← ratMatrixToReal_mul]
  exact (ratCastMatrix_sum _).symm.trans (by rw [d.sum, castMatrix_one4])
theorem prob (u : ∀ j, Vec2 (F j).n ℝ) (i) : realMatrix (π i) *ᵥ ∑ j, realMatrix (ι j) *ᵥ u j = u i :=
  proj_sum_inj (fun j => ((d.scaleChain j).splitting_map ℝ).one) (fun i j e => by rw [← castMatrix_mul6, d.kernel_iff_of_simple_factors i j e, ratCastMatrix_zero]) u i
theorem mem_hom_iff_intertwines : y ∈ D.X ↔ ∀ j, realMatrix (π j) *ᵥ y ∈ (F j).X := ⟨fun h j => ((d.scaleChain j).hom (d.hyPos j)).2 y h, fun h =>
  ((isPreconnected_univ_pi (s := fun j => (F j).X) fun _ => isPreconnected_connectedComponentIn).image
    (fun u => ∑ j, realMatrix (ι j) *ᵥ u j) (continuous_finsetSum _ fun j _ =>
      continuous_const.matrix_mulVec (continuous_apply j)).continuousOn).subset_connectedComponentIn
    ⟨_, fun j _ => (d.hyPos j).symm ▸ mem_connectedComponentIn (F j).mem, sum_inj_proj d.sum_inclusion_projection D.y₀⟩ (by
      rintro _ ⟨u, a, rfl⟩
      exact mem_periodPoints_of_projections (fun j => (d.scaleChain j).splitting_map ℝ) d.sum_inclusion_projection fun j =>
        (congrArg (· ∈ periodPoints2 (F j).L) (d.prob u j)).mpr (connectedComponentIn_subset _ _ (a j trivial)))
    ⟨_, fun j _ => h j, sum_inj_proj d.sum_inclusion_projection y⟩⟩
theorem exists_pow_eval_lower_bound {B : Fin m → Datum2} {ρ : ∀ j, Matrix (Fin (B j).n) (Fin G.n) ℚ} {α : ∀ j, Matrix (Fin (F j).n) (Fin (B j).n) ℚ}
    {z : ∀ j, Vec2 (F j).n ℝ} (h : ∀ j, G.Hom (B j) (ρ j)) (k : ∀ x, (∀ j, ρ j *ᵥ x = 0) → ∀ y ∈ G.X, ad G.L ℝ y *ᵥ countable_algebraicClosure_rat x = 0)
    (a : ∀ j, HasCompatibleGaloisLift (B j) (F j) (α j) (z j)) : ∃ γ, (∀ j, π j * γ = α j * ρ j) ∧ HasCompatibleGaloisLift G D γ (∑ j, realMatrix (ι j) *ᵥ z j) := by
  have g : ∀ i, π i * ∑ j, ι j * (α j * ρ j) = α i * ρ i := fun i => ext_of_mulVec_single fun l => by
    rw [← mulVec_mulVec, sum_mulVec]
    simp only [← mulVec_mulVec _ (ι _)]
    exact proj_sum_inj (fun j => (d.scaleChain j).one) d.kernel_iff_of_simple_factors _ i
  refine ⟨_, g, ?_⟩
  have e := d.prob z
  generalize ∑ j, realMatrix (ι j) *ᵥ z j = ζ at e
  generalize ∑ j, ι j * (α j * ρ j) = γ at g
  refine ⟨fun x => matrix_eq_of_projections_eq d.sum fun j => ?_, ⟨matrix_eq_of_projections_eq d.sum_inclusion_projection fun j => ?_, shiftDerivation_eq_bot_iff.2 fun φ ψ => vec_eq_of_projections_eq d.sum fun j => ?_⟩,
    fun y u => d.mem_hom_iff_intertwines.2 fun j => ?_, fun x u y v => map_filter_compl v (fun x c => k x c y v) fun j => ?_⟩
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (d.scaleChain j).consequence_of_common_and_shared, mulVec_mulVec, Matrix.mul_assoc _ (π j), g]
    exact IsAdjointIntertwiner.mul (h j).1 (a j).lie x
  · rw [← Matrix.mul_assoc, isLieHom_realCast (d.scaleChain j).consequence_of_common_and_shared, e, Matrix.mul_assoc, ← ratMatrixToReal_mul, g, ratMatrixToReal_mul, ← Matrix.mul_assoc, (a j).lieCenter.1,
      Matrix.zero_mul, Matrix.mul_zero]
  · rw [(d.scaleChain j).consequence_of_common_and_shared.monoElt, ← functional_comp_realMatrix_mulVec, ← functional_comp_realMatrix_mulVec, e, shiftDerivation_eq_bot_iff.1 (a j).lieCenter.2, mulVec_zero]
  · rw [mulVec_add, e, mulVec_mulVec, ← ratMatrixToReal_mul, g, ratMatrixToReal_mul, ← mulVec_mulVec]
    exact (a j).mem _ ((h j).2 y u)
  · rw [(isLieHom_realCast (h j).1).monoElt, realMatrix_mulVec_cast]
    exact (a j).ker _ (by rw [mulVec_mulVec, ← g, ← mulVec_mulVec, u, mulVec_zero]) _ ((h j).2 y v)
theorem coordDual_of_projections {U₀} {V : ∀ j, RationalSubspace (F j).n} (s : D.Sub U₀) (f : ∀ j, CoordDual (F j) (V j)) (h : ∀ j, ∀ x ∈ V j, ∃ u ∈ U₀, π j *ᵥ u = x) :
    CoordDual D U₀ := ⟨s, fun x _ => by
  rw [← sum_inj_proj d.sum x]
  refine sum_mem fun j _ => (Submodule.mem_comap (f := (ι j).mulVecLin) (x := π j *ᵥ x)).1
    (Submodule.span_le.2 ?_ ((f j).2 trivial))
  rintro _ ⟨ω, a, v, b, rfl⟩
  obtain ⟨u, c, rfl⟩ := h j v b
  refine Submodule.subset_span ⟨ι j * ω * π j, fun z => ?_, u, c, by simp [Matrix.mul_assoc]⟩
  rw [Matrix.mul_assoc, (d.scaleChain j).consequence_of_common_and_shared, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (d.scaleChain j).arithmeticAction_inv_apply2,
    Matrix.mul_assoc (ι j), a, ← Matrix.mul_assoc (ι j)]⟩
theorem pre (cm : Lie.IsSpecialPoint E) (h : ∀ j, ∃ p : FrameReduction (F j) E, p.everyAtom) : ∃ p : FrameReduction D E, p.everyAtom := by
  choose p hp using h
  choose Q cartanForm_map_one complement_mul_add using fun a : Σ j, Fin (p j).m => transport_along_embedding (J' := D.y₀) ((p a.1).P a.2) (d.scaleChain a.1).ad_intertwine
    (by rw [← d.hyPos]; exact (((d.scaleChain a.1).splitting_map ℝ).arithmeticAction_inv_apply2 _).symm)
    (fun i e => (((p a.1).P a.2).mem i).1 (by rw [← ((d.scaleChain a.1).splitting_map ℂ).stack (((p a.1).P a.2).e i), e, mulVec_zero])) rfl
  let s := (finSigmaFinEquiv (n := fun j => (p j).m)).symm
  have c : ∀ a b : Σ j, Fin (p j).m, a ≠ b →
      ((p a.1).U a.2).map (ι a.1).mulVecLin ≤ D.lieCenter (((p b.1).U b.2).map (ι b.1).mulVecLin) := by
    rintro ⟨i, a⟩ ⟨j, b⟩ e _ ⟨u, hu, rfl⟩
    refine mem_centralizer_iff2.2 ?_
    rintro _ ⟨v, hvMem, rfl⟩
    rw [mulVecLin_apply, mulVecLin_apply, (d.scaleChain j).inc, ← mulVec_mulVec, ← mulVec_mulVec]
    by_cases t : i = j
    · subst t
      rw [(d.scaleChain i).stack, mem_centralizer_iff2.1 ((p i).sum.2 a b (fun t => e (t ▸ rfl)) hu) v hvMem, mulVec_zero]
    · rw [mulVec_mulVec u, d.kernel_iff_of_simple_factors j i t, zero_mulVec, mulVec_zero, mulVec_zero]
  refine ⟨⟨_, _, _, _, fun k => Q (s k), cm, ⟨?_, fun i j e => c _ _ (s.injective.ne e)⟩, fun k => ?_⟩, fun k => ?_⟩
  · rw [s.iSup_comp (g := fun a => ((p a.1).U a.2).map (ι a.1).mulVecLin), iSup_sigma, eq_top_iff]
    intro x _
    rw [← sum_inj_proj d.sum x]
    refine sum_mem fun j _ => Submodule.mem_iSup_of_mem j ?_
    exact (Submodule.map_iSup (ι j).mulVecLin (p j).U).le ⟨_, (p j).sum.1.ge trivial, rfl⟩
  · rw [cartanForm_map_one]
    exact ((p _).bounded_equiv_of_indep_specialization _).imp_left (complement_mul_add _)
  · simp only [cartanForm_map_one]
    exact hp _ _
end IsDirectSumDecomposition

theorem pairing5 : BlockDiagonalFactorization := fun m F => by
  obtain ⟨D, ι, π, d⟩ := exists_product_datum F
  have p := proj_sum_inj (fun j => (d.scaleChain j).one) d.kernel_iff_of_simple_factors
  refine ⟨D, ι, fun j x => ⟨(d.scaleChain j).ad_intertwine x, fun i e => ?_⟩, ⟨fun x y e => funext fun i => ?_, fun x => ⟨_, sum_inj_proj d.sum x⟩⟩,
    fun y => d.mem_hom_iff_intertwines.trans (by simp only [d.prob]), fun E => d.pre⟩
  · rw [(d.scaleChain j).inc, Matrix.mul_assoc, d.kernel_iff_of_simple_factors j i e, Matrix.mul_zero]
  · exact (p x i).symm.trans ((congrArg _ e).trans (p y i))
theorem exists_frame_of_quotients {B : Fin m → Datum2} {ρ : ∀ j, Matrix (Fin (B j).n) (Fin G.n) ℚ} (cm : Lie.IsSpecialPoint E) (h : ∀ j, G.Hom (B j) (ρ j))
    (s : ∀ j, Function.Surjective (ρ j).mulVec) (k : ∀ x, (∀ j, ρ j *ᵥ x = 0) → ∀ y ∈ G.X, ad G.L ℝ y *ᵥ countable_algebraicClosure_rat x = 0)
    (a : ∀ j, ∃ F α, HasCompatibleGaloisLift (B j) F α 0 ∧ CoordDual F (LinearMap.range α.mulVecLin) ∧ ∃ p : FrameReduction F E, p.everyAtom) :
    ∃ D α, HasCompatibleGaloisLift G D α 0 ∧ CoordDual D (LinearMap.range α.mulVecLin) ∧ ∃ p : FrameReduction D E, p.everyAtom := by
  choose F α a b c using a
  obtain ⟨D, ι, π, d⟩ := exists_product_datum F
  obtain ⟨γ, g, l⟩ := d.exists_pow_eval_lower_bound h k a
  simp only [mulVec_zero, Finset.sum_const_zero] at l
  refine ⟨D, γ, l, d.coordDual_of_projections (sub_range_of_lieHom l.lie) b ?_, d.pre cm c⟩
  rintro j _ ⟨x, rfl⟩
  obtain ⟨u, rfl⟩ := s j x
  exact ⟨_, ⟨u, rfl⟩, by rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, g, mulVec_mulVec]⟩
end PureShimura2.Top.U
