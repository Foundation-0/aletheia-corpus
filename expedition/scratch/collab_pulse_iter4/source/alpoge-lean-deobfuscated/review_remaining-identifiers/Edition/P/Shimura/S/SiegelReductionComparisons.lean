/- Reading edition
Collects comparison lemmas for trace forms, symplectic transposes, monotonicity of
integral change of basis bounds and product data, then assembles reduction and finiteness
inputs for mixed Siegel families.
-/

import P.Shimura.I.IntegralChangeOfBasisStatements
import P.Shimura.L.LieBlockProjectionsAndLocusDimensions
import P.PureShimura.L.LevelStructureIntertwiningCorrespondence
import P.PureShimura.P.ProductDomainsAndBlockMatrices
import P.PureShimura.A.ArithmeticActionsOnLieDomains

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace MixedShimura3.D
open Matrix Module PureShimura2 PureShimura2.L MixedShimura3.L
open PureShimura2.LinearGroup.ResidueSubspaceFamily (taggedConsistencyRows exists_basis_of_siegelModel termModel AuxVar2 AuxiliaryBounds toReal_basisCombination castRat_basisCombination frameZeroSet sameValueAt_iff_reduce_eq2)
open Siegel2 (MatrixFamily CoordinateFamily SymplecticIndex SubFamily IsInfinitesimallySymplectic IsSymplecticLieSubalgebra siegelProof hcLe2 intToRat toR CongruentMod HasBoundedDuplicationModel LaurentPoly)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem main_reduction (y : AuxiliaryConstructionInputs) : ExpansionContextExists := fun g D =>
  let ⟨IsDirectSumDecomposition, ρ, π, s⟩ := y.exists_representation_and_projection g
  let ⟨E, e, p⟩ := y.pd IsDirectSumDecomposition D
  ⟨⟨D, IsDirectSumDecomposition, E, ρ, π, e, s, p⟩, rfl⟩

theorem heights_statement_holds (a : OptimalSubvarietyInputs) : FormCharacterization := by
  rintro g D _ π s
  obtain ⟨b, rfl, h⟩ := exists_basis_of_siegelModel s
  have i : Function.Injective (taggedConsistencyRows ℝ b) := h.basisCombination_injective
  have ex : ∀ U, D.Sub U → ∃ 𝔥 : Siegel2.Lie g, IsSymplecticLieSubalgebra 𝔥 ∧ U = 𝔥.toSubmodule.comap (taggedConsistencyRows ℚ b) := fun U u =>
    ⟨⟨U.map (taggedConsistencyRows ℚ b), by rintro _ _ ⟨x, p, rfl⟩ ⟨x', p', rfl⟩; exact ⟨_, u x p x' p', h.monoElt x x'⟩⟩,
      by rintro _ ⟨x, -, rfl⟩; exact h.repMatrix x, (Submodule.comap_map_eq_of_injective h.basisCombination_injective U).symm⟩
  have sub : ∀ 𝔥 : Siegel2.Lie g, D.Sub (𝔥.toSubmodule.comap (taggedConsistencyRows ℚ b)) := fun 𝔥 x p x' p' => by
    show taggedConsistencyRows ℚ b _ ∈ 𝔥
    rw [h.monoElt]; exact 𝔥.lie_mem p p'
  have mp : ∀ 𝔥 : Siegel2.Lie g, IsSymplecticLieSubalgebra 𝔥 → (project2 (𝔥.toSubmodule.comap (taggedConsistencyRows ℚ b))).map (taggedConsistencyRows ℝ b) = Siegel2.project2 𝔥 := fun 𝔥 q => by
    rw [project2, Submodule.map_span, Set.image_image]
    refine congrArg _ (Set.ext fun Y => ⟨?_, ?_⟩)
    · rintro ⟨x, p, rfl⟩; exact ⟨_, p, toReal_basisCombination x⟩
    · rintro ⟨A, p, rfl⟩
      obtain ⟨x, rfl⟩ := h.exists_coords_of_symplectic (q A p)
      exact ⟨x, p, (toReal_basisCombination x).symm⟩
  have m : ∀ 𝔥 : Siegel2.Lie g, IsSymplecticLieSubalgebra 𝔥 → ∀ y, (2 : ℝ) • taggedConsistencyRows ℝ b y ∈ Siegel2.project2 𝔥 ↔ y ∈ project2 (𝔥.toSubmodule.comap (taggedConsistencyRows ℚ b)) := fun 𝔥 q y => by
    rw [Submodule.smul_mem_iff _ two_ne_zero, ← mp 𝔥 q]
    exact ⟨fun ⟨z, p, e⟩ => i e ▸ p, fun p => ⟨y, p, rfl⟩⟩
  refine ⟨ex, fun τ t => ⟨?_, fun 𝔥 q => ⟨?_, Set.ext fun y => ⟨?_, fun u => ?_⟩, ?_⟩⟩⟩
  · obtain ⟨l, l'⟩ := (a.G.f.hLocalUniformization g).2.2.2.2 τ t
    refine le_antisymm (sInf_le ⟨sub _, (m _ l.2.1 _).1 (h.hcLe2 τ t ▸ l.2.2)⟩) ?_
    obtain ⟨-, u, v⟩ := admissible_minimal_subspace (h.bij.1 t)
    obtain ⟨𝔥, q, e⟩ := ex _ u
    rw [e] at v ⊢
    exact Submodule.comap_mono (l' 𝔥 (h.hcLe2 τ t ▸ (m _ q _).2 v))
  · have e : ∀ x, hcLe2 τ * toR (taggedConsistencyRows ℚ b x) - toR (taggedConsistencyRows ℚ b x) * hcLe2 τ = (2 : ℝ) • taggedConsistencyRows ℝ b (ad D.L ℝ (π τ) *ᵥ countable_algebraicClosure_rat x) := fun x => by
      rw [h.monoElt, toReal_basisCombination, h.hcLe2 τ t, smul_sub, smul_mul_assoc, mul_smul_comm]
    refine ⟨fun n => ⟨h.bij.1 t, sub _, fun x p => (m _ q _).1 (e x ▸ n.2.2 _ p)⟩, fun n => ⟨t, q, fun A p => ?_⟩⟩
    obtain ⟨x, rfl⟩ := h.exists_coords_of_symplectic (q A p)
    exact e x ▸ (m _ q _).2 (n.2.2 x p)
  · rintro ⟨τ', u, rfl⟩
    exact ⟨h.bij.1 u.1, (m _ q _).1 (by rw [map_sub, smul_sub, ← h.hcLe2 τ t, ← h.hcLe2 τ' u.1]; exact u.2)⟩
  · obtain ⟨τ', t', rfl⟩ := h.bij.2.2 u.1
    exact ⟨τ', ⟨t', by rw [h.hcLe2 τ t, h.hcLe2 τ' t', ← smul_sub, ← map_sub]; exact (m _ q _).2 u.2⟩, rfl⟩
  · have j := (((a.G.f.hCoefficientNorm g).1 τ t).1)
    have hMemIff : ∀ w, taggedConsistencyRows ℝ b w ∈ Siegel2.anticommutingSubmodule τ ↔ w ∈ D.pp (π τ) := fun w => by
      show hcLe2 τ * taggedConsistencyRows ℝ b w + taggedConsistencyRows ℝ b w * hcLe2 τ = 0 ↔ _
      rw [h.hcLe2 τ t] at j ⊢
      refine ⟨fun k => ⟨-(ad D.L ℝ (π τ) *ᵥ w), i ?_⟩, ?_⟩
      · have k1_2 := congrArg (taggedConsistencyRows ℝ b (π τ) * ·) k
        have k2 := congrArg (· * taggedConsistencyRows ℝ b (π τ)) k
        have hMulEq := congrArg (· * taggedConsistencyRows ℝ b w) j
        simp only [mulVecLin_apply, h.monoElt, map_neg, mul_add, add_mul, mul_sub, sub_mul, neg_mul, smul_mul_assoc, mul_smul_comm,
          mul_assoc, mul_zero, zero_mul, one_mul] at k1_2 k2 hMulEq ⊢
        linear_combination (norm := module) (3 / 2 : ℝ) • k1_2 - (1 / 2 : ℝ) • k2 - hMulEq
      · rintro ⟨z, rfl⟩
        have k1_2 := congrArg (taggedConsistencyRows ℝ b z * ·) j
        have k2 := congrArg (· * taggedConsistencyRows ℝ b z) j
        simp only [mulVecLin_apply, h.monoElt, mul_sub, sub_mul, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm,
          mul_assoc, one_mul, mul_one] at k1_2 k2 ⊢
        linear_combination (norm := module) (1 / 2 : ℝ) • k2 - (1 / 2 : ℝ) • k1_2
    rw [Siegel2.hFinMod, Datum2.hFinMod, (Submodule.equivMapOfInjective _ i _).finrank_eq, ← mp 𝔥 q,
      show D.pp (π τ) = (Siegel2.anticommutingSubmodule τ).comap (taggedConsistencyRows ℝ b) from Submodule.ext fun w => (hMemIff w).symm, Submodule.map_inf_eq_map_inf_comap]

section
variable {g r : ℕ} (a : OptimalSubvarietyInputs)
theorem unique8 {G : ℕ} (γ : SubFamily G) {𝔩 𝔨 imageSubalg : Siegel2.Lie G} (c : HasBoundedDuplicationModel (intToRat γ.1) 𝔩 𝔨) (c' : HasBoundedDuplicationModel (intToRat γ.1) 𝔩 imageSubalg) : 𝔨 = imageSubalg :=
  LieSubalgebra.ext _ _ fun A => (MixedShimura2.lie_conjugacy_inv γ c A).trans (MixedShimura2.lie_conjugacy_inv γ c' A).symm
theorem action_injective {n : ℕ} (η : IntGL n) : Function.Injective (act2 η) := fun u v e => by
  have := congrArg (hgZero2 ℝ η⁻¹ *ᵥ ·) (show hgZero2 ℝ η *ᵥ u = hgZero2 ℝ η *ᵥ v from e)
  simpa only [mulVec_mulVec, (cast_integral_matrix_inv_products η).2, one_mulVec] using this
theorem realMatrix_evalPolynomial_eq_cast {n : ℕ} (η : IntGL n) : (realMatrix (castMap2 η)).mulVec = act2 η := funext fun y =>
  congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
include a
theorem low_fixing_tau_and_conj_compat {γ : SubFamily (g + r)} (h : MixedShimura2.FixesLowVectors γ) {β : SubFamily g} {v c} (e : intToRat γ.1 = MixedShimura2.jacobiBlockMatrix (intToRat β.1) v c) :
    (∀ T ∈ MixedShimura2.siegelBlockMatrices g r, MixedShimura2.tau2 (Siegel2.act2 γ.1 T) = Siegel2.act2 β.1 (MixedShimura2.tau2 T)) ∧
      ∀ A, MixedShimura2.IsParabolicInfinitesimal A → MixedShimura2.castBlock (intToRat γ.1 * A * (intToRat γ.1)⁻¹) = intToRat β.1 * MixedShimura2.castBlock A * (intToRat β.1)⁻¹ := by
  obtain ⟨g1, -, g2⟩ := (a.l.hOptimalInput g r).1 ℚ
  obtain ⟨c1, c2, -⟩ := a.l.hSymmetricInput g r
  have q := ((a.l.hOptimalInput g r).2.2.1 γ h).1
  obtain ⟨β', s, v', c', hyPolar, e'⟩ := (g1 _).1 q
  obtain rfl : β' = intToRat β.1 := by rw [← (g2 _ s v' c').1, ← e', e, (g2 _ ((a.G.f.hLTwo g).2.1 β).1 v c).1]
  refine ⟨fun T u => ?_, fun A u => ?_⟩
  · have k := (c2 (MixedShimura2.tau2 T) u.2 (MixedShimura2.lowerUnit T) _ (c1 T u).2.1).2.2.2.2 _ s v' c' hyPolar
    rw [(c1 T u).1, ← e', ← (a.G.f.hLTwo _).1, ← (a.G.f.hLTwo _).1] at k
    rw [k]
    ext i j
    simp [MixedShimura2.tau2, MixedShimura2.point2]
  · obtain ⟨t, b, w, S, u', -, rfl⟩ := (block_condition_iff_decomposition a).1 u
    have d := SymplecticGroup.symplectic_det q.1
    rw [e'] at d ⊢
    rw [(g2 _ s v' c').2.2 t b w S u', mul_nonsing_inv_cancel_right _ _ d, project_block_matrix a, project_block_matrix a]
end
open MixedDatum

theorem trace_mul_neg (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (y : AuxiliaryConstructionInputs) (d : FormCharacterization) : frameTransportUnderBasisChange := by
  rintro g r ⟨D, IsDirectSumDecomposition, E, _, π, e, s, p⟩
  obtain ⟨b, rfl, h⟩ := exists_basis_of_siegelModel s
  obtain ⟨l1, hl1, -⟩ := y.lp IsDirectSumDecomposition D E e p
  have hGf := a.G.f.hLTwo
  have fa : ∀ (γ : SubFamily (g + r)) (β : SubFamily g) v c (u : IntGL IsDirectSumDecomposition.n) δ (η : IntGL E.n), MixedShimura2.FixesLowVectors γ → intToRat γ.1 = MixedShimura2.jacobiBlockMatrix (intToRat β.1) v c → AuxiliaryBounds b β.1 u.1 →
      η.1 = LinearGroup.shiftedVertexProduct e u.1 δ.1 → ∀ T ∈ MixedShimura2.siegelBlockMatrices g r, ∀ z, LinearGroup.prob e (π (MixedShimura2.tau2 (Siegel2.act2 γ.1 T))) (act2 δ z) = act2 η (LinearGroup.prob e (π (MixedShimura2.tau2 T)) z) :=
    fun γ β v c u δ η i q t k T m z => by rw [(low_fixing_tau_and_conj_compat a i q).1 T m, h.act2 hGf t (τ := MixedShimura2.tau2 T) m.2, LinearGroup.SubmoduleModel.arithmeticAction_baseChangePointMap k]
  refine ⟨fun γ i δ o => ?_, fun η o => ?_⟩
  swap
  · obtain ⟨u, hMemU9, δ, hMemW8, k⟩ := (l1 3 η dvd_rfl).1 o
    obtain ⟨β, t⟩ := h.exists_symplectic_of_aut hGf a.G.f.hCoefficientNorm (((x.lv IsDirectSumDecomposition 3).1 u).1 hMemU9).1
    obtain ⟨γ, i, c, q, -⟩ := (a.l.hOptimalInput g r).2.2.2 β 0 0 isSymm_zero
    exact ⟨γ, i, δ, hMemW8, fun z m => fa γ β _ _ u δ η i q t k _ m.1 _⟩
  obtain ⟨-, β, v, c, q', q⟩ := (a.l.hOptimalInput g r).2.2.1 γ i
  obtain ⟨u, hu, t⟩ := h.exists_aut_of_symplectic hGf β
  obtain ⟨η, k⟩ := hl1 u δ
  have hLevel5 := (((x.lv D 3).1 δ).1 o).1
  have hEta : PureShimura2.IsAut2 E.L E.y₀ η := ⟨fun z => by
    obtain ⟨z, z', rfl⟩ := exists_paired_vector e z
    rw [k, block_diagonal_mulVec_pair, p.1, p.1, LinearGroup.SubmoduleModel.block_diag_mul, LinearGroup.SubmoduleModel.block_diag_mul, hu.1, hLevel5.1], Set.ext fun z => by
    constructor
    · rintro ⟨w, m, rfl⟩
      obtain ⟨w, w', rfl⟩ := exists_paired_vector e w
      rw [LinearGroup.SubmoduleModel.arithmeticAction_baseChangePointMap k]
      exact (p.2.1 _ _).2 ⟨hu.2.le ⟨w, ((p.2.1 _ _).1 m).1, rfl⟩, hLevel5.2.le ⟨w', ((p.2.1 _ _).1 m).2, rfl⟩⟩
    · intro m
      obtain ⟨z, z', rfl⟩ := exists_paired_vector e z
      obtain ⟨w, m1, rfl⟩ := hu.2.ge ((p.2.1 _ _).1 m).1
      obtain ⟨w', rho_inv_mul_rho, rfl⟩ := hLevel5.2.ge ((p.2.1 _ _).1 m).2
      exact ⟨_, (p.2.1 _ _).2 ⟨m1, rho_inv_mul_rho⟩, LinearGroup.SubmoduleModel.arithmeticAction_baseChangePointMap k⟩⟩
  have f := fa γ β _ _ u δ η i q t k
  refine ⟨η, hEta, fun cg => (l1 3 η dvd_rfl).2 ⟨u, ((x.lv IsDirectSumDecomposition 3).1 u).2 ⟨hu, sameValueAt_iff_reduce_eq2.2 ?_⟩, δ, o, k⟩,
    fun z m => ⟨⟨MixedShimura2.arithmeticAction_mem_of_terms a.G a.l i m.1, hLevel5.2.le ⟨_, m.2, rfl⟩⟩, f _ m.1 _⟩, fun l => ?_⟩
  · have t' := t.reduce2 3
    rw [q'] at t'
    rw [map_one]
    refine AuxiliaryBounds.model_hom_ext_of_projection (h.basisCombination_injective_zmod three_pos) (mul_one 1) (fun z => ?_) .one2
    rcases cg with cg | cg <;> simpa [Siegel2.CongruenceAndGaloisLifting.matrix_congr_iff_exists_smul.1 cg] using t' z
  obtain ⟨𝔩, hLattice⟩ := MixedShimura2.exists_conjugate_lie2 a.G γ l.1
  obtain ⟨t1, -, t2⟩ := MixedShimura2.eq_zero_of_posDef_adjoint_trace a.G a.l i hLattice
  refine ⟨(𝔩, l.2.map (castMap2 η).mulVecLin), hLattice, rfl, fun N ⟨hTraceBounds, N', topGram, hThreeTermRatio⟩ => ⟨t1 N hTraceBounds, N', topGram, PrimeFiltrationFamily.projection_level_map_aut hEta hThreeTermRatio⟩, fun z n => ?_⟩
  obtain ⟨n1, hn1Map, hn1Spec, hn1Last⟩ := t2 z.1 n.1.1
  have L := fun U => x.map_arithmeticAction2 E E _ U (LinearGroup.prob e (π (MixedShimura2.tau2 z.1)) z.2) ((x.lv E 3).2 η hEta)
  simp only [realMatrix_evalPolynomial_eq_cast, ← f _ n.1.1] at L
  obtain ⟨m1, rho_inv_mul_rho, -, hm1, -⟩ := L _ n.2
  refine ⟨⟨n1 n.1, m1⟩, fun w => ⟨hn1Map w.1, m1.1, m1.2.1, (map_real_span_mem _).ge ⟨_, w.2.2.2, (congrFun (realMatrix_evalPolynomial_eq_cast η) _).trans (f _ n.1.1 _).symm⟩⟩,
    Set.ext fun w => ⟨?_, fun m => ?_⟩, ?_, ?_⟩
  · rintro ⟨w, m, rfl⟩
    exact ⟨hn1Spec.le ⟨_, m.1, rfl⟩, rho_inv_mul_rho.le ⟨_, m.2, (f _ m.1.1 _).symm⟩⟩
  · obtain ⟨T, w⟩ := w
    obtain ⟨T, hMemU9, rfl⟩ := hn1Spec.ge m.1
    obtain ⟨w, -, rfl⟩ := hLevel5.2.ge ((p.2.1 _ _).1 m.2.1).2
    obtain ⟨w', hMemW8, hImageEq21⟩ := rho_inv_mul_rho.ge m.2
    obtain rfl := action_injective η (hImageEq21.trans (f _ hMemU9.1 _))
    exact ⟨(T, w), ⟨hMemU9, hMemW8⟩, rfl⟩
  · have n' := n1 n.1
    have sβ := ((hGf g).2.1 β).1
    have hDetBeta := SymplecticGroup.symplectic_det sβ
    have cp : HasBoundedDuplicationModel (intToRat β.1) (bracket2 l.1) (bracket2 𝔩) := fun A => by
      rw [mem_block_projection_iff a n.1.2.1, mem_block_projection_iff a n'.2.1]
      refine ⟨?_, fun ⟨A', hMemU9, hMemW8⟩ => ?_⟩
      · rintro ⟨A, hMemU9, rfl⟩
        exact ⟨_, (hLattice A).1 hMemU9, (low_fixing_tau_and_conj_compat a i q).2 A (n.1.2.1 A hMemU9)⟩
      · have hImageEq21 := (MixedShimura2.lie_conjugacy_inv γ hLattice A').1 hMemU9
        have hDetGamma := SymplecticGroup.symplectic_det ((hGf _).2.1 γ).1
        have := (low_fixing_tau_and_conj_compat a i q).2 _ (n.1.2.1 _ hImageEq21)
        rw [MixedShimura2.rat_matrix_inv, nonsing_inv_nonsing_inv _ hDetGamma] at hImageEq21 this
        rw [← mul_assoc, mul_nonsing_inv_cancel_left _ _ hDetGamma, mul_nonsing_inv_cancel_right _ _ hDetGamma, hMemW8] at this
        refine ⟨_, hImageEq21, ?_⟩
        have := congrArg (fun X => (intToRat β.1)⁻¹ * (X * intToRat β.1)) this
        simpa only [nonsing_inv_mul_cancel_right _ _ hDetBeta, nonsing_inv_mul_cancel_left _ _ hDetBeta] using this.symm
    have e1 := (((a.G.f.hRouting2 g _ sβ).2.2 _ _ cp).2.2 (MixedShimura2.tau2 z.1) n.1.1.2).2.2.2.2
    rw [← (hGf g).1, ← (low_fixing_tau_and_conj_compat a i q).1 _ n.1.1] at e1
    have e2 := (block_projection_dim_and_locus a n.1).2.1
    have hAux := (block_projection_dim_and_locus a n').2.1
    have hL := (L _ (mixed_projection_maps_locus_onto a d n).1).2.2.1
    rw [mixed_dim_eq_kernel_add_projected a n.1.2.1, mixed_dim_eq_kernel_add_projected a (by exact n'.2.1)]
    refine congrArg₂ _ (show MixedShimura2.hFinMod (𝔩 ⊓ blockKernel g r) (Siegel2.act2 γ.1 z.1) = _ by omega) (Eq.trans (congrArg (E.hFinMod · _) ?_) hL)
    rw [ignoreExtra, ignoreExtra, Submodule.map_inf_eq_map_inf_comap]
    refine congrArg (fun V => Submodule.map _ (_ ⊓ V)) (Submodule.ext fun w => ?_)
    obtain ⟨w, w', rfl⟩ := exists_paired_vector e w
    show taggedConsistencyRows ℚ b ((castMap2 η *ᵥ LinearGroup.prob e w w') ∘ (e ∘ .inl)) ∈ bracket2 𝔩 ↔ taggedConsistencyRows ℚ b (LinearGroup.prob e w w' ∘ (e ∘ .inl)) ∈ bracket2 l.1
    rw [castMap2, k, LinearGroup.SubmoduleModel.block_diag_map _ Int.cast_zero, block_diagonal_mulVec_pair, paired_vector_comp_left, paired_vector_comp_left, cp,
      show intToRat β.1 * _ = _ * intToRat β.1 from t.map (Int.castRingHom ℚ) w, mul_nonsing_inv_cancel_right _ _ hDetBeta]
    rfl
  · rintro 𝔲 rfl
    exact Prod.ext (unique8 γ hLattice (MixedShimura2.conj_transport_special_hull a.G a.l i 𝔲 n.1.1)) hm1.symm

theorem laurent_bound_of_surjective_pullback (κ κ' : Type) [Fintype κ] [Fintype κ'] [DecidableEq κ] {c t : ℝ} (hc : 0 < c) (ht : 1 ≤ t) : ∃ c' : ℝ, 0 < c' ∧
    ∀ (f : κ' → κ) (Q : Matrix κ' κ' ℝ) (R : Matrix κ κ ℝ) χ, f.Surjective → LaurentPoly c Q (χ ∘ f) →
      (∀ m m', m ⬝ᵥ R *ᵥ m' = t * ((m ∘ f) ⬝ᵥ Q *ᵥ (m' ∘ f))) → LaurentPoly c' R χ := by
  have k1_2 : (1 : ℝ) ≤ t * ((Fintype.card κ' : ℝ) ^ 2 + 1) := one_le_mul_of_one_le_of_one_le ht (le_add_of_nonneg_left (by positivity))
  refine ⟨c / (t * ((Fintype.card κ' : ℝ) ^ 2 + 1)), by positivity, fun f Q R χ s ⟨hWidthBound, hTwoMulDist, ternaryWeights, hScaleLe⟩ e => ?_⟩
  have p : ∀ i, 0 < χ i := s.forall.2 hTwoMulDist
  refine ⟨matrix_ext_of_dot_mul_vec fun u v => ?_, p, fun i j => ?_, fun m => ?_⟩
  · rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, e, e, dotProduct_mulVec, ← mulVec_transpose, hWidthBound, dotProduct_comm]
  · have : c * |(Pi.single i 1 ∘ f) ⬝ᵥ Q *ᵥ (Pi.single j 1 ∘ f)| ≤ ∑ _p : κ', ∑ _q : κ', χ i := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)) hc.le).trans ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      by_cases u : f a = i <;> by_cases v : f b = j <;> simp [u, v, (p i).le]
      exact u ▸ ternaryWeights a b
    rw [show R i j = Pi.single i 1 ⬝ᵥ R *ᵥ Pi.single j 1 by simp, e, abs_mul, abs_of_pos (one_pos.trans_le ht), div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    nlinarith [mul_le_mul_of_nonneg_left this (zero_le_one.trans ht), p i]
  · obtain ⟨σ, r⟩ := s.hasRightInverse
    have n : ∀ i, 0 ≤ χ i * m i ^ 2 := fun i => mul_nonneg (p i).le (sq_nonneg _)
    have a1 : ∑ i, χ i * m i ^ 2 ≤ ∑ a, χ (f a) * m (f a) ^ 2 := by
      refine le_trans (le_of_eq ?_) (Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.map ⟨σ, r.injective⟩) fun a => n (f a))
      simp only [Finset.sum_map, Function.Embedding.coeFn_mk, r _]
    have a2 := (mul_le_mul_of_nonneg_left a1 hc.le).trans (hScaleLe (m ∘ f))
    have a3 := Finset.sum_nonneg (s := Finset.univ) fun i _ => n i
    rw [e]
    exact (mul_le_mul_of_nonneg_right (div_le_self hc.le k1_2) a3).trans
      (a2.trans (le_mul_of_one_le_left ((mul_nonneg hc.le a3).trans a2) ht))
theorem dotProduct_conj {n : ℕ} (P Q : SquareMatrix n ℝ) (u v : Vec2 n ℝ) : u ⬝ᵥ (Pᵀ * Q * P) *ᵥ v = (P *ᵥ u) ⬝ᵥ Q *ᵥ P *ᵥ v := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
theorem twisted_killing_pairing_eq (D : Datum2) (y u v : Vec2 D.n ℝ) : u ⬝ᵥ D.twistedKillingForm y *ᵥ v =
    -(ad D.L ℝ u * ad D.L ℝ v).trace - 2 * (ad D.L ℝ u * ad D.L ℝ (ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v)).trace := by
  rw [← killing_eq_trace_ad_mul, ← killing_eq_trace_ad_mul, Datum2.twistedKillingForm, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_add,
    mulVec_smul, dotProduct_neg, dotProduct_add, dotProduct_smul, smul_eq_mul, neg_add']
theorem integralChange_product_bound (mulVec_eq_zero_of_det_ne_zero : Siegel2.ReducedBoundProperties) {D D' E : Datum2} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : LinearGroup.IsProductDatum e) {c : ℝ} (hc : 0 < c) : ∃ c' : ℝ, 0 < c' ∧
    ∀ P P' (η : IntGL E.n) y y', η.1 = LinearGroup.shiftedVertexProduct e P.1 P'.1 → D.IntegralChangeOfBasis P c y → D'.IntegralChangeOfBasis P' c y' → E.IntegralChangeOfBasis η c' (LinearGroup.prob e y y') := by
  obtain ⟨c', p, k⟩ := laurent_bound_of_surjective_pullback (Fin E.n) (Fin D.n ⊕ Fin D'.n) hc le_rfl
  refine ⟨c', p, fun P P' η y y' q ⟨m, χ, w⟩ ⟨m', χ', w'⟩ => ⟨(h.2.1 _ _).2 ⟨m, m'⟩, LinearGroup.prob e χ χ', k e _ _ _ e.surjective
    ((funext paired_vector_apply_equiv : LinearGroup.prob e χ χ' ∘ e = _).symm ▸ ((mulVec_eq_zero_of_det_ne_zero _ _ c _ χ hc w).2 _ χ' w').2) fun u v => ?_⟩⟩
  obtain ⟨u, u', rfl⟩ := exists_paired_vector e u
  obtain ⟨v, v', rfl⟩ := exists_paired_vector e v
  have t : ∀ (A : SquareMatrix D.n ℝ) B, (LinearGroup.shiftedVertexProduct e A B).trace = A.trace + B.trace := fun A B => by
    simp [trace, ← e.sum_comp, block_diagonal_apply_equiv]
  rw [(funext paired_vector_apply_equiv : LinearGroup.prob e u u' ∘ e = _), (funext paired_vector_apply_equiv : LinearGroup.prob e v v' ∘ e = _), fromBlocks_mulVec, dotProduct_conj, q,
    LinearGroup.SubmoduleModel.block_diag_map _ Int.cast_zero]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add, sumElim_dotProduct_sumElim, dotProduct_conj, twisted_killing_pairing_eq, h.1, block_diagonal_mulVec_pair,
    LinearGroup.SubmoduleModel.block_diag_mul, t]
  ring
section
variable {κ : Type} [Fintype κ] [DecidableEq κ]
theorem trace_eq_sum (F : Matrix κ κ ℝ →ₗ[ℝ] Matrix κ κ ℝ) : LinearMap.trace ℝ _ F = ∑ p, ∑ q, F (single p q 1) p q := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (stdBasis ℝ κ κ), trace, Fintype.sum_prod_type]
  simp only [diag, LinearMap.toMatrix_apply, stdBasis_eq_single]
  simp [stdBasis]
theorem signMatrix (A B : Matrix κ κ ℝ) (i j p q) : (A * (single i j (1 : ℝ) * B)) p q = A p i * B j q := by
  simp [mul_apply, single, ite_and]
omit [DecidableEq κ] in
theorem tensor2 (S S' Q : Matrix κ κ ℝ) :
    (fun p : κ × κ => S p.1 p.2) ⬝ᵥ kroneckerMap (· * ·) Q Q *ᵥ (fun p => S' p.1 p.2) = (Sᵀ * (Q * S' * Qᵀ)).trace := by
  rw [show kroneckerMap (· * ·) Q Q *ᵥ (fun p => S' p.1 p.2) = fun p => (Q * S' * Qᵀ) p.1 p.2 from funext fun p => by
    simp only [mulVec, dotProduct, mul_apply, Fintype.sum_prod_type_right, Finset.sum_mul, kroneckerMap_apply, transpose_apply,
      mul_right_comm], dotProduct, Fintype.sum_prod_type_right]
  rfl
end
section
variable {g n : ℕ} {L : LieLattice2 n} {b : Fin n → MatrixFamily g ℤ}
theorem transpose_eq_of_infinitesimally_symplectic {R : Type} [CommRing R] {A : MatrixFamily g R} (h : IsInfinitesimallySymplectic A) : Aᵀ = J (Fin g) R * A * J (Fin g) R := by
  have j := J_squared (Fin g) R
  unfold IsInfinitesimallySymplectic at h
  have := congrArg (· * J (Fin g) R) h
  simp only [add_mul, mul_assoc, j, mul_neg, mul_one, zero_mul] at this
  rw [mul_assoc, neg_add_eq_zero.1 this]
theorem trace_ad_eq_scaled_trace (h : AuxVar2 L b) (u v : Vec2 n ℝ) : (ad L ℝ u * ad L ℝ v).trace = (2 * g + 2) * (taggedConsistencyRows ℝ b u * taggedConsistencyRows ℝ b v).trace := by
  obtain ⟨l, hl⟩ := (taggedConsistencyRows ℝ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.basisCombination_injective)
  have j := J_squared (Fin g) ℝ
  have j' : ∀ X : MatrixFamily g ℝ, J (Fin g) ℝ * (J (Fin g) ℝ * X) = -X := fun X => by rw [← mul_assoc, j, neg_one_mul]
  let pj : MatrixFamily g ℝ →ₗ[ℝ] MatrixFamily g ℝ := (2 : ℝ)⁻¹ • (LinearMap.id + LinearMap.mulLeft ℝ (J (Fin g) ℝ) ∘ₗ
    LinearMap.mulRight ℝ (J (Fin g) ℝ) ∘ₗ (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap)
  have p : ∀ X, pj X = (2 : ℝ)⁻¹ • (X + J (Fin g) ℝ * (Xᵀ * J (Fin g) ℝ)) := fun _ => rfl
  have p1 : ∀ x, l (pj (taggedConsistencyRows ℝ b x)) = x := fun x => by
    rw [p, transpose_eq_of_infinitesimally_symplectic (h.repMatrix x), mul_assoc, mul_assoc, j', j, mul_neg, neg_neg, mul_one, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero]
    exact LinearMap.congr_fun hl x
  have p2 : ∀ X, taggedConsistencyRows ℝ b (l (pj X)) = pj X := fun X => by
    obtain ⟨x, e⟩ := h.exists_coords_of_symplectic (A := pj X) (by
      simp only [IsInfinitesimallySymplectic, p, transpose_smul, transpose_add, transpose_mul, J_transpose, transpose_transpose, smul_mul_assoc, mul_smul_comm,
        add_mul, mul_add, mul_assoc, j', j, neg_mul, mul_neg, mul_one, neg_neg]
      module)
    rw [← e]; exact congrArg _ (LinearMap.congr_fun hl x)
  have e : toLin' (ad L ℝ u * ad L ℝ v) = (toLin' (ad L ℝ u * ad L ℝ v) ∘ₗ l ∘ₗ pj) ∘ₗ taggedConsistencyRows ℝ b := LinearMap.ext fun x => congrArg _ (p1 x).symm
  have hUSpec := transpose_eq_of_infinitesimally_symplectic (h.repMatrix u)
  have hVSpec := transpose_eq_of_infinitesimally_symplectic (h.repMatrix v)
  have z : (taggedConsistencyRows ℝ b u).trace = 0 := by
    have := trace_transpose (taggedConsistencyRows ℝ b u)
    rw [hUSpec, trace_mul_comm, j', trace_neg] at this
    linarith
  rw [← trace_toLin'_eq, e, LinearMap.trace_comp_comm', trace_eq_sum]
  simp only [LinearMap.comp_apply, toLin'_apply, ← mulVec_mulVec, h.monoElt, p2]
  generalize taggedConsistencyRows ℝ b u = A at *
  generalize taggedConsistencyRows ℝ b v = B at *
  have t1 : ∀ A B : MatrixFamily g ℝ, ∑ p : SymplecticIndex g, ∑ q : SymplecticIndex g, (A * (single p q (1 : ℝ) * B)) p q = A.trace * B.trace := fun A B => by
    simp only [signMatrix, trace, diag, Finset.sum_mul_sum]
  have t2 : ∀ A B : MatrixFamily g ℝ, ∑ p : SymplecticIndex g, ∑ q : SymplecticIndex g, (A * (single q p (1 : ℝ) * B)) p q = (A * Bᵀ).trace := fun A B => by
    simp only [signMatrix]; rfl
  have k : ∀ X, A * (B * pj X - pj X * B) - (B * pj X - pj X * B) * A = (2 : ℝ)⁻¹ • (A * B * (X * 1) - A * (X * B) - B * (X * A) +
      1 * (X * (B * A)) + (A * B * J _ ℝ * (Xᵀ * J _ ℝ) - A * J _ ℝ * (Xᵀ * (J _ ℝ * B)) - B * J _ ℝ * (Xᵀ * (J _ ℝ * A)) +
        J _ ℝ * (Xᵀ * (J _ ℝ * B * A)))) := fun X => by
    simp only [p, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_sub, sub_mul, mul_assoc, mul_one, one_mul]
    module
  simp only [k]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, transpose_single, t1, t2, z]
  simp only [transpose_mul, J_transpose, hUSpec, hVSpec, mul_assoc, j', j, neg_mul, mul_neg, neg_neg, mul_one, trace_neg, trace_mul_comm B A,
    trace_one, Fintype.card_sum, Fintype.card_fin]
  push_cast
  ring
theorem exists_quadratic_monomial_index (h : AuxVar2 L b) : ∃ (f : SymplecticIndex g × SymplecticIndex g → Fin n) (P : IntGL n), f.Surjective ∧ (∀ χ : SymplecticIndex g → ℝ, ∃ χ' : Fin n → ℝ,
    χ' ∘ f = fun p => χ p.1 * χ p.2) ∧ ∀ m, taggedConsistencyRows ℝ b (P.1.map Int.cast *ᵥ m) * J (Fin g) ℝ = of fun p q => m (f (p, q)) := by
  have j := J_squared (Fin g) ℤ
  have hyPolar : ∀ i, (b i * J (Fin g) ℤ)ᵀ = b i * J (Fin g) ℤ := fun i => by
    rw [transpose_mul, J_transpose, transpose_eq_of_infinitesimally_symplectic (h.sp i), ← mul_assoc, ← mul_assoc, neg_mul, j, neg_neg, one_mul]
  let B : Matrix (Sym2 (SymplecticIndex g)) (Fin n) ℤ := of fun k i => Sym2.lift ⟨b i * J (Fin g) ℤ, fun p q => congrFun₂ (hyPolar i) q p⟩ k
  have hB : ∀ (R : Type) [CommRing R] x p q, (B.map Int.cast *ᵥ x) s(p, q) = (taggedConsistencyRows R b x * J (Fin g) R) p q := fun R _ x p q => by
    have e : (J (Fin g) ℤ).map (Int.castRingHom R) = J (Fin g) R := by ext (i | i) (j | j) <;> simp [J, one_apply]
    rw [LinearGroup.ResidueSubspaceFamily.latticeMap_apply, Finset.sum_mul, Matrix.sum_apply, ← e, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, mul_comm]
    exact congrArg (x i * ·) (congrFun₂ (Matrix.map_mul (L := b i) (M := J (Fin g) ℤ) (f := Int.castRingHom R)) p q)
  have ex : ∀ k : Sym2 (SymplecticIndex g), ∃ c, B *ᵥ c = Pi.single k 1 := fun k => by
    obtain ⟨S, s, e⟩ : ∃ S : MatrixFamily g ℤ, Sᵀ = S ∧ ∀ p q, S p q = (Pi.single k 1 : _ → ℤ) s(p, q) :=
      ⟨of fun p q => (Pi.single k 1 : _ → ℤ) s(p, q), Matrix.ext fun p q => congrArg (Pi.single k 1 : _ → ℤ) Sym2.eq_swap, fun _ _ => rfl⟩
    obtain ⟨c, hc⟩ := h.hSurj13 (-(S * J (Fin g) ℤ)) (by simp [IsInfinitesimallySymplectic, s, J_transpose, mul_assoc])
    refine ⟨c, funext (Sym2.ind fun p q => (hB ℤ c p q).trans ?_)⟩
    rw [hc, neg_mul, mul_assoc, j, mul_neg, neg_neg, mul_one, e]
  choose c hc using ex
  have hBMulC : B * (of fun i k => c k i) = 1 := Matrix.ext fun k k' => (congrFun (hc k') k).trans (by rw [Pi.single_apply, one_apply])
  have hCMulB : (of fun i k => c k i) * B = 1 := LinearGroup.ResidueSubspaceFamily.ext_of_mulVec fun x => h.inj (LinearGroup.ResidueSubspaceFamily.evaluation_eq_and_mem_of_height_bounds (w' := -J (Fin g) ℤ) (by rw [mul_neg, j, neg_neg])
    (Matrix.ext fun p q => by
      rw [← hB, ← hB]
      show (B *ᵥ _) _ = (B *ᵥ _) _
      rw [mulVec_mulVec, ← Matrix.mul_assoc, hBMulC, Matrix.one_mul, one_mulVec]))
  generalize (of fun i k => c k i) = C at hBMulC hCMulB
  let e := indexEquivOfInv hCMulB hBMulC
  refine ⟨fun p => e.symm s(p.1, p.2), ⟨C.submatrix id e, B.submatrix e id, by rw [submatrix_mul_equiv, hCMulB, submatrix_id_id],
    by rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, hBMulC, submatrix_one_equiv]⟩,
    e.symm.surjective.forall.2 (Sym2.ind fun p q => ⟨(p, q), rfl⟩),
    fun χ => ⟨fun i => Sym2.lift ⟨fun p q => χ p * χ q, fun _ _ => mul_comm _ _⟩ (e i), funext fun p => by simp⟩,
    fun m => Matrix.ext fun p q => ?_⟩
  have : B.map (Int.cast : ℤ → ℝ) * C.map (Int.cast : ℤ → ℝ) = 1 :=
    (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans (by rw [hBMulC]; exact Matrix.map_one _ Int.cast_zero Int.cast_one)
  rw [← hB, Units.val_mk, ← submatrix_map, submatrix_mulVec_equiv, Function.comp_id, mulVec_mulVec, this, one_mulVec]
  rfl
end
theorem exists_bound9 (a : OptimalSubvarietyInputs) {g : ℕ} {D : Datum2} {b : Fin D.n → MatrixFamily g ℤ} {π} (h : termModel D b π) {c : ℝ} (hc : 0 < c) :
    ∃ (c' : ℝ) (P : IntGL D.n), 0 < c' ∧ ∀ τ, Siegel2.IsReduced3 c τ → D.IntegralChangeOfBasis P c' (π τ) := by
  obtain ⟨c₁, p₁, k₁⟩ := a.G.f.hWeightedNormConsequences g c hc
  obtain ⟨c₂, p₂, k₂⟩ := laurent_bound_of_surjective_pullback (Fin D.n) (SymplecticIndex g × SymplecticIndex g) (t := 2 * g + 2) (pow_pos p₁ 2) (by linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)])
  obtain ⟨f, P, s, ch, e⟩ := exists_quadratic_monomial_index h.toAuxVar2
  refine ⟨c₂, P, p₂, fun τ t => ⟨h.bij.1 t.1, ?_⟩⟩
  have w := (k₁ τ t).1
  obtain ⟨χ, q⟩ := ch (Sum.elim (fun i => ((τ i i).im)⁻¹) fun i => (τ i i).im)
  refine ⟨χ, k₂ f _ _ χ s (q.symm ▸ ((a.G.f.hSubstitutionInput _ _ _ _ _ p₁ w).2 _ _ w).1) fun u v => ?_⟩
  have j := (((a.G.f.hCoefficientNorm g).1 τ t.1).1)
  have j' : ∀ X : MatrixFamily g ℝ, J (Fin g) ℝ * (J (Fin g) ℝ * X) = -X := fun X => by rw [← mul_assoc, J_squared, neg_one_mul]
  rw [dotProduct_conj, twisted_killing_pairing_eq, trace_ad_eq_scaled_trace h.toAuxVar2, trace_ad_eq_scaled_trace h.toAuxVar2, h.monoElt, h.monoElt, show (u ∘ f) ⬝ᵥ _ *ᵥ (v ∘ f) = _ from tensor2 (of fun p q => u (f (p, q)))
    (of fun p q => v (f (p, q))) _, ← e, ← e, w.1, transpose_mul, transpose_eq_of_infinitesimally_symplectic (h.repMatrix _), J_transpose, Siegel2.extendModuli, h.hcLe2 τ t.1]
  rw [h.hcLe2 τ t.1] at j
  generalize taggedConsistencyRows ℝ b (π τ) = Y at *
  generalize taggedConsistencyRows ℝ b (_ *ᵥ u) = A
  generalize taggedConsistencyRows ℝ b (_ *ᵥ v) = B
  have k1_2 := congrArg (fun X => (A * (X * B)).trace) j
  have k2 := congrArg (fun X => (A * (B * X)).trace) j
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, j', neg_mul, mul_neg, neg_neg, trace_sub, trace_neg, trace_smul,
    smul_neg, smul_eq_mul, one_mul, mul_one] at k1_2 k2 ⊢
  linear_combination (-(g : ℝ) - 1) * (k1_2 + k2)

theorem integralChange_mono_const (a : OptimalSubvarietyInputs) {D : Datum2} {P c c' z} (u : 0 < c') (v : c' ≤ c) : D.IntegralChangeOfBasis P c z → D.IntegralChangeOfBasis P c' z := fun ⟨m, χ, w⟩ =>
  ⟨m, χ, (a.G.f.hSubstitutionInput _ Unit _ _ χ (u.trans_le v) w).1 _ u v⟩
theorem reducedMixedPoint_mono_const (a : OptimalSubvarietyInputs) {g r : ℕ} {c c' : ℝ} {T : CoordinateFamily (g + r)} (u : 0 < c') (v : c' ≤ c) (h : MixedShimura2.IsReducedMixedPoint c T) : MixedShimura2.IsReducedMixedPoint c' T :=
  ⟨h.1, (a.G.f.hTangentLift g).2.1 _ _ _ u v h.2.1, h.2.2⟩

theorem product_integralChange_input (a : OptimalSubvarietyInputs) (y : AuxiliaryConstructionInputs) : integralChangeProduct := fun D D' E e h P P' _ hc =>
  let ⟨η, k⟩ := (y.lp D D' E e h).2.1 P P'
  let ⟨c', p, q⟩ := integralChange_product_bound a.G.f.hSubstitutionInput h hc
  ⟨η, c', p, fun z z' => q P P' η z z' k⟩

theorem finite_integralChange_cover (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (y : AuxiliaryConstructionInputs) : integralBaseChangeFinite := by
  rintro g r ⟨D, IsDirectSumDecomposition, E, _, π, e, s, p⟩ P c hc
  obtain ⟨b, rfl, h⟩ := exists_basis_of_siegelModel s
  obtain ⟨c₁, P₁, p₁, k₁⟩ := exists_bound9 a h hc
  obtain ⟨η, c₂, p₂, k₂⟩ := product_integralChange_input a y IsDirectSumDecomposition D E e p P₁ P _ (lt_min p₁ hc)
  obtain ⟨𝒞, f, k₃⟩ := x.genusBound4 D P c hc
  refine ⟨min c c₂, Prod.mk η '' 𝒞, lt_min hc p₂, f.image _, fun z m q => ?_⟩
  obtain ⟨t, u, v⟩ := k₃ _ q
  exact ⟨(η, t), ⟨t, u, rfl⟩, reducedMixedPoint_mono_const a (lt_min hc p₂) (min_le_left _ _) m, v, integralChange_mono_const a (lt_min hc p₂) (min_le_right _ _)
    (k₂ _ _ (integralChange_mono_const a (lt_min p₁ hc) (min_le_left _ _) (k₁ _ m.2.1)) (integralChange_mono_const a (lt_min p₁ hc) (min_le_right _ _) q))⟩

theorem reduction_input_holds (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (y : AuxiliaryConstructionInputs) : FundamentalSetCover := fun g r B => by
  obtain ⟨c₀, p₀, k₀⟩ := a.G.red g
  obtain ⟨c₂, PP, p₂, k₂⟩ := x.red B.D
  have p := lt_min p₀ p₂
  choose c F p' f k using fun P => finite_integralChange_cover a x y g r B P _ p
  obtain ⟨c', p₃, k₃⟩ : ∃ c' : ℝ, 0 < c' ∧ ∀ P ∈ PP, c' ≤ c P := PP.eq_empty_or_nonempty.elim
    (fun e => ⟨1, one_pos, by simp [e]⟩) fun e => let ⟨P, _, u⟩ := PP.exists_min_image c e; ⟨c P, p' P, u⟩
  refine ⟨c', ⋃ P ∈ PP, F P, p₃, PP.finite_toSet.biUnion fun P _ => f P, fun z m => ?_⟩
  obtain ⟨γ, i, m'⟩ := (a.l.hSymmetricInput g r).2.2.2.2.2.2 c₀ k₀ _ m.1
  obtain ⟨δ, o, P, o', q⟩ := k₂ _ m.2
  obtain ⟨t, u, v1, v2, v3⟩ := k P (modularAction γ δ z) (reducedMixedPoint_mono_const a p (min_le_left _ _) m') (integralChange_mono_const a p (min_le_right _ _) q)
  exact ⟨γ, i, δ, o, t, Set.mem_biUnion o' u, reducedMixedPoint_mono_const a p₃ (k₃ P o') v1, v2, integralChange_mono_const a p₃ (k₃ P o') v3⟩
end MixedShimura3.D
