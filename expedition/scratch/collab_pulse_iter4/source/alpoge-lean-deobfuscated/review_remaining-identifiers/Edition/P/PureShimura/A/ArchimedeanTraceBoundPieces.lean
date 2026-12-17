/- Reading edition
Collects field-agreement, entry-membership and conjugate-transpose facts, and bounds a
trace built from root projections and a retraction under every complex automorphism,
toward the integral entry bound statement.
-/

import P.PureShimura.R.RootProjectionValuationLemmas
import P.AdditionalResults.C.ComplexEmbeddingsAndIndependentTuples

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.Instances3
open Matrix NumberField Finset
open Module (finrank)
open L (harm twistMatrix killing_matrix_transpose ad_complexify ad_neg)
open E (ComplexSubfield)
open SubdataAndModularForms (hMem8)

theorem agreesOn_sup {E F : ComplexSubfield} {σ τ : ℂ ≃+* ℂ} (a : IsRelated2 E σ τ) (b : IsRelated2 F σ τ) : IsRelated2 (E ⊔ F) σ τ := fun _ m =>
  sup_le (c := (RingHom.eqLocusField σ.toRingHom τ.toRingHom).toIntermediateField fun q => by
    show σ (algebraMap ℚ ℂ q) = τ (algebraMap ℚ ℂ q); simp) a b m
theorem exists_ringEquiv_extend_embedding (F : ComplexSubfield) [FiniteDimensional ℚ F] (φ : F →+* ℂ) : ∃ σ : ℂ ≃+* ℂ, ∀ y : F, σ y = φ y :=
  (Siegel2.F.complex_extensions_and_independence F.toSubfield (Module.finBasis ℚ F).equivFun.injective.countable).1 φ
theorem prod_embeddings_le_inv (E F : ComplexSubfield) [NumberField E] [NumberField ↥(E ⊔ F)] {c : ℕ} (hE : finrank ℚ E ≤ c) (hF : 20 * c ^ 6 ≤ finrank ℚ F)
    (s : Finset (ℂ ≃+* ℂ)) (hs : s.card ≤ c) (f : ℂ → ℝ) (hAtZero3 : ∀ z, 0 ≤ f z) (ξ : ↥(E ⊔ F)) {A ρ : ℝ} (A1 : 1 ≤ A) (hRhoNonneg11 : 0 ≤ ρ)
    (hRhoPow3 : ρ ^ c ^ 3 ≤ A⁻¹) (h : ∀ σ : ℂ ≃+* ℂ, f (σ ξ) ≤ A ^ 8 ∧ ((¬ ∃ τ ∈ s, IsRelated2 F σ τ) → f (σ ξ) ≤ 1 ∧
      (IsRelated2 E σ (.refl ℂ) → f (σ ξ) ≤ ρ))) : ∏ φ : ↥(E ⊔ F) →+* ℂ, f (φ ξ) ≤ A⁻¹ := by
  classical
  choose e he using exists_ringEquiv_extend_embedding (E ⊔ F)
  choose u hu using exists_ringEquiv_extend_embedding E
  let res := fun φ : ↥(E ⊔ F) →+* ℂ => φ.comp (IntermediateField.inclusion (le_sup_left : E ≤ E ⊔ F)).toRingHom
  have re : ∀ φ z (m : z ∈ E), e φ z = res φ ⟨z, m⟩ := fun φ z m => he φ ⟨z, le_sup_left (a := E) m⟩
  obtain ⟨embFinset, hb⟩ : ∃ t : Finset _, ∀ φ, φ ∈ t ↔ ∃ τ ∈ s, IsRelated2 F (e φ) τ := ⟨univ.filter _, fun _ => mem_filter_univ _⟩
  obtain ⟨fix, hx⟩ : ∃ t : Finset _, ∀ φ, φ ∈ t ↔ IsRelated2 E (e φ) (.refl ℂ) := ⟨univ.filter _, fun _ => mem_filter_univ _⟩
  have hCardLe : (univ : Finset (E →+* ℂ)).card ≤ c := (Embeddings.card E ℂ).trans_le hE
  have c1 : 1 ≤ c := Module.finrank_pos.trans_le hE
  have h1 : embFinset.card ≤ c * c := by
    refine (card_le_card (t := s.biUnion fun τ => univ.filter fun φ => IsRelated2 F (e φ) τ) fun φ m => by simpa using (hb φ).1 m).trans
      ((card_biUnion_le_card_mul _ _ c fun τ _ => (card_le_card_of_injOn res (fun _ _ => mem_univ _) fun φ a ψ b w =>
        RingHom.ext fun z => ?_).trans hCardLe).trans (by gcongr))
    rw [← he, ← he]
    exact agreesOn_sup (fun z m => by rw [re φ z m, re ψ z m, w])
      (fun z m => ((mem_filter.1 a).2 z m).trans ((mem_filter.1 b).2 z m).symm) z z.2
  have h2 : 20 * c ^ 6 ≤ c * fix.card := by
    refine hF.trans ((IntermediateField.finrank_le_of_le_right (le_sup_right : F ≤ E ⊔ F)).trans ((Embeddings.card _ ℂ).ge.trans
      ((card_le_card_of_injOn (t := univ ×ˢ fix) (fun φ => (res φ, (u (res φ)).symm.toRingHom.comp φ)) (fun φ _ => ?_)
        fun φ _ ψ _ w => ?_).trans (by rw [card_product]; gcongr))))
    · exact mem_product.2 ⟨mem_univ _, (hx _).2 fun z m => (re _ z m).trans
        ((u (res φ)).symm_apply_eq.2 (hu (res φ) ⟨z, m⟩).symm)⟩
    · obtain ⟨a, b⟩ := Prod.mk.inj w
      rw [a] at b
      exact RingHom.ext fun z => (u (res ψ)).symm.injective (RingHom.congr_fun b z)
  have h3 : c ^ 3 * (8 * embFinset.card + 1) ≤ (fix \ embFinset).card := by
    have := le_card_sdiff embFinset fix
    have : 20 * c ^ 5 ≤ fix.card := Nat.le_of_mul_le_mul_left (le_of_eq_of_le (by ring) h2) c1
    have : c ^ 3 * (8 * embFinset.card + 1) ≤ 8 * c ^ 5 + c ^ 3 := le_of_le_of_eq (b := c ^ 3 * (8 * (c * c) + 1)) (by gcongr) (by ring)
    have : c ^ 3 ≤ c ^ 5 := pow_le_pow_right₀ c1 (by norm_num)
    have : c * c ≤ c ^ 5 := (pow_two c).ge.trans (pow_le_pow_right₀ c1 (by norm_num))
    omega
  have hRhoLeOne : ρ ≤ 1 := (pow_le_one_iff_of_nonneg hRhoNonneg11 (by positivity)).1 (hRhoPow3.trans (inv_le_one_of_one_le₀ A1))
  calc _ ≤ ∏ φ, (if φ ∈ embFinset then A ^ 8 else 1) * (if φ ∈ fix \ embFinset then ρ else 1) := prod_le_prod₀ (fun _ _ => hAtZero3 _) fun φ _ => by
        obtain ⟨a, b⟩ := h (e φ)
        rw [he] at a b
        rw [← hb, ← hx] at b
        by_cases w : φ ∈ embFinset
        · simpa [w] using a
        · by_cases w' : φ ∈ fix
          exacts [by simpa [w, w'] using (b w).2 w', by simpa [w, w'] using (b w).1]
    _ = (A ^ 8) ^ embFinset.card * ρ ^ (fix \ embFinset).card := by simp only [prod_mul_distrib, prod_ite_mem, univ_inter, prod_const]
    _ ≤ (A ^ 8) ^ embFinset.card * A⁻¹ ^ (8 * embFinset.card + 1) := mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one hRhoNonneg11 hRhoLeOne h3).trans
        ((pow_mul _ _ _).trans_le (pow_le_pow_left₀ (by positivity) hRhoPow3 _))) (by positivity)
    _ = A⁻¹ := by rw [pow_succ A⁻¹, ← pow_mul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow, one_mul]

section
variable {n m : ℕ} {L : LieLattice2 n} {L₁ : LieLattice2 m} {ι κ μ : Type} {F : ComplexSubfield}
theorem involution_ofReal_eq_map (x : Vec2 n ℝ) : twistMatrix L (permutationTags x) = (twistMatrix L x).map (↑) := by
  show _ = Complex.ofRealHom.mapMatrix _
  rw [twistMatrix, twistMatrix, two_smul, two_smul, ad_complexify]
  simp only [map_add, map_one, map_pow]; rfl
theorem degree_blockSum_ge {J : Matrix (Fin m) (Fin n) ℂ} {J' : Matrix (Fin n) (Fin m) ℂ} {ε π : SquareMatrix n ℂ} (p : IsLieEmbedding L L₁ J J' ε) (hConjEq6 : Jᴴ = Jᵀ)
    (hConjT : J'ᴴ = J'ᵀ) {x : Vec2 n ℂ} {x₁ : Vec2 m ℂ} (e : J' *ᵥ x₁ = ε *ᵥ x) (i : π * ε * π = π * ε ∨ π * ε * π = ε * π)
    (k : πᴴ * killingMatrix2 L ℂ = killingMatrix2 L ℂ * π) (t : twistMatrix L x * π = π ∨ twistMatrix L x * π = -π) (a : SquareMatrix m ℂ) (h : a = J * π * J') :
    a * a = a ∧ aᴴ * killingMatrix2 L₁ ℂ = killingMatrix2 L₁ ℂ * a ∧ (twistMatrix L₁ x₁ * a = a ∨ twistMatrix L₁ x₁ * a = -a) := by
  subst h
  have u : ad L₁ ℂ x₁ * J = J * ad L ℂ x := by rw [← p.embed_mul_ad_eq_ad_mul_embed, e, ad_mulVec_center_eq_mul p.e, ← Matrix.mul_assoc, p.b]
  have w : twistMatrix L₁ x₁ * (J * π * J') = J * (twistMatrix L x * π) * J' := by
    simp only [twistMatrix, pow_two, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, ← u]
    simp only [Matrix.mul_assoc, ← u]
  have k' := congrArg transpose p.killingMatrix2
  simp only [transpose_mul, transpose_transpose, killing_matrix_transpose] at k'
  refine ⟨?_, ?_, t.imp (fun t => by rw [w, t]) fun t => by rw [w, t, Matrix.mul_neg, Matrix.neg_mul]⟩
  · rw [show J * π * J' * (J * π * J') = J * (π * (J' * J) * π) * J' by simp only [Matrix.mul_assoc], p.a]
    obtain i | i := i <;> rw [i]
    exacts [by simp only [Matrix.mul_assoc, p.c], by simp only [← Matrix.mul_assoc, p.b]]
  · rw [conjTranspose_mul, conjTranspose_mul, hConjEq6, hConjT, Matrix.mul_assoc, Matrix.mul_assoc, p.killingMatrix2, ← Matrix.mul_assoc _ _ J', k]
    simp only [← Matrix.mul_assoc, k']
theorem mul25 [Fintype κ] {A : Matrix ι κ ℂ} {B : Matrix κ μ ℂ} (a : entriesInField F A) (b : entriesInField F B) : entriesInField F (A * B) :=
  fun i j => sum_mem fun k _ => mul_mem (a i k) (b k j)
theorem entriesInField_ratCast (A : Matrix ι κ ℚ) : entriesInField F (hMem8 A) := fun _ _ => SubfieldClass.ratCast_mem F _
theorem entriesInField_one_sub_sum [Fintype ι] {π : ι → SquareMatrix n ℂ} (a : ∀ i, entriesInField F (π i)) : entriesInField F (1 - ∑ i, π i) := fun i j =>
  sub_mem (by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]) (by rw [Matrix.sum_apply]; exact sum_mem fun k _ => a k i j)
theorem conjTranspose_map_eq_transpose (t : IsTotallyRealGaloisNumberField F) {A : Matrix ι κ ℂ} (a : entriesInField F A) (σ : ℂ ≃+* ℂ) : (A.map σ)ᴴ = (A.map σ)ᵀ :=
  Matrix.ext fun i j => (t.2 _ (t.2 _ (a j i) σ).1 σ).2
theorem tags_mem_degreeBlock_of_mem_reduce {U : RationalSubspace n} {x : Vec2 n ℝ} (a : x ∈ project2 U) : permutationTags x ∈ degreeBlock U :=
  L.mem_rationalSpan_iff_forall_functional.2 fun φ => L.mem_real_span_iff_rho_add_central.1 a (φ ∘ₗ Complex.ofRealHom.toAddMonoidHom.toRatLinearMap)
end

section
variable {D D' : Datum2} {i : Support2 D D'} {c q c₁ C C' q₁ : ℕ} {s : BoundedReductionData i c q} {τ : SeparationBoundData s} (κ : LiftedCellData τ c₁ C C' q₁)
def residue_partition_sum_mem (j : Fin s.R'.m) (g : FiniteGrowthAlgebra κ.D₁.n) : ℂ :=
  (s.R'.π j * κ.b.J' * hMem8 g.1 * κ.b.J * (1 - ∑ j, s.R'.π j) * κ.b.J' * hMem8 g⁻¹.1 * κ.b.J).trace
theorem retract_map_basePoint_eq (σ : ℂ ≃+* ℂ) : κ.b.J'.map σ *ᵥ permutationTags κ.x' = s.ε.map σ *ᵥ permutationTags i.x' := by
  have : κ.b.J' * height_mul2 ℂ κ.b.ι = s.ε := by
    have := congrArg (κ.b.J' * ·) κ.b.conj_mul_eq2.2.2.2.1
    simpa only [← Matrix.mul_assoc, κ.b.conj_mul_eq2.1, κ.b.conj_mul_eq2.2.2.1] using this
  rw [← congrArg (·.map σ) this, map_mul8, ← mulVec_mulVec, LiftedCellData.x', W.reindexRat, L.complexify_mulVec2]
  congr 2
  exact Matrix.ext fun a b => by simp [height_mul2]
theorem norm_conj_residue_le_and_zero_imp (arithmetic_action_preserves_curve : transcendentalRatioDiscVariation) (g : FiniteGrowthAlgebra κ.D₁.n) (hg : harm κ.D₁.L g.1) (σ : ℂ ≃+* ℂ) (j : Fin s.R'.m) : ‖σ (residue_partition_sum_mem κ j g)‖ ≤ weightedProductSum κ.D₁ κ.x' g ∧
    (σ (residue_partition_sum_mem κ j g) = 0 → κ.b.J.map σ * (s.R'.π j).map σ * κ.b.J'.map σ * hMem8 g.1 *
      (κ.b.J.map σ * (1 - ∑ j, s.R'.π j) * κ.b.J'.map σ) = 0) := by
  have mem_roots_map_of_eval_eq_zero := s.mem_roots_map_of_eval_eq_zero.2.1
  have jp := (embeddingPair_of_reduction κ.b s.proj2.1.fa.2.2.1).map σ
  obtain ⟨k, e⟩ := (mem_roots_map_of_eval_eq_zero.pr j).2.2.2.2.2 σ
  have hx := tags_mem_degreeBlock_of_mem_reduce mem_roots_map_of_eval_eq_zero.pt.1.2.2
  have hCommPi : ∀ k, (s.R'.π k)ᴴ * killingMatrix2 D.L ℂ = killingMatrix2 D.L ℂ * s.R'.π k := fun k => by
    rw [← proj_opposite_transpose_killing, ← (mem_roots_map_of_eval_eq_zero.pr k).2.2.2.2.1]; rfl
  have T := fun π => degree_blockSum_ge (π := π) jp (conjTranspose_map_eq_transpose s.fl.1 κ.b.rat.1 σ) (conjTranspose_map_eq_transpose s.fl.1 κ.b.rat.2.1 σ) (retract_map_basePoint_eq κ σ)
  have := arithmetic_action_preserves_curve κ.D₁ g (κ.b.J.map σ * s.R'.π k * κ.b.J'.map σ) (κ.b.J.map σ * (1 - ∑ j, s.R'.π j) * κ.b.J'.map σ) _ κ.x'
    (κ.b.quarterMin.2.2.1.2.2.2.1 _ mem_roots_map_of_eval_eq_zero.pt.1.1) hg (involution_ofReal_eq_map _) fun a m => (List.mem_pair.1 m).elim
    (T _ (.inl (proj_mul_central_mul_proj s.R' k jp.e)) (hCommPi k) ?_ a) (T _ (.inr (ext_of_mulVec2 fun y => ?_)) ?_ (.inl (ext_of_mulVec2 fun y => ?_)) a)
  · rw [residue_partition_sum_mem, trace_mul_comm, map_trace2]
    simpa only [map_mul8, complexMatrix_map_ringEquiv2, compl_proj_map_eq_self σ mem_roots_map_of_eval_eq_zero, e, Matrix.mul_assoc] using this
  · obtain ⟨β, w⟩ : ∃ β : ℂ, twistMatrix D.L (permutationTags i.x') * s.R'.π k = β • s.R'.π k := ⟨1 + 2 * (s.R'.α k (permutationTags i.x') * s.R'.α k (permutationTags i.x')), by
      rw [twistMatrix, pow_two, add_mul, one_mul, smul_mul_assoc, mul_assoc, ad_mul_proj_eq_smul_proj s.R' k hx, mul_smul_comm, ad_mul_proj_eq_smul_proj s.R' k hx, add_smul,
        one_smul, mul_smul, mul_smul]⟩
    have := congrArg (HMul.hMul (twistMatrix D.L (permutationTags i.x'))) w
    rw [← mul_assoc, L.involution_mul_self (L.ad_complex_cube (connectedComponentIn_subset _ _ mem_roots_map_of_eval_eq_zero.pt.1.1)), one_mul, mul_smul_comm, w] at this
    have : ((β - 1) * (β + 1)) • s.R'.π k = 0 := by
      rw [show (β - 1) * (β + 1) = β * β - 1 by ring, sub_smul, mul_smul, ← this, one_smul, sub_self]
    rw [w]
    obtain z | z := smul_eq_zero.1 this
    · exact (mul_eq_zero.1 z).imp (fun z => by rw [sub_eq_zero.1 z, one_smul]) fun z => by
        rw [eq_neg_of_add_eq_zero_left z, neg_smul, one_smul]
    · exact .inl (by rw [z, smul_zero])
  · simp only [← mulVec_mulVec]
    exact compl_proj_fixes_torus s.R' (mulVec_mem_toral_of_mem_center s.R' jp.e (compl_proj_mulVec_mem_torus s.R' y))
  · rw [conjTranspose_sub, conjTranspose_one, conjTranspose_sum, sub_mul, mul_sub, sum_mul, mul_sum, one_mul, mul_one]
    simp only [hCommPi]
  · rw [← mulVec_mulVec, twistMatrix, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec _ (ad _ _ _),
      (s.R'.norm_charpoly_root_le _ hx).1 _ (compl_proj_mulVec_mem_torus s.R' y), mulVec_zero, smul_zero, add_zero]
theorem hReflBounds (τ : SeparationBoundData s) (l : pairConsistencyIndicator) : ‖(τ.N : ℚ_[l])‖ = if l ∈ τ.𝓛 then ((l.1 : ℝ) ^ τ.a l)⁻¹ else 1 := by
  rw [SeparationBoundData.N, Nat.cast_prod, norm_prod, ← prod_ite_eq' τ.𝓛 l fun l' => ((l.1 : ℝ) ^ τ.a l')⁻¹]
  refine prod_congr rfl fun l' _ => ?_
  rw [norm2 l (pow_pos l'.2.pos _), l'.2.factorization_pow, Finsupp.single_apply]
  by_cases e : l' = l
  · rw [if_pos e, if_pos (show l'.1 = l.1 from e ▸ rfl)]
  · rw [if_neg e, if_neg fun z => e (Subtype.ext z), pow_zero, inv_one]
theorem patchState (hFinal45 : structureProperties) (τ : SeparationBoundData s) {A : SquareMatrix D.n ℂ} (hA : entriesInField i.F A) (h : ∀ j, s.R'.z j ∈ lo D.L (-τ.hw) (-1) →
    s.R'.π j * A * (1 - ∑ j, s.R'.π j) = 0) (j : Fin s.R'.m) (hj : ad D.L ℂ (s.R'.z j) * i.e ≠ 0) :
    s.R'.π j * A * (1 - ∑ j, s.R'.π j) = 0 := by
  have mem_roots_map_of_eval_eq_zero := s.mem_roots_map_of_eval_eq_zero.2.1
  obtain ⟨w₁, w₂, w₃, w₄⟩ := τ.htPos2.w
  have hConjZero : ∀ σ, IsRelated2 i.F σ (.refl ℂ) → ∀ j k, (s.R'.π k).map σ = s.R'.π j → s.R'.π k * A * (1 - ∑ j, s.R'.π j) = 0 →
      s.R'.π j * A * (1 - ∑ j, s.R'.π j) = 0 := fun σ a j k e z => by
    rw [← e, ← map_eq_self_of_entries_fixed σ hA a, ← compl_proj_map_eq_self σ mem_roots_map_of_eval_eq_zero, ← map_mul8, ← map_mul8, z]; exact Matrix.map_zero _ (map_zero σ)
  obtain ⟨σ, hσ, w⟩ : ∃ σ, IsRelated2 i.F σ (.refl ℂ) ∧ s.R'.α j (σ ∘ τ.hw) ≠ 0 := by
    by_contra! w
    exact hj (((hFinal45 _ _ D.L D'.L ℂ _ s.R' _ _ _ (L.killing_det_ne_zero D.mem) (L.killing_det_ne_zero D'.mem) s.proj2.2.2.1 s.proj2.2.2.2.2.1).2.2.2 j).2.1
      fun a m => Submodule.span_le (p := LinearMap.ker (s.R'.α j)).2 (by rintro _ ⟨σ, p, rfl⟩; exact w σ p)
        (s.hy.2.2.2.2.2.2.2.1 _ w₁ w₂ w₃ (fun z m => let ⟨k, e⟩ := spec w₄ m; ⟨k, by simpa using e⟩) a m))
  obtain ⟨k, e⟩ := (mem_roots_map_of_eval_eq_zero.pr j).2.2.2.2.2 σ.symm
  replace e : (s.R'.π k).map σ = s.R'.π j := e ▸ Matrix.ext fun a b => σ.apply_symm_apply _
  refine hConjZero σ hσ j k e ?_
  obtain ⟨m, hm⟩ := exists_int_root_value s.R' k w₁ w₄
  obtain l | rfl | l := lt_trichotomy m 0
  · refine hConjZero starRingAut (fun z m => (s.fl.1.2 z m (.refl ℂ)).2) k (s.R'.conjIndex2 k) ((mem_roots_map_of_eval_eq_zero.pr _).2.2.2.2.1.trans (by rw [root_opposite_opposite]))
      (h _ (mem_lowerFilt_of_weight_le (j := m) (by omega) (mem_wt_iff.2 ?_)))
    rw [ad_neg, neg_mulVec, ((s.R'.norm_charpoly_root_le _ w₁).2 _).1, ((s.R'.norm_charpoly_root_le _ w₁).2 _).2, hm, neg_smul, neg_neg]
  · have := congrArg (·.map σ) (ad_mul_proj_eq_smul_proj s.R' k w₁)
    simp only [map_mul8, ad_map_eq_ad_comp, e, ad_mul_proj_eq_smul_proj s.R' j (comp_mem_degreeBlock_of_ringEquiv σ w₁), hm, Int.cast_zero, zero_smul, Matrix.map_zero _ (map_zero σ)] at this
    exact absurd ((s.R'.consequence_of_common_and_shared j).2.1.symm.trans (by rw [(smul_eq_zero.1 this).resolve_left w, zero_mulVec])) (s.R'.consequence_of_common_and_shared j).1
  · refine h _ (mem_lowerFilt_of_weight_le (j := -m) (by omega) (mem_wt_iff.2 ?_))
    rw [ad_neg, neg_mulVec, ((s.R'.norm_charpoly_root_le _ w₁).2 _).1, hm, Int.cast_neg, neg_smul]
end

theorem haStep (main_statement_of_inputs4 : BoundedSplitPrimeForPairs) (traceProjectionBound_of_inputs : TraceProjectionValuationBound) (arithmetic_action_preserves_curve : transcendentalRatioDiscVariation) (rational_norm_bound_holds : productFormulaBound) (hFinal45 : structureProperties) : BlockAnnihilationCriterion := fun c c₁ => by
  obtain ⟨C₀, h₀⟩ := traceProjectionBound_of_inputs c c₁
  refine ⟨C₀, fun C C' hC => ?_⟩
  obtain ⟨k, hk⟩ := h₀ C C' hC
  clear h₀
  refine ⟨(k + 11) * (c * c₁), fun D D' i q s τ q₁ κ hf q₂ H a a' ta hTa hH hN j hj y hy => ?_⟩
  replace hk := hk D D' i q s τ q₁ κ q₂ a a' ta hTa
  have mem_roots_map_of_eval_eq_zero := s.mem_roots_map_of_eval_eq_zero.2.1
  have jp := embeddingPair_of_reduction κ.b s.proj2.1.fa.2.2.1
  have := congrArg (· *ᵥ y) (patchState hFinal45 τ (mul25 (mul25 κ.b.rat.2.1 (entriesInField_ratCast (a * a'⁻¹).1)) κ.b.rat.1) (fun j hj => ?_) j hj)
  · simpa only [← mulVec_mulVec, compl_proj_fixes_torus s.R' hy, zero_mulVec] using this
  have ar := fun σ => norm_conj_residue_le_and_zero_imp κ arithmetic_action_preserves_curve (a * a'⁻¹) (mul_mem ta.1 (inv_mem hTa.1)).1.1.1 σ j
  by_contra ne
  have x0 : residue_partition_sum_mem κ j (a * a'⁻¹) ≠ 0 := fun z => ne (ext_of_mulVec2 fun y => by
    have e : κ.b.J * s.R'.π j * κ.b.J' * hMem8 (a * a'⁻¹).1 * (κ.b.J * (1 - ∑ j, s.R'.π j) * κ.b.J') = 0 := (ar (.refl ℂ)).2 z
    have := congrArg (fun X => (s.R'.π j * κ.b.J' * X * κ.b.J) *ᵥ (1 - ∑ j, s.R'.π j) *ᵥ y) e
    simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ κ.b.J' κ.b.J, jp.a, proj_mul_central_mul_proj s.R' j jp.e, Matrix.mul_assoc _ s.ε κ.b.J', jp.c,
      Matrix.mul_zero, Matrix.zero_mul, zero_mulVec] at this ⊢
    rwa [← mulVec_mulVec, ← mulVec_mulVec, compl_proj_fixes_torus s.R' (mulVec_mem_toral_of_mem_center s.R' jp.e (compl_proj_mulVec_mem_torus s.R' y)), mulVec_mulVec, Matrix.mul_assoc, jp.b,
      mulVec_mulVec] at this)
  have q0 := κ.b.quarterMin.2.1
  have p0 := ta.2.1
  have := s.mem_roots_map_of_eval_eq_zero.1.pt.2.2.1
  have := mem_roots_map_of_eval_eq_zero.pt.2.2.1
  have := s.fl.1.1
  have : NumberField ↥(s.L ⊔ s.L') := {}
  have : NumberField ↥(s.L ⊔ s.L' ⊔ i.F) := {}
  have hRationalPi : ∀ j, entriesInField (s.L ⊔ s.L' ⊔ i.F) (s.R'.π j) := fun j p r =>
    le_sup_left (a := s.L ⊔ s.L') (le_sup_right (a := s.L) ((mem_roots_map_of_eval_eq_zero.pr j).2.2.1 p r))
  have hRationalJ : entriesInField (s.L ⊔ s.L' ⊔ i.F) κ.b.J := fun p r => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.1 p r)
  have hRationalJPrime : entriesInField (s.L ⊔ s.L' ⊔ i.F) κ.b.J' := fun p r => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.2.1 p r)
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ↥(s.L ⊔ s.L' ⊔ i.F), ξ.1 = residue_partition_sum_mem κ j (a * a'⁻¹) * q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4) := ⟨⟨_, sum_mem fun p _ =>
    mul25 (mul25 (mul25 (mul25 (mul25 (mul25 (mul25 (hRationalPi j) hRationalJPrime) (entriesInField_ratCast _)) hRationalJ) (entriesInField_one_sub_sum hRationalPi)) hRationalJPrime) (entriesInField_ratCast _)) hRationalJ p p⟩ *
      q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4), by push_cast; rfl⟩
  have hSigmaXi : ∀ σ : ℂ ≃+* ℂ, σ ξ = σ (residue_partition_sum_mem κ j (a * a'⁻¹)) * q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4) := fun σ => by simp [hξ]
  have hOneLeSum : 1 ≤ q₁ + q₂ + H := by omega
  have := rational_norm_bound_holds _ ξ τ.N ((q₁ + q₂ + H : ℕ) ^ (k + 11)) (fun z => by
      have := congrArg Subtype.val z
      rw [hξ] at this
      simp [x0, q0.ne', p0.ne'] at this)
    (Nat.cast_ne_zero.2 (Nat.ne_zero_of_lt hN)) (fun φ => ?_) fun l _ => ⟨τ.v ⟨l, Fact.out⟩, ?_⟩
  · rw [← pow_mul] at this
    norm_cast at this
    exact hN.not_ge (this.trans (Nat.pow_le_pow_right hOneLeSum (Nat.mul_le_mul_left _
      ((IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul s.mem_roots_map_of_eval_eq_zero.2.2 κ.num.2.2.1)))))
  · obtain ⟨σ, e⟩ := exists_ringEquiv_extend_embedding _ φ
    have := (ar σ).1.trans hH
    simp only [← e, hSigmaXi, norm_mul, norm_pow, Complex.norm_natCast]
    calc _ ≤ ((q₁ + q₂ + H : ℕ) : ℝ) * (q₁ + q₂ + H : ℕ) ^ k * ((q₁ + q₂ + H : ℕ) ^ 6 * (q₁ + q₂ + H : ℕ) ^ 4) := by
          gcongr
          exacts [this.trans (Nat.cast_le.2 (by omega)), by omega, by omega, by omega]
      _ = _ := by ring
  obtain ⟨l, rfl⟩ : ∃ l' : pairConsistencyIndicator, l'.1 = l := ⟨⟨l, Fact.out⟩, rfl⟩
  show ∏ φ : _ →+* ℂ, (τ.v l).ν (φ ξ) ≤ _
  have n1 : ∀ N : ℕ, (τ.v l).ν N ≤ 1 := fun N => (main_statement_of_inputs4 2).2.1 _ _ (isIntegral_natCast N)
  rw [Rat.cast_natCast, hReflBounds]
  split_ifs with hl
  · obtain ⟨S, hS, cS⟩ := s.fl.2.2.2.2.2.1 l (τ.v l)
    obtain ⟨-, -, -, hPlaceProp, -, rc, -⟩ := τ.pl l hl
    have A1 : (1 : ℝ) ≤ l.1 ^ τ.a l := one_le_pow₀ (one_le_prime l)
    have c1 : 0 < c := Module.finrank_pos.trans_le s.mem_roots_map_of_eval_eq_zero.2.2
    refine prod_embeddings_le_inv _ _ s.mem_roots_map_of_eval_eq_zero.2.2 hf S hS _ (τ.v l).ν.nonneg ξ A1 (ρ := max (τ.r l) (l.1 ^ τ.a l)⁻¹) (by positivity) ?_ fun σ => ?_
    · obtain e | e := max_choice (τ.r l) (l.1 ^ τ.a l)⁻¹ <;> rw [e]
      exacts [by rwa [← one_div, le_div_iff₀ (by positivity)],
        pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ A1) (by positivity)]
    have u : (τ.v l).ν (σ ξ) ≤ (τ.v l).ν (σ (residue_partition_sum_mem κ j (a * a'⁻¹)) * q₁ ^ k) := by
      rw [hSigmaXi, map_mul]; exact mul_le_of_le_one_right ((τ.v l).ν.nonneg _) (by exact_mod_cast n1 (q₁ ^ 6 * q₂ ^ 4))
    obtain ⟨u₁, secondSeq⟩ := hk j hj l hl σ
    exact ⟨u.trans (u₁.trans_eq (pow_mul' _ _ _)), fun nb => (secondSeq fun ⟨ρ, p, e⟩ => nb ((cS ρ p).imp fun _ w =>
      ⟨w.1, fun z m => (e z m).trans (w.2 z m)⟩)).imp u.trans fun w e => u.trans (w e)⟩
  · refine prod_le_one₀ (fun _ _ => (τ.v l).ν.nonneg _) fun φ _ => ?_
    obtain ⟨σ, e⟩ := exists_ringEquiv_extend_embedding _ φ
    have hNuPos : ∀ N : ℕ, 0 < N → 0 < (τ.v l).ν N := fun N p => (τ.v l).ν.pos (Nat.cast_ne_zero.2 p.ne')
    have u₁ := hNuPos _ q0
    have secondSeq := hNuPos _ p0
    have hValPr := fun j => bounded_map_of_scaled_integral σ main_statement_of_inputs4 (τ.v l).toVal (mem_roots_map_of_eval_eq_zero.pr j).2.1 κ.num.1 q0
    have hValNum := bounded_map_of_scaled_integral σ main_statement_of_inputs4 (τ.v l).toVal κ.b.rat.2.2.1 dvd_rfl q0
    have hValRat := bounded_map_of_scaled_integral σ main_statement_of_inputs4 (τ.v l).toVal κ.b.rat.2.2.2.1 dvd_rfl q0
    have hInvBound := one_sub_sum_bounded ((one_le_inv₀ u₁).2 (n1 _)) hValPr
    have G : ∀ a a', κ.HasLocalCellControl q₂ a → κ.HasLocalCellControl q₂ a' → RationalPeriodMap (τ.v l).toVal (((τ.v l).ν q₂)⁻¹ * ((τ.v l).ν q₂)⁻¹) (hMem8 (a * a'⁻¹).1) :=
      fun a a' p p' => by
        rw [← map_reindex_conj_eq_complexMatrix (τ.v l), map_mul, map_inv, valuation_natCast_eq_padicNorm]
        exact bounded_map_padic_embedding _ (((p.2.2 l).1 hl).1.mul ((p'.2.2 l).1 hl).2 (by positivity) (by positivity))
    have := trace_val_le_of_entries ((((((((hValPr j).mul hValRat (by positivity) (by positivity)).mul (G a a' ta hTa) (by positivity) (by positivity)).mul hValNum
      (by positivity) (by positivity)).mul hInvBound (by positivity) (by positivity)).mul hValRat (by positivity) (by positivity)).mul
      (G a' a hTa ta) (by positivity) (by positivity)).mul hValNum (by positivity) (by positivity)) (by positivity)
    rw [← e, hSigmaXi, mul_right_comm, map_mul, map_mul, residue_partition_sum_mem, map_trace2, show (a * a'⁻¹)⁻¹ = a' * a⁻¹ by group]
    simp only [map_mul8, complexMatrix_map_ringEquiv2, map_sub4, map_one10, left_auxiliary_condition_proof, map_mul, map_pow]
    refine mul_le_one₀ ((mul_le_mul_of_nonneg_right this (by positivity)).trans_eq (by field_simp)) (by positivity)
      (pow_le_one₀ u₁.le (n1 _))
end PureShimura2.PadicLevelBounds.Instances3
