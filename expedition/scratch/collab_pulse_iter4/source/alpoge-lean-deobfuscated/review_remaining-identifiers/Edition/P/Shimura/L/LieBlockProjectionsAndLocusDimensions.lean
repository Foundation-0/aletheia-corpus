/- Reading edition
Develops coordinate projections for product data and block Lie algebras, proving lifting
results and decomposing mixed locus dimensions into kernel and projected contributions.
-/

import P.Shimura.M.MixedShimuraInputPackages
import P.PureShimura.R.RationalSubspaceRealSpans
import P.MixedShimura.L.LevelGroupActionAndDimensionLemmas

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace MixedShimura3.L
open Matrix Module PureShimura2 PureShimura2.L
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
open LinearGroup (prob shiftedVertexProduct)
variable {D D' E : Datum2} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}

section
variable {α β : Type} {x : Vec2 D.n α} {x' : Vec2 D'.n α}
theorem paired_vector_apply_equiv (a) : prob e x x' (e a) = Sum.elim x x' a := by simp only [prob, Function.comp_apply, Equiv.symm_apply_apply]
theorem paired_vector_apply_left (a) : prob e x x' (e (.inl a)) = x a := paired_vector_apply_equiv _
theorem paired_vector_apply_right (a) : prob e x x' (e (.inr a)) = x' a := paired_vector_apply_equiv _
variable (e) in
theorem exists_paired_vector (u : Vec2 E.n α) : ∃ x x', u = prob e x x' :=
  ⟨fun a => u (e (.inl a)), fun a => u (e (.inr a)), funext fun i => by
    obtain ⟨a | a, rfl⟩ := e.surjective i <;> simp only [paired_vector_apply_left, paired_vector_apply_right]⟩
theorem comp_paired_vector (f : α → β) : f ∘ prob e x x' = prob e (f ∘ x) (f ∘ x') := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i <;> simp only [Function.comp_apply, paired_vector_apply_left, paired_vector_apply_right]
theorem forall_paired_vector_iff (P : α → Prop) : (∀ i, P (prob e x x' i)) ↔ (∀ i, P (x i)) ∧ ∀ i, P (x' i) :=
  e.surjective.forall.trans (by simp only [Sum.forall, paired_vector_apply_left, paired_vector_apply_right])
end
section
variable {R : Type} [CommRing R] {x : Vec2 D.n R} {x' : Vec2 D'.n R} {A : SquareMatrix D.n R} {B : SquareMatrix D'.n R}
theorem paired_vector_eq_zero_iff : prob e x x' = 0 ↔ x = 0 ∧ x' = 0 :=
  funext_iff.trans ((forall_paired_vector_iff (· = 0)).trans (and_congr funext_iff funext_iff).symm)
theorem block_diagonal_apply_equiv (a b) : shiftedVertexProduct e A B (e a) (e b) = fromBlocks A 0 0 B a b := by
  simp only [shiftedVertexProduct, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
theorem block_diagonal_mulVec_pair : shiftedVertexProduct e A B *ᵥ prob e x x' = prob e (A *ᵥ x) (B *ᵥ x') := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i <;>
    simp only [mulVec, dotProduct, ← e.sum_comp, paired_vector_apply_left, paired_vector_apply_right, block_diagonal_apply_equiv, Fintype.sum_sum_type] <;> simp
end
end

section
variable {D D' : Datum2} {f : Fin D'.n → Fin D.n} {U U' : RationalSubspace D.n} {V : RationalSubspace D'.n} {y y' y'' w : Vec2 D.n ℝ}
def LayeredIndex (D D' : Datum2) (f : Fin D'.n → Fin D.n) : Prop :=
  ∀ (R : Type) [CommRing R] (a b : Vec2 D.n R), (ad D.L R a *ᵥ b) ∘ f = ad D'.L R (a ∘ f) *ᵥ (b ∘ f)
def scaledBoxBudget {n n' : ℕ} (f : Fin n' → Fin n) (V : RationalSubspace n') : RationalSubspace n := V.comap (LinearMap.funLeft ℚ ℚ f)
theorem mem_real_coordinate_comap_iff : w ∈ project2 (scaledBoxBudget f V) ↔ w ∘ f ∈ project2 V := by
  simp only [mem_real_span_iff_rho_add_central]; rfl
theorem LayeredIndex.sub2 (h : LayeredIndex D D' f) (s : D'.Sub V) : D.Sub (scaledBoxBudget f V) := fun a u b v => by
  show (ad D.L ℚ a *ᵥ b) ∘ f ∈ V
  rw [h]; exact s _ u _ v
theorem LayeredIndex.left_combined_of_linear_input (h : LayeredIndex D D' f) (hy : y ∈ D.X) (s : D'.TorsionMatrixCompatibility V (y ∘ f)) : D.TorsionMatrixCompatibility (scaledBoxBudget f V) y :=
  ⟨hy, h.sub2 s.2.1, fun a u => mem_real_coordinate_comap_iff.2 (by rw [h]; exact s.2.2 _ u)⟩
theorem LayeredIndex.pp (h : LayeredIndex D D' f) (u : w ∈ D.pp y) : w ∘ f ∈ D'.pp (y ∘ f) := by
  obtain ⟨z, rfl⟩ := u
  exact ⟨z ∘ f, (h ℝ y z).symm⟩
theorem LayeredIndex.partner (h : LayeredIndex D D' f) (hy : y ∘ f ∈ D'.X) : D.partner y ≤ scaledBoxBudget f (D'.partner (y ∘ f)) :=
  sInf_le ⟨h.sub2 (admissible_minimal_subspace hy).2.1, mem_real_coordinate_comap_iff.2 (admissible_minimal_subspace hy).2.2⟩
theorem dim_le_of_real_pp_inclusion (h : ∀ w ∈ project2 U, w ∈ D.pp y → w ∈ project2 U') : D.hFinMod U y ≤ D.hFinMod U' y :=
  Nat.div_le_div_right (Submodule.finrank_mono fun w u => ⟨h w u.1 u.2, u.2⟩)
theorem locus_dim_mono (h : U ≤ U') : D.hFinMod U y ≤ D.hFinMod U' y := dim_le_of_real_pp_inclusion fun _ u _ => realSpan_le_realSpan_iff.2 h u
theorem real_span_bot {n : ℕ} : project2 (⊥ : RationalSubspace n) = ⊥ := le_bot_iff.1 (realSpan_le_iff.2 fun x u => by
  rw [(Submodule.mem_bot _).1 u]; exact funext fun _ => Rat.cast_zero)
theorem locus_dim_bot : D.hFinMod ⊥ y = 0 := by rw [Datum2.hFinMod, real_span_bot, bot_inf_eq, finrank_bot]
theorem bot_compatible (h : y ∈ D.X) : D.TorsionMatrixCompatibility ⊥ y := ⟨h, fun x _ z u => by rw [(Submodule.mem_bot _).1 u, mulVec_zero]; exact zero_mem _,
  fun x u => by rw [(Submodule.mem_bot _).1 (real_span_bot.le (cast_mem_realSpan u)), mulVec_zero]; exact zero_mem _⟩
theorem dim_zero_of_trivial_pp_inter (h : ∀ w ∈ project2 U, w ∈ D.pp y → w = 0) : D.hFinMod U y = 0 :=
  Nat.le_zero.1 ((dim_le_of_real_pp_inclusion fun w u v => by rw [h w u v]; exact zero_mem _).trans locus_dim_bot.le)
theorem mem_smaller_of_dim_le (h : D.TorsionMatrixCompatibility U y) (h' : D.TorsionMatrixCompatibility U' y) (s : U ≤ U') (m : D.hFinMod U' y ≤ D.hFinMod U y) (u : w ∈ project2 U') (v : w ∈ D.pp y) : w ∈ project2 U :=
  ((Submodule.eq_of_le_of_finrank_le (inf_le_inf_right (D.pp y) (realSpan_le_realSpan_iff.2 s)) (by rw [finrank_inf_pp_eq_two_mul h, finrank_inf_pp_eq_two_mul h']; omega)).ge ⟨u, v⟩).1
theorem locus_mono (h : U ≤ U') : D.subspaceSlice U y ⊆ D.subspaceSlice U' y := fun _ u => ⟨u.1, realSpan_le_realSpan_iff.2 h u.2⟩
theorem locus_mem_symm (h : y ∈ D.X) (u : y' ∈ D.subspaceSlice U y) : y ∈ D.subspaceSlice U y' := ⟨h, by simpa using neg_mem u.2⟩

theorem sd_inf_dim_balance (x : LieAndAnalyticInputs) (h : D.TorsionMatrixCompatibility U y) (u : y' ∈ D.subspaceSlice U y) :
    D.sd y' + D.hFinMod (U ⊓ D.partner y) y = D.sd y + D.hFinMod (U ⊓ D.partner y') y' := by
  obtain ⟨h', m⟩ := (x.energyBounds D U y h).1 y' u
  have k : ∀ z, D.TorsionMatrixCompatibility U z → D.IsAdmissibleExtension (U ⊔ D.partner z) z ∧ D.hFinMod (U ⊔ D.partner z) z + D.hFinMod (U ⊓ D.partner z) z = D.sd z + D.hFinMod U z := fun z hz => by
    obtain ⟨a, b⟩ := (x.hBlock5 D U z).2 hz
    refine ⟨a, ?_⟩
    rw [← b, ← (x.overflow_le_bucket_capacity D _ z (compatible_inf hz (compatible_of_admissible (admissible_minimal_subspace hz.1)))).2.2.2.2.2.2.1, Datum2.slice, complexSpan_inf, inf_inf_distrib_right]
    rfl
  have s : ∀ z z', D.TorsionMatrixCompatibility U z → z' ∈ D.subspaceSlice U z → U ⊔ D.partner z' ≤ U ⊔ D.partner z := fun z z' a b => sup_le le_sup_left
    (sInf_le ⟨(k z a).1.2.1, by simpa using add_mem (realSpan_le_realSpan_iff.2 le_sup_left b.2) (k z a).1.2.2⟩)
  have e := le_antisymm (s _ _ h u) (s _ _ h' (locus_mem_symm h.1 u))
  have e' := ((x.energyBounds D _ y (compatible_of_admissible (k y h).1)).1 y' (locus_mono le_sup_left u)).2
  have k1_2 := (k y h).2
  have k2 := (k y' h').2
  rw [e] at k2
  omega
theorem centralizer_admissible_and_dim_zero {t} (h : y ∈ D.X) (p : LinearGroup.RationalSlTwoFrame D U t y) : D.IsAdmissibleExtension (LinearMap.ker (ad D.L ℚ (matrixCentralizer t)).mulVecLin) y ∧
    D.hFinMod (U ⊓ LinearMap.ker (ad D.L ℚ (matrixCentralizer t)).mulVecLin) y = 0 := by
  refine ⟨⟨h, fun a u b v => ?_, mem_real_span_iff_rho_add_central.2 fun φ => ?_⟩, dim_zero_of_trivial_pp_inter fun w u v => ?_⟩
  · have u' : ad D.L ℚ (matrixCentralizer t) *ᵥ a = 0 := u
    have v' : ad D.L ℚ (matrixCentralizer t) *ᵥ b = 0 := v
    have := congrArg (· *ᵥ b) (ad_bracket_eq_commutator (L := D.L) (matrixCentralizer t) a)
    simp only [u', ad_zero, zero_mulVec, sub_mulVec, ← mulVec_mulVec, v', mulVec_zero, sub_zero] at this
    exact this.symm
  · show ad D.L ℚ (matrixCentralizer t) *ᵥ _ = 0
    rw [ad_mul_vec_antisymm, ← functional_comp_ad_mulVec, show ad D.L ℝ y *ᵥ countable_algebraicClosure_rat (matrixCentralizer t) = 0 from p.2 _ p.1 (ad_mulVec_self _), neg_eq_zero]
    exact funext fun _ => φ.map_zero
  · have : ad D.L ℝ y *ᵥ w = 0 := ad_mulVec_mem_of_generators (W := ⊥) (U := U ⊓ _) (fun a s => p.2 a s.1 (by rw [ad_mul_vec_antisymm, neg_eq_zero]; exact s.2)) w u
    rw [← neg_eq_zero, ← ad_sq_on_pp_eq_neg h v, this, mulVec_zero]
theorem partner_inf_dim_zero {t} (h : y ∈ D.X) (p : LinearGroup.RationalSlTwoFrame D U t y) : D.hFinMod (U ⊓ D.partner y) y = 0 :=
  Nat.le_zero.1 ((locus_dim_mono (inf_le_inf_left _ (sInf_le (centralizer_admissible_and_dim_zero h p).1.2))).trans (centralizer_admissible_and_dim_zero h p).2.le)
theorem eq_of_common_centralizer_witness (x : LieAndAnalyticInputs) {t} (h : D.TorsionMatrixCompatibility U y) (u : y' ∈ D.subspaceSlice U y) (p : LinearGroup.RationalSlTwoFrame D U t y) (p' : LinearGroup.RationalSlTwoFrame D U t y') : y' = y := by
  obtain ⟨a, m⟩ := centralizer_admissible_and_dim_zero h.1 p
  have := ((x.energyBounds D ⊥ y (bot_compatible h.1)).2.1 _ (compatible_inf h (compatible_of_admissible a)) (locus_mono bot_le)).2 (m.trans locus_dim_bot.symm).le
  exact sub_eq_zero.1 (real_span_bot.le (this.ge ⟨u.1, realSpan_inf.ge ⟨u.2, sub_mem (centralizer_admissible_and_dim_zero u.1 p').1.2.2 a.2.2⟩⟩).2)
theorem partner_inf_dim_coordinate_comap {s : Fin D.n → Fin D'.n} (h : LayeredIndex D D' f) (h' : LayeredIndex D' D s) (e : ∀ i, f (s i) = i) (hy : y ∈ D.X) (hy' : y ∘ f ∈ D'.X) :
    D'.hFinMod (V ⊓ D'.partner (y ∘ f)) (y ∘ f) = D.hFinMod (scaledBoxBudget f V ⊓ D.partner y) y := by
  have c : ∀ {R : Type} (a : Vec2 D.n R), (a ∘ f) ∘ s = a := fun a => funext fun i => congrArg a (e i)
  have m : D'.partner (y ∘ f) ≤ LinearMap.eqLocus (LinearMap.funLeft ℚ ℚ (s ∘ f)) LinearMap.id := sInf_le ⟨fun a u b v => by
    have u' : (a ∘ s) ∘ f = a := u
    have v' : (b ∘ s) ∘ f = b := v
    show ((ad D'.L ℚ a *ᵥ b) ∘ s) ∘ f = ad D'.L ℚ a *ᵥ b
    rw [h', h, u', v'], mem_real_span_iff_rho_add_central.2 fun φ => congrArg (· ∘ f) (c (φ ∘ y))⟩
  have m' : project2 (D'.partner (y ∘ f)) ≤ LinearMap.eqLocus (LinearMap.funLeft ℝ ℝ (s ∘ f)) LinearMap.id :=
    realSpan_le_iff.2 fun a u => congrArg countable_algebraicClosure_rat (m u)
  have k : (project2 (scaledBoxBudget f V ⊓ D.partner y) ⊓ D.pp y).map (LinearMap.funLeft ℝ ℝ f) = project2 (V ⊓ D'.partner (y ∘ f)) ⊓ D'.pp (y ∘ f) := by
    rw [realSpan_inf, realSpan_inf]
    refine le_antisymm ?_ fun w ⟨⟨u, v⟩, p⟩ => ?_
    · rintro _ ⟨w, ⟨⟨u, v⟩, p⟩, rfl⟩
      exact ⟨⟨(mem_real_coordinate_comap_iff (f := f)).1 u, (mem_real_coordinate_comap_iff (f := f)).1 (realSpan_le_realSpan_iff.2 (h.partner hy') v)⟩, h.pp p⟩
    · have q : (w ∘ s) ∘ f = w := m' v
      have v' := mem_real_coordinate_comap_iff.1 (realSpan_le_realSpan_iff.2 (h'.partner (by rwa [c])) v)
      have p' := h'.pp p
      rw [c] at v' p'
      exact ⟨w ∘ s, ⟨⟨mem_real_coordinate_comap_iff.2 (by rwa [q]), v'⟩, p'⟩, q⟩
  rw [Datum2.hFinMod, Datum2.hFinMod, ← k, ← (Submodule.equivMapOfInjective _ (fun a b u => by
    rw [← c a, ← c b]; exact congrArg (· ∘ s) u) _).finrank_eq]
variable {E : Datum2} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}
theorem paired_vector_comp_left {R : Type} (a : Vec2 D.n R) (b : Vec2 D'.n R) : LinearGroup.prob e a b ∘ (e ∘ .inl) = a := funext paired_vector_apply_left
theorem paired_vector_comp_right {R : Type} (a : Vec2 D.n R) (b : Vec2 D'.n R) : LinearGroup.prob e a b ∘ (e ∘ .inr) = b := funext paired_vector_apply_right
theorem left_projection_preserves_bracket (h : LinearGroup.IsProductDatum e) : LayeredIndex E D (e ∘ .inl) := fun R _ a b => by
  obtain ⟨a, a', rfl⟩ := exists_paired_vector e a
  obtain ⟨b, b', rfl⟩ := exists_paired_vector e b
  rw [h.1, block_diagonal_mulVec_pair, paired_vector_comp_left, paired_vector_comp_left, paired_vector_comp_left]
theorem right_projection_preserves_bracket (h : LinearGroup.IsProductDatum e) : LayeredIndex E D' (e ∘ .inr) := fun R _ a b => by
  obtain ⟨a, a', rfl⟩ := exists_paired_vector e a
  obtain ⟨b, b', rfl⟩ := exists_paired_vector e b
  rw [h.1, block_diagonal_mulVec_pair, paired_vector_comp_right, paired_vector_comp_right, paired_vector_comp_right]
theorem paired_section_preserves_bracket {f : Fin D.n → Fin D'.n} (h : LinearGroup.IsProductDatum e) (h' : LayeredIndex D' D f) : LayeredIndex D' E (LinearGroup.prob e f id) := fun R _ a b => by
  rw [comp_paired_vector, comp_paired_vector, comp_paired_vector, h.1, block_diagonal_mulVec_pair, h']; rfl
theorem eq_zero_of_both_projections_zero {w : Vec2 E.n ℝ} (a : w ∘ (e ∘ .inl) = 0) (b : w ∘ (e ∘ .inr) = 0) : w = 0 := by
  obtain ⟨u, v, rfl⟩ := exists_paired_vector e w
  exact paired_vector_eq_zero_iff.2 ⟨(paired_vector_comp_left u v).symm.trans a, (paired_vector_comp_right u v).symm.trans b⟩
end
theorem finrank_le_add_of_kernel_injection {n a b : ℕ} {W : Submodule ℝ (Vec2 n ℝ)} {W₁ : Submodule ℝ (Vec2 a ℝ)} {W₂ : Submodule ℝ (Vec2 b ℝ)} (f₁ : Vec2 n ℝ →ₗ[ℝ] Vec2 a ℝ)
    (f₂ : Vec2 n ℝ →ₗ[ℝ] Vec2 b ℝ) (h : ∀ w ∈ W, f₁ w ∈ W₁) (h' : ∀ w ∈ W, f₁ w = 0 → f₂ w ∈ W₂ ∧ (f₂ w = 0 → w = 0)) :
    finrank ℝ W ≤ finrank ℝ W₁ + finrank ℝ W₂ := by
  rw [← (f₁.restrict h).finrank_range_add_finrank_ker]
  refine add_le_add (Submodule.finrank_le _) (LinearMap.finrank_le_finrank_of_injective (f := (f₂ ∘ₗ W.subtype ∘ₗ
    (LinearMap.ker (f₁.restrict h)).subtype).codRestrict W₂ fun w => (h' _ w.1.2 (congrArg Subtype.val w.2)).1) ?_)
  exact (injective_iff_map_eq_zero _).2 fun w u => Subtype.ext (Subtype.ext
    ((h' _ w.1.2 (congrArg Subtype.val w.2)).2 (congrArg Subtype.val u)))

section
open Siegel2 (CoordinateFamily MatrixFamily IsInfinitesimallySymplectic IsSymplecticLieSubalgebra HasBoundedDuplicationModel siegelProof rationalSymplecticAction)
open MixedShimura2 (IsParabolicInfinitesimal castBlock toSubmodule2 baseBlockLieSubalgebra weight_polynomial_matrix_bound two_pow_mono lowerRightBlock2 tau2 siegelBlockMatrices modular_uniform_below_budget lowerUnit hSignSq baseChangeSubmodule)
variable {g r : ℕ} {A A' : MatrixFamily (g + r) ℚ} {𝔩 𝔨 : Siegel2.Lie (g + r)} {𝔥 : Siegel2.Lie g} {T T' : CoordinateFamily (g + r)} {𝔲 otherSub : MixedShimura2.Sub r}
def blockKernel (g r : ℕ) : Siegel2.Lie (g + r) := LieSubalgebra.lieSpan ℚ _ {A | IsParabolicInfinitesimal A ∧ castBlock A = 0}
def parabolicBlockPreimage (r : ℕ) (𝔥 : Siegel2.Lie g) : Siegel2.Lie (g + r) := LieSubalgebra.lieSpan ℚ _ {A | IsParabolicInfinitesimal A ∧ castBlock A ∈ 𝔥}
def bracket2 (𝔩 : Siegel2.Lie (g + r)) : Siegel2.Lie g := LieSubalgebra.lieSpan ℚ _ (castBlock '' (𝔩 : Set (MatrixFamily (g + r) ℚ)))
theorem block_projection_mono (h : 𝔩 ≤ 𝔨) : bracket2 𝔩 ≤ bracket2 𝔨 := LieSubalgebra.lieSpan_mono (Set.image_mono h)
theorem block_kernel_eq_lift_bot : blockKernel g r = parabolicBlockPreimage r ⊥ := by simp only [blockKernel, parabolicBlockPreimage, LieSubalgebra.mem_bot]
theorem siegel_locus_dim_bot (τ : CoordinateFamily g) : Siegel2.hFinMod ⊥ τ = 0 := by
  have : Siegel2.project2 (⊥ : Siegel2.Lie g) = ⊥ := Submodule.span_eq_bot.2 (by
    rintro _ ⟨A, u, rfl⟩
    rw [(LieSubalgebra.mem_bot _).1 u]; exact Matrix.map_zero _ Rat.cast_zero)
  rw [Siegel2.hFinMod, this, bot_inf_eq, finrank_bot]
variable (a : OptimalSubvarietyInputs)
include a
theorem block_condition_iff_decomposition : IsParabolicInfinitesimal A ↔ ∃ c b v S, IsInfinitesimallySymplectic b ∧ S.IsSymm ∧ A = toSubmodule2 c b v S :=
  ⟨fun ⟨u, c, v⟩ => ⟨-c, ((a.l.hML2 g r).2.1 ℚ A (-c)).1 ⟨u, by simpa using v⟩⟩, fun ⟨c, u⟩ =>
    let k := ((a.l.hML2 g r).2.1 ℚ A c).2 u; ⟨k.1, -c, k.2⟩⟩
theorem project_block_matrix (c : ℚ) b (v : MixedShimura2.IsPowerProductForm g r ℚ) S : castBlock (toSubmodule2 c b v S) = b := ((a.l.hML2 g r).1 ℚ c c c b b v v S S).2.2.1
theorem projected_block_condition (h : IsParabolicInfinitesimal A) : IsInfinitesimallySymplectic (castBlock A) := by
  obtain ⟨c, b, v, S, u, -, rfl⟩ := (block_condition_iff_decomposition a).1 h
  rwa [project_block_matrix a]
theorem block_projection_lie_bracket (h : IsParabolicInfinitesimal A) (h' : IsParabolicInfinitesimal A') : castBlock ⁅A, A'⁆ = ⁅castBlock A, castBlock A'⁆ := by
  obtain ⟨c, b, v, S, u, -, rfl⟩ := (block_condition_iff_decomposition a).1 h
  obtain ⟨c', b', v', S', u', -, rfl⟩ := (block_condition_iff_decomposition a).1 h'
  rw [Ring.lie_def, ((a.l.hML2 g r).1 ℚ c c' c b b' v v' S S').2.2.2.2 u u', project_block_matrix a, project_block_matrix a, project_block_matrix a, Ring.lie_def]
theorem mem_block_lift_iff : A ∈ parabolicBlockPreimage r 𝔥 ↔ IsParabolicInfinitesimal A ∧ castBlock A ∈ 𝔥 := by
  obtain ⟨𝔭, p, -⟩ := (a.l.hMatrixInput g r).2.1
  refine ⟨fun h => ?_, fun h => LieSubalgebra.subset_lieSpan h⟩
  simp only [parabolicBlockPreimage, ← p] at h ⊢
  exact (LieSubalgebra.lieSpan_le (K := ⟨⟨⟨⟨{A | A ∈ 𝔭 ∧ castBlock A ∈ 𝔥}, fun u v => ⟨add_mem u.1 v.1, add_mem u.2 v.2⟩⟩,
    zero_mem _, zero_mem 𝔥⟩, fun c _ u => ⟨𝔭.smul_mem c u.1, 𝔥.smul_mem c u.2⟩⟩, fun u v => ⟨𝔭.lie_mem u.1 v.1, by
      rw [block_projection_lie_bracket a ((p _).1 u.1) ((p _).1 v.1)]; exact 𝔥.lie_mem u.2 v.2⟩⟩)).2 subset_rfl h
theorem mem_block_kernel_iff : A ∈ blockKernel g r ↔ IsParabolicInfinitesimal A ∧ castBlock A = 0 := by rw [block_kernel_eq_lift_bot, mem_block_lift_iff a, LieSubalgebra.mem_bot]
theorem mem_block_projection_iff (p : ∀ A ∈ 𝔩, IsParabolicInfinitesimal A) {b} : b ∈ bracket2 𝔩 ↔ ∃ A ∈ 𝔩, castBlock A = b := by
  refine ⟨fun h => ?_, fun h => LieSubalgebra.subset_lieSpan h⟩
  exact (LieSubalgebra.lieSpan_le (K := ⟨⟨⟨⟨castBlock '' (𝔩 : Set (MatrixFamily (g + r) ℚ)), by
    rintro _ _ ⟨A, u, rfl⟩ ⟨B, v, rfl⟩; exact ⟨A + B, add_mem u v, rfl⟩⟩, 0, zero_mem _, rfl⟩, by
    rintro c _ ⟨A, u, rfl⟩; exact ⟨c • A, 𝔩.smul_mem c u, rfl⟩⟩, by
    rintro _ _ ⟨A, u, rfl⟩ ⟨B, v, rfl⟩; exact ⟨⁅A, B⁆, 𝔩.lie_mem u v, block_projection_lie_bracket a (p _ u) (p _ v)⟩⟩)).2 subset_rfl h
theorem block_projection_is_symplectic (p : ∀ A ∈ 𝔩, IsParabolicInfinitesimal A) : IsSymplecticLieSubalgebra (bracket2 𝔩) := fun b h => by
  obtain ⟨A, u, rfl⟩ := (mem_block_projection_iff a p).1 h
  exact projected_block_condition a (p A u)
theorem block_kernel_le_lift : blockKernel g r ≤ parabolicBlockPreimage r 𝔥 := fun _ h => (mem_block_lift_iff a).2 ⟨((mem_block_kernel_iff a).1 h).1, ((mem_block_kernel_iff a).1 h).2 ▸ zero_mem _⟩
theorem le_lift_block_projection (p : ∀ A ∈ 𝔩, IsParabolicInfinitesimal A) : 𝔩 ≤ parabolicBlockPreimage r (bracket2 𝔩) := fun A h => (mem_block_lift_iff a).2 ⟨p A h, (mem_block_projection_iff a p).2 ⟨A, h, rfl⟩⟩
theorem kernel_sup_eq_lift_projection (p : ∀ A ∈ 𝔩, IsParabolicInfinitesimal A) : blockKernel g r ⊔ 𝔩 = parabolicBlockPreimage r (bracket2 𝔩) := le_antisymm (sup_le (block_kernel_le_lift a) (le_lift_block_projection a p)) fun A h => by
  obtain ⟨B, u, e⟩ := (mem_block_projection_iff a p).1 ((mem_block_lift_iff a).1 h).2
  rw [← sub_add_cancel A B]
  exact add_mem (le_sup_left (α := Siegel2.Lie (g + r)) ((mem_block_kernel_iff a).2 ⟨((mem_block_lift_iff a).1 (sub_mem h (le_lift_block_projection a p u))).1, sub_eq_zero.2 e.symm⟩))
    (le_sup_right (α := Siegel2.Lie (g + r)) u)
theorem mem_block_kernel_normalizer (h : IsParabolicInfinitesimal A) : A ∈ (blockKernel g r).normalizer := (LieSubalgebra.mem_normalizer_iff _ _).2 fun B u => by
  obtain ⟨u, v⟩ := (mem_block_kernel_iff a).1 u
  refine (mem_block_kernel_iff a).2 ⟨((mem_block_lift_iff a (𝔥 := ⊤)).1 (LieSubalgebra.lie_mem _ ((mem_block_lift_iff a).2 ⟨h, trivial⟩) ((mem_block_lift_iff a).2 ⟨u, trivial⟩))).1, ?_⟩
  rw [block_projection_lie_bracket a h u, v, lie_zero]
theorem block_kernel_compatible (h : T ∈ siegelBlockMatrices g r) : MixedShimura2.TorsionMatrixCompatibility (blockKernel g r) T :=
  let k := (a.l.hMatrixInput g r).2.2 T h
  (k.2.2.2.1 _ fun _ u => ((mem_block_kernel_iff a).1 u).1).2 fun A u => mem_block_kernel_normalizer a (k.1.2.1 A u)
theorem grading_element_mem_block_kernel : lowerRightBlock2 g r ∈ blockKernel g r :=
  (mem_block_kernel_iff a).2 ⟨(block_condition_iff_decomposition a).2 ⟨1, 0, 0, 0, by simp [IsInfinitesimallySymplectic], isSymm_zero, rfl⟩, project_block_matrix a _ _ _ _⟩
theorem kernel_inf_preserves_components (p : ∀ A ∈ 𝔩, IsParabolicInfinitesimal A) : weight_polynomial_matrix_bound (𝔩 ⊓ blockKernel g r) = weight_polynomial_matrix_bound 𝔩 ∧ two_pow_mono (𝔩 ⊓ blockKernel g r) = two_pow_mono 𝔩 := by
  have : ∀ v S, toSubmodule2 0 0 v S ∈ 𝔩 ⊓ blockKernel g r ↔ toSubmodule2 0 0 v S ∈ 𝔩 := fun v S => ⟨fun u => u.1, fun u => ⟨u, (mem_block_kernel_iff a).2 ⟨p _ u, project_block_matrix a _ _ _ _⟩⟩⟩
  simp only [weight_polynomial_matrix_bound, two_pow_mono, this, and_self]
theorem pure_block_le_projection : baseBlockLieSubalgebra 𝔩 ≤ bracket2 𝔩 := LieSubalgebra.lieSpan_mono fun _ u => ⟨_, u, project_block_matrix a _ _ _ _⟩
theorem project_lift_le : bracket2 (parabolicBlockPreimage r 𝔥) ≤ 𝔥 := LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨A, u, rfl⟩; exact ((mem_block_lift_iff a).1 u).2)
theorem pure_block_lift_eq (h : IsSymplecticLieSubalgebra 𝔥) : baseBlockLieSubalgebra (parabolicBlockPreimage r 𝔥) = 𝔥 := le_antisymm ((pure_block_le_projection a).trans (project_lift_le a)) fun b u => LieSubalgebra.subset_lieSpan
  ((mem_block_lift_iff a).2 ⟨(block_condition_iff_decomposition a).2 ⟨0, b, 0, 0, h b u, isSymm_zero, rfl⟩, by rwa [project_block_matrix a]⟩)
theorem lie_inf_compatible (h : MixedShimura2.TorsionMatrixCompatibility 𝔩 T) (h' : MixedShimura2.TorsionMatrixCompatibility 𝔨 T) : MixedShimura2.TorsionMatrixCompatibility (𝔩 ⊓ 𝔨) T := ((a.l.hPartitionInput g r 𝔩 T h).2.2.2.1 𝔨 h').1
theorem dim_split_of_grading_normalizer (h : MixedShimura2.TorsionMatrixCompatibility 𝔩 T) (w : lowerRightBlock2 g r ∈ 𝔩.normalizer) :
    Siegel2.TorsionMatrixCompatibility (baseBlockLieSubalgebra 𝔩) (tau2 T) ∧ MixedShimura2.hFinMod 𝔩 T = MixedShimura2.hFinMod (𝔩 ⊓ blockKernel g r) T + Siegel2.hFinMod (baseBlockLieSubalgebra 𝔩) (tau2 T) := by
  obtain ⟨-, k1_2, k2, -⟩ := a.l.subvarSpec g r T h.1
  obtain ⟨t, -, -, k⟩ := k2 𝔩 h.2.1 w
  have n := lie_inf_compatible a h (block_kernel_compatible a h.1)
  have e := ((k2 _ n.2.1 ((LieSubalgebra.mem_normalizer_iff _ _).2 fun B u =>
    ⟨(LieSubalgebra.mem_normalizer_iff _ _).1 w B u.1, LieSubalgebra.lie_mem _ (grading_element_mem_block_kernel a) u.2⟩)).2.2.2 n).2.2
  have z : baseBlockLieSubalgebra (𝔩 ⊓ blockKernel g r) = ⊥ := le_bot_iff.1 ((pure_block_le_projection a).trans ((block_projection_mono (inf_le_right.trans (block_kernel_le_lift a))).trans (project_lift_le a)))
  rw [z, siegel_locus_dim_bot, (kernel_inf_preserves_components a h.2.1).1, (kernel_inf_preserves_components a h.2.1).2] at e
  have := (k h).2.2
  exact ⟨((k1_2 _ _ _ t).2.1 (k h).1).1, by omega⟩
theorem block_lift_admissibility_and_locus (s : IsSymplecticLieSubalgebra 𝔥) (h : T ∈ siegelBlockMatrices g r) : (MixedShimura2.IsAdmissibleExtension (parabolicBlockPreimage r 𝔥) T ↔ Siegel2.IsAdmissibleExtension 𝔥 (tau2 T)) ∧
    (MixedShimura2.TorsionMatrixCompatibility (parabolicBlockPreimage r 𝔥) T → ∀ T' ∈ siegelBlockMatrices g r, T' ∈ MixedShimura2.lieLocus (parabolicBlockPreimage r 𝔥) T ↔ tau2 T' ∈ Siegel2.lieLocus 𝔥 (tau2 T)) := by
  have q : ∀ 𝔩 : Siegel2.Lie (g + r), (∀ A ∈ 𝔩, IsParabolicInfinitesimal A) → blockKernel g r ≤ 𝔩 → ∀ T ∈ siegelBlockMatrices g r,
      (MixedShimura2.IsAdmissibleExtension 𝔩 T ↔ Siegel2.IsAdmissibleExtension (baseBlockLieSubalgebra 𝔩) (tau2 T) ∧ lowerUnit T ∈ baseChangeSubmodule ℝ (weight_polynomial_matrix_bound (blockKernel g r)) ∧ hSignSq T ∈ baseChangeSubmodule ℂ (two_pow_mono (blockKernel g r))) ∧ (MixedShimura2.TorsionMatrixCompatibility 𝔩 T → MixedShimura2.lieLocus 𝔩 T =
        {T' ∈ siegelBlockMatrices g r | tau2 T' ∈ Siegel2.lieLocus (baseBlockLieSubalgebra 𝔩) (tau2 T) ∧ lowerUnit T' - lowerUnit T ∈ baseChangeSubmodule ℝ (weight_polynomial_matrix_bound (blockKernel g r)) ∧ hSignSq T' - hSignSq T ∈ baseChangeSubmodule ℂ (two_pow_mono (blockKernel g r))}) := by
    intro 𝔩 p s T h
    obtain ⟨-, k1_2, k2, -⟩ := a.l.subvarSpec g r T h
    obtain ⟨t, -, e, k⟩ := k2 𝔩 p (𝔩.le_normalizer (s (grading_element_mem_block_kernel a)))
    rw [← inf_eq_right.2 s, (kernel_inf_preserves_components a p).1, (kernel_inf_preserves_components a p).2, ← (k1_2 _ _ _ t).1, ← e (s (grading_element_mem_block_kernel a))]
    exact ⟨Iff.rfl, fun n => (k n).2.1⟩
  obtain ⟨𝔭, p, v⟩ := (a.l.hMatrixInput g r).2.1
  have v' := fun T h => ((q 𝔭 (fun A => (p A).1) (fun A u => (p A).2 ((mem_block_kernel_iff a).1 u).1) T h).1.1 (v T h).1).2
  obtain ⟨hLeft, hRight⟩ := q (parabolicBlockPreimage r 𝔥) (fun A u => ((mem_block_lift_iff a).1 u).1) (block_kernel_le_lift a) T h
  rw [pure_block_lift_eq a s] at hLeft hRight
  refine ⟨hLeft.trans (and_iff_left (v' T h)), fun n T' h' => ?_⟩
  rw [hRight n]
  exact ⟨fun u => u.2.1, fun u => ⟨h', u, sub_mem (v' T' h').1 (v' T h).1, sub_mem (v' T' h').2 (v' T h).2⟩⟩
theorem mem_kernel_locus_of_tau_eq (h : T ∈ siegelBlockMatrices g r) (h' : T' ∈ siegelBlockMatrices g r) (e : tau2 T' = tau2 T) : T' ∈ MixedShimura2.lieLocus (blockKernel g r) T := by
  have n := block_kernel_compatible a h
  rw [block_kernel_eq_lift_bot] at n ⊢
  exact ((block_lift_admissibility_and_locus a (fun b u => by simp [(LieSubalgebra.mem_bot _).1 u, IsInfinitesimallySymplectic]) h).2 n T' h').2 ⟨h'.2, by simp [e]⟩
theorem block_projection_dim_and_locus (h : MixedShimura2.TorsionMatrixCompatibility 𝔩 T) : Siegel2.TorsionMatrixCompatibility (bracket2 𝔩) (tau2 T) ∧ MixedShimura2.hFinMod 𝔩 T = MixedShimura2.hFinMod (𝔩 ⊓ blockKernel g r) T + Siegel2.hFinMod (bracket2 𝔩) (tau2 T) ∧
    ∀ T' ∈ MixedShimura2.lieLocus 𝔩 T, tau2 T' ∈ Siegel2.lieLocus (bracket2 𝔩) (tau2 T) := by
  have s := block_projection_is_symplectic a h.2.1
  obtain ⟨n, e⟩ := ((a.l.hPartitionInput g r _ T (block_kernel_compatible a h.1)).2.2.2.1 𝔩 h).2.2.2.2 fun A u => mem_block_kernel_normalizer a (h.2.1 A u)
  rw [kernel_sup_eq_lift_projection a h.2.1] at n e
  obtain ⟨n', e'⟩ := dim_split_of_grading_normalizer a n (LieSubalgebra.le_normalizer _ (block_kernel_le_lift a (grading_element_mem_block_kernel a)))
  rw [pure_block_lift_eq a s] at n' e'
  rw [inf_eq_right.2 (block_kernel_le_lift a)] at e'
  rw [inf_comm] at e
  exact ⟨n', by omega, fun T' u => ((block_lift_admissibility_and_locus a s h.1).2 n T' u.1).1 (MixedShimura2.locus_mono (le_lift_block_projection a h.2.1) T u)⟩
theorem vertical_le_kernel_and_valid (p : ∀ A ∈ modular_uniform_below_budget g 𝔲, IsParabolicInfinitesimal A) : modular_uniform_below_budget g 𝔲 ≤ blockKernel g r ∧ MixedShimura2.Special2.depth4 𝔲 := by
  have k := (a.l.hML2 g r).2.2.1 𝔲
  refine ⟨fun A u => (mem_block_kernel_iff a).2 ⟨p A u, ?_⟩, fun S u => ?_⟩
  · obtain ⟨S, -, rfl⟩ := (k A).1 u
    exact project_block_matrix a _ _ _ _
  · obtain ⟨c, b, v, S', -, s, e⟩ := (block_condition_iff_decomposition a).1 (p _ ((k _).2 ⟨S, u, rfl⟩))
    rwa [(((a.l.hML2 g r).1 ℚ _ _ c _ _ _ _ _ _).2.1.1 e).2.2.2]
theorem project_hull_eq_partner (s : MixedShimura2.Special2.depth4 𝔲) (h : T ∈ siegelBlockMatrices g r) : bracket2 (MixedShimura2.specialHull 𝔲 T) = Siegel2.partner (tau2 T) := by
  obtain ⟨-, k, -, -, -, k'⟩ := (a.l.hMatrixInput g r).2.2 T h
  obtain ⟨m, n, -⟩ := k' 𝔲 s
  obtain ⟨l, l'⟩ := (a.G.f.hLocalUniformization g).2.2.2.2 (tau2 T) h.2
  exact le_antisymm ((block_projection_mono (sup_le (k _ ((block_lift_admissibility_and_locus a l.2.1 h).1.2 l).2.2) ((vertical_le_kernel_and_valid a n.2.1).1.trans (block_kernel_le_lift a)))).trans (project_lift_le a))
    (l' _ ((block_lift_admissibility_and_locus a (block_projection_is_symplectic a m.2.1) h).1.1 (m.up (le_lift_block_projection a m.2.1) fun A u => ((mem_block_lift_iff a).1 u).1)).2.2)
theorem lift (h : T ∈ siegelBlockMatrices g r) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    ∃ T', tau2 T' = τ ∧ ∀ 𝔩, MixedShimura2.TorsionMatrixCompatibility 𝔩 T → τ ∈ Siegel2.lieLocus (bracket2 𝔩) (tau2 T) → T' ∈ MixedShimura2.lieLocus 𝔩 T := by
  obtain ⟨v, s, hAux, w⟩ := (a.l.subvarSpec g r T h).1
  obtain ⟨g1, -, g2⟩ := (a.l.hOptimalInput g r).1 ℚ
  obtain ⟨c1, c2, -⟩ := a.l.hSymmetricInput g r
  have q : MixedShimura2.IsLowFixingSymplectic (MixedShimura2.jacobiBlockMatrix 1 v s) := (g1 _).2 ⟨1, one_mem _, v, s, hAux, rfl⟩
  have pc : ∀ A, IsParabolicInfinitesimal A → castBlock (MixedShimura2.jacobiBlockMatrix 1 v s * A * (MixedShimura2.jacobiBlockMatrix 1 v s)⁻¹) = castBlock A := fun A u => by
    obtain ⟨c, b, v', S, u', -, rfl⟩ := (block_condition_iff_decomposition a).1 u
    rw [(g2 1 (one_mem _) v s).2.2 c b v' S u', mul_nonsing_inv_cancel_right _ _ (SymplecticGroup.symplectic_det q.1), project_block_matrix a,
      project_block_matrix a, inv_one, mul_one, one_mul]
  have ta : ∀ X ∈ siegelBlockMatrices g r, tau2 (rationalSymplecticAction (MixedShimura2.jacobiBlockMatrix 1 v s) X) = tau2 X := fun X u => by
    have m := ((a.l.hMFourth g r X u).2.2.2 _ q).1
    have e := (c2 (tau2 X) u.2 (lowerUnit X) _ (c1 X u).2.1).2.2.2.2 1 (one_mem _) v s hAux
    rw [show MixedShimura2.point2 _ _ _ = X from (c1 X u).1, ((a.G.f.hLTwo g).2.2.1 _).1] at e
    rw [e]
    ext i j
    simp [tau2, MixedShimura2.point2]
  generalize MixedShimura2.jacobiBlockMatrix 1 v s = α at q pc ta w
  obtain ⟨q', -, -, t⟩ := a.l.subvar g r α q
  have d := SymplecticGroup.symplectic_det q.1
  have m := ((a.l.hMFourth g r T h).2.2.2 _ q).1
  obtain ⟨m', e1, e2, e3, -⟩ := c2 τ hτ (lowerUnit (rationalSymplecticAction α T)) _ (c1 _ m).2.1
  obtain ⟨m'', -, mu⟩ := (a.l.hMFourth g r _ m').2.2.2 _ q'
  refine ⟨_, by rw [← ta _ m'', ← mu α q, mul_nonsing_inv _ d, ((a.G.f.hLTwo _).2.2.1 _).1, e1], fun 𝔩 n u => ?_⟩
  obtain ⟨lieWitness, c⟩ := (a.G.f.hRouting2 _ α q.1).1 𝔩
  obtain ⟨t1, -, t2, -⟩ := (t 𝔩 lieWitness c).2.2 T h
  have n' := t1 n
  have w' := (((a.l.hMatrixInput g r).2.2 _ m).2.2.2.1 lieWitness n'.2.1).1 n' w
  obtain ⟨n0, d0⟩ := dim_split_of_grading_normalizer a n' w'
  obtain ⟨n1, d1, -⟩ := block_projection_dim_and_locus a n'
  have hLocusMono : ∀ {𝔞 𝔟 : Siegel2.Lie g} τ, 𝔞 ≤ 𝔟 → Siegel2.lieLocus 𝔞 τ ⊆ Siegel2.lieLocus 𝔟 τ := fun τ s _ u => ⟨u.1, Submodule.span_mono (Set.image_mono s) u.2⟩
  have e := (((a.G.f.levelProperty g _ _ n0).2.2.2.1 _ n1).2 (hLocusMono _ (pure_block_le_projection a))).2 (by omega)
  have : MixedShimura2.point2 τ (lowerUnit (rationalSymplecticAction α T)) (hSignSq (rationalSymplecticAction α T)) ∈ MixedShimura2.lieLocus lieWitness (rationalSymplecticAction α T) := by
    rw [(((a.l.subvarSpec g r _ m).2.2.1 lieWitness n'.2.1 w').2.2.2 n').2.1, e, ta T h]
    refine ⟨m', e1.symm ▸ hLocusMono _ (LieSubalgebra.lieSpan_mono ?_) u, by simp [e2], by simp [e3]⟩
    rintro _ ⟨A, s, rfl⟩
    exact ⟨_, (c A).1 s, pc A (n.2.1 A s)⟩
  obtain ⟨X, u, e⟩ := t2.ge this
  rwa [← e, ← ((a.l.hMFourth g r X u.1).2.2.2 _ q).2.2 _ q', nonsing_inv_mul _ d, ((a.G.f.hLTwo _).2.2.1 _).1]
theorem hull_inf_dim_balance (h : MixedShimura2.TorsionMatrixCompatibility 𝔩 T) (w : T' ∈ MixedShimura2.lieLocus 𝔩 T) (u : modular_uniform_below_budget g 𝔲 ≤ 𝔩) (u' : modular_uniform_below_budget g otherSub ≤ 𝔩) :
    MixedShimura2.hFinMod (MixedShimura2.specialHull otherSub T') T' + MixedShimura2.hFinMod (𝔩 ⊓ MixedShimura2.specialHull 𝔲 T) T = MixedShimura2.hFinMod (MixedShimura2.specialHull 𝔲 T) T + MixedShimura2.hFinMod (𝔩 ⊓ MixedShimura2.specialHull otherSub T') T' := by
  obtain ⟨h', e, m⟩ := (a.l.hPartitionInput g r 𝔩 T h).2.1 T' w
  have k : ∀ 𝔲 T, MixedShimura2.TorsionMatrixCompatibility 𝔩 T → modular_uniform_below_budget g 𝔲 ≤ 𝔩 → MixedShimura2.IsAdmissibleExtension (𝔩 ⊔ MixedShimura2.specialHull 𝔲 T) T ∧
      MixedShimura2.hFinMod (𝔩 ⊔ MixedShimura2.specialHull 𝔲 T) T + MixedShimura2.hFinMod (𝔩 ⊓ MixedShimura2.specialHull 𝔲 T) T = MixedShimura2.hFinMod 𝔩 T + MixedShimura2.hFinMod (MixedShimura2.specialHull 𝔲 T) T := fun 𝔲 T h u => by
    obtain ⟨-, -, -, k, -, k'⟩ := (a.l.hMatrixInput g r).2.2 T h.1
    have m := (k' 𝔲 (vertical_le_kernel_and_valid a fun A s => h.2.1 A (u s)).2).1
    have := ((a.l.hPartitionInput g r 𝔩 T h).2.2.2.1 _ (m.left_combined_of_linear_input a.l)).2.2.2.2 (sup_le ((k 𝔩 h.2.1).1 h) (u.trans 𝔩.le_normalizer))
    exact ⟨m.up le_sup_right this.1.2.1, this.2⟩
  obtain ⟨b, k1_2⟩ := k 𝔲 T h u
  obtain ⟨b', k2⟩ := k otherSub T' h' u'
  have c := b.mem_lie_domain_iff_admissible.1 (MixedShimura2.locus_mono le_sup_left _ w)
  have c' := b'.mem_lie_domain_iff_admissible.1 (MixedShimura2.locus_mono le_sup_left _ (e.ge (MixedShimura2.mem_own_lie_domain 𝔩 h.1)))
  rw [show 𝔩 ⊔ MixedShimura2.specialHull otherSub T' = 𝔩 ⊔ MixedShimura2.specialHull 𝔲 T from le_antisymm (sup_le le_sup_left (sup_le (c.partner_le a.l) (u'.trans le_sup_left)))
    (sup_le le_sup_left (sup_le (c'.partner_le a.l) (u.trans le_sup_left))), b.mixed_dim_eq_kernel_add_projected a.l c] at k2
  omega
end

section
open Siegel2 (CoordinateFamily)
open MixedShimura2 (IsParabolicInfinitesimal tau2 siegelBlockMatrices modular_uniform_below_budget)
open MixedDatum
variable {g r : ℕ} {B : MixedDatum g} {𝔩 𝔨 : Siegel2.Lie (g + r)} {T T' : CoordinateFamily (g + r)} {𝔲 otherSub : MixedShimura2.Sub r} {l k : B.L r} {x z : B.P r}
def toGeometricPoint3 (B : MixedDatum g) (𝔩 : Siegel2.Lie (g + r)) : RationalSubspace B.IsDirectSumDecomposition.n := (bracket2 𝔩).toSubmodule.comap B.ρ
def ignoreExtra (l : B.L r) : RationalSubspace B.E.n := l.2 ⊓ scaledBoxBudget (B.e ∘ .inl) (toGeometricPoint3 B l.1)
theorem projected_comap_mono (h : 𝔩 ≤ 𝔨) : toGeometricPoint3 B 𝔩 ≤ toGeometricPoint3 B 𝔨 := fun _ u => block_projection_mono h u
theorem mixed_projection_mono (h : l ≤ k) : ignoreExtra l ≤ ignoreExtra k := inf_le_inf h.2 fun _ u => projected_comap_mono h.1 u
theorem flip_inl : B.flipFirstBlock x ∘ (B.e ∘ .inl) = B.π (tau2 x.1) := paired_vector_comp_left _ _
theorem mem_X (h : T ∈ siegelBlockMatrices g r) : B.π (tau2 T) ∈ B.IsDirectSumDecomposition.X := B.sum_single_mul_eq.2.2.2.2.1.mapsTo h.2
theorem paired_point_mem_domain (h : x ∈ B.X r) : B.flipFirstBlock x ∈ B.E.X := (B.levelPowerOperator_prod.2.1 _ _).2 ⟨mem_X h.1, h.2⟩
theorem mem_domain_of_paired_point (h : x.1 ∈ siegelBlockMatrices g r) (h' : B.flipFirstBlock x ∈ B.E.X) : x ∈ B.X r := ⟨h, ((B.levelPowerOperator_prod.2.1 _ _).1 h').2⟩
variable (a : OptimalSubvarietyInputs)
include a
theorem mixed_dim_eq_kernel_add_projected (p : ∀ A ∈ l.1, IsParabolicInfinitesimal A) : hFinMod l x = MixedShimura2.hFinMod (l.1 ⊓ blockKernel g r) x.1 + B.E.hFinMod (ignoreExtra l) (B.flipFirstBlock x) := by
  rw [hFinMod, ignoreExtra, ← Submodule.span_eq (scaledBoxBudget _ _)]
  exact congrArg (fun S => _ + B.E.hFinMod (l.2 ⊓ Submodule.span ℚ S) (B.flipFirstBlock x)) (Set.ext fun _ => (mem_block_projection_iff a p).symm)
theorem kernel_inf_dim_constant_on_locus (h : MixedShimura2.TorsionMatrixCompatibility 𝔩 T) (w : T' ∈ MixedShimura2.lieLocus 𝔩 T) : MixedShimura2.hFinMod (𝔩 ⊓ blockKernel g r) T' = MixedShimura2.hFinMod (𝔩 ⊓ blockKernel g r) T := by
  obtain ⟨h', -, m⟩ := (a.l.hPartitionInput g r 𝔩 T h).2.1 T' w
  obtain ⟨n, e, s⟩ := block_projection_dim_and_locus a h
  have e' := (block_projection_dim_and_locus a h').2.1
  have := ((a.G.f.levelProperty g _ _ n).2.1 _ (s T' w)).2.2
  omega
theorem hull_admissible (s : MixedShimura2.Special2.depth4 𝔲) (h : T ∈ siegelBlockMatrices g r) : MixedShimura2.IsAdmissibleExtension (MixedShimura2.specialHull 𝔲 T) T := (((a.l.hMatrixInput g r).2.2 T h).2.2.2.2.2 𝔲 s).1
theorem inf_compatible_and_locus_inter (h : TorsionMatrixCompatibility l x) (h' : TorsionMatrixCompatibility k x) : TorsionMatrixCompatibility (l ⊓ k) x ∧ pairedLocus (l ⊓ k) x = pairedLocus l x ∩ pairedLocus k x := by
  obtain ⟨n, e, -⟩ := (a.l.hPartitionInput g r _ _ h.1).2.2.2.1 _ h'.1
  exact ⟨⟨n, compatible_inf h.2 h'.2⟩, Set.ext fun z => ⟨fun u => ⟨⟨(e.le u.1).1, locus_mono inf_le_left u.2⟩, (e.le u.1).2,
    locus_mono inf_le_right u.2⟩, fun u => ⟨e.ge ⟨u.1.1, u.2.1⟩, u.1.2.1, realSpan_inf.ge ⟨u.1.2.2, u.2.2.2⟩⟩⟩⟩
variable (d : FormCharacterization)
include d
theorem projected_comap_dim_and_locus (h : MixedShimura2.TorsionMatrixCompatibility 𝔩 T) : B.IsDirectSumDecomposition.TorsionMatrixCompatibility (toGeometricPoint3 B 𝔩) (B.π (tau2 T)) ∧
    MixedShimura2.hFinMod 𝔩 T = MixedShimura2.hFinMod (𝔩 ⊓ blockKernel g r) T + B.IsDirectSumDecomposition.hFinMod (toGeometricPoint3 B 𝔩) (B.π (tau2 T)) ∧
    ∀ T' ∈ MixedShimura2.lieLocus 𝔩 T, B.π (tau2 T') ∈ B.IsDirectSumDecomposition.subspaceSlice (toGeometricPoint3 B 𝔩) (B.π (tau2 T)) := by
  obtain ⟨n, e, s⟩ := block_projection_dim_and_locus a h
  obtain ⟨d1, d2, d3⟩ := ((d g _ _ _ B.sum_single_mul_eq).2 _ n.1).2 _ n.2.1
  exact ⟨d1.1 n, e.trans (congrArg _ d3), fun T' u => d2.le ⟨_, s T' u, rfl⟩⟩
theorem hull_comap_eq_partner (s : MixedShimura2.Special2.depth4 𝔲) (h : T ∈ siegelBlockMatrices g r) : toGeometricPoint3 B (MixedShimura2.specialHull 𝔲 T) = B.IsDirectSumDecomposition.partner (B.π (tau2 T)) := by
  rw [toGeometricPoint3, project_hull_eq_partner a s h, ((d g _ _ _ B.sum_single_mul_eq).2 (tau2 T) h.2).1]
theorem exists_simultaneous_projected_lift (h : T ∈ siegelBlockMatrices g r) {y} (hy : y ∈ B.IsDirectSumDecomposition.X) :
    ∃ T', B.π (tau2 T') = y ∧ ∀ 𝔩, MixedShimura2.TorsionMatrixCompatibility 𝔩 T → y ∈ B.IsDirectSumDecomposition.subspaceSlice (toGeometricPoint3 B 𝔩) (B.π (tau2 T)) → T' ∈ MixedShimura2.lieLocus 𝔩 T := by
  obtain ⟨τ, s, rfl⟩ := B.sum_single_mul_eq.2.2.2.2.1.surjOn hy
  obtain ⟨T', rfl, k⟩ := lift a h s
  refine ⟨T', rfl, fun 𝔩 n u => k 𝔩 n ?_⟩
  obtain ⟨τ, v, e⟩ := (((d g _ _ _ B.sum_single_mul_eq).2 (tau2 T) h.2).2 _ (block_projection_is_symplectic a n.2.1)).2.1.ge u
  rwa [← B.sum_single_mul_eq.2.2.2.2.1.injOn v.1 s e]
theorem mixed_projection_maps_locus_onto (h : TorsionMatrixCompatibility l x) : B.E.TorsionMatrixCompatibility (ignoreExtra l) (B.flipFirstBlock x) ∧ (∀ z ∈ pairedLocus l x, B.flipFirstBlock z ∈ B.E.subspaceSlice (ignoreExtra l) (B.flipFirstBlock x)) ∧
    ∀ y ∈ B.E.subspaceSlice (ignoreExtra l) (B.flipFirstBlock x), ∃ z ∈ pairedLocus l x, B.flipFirstBlock z = y := by
  obtain ⟨n, -, s⟩ := projected_comap_dim_and_locus (B := B) a d h.1
  refine ⟨compatible_inf h.2 ((left_projection_preserves_bracket B.levelPowerOperator_prod).left_combined_of_linear_input h.2.1 (by rwa [flip_inl])), fun z u => ⟨u.2.1, realSpan_inf.ge ⟨u.2.2, mem_real_coordinate_comap_iff.2 ?_⟩⟩, fun y u => ?_⟩
  · rw [Pi.sub_comp, flip_inl, flip_inl]; exact (s _ u.1).2
  · obtain ⟨y, y', rfl⟩ := exists_paired_vector B.e y
    have v := ((B.levelPowerOperator_prod.2.1 _ _).1 u.1).1
    obtain ⟨T', rfl, k⟩ := exists_simultaneous_projected_lift a d h.1.1 v
    have w := mem_real_coordinate_comap_iff.1 (realSpan_inf.le u.2).2
    rw [Pi.sub_comp, flip_inl, paired_vector_comp_left] at w
    exact ⟨(T', y'), ⟨k _ h.1 ⟨v, w⟩, locus_mono inf_le_left u⟩, rfl⟩
theorem hull_dim_eq_kernel_add_sd (s : MixedShimura2.Special2.depth4 𝔲) (h : x ∈ B.X r) : hFinMod (specialHull 𝔲 x) x = MixedShimura2.hFinMod (MixedShimura2.specialHull 𝔲 x.1 ⊓ blockKernel g r) x.1 + B.E.sd (B.flipFirstBlock x) := by
  have := (left_projection_preserves_bracket B.levelPowerOperator_prod).partner (y := B.flipFirstBlock x) (flip_inl (x := x) ▸ mem_X h.1)
  rw [flip_inl, ← hull_comap_eq_partner a d s h.1] at this
  rw [mixed_dim_eq_kernel_add_projected a (hull_admissible a s h.1).2.1, show ignoreExtra (specialHull 𝔲 x) = B.E.partner (B.flipFirstBlock x) from inf_eq_left.2 this]
  rfl
variable (y : LieAndAnalyticInputs)
include y
theorem projected_inf_dim_eq_inf_dim (h : MixedShimura2.TorsionMatrixCompatibility 𝔩 T) (h' : MixedShimura2.TorsionMatrixCompatibility 𝔨 T) :
    B.IsDirectSumDecomposition.hFinMod (toGeometricPoint3 B (𝔩 ⊓ 𝔨)) (B.π (tau2 T)) = B.IsDirectSumDecomposition.hFinMod (toGeometricPoint3 B 𝔩 ⊓ toGeometricPoint3 B 𝔨) (B.π (tau2 T)) := by
  obtain ⟨n, e, -⟩ := (a.l.hPartitionInput g r _ _ h).2.2.2.1 _ h'
  obtain ⟨n', -, s⟩ := projected_comap_dim_and_locus (B := B) a d n
  refine le_antisymm (locus_dim_mono (le_inf (projected_comap_mono inf_le_left) (projected_comap_mono inf_le_right)))
    ((y.energyBounds _ _ _ (compatible_inf (projected_comap_dim_and_locus a d h).1 (projected_comap_dim_and_locus a d h').1)).2.1 _ n' fun v u => ?_).1
  obtain ⟨T', rfl, k⟩ := exists_simultaneous_projected_lift a d h.1 u.1
  exact s T' (e.ge ⟨k _ h (locus_mono inf_le_left u), k _ h' (locus_mono inf_le_right u)⟩)
theorem hull_and_inf_dim_decomposition (h : MixedShimura2.TorsionMatrixCompatibility 𝔩 T) (s : MixedShimura2.Special2.depth4 𝔲) : MixedShimura2.hFinMod (MixedShimura2.specialHull 𝔲 T) T = MixedShimura2.hFinMod (MixedShimura2.specialHull 𝔲 T ⊓ blockKernel g r) T + B.IsDirectSumDecomposition.sd (B.π (tau2 T)) ∧
    MixedShimura2.hFinMod (𝔩 ⊓ MixedShimura2.specialHull 𝔲 T) T = MixedShimura2.hFinMod (𝔩 ⊓ MixedShimura2.specialHull 𝔲 T ⊓ blockKernel g r) T + B.IsDirectSumDecomposition.hFinMod (toGeometricPoint3 B 𝔩 ⊓ B.IsDirectSumDecomposition.partner (B.π (tau2 T))) (B.π (tau2 T)) := by
  have m := (hull_admissible a s h.1).left_combined_of_linear_input a.l
  rw [Datum2.sd, ← hull_comap_eq_partner a d s h.1, ← projected_inf_dim_eq_inf_dim a d y h m]
  exact ⟨(projected_comap_dim_and_locus a d m).2.1, (projected_comap_dim_and_locus a d (lie_inf_compatible a h m)).2.1⟩
theorem kernel_hull_inf_dim_balance (B : MixedDatum g) (h : MixedShimura2.TorsionMatrixCompatibility 𝔩 T) (w : T' ∈ MixedShimura2.lieLocus 𝔩 T) (u : modular_uniform_below_budget g 𝔲 ≤ 𝔩) (u' : modular_uniform_below_budget g otherSub ≤ 𝔩) :
    MixedShimura2.hFinMod (MixedShimura2.specialHull otherSub T' ⊓ blockKernel g r) T' + MixedShimura2.hFinMod (𝔩 ⊓ MixedShimura2.specialHull 𝔲 T ⊓ blockKernel g r) T =
      MixedShimura2.hFinMod (MixedShimura2.specialHull 𝔲 T ⊓ blockKernel g r) T + MixedShimura2.hFinMod (𝔩 ⊓ MixedShimura2.specialHull otherSub T' ⊓ blockKernel g r) T' := by
  obtain ⟨n, -, s⟩ := projected_comap_dim_and_locus (B := B) a d h
  have e1 := hull_inf_dim_balance a h w u u'
  have e2 := sd_inf_dim_balance y n (s T' w)
  have e3 := hull_and_inf_dim_decomposition (B := B) a d y h (vertical_le_kernel_and_valid a fun A v => h.2.1 A (u v)).2
  have eventually_chart_bound := hull_and_inf_dim_decomposition (B := B) a d y ((a.l.hPartitionInput g r 𝔩 T h).2.1 T' w).1 (vertical_le_kernel_and_valid a fun A v => h.2.1 A (u' v)).2
  omega
end
open MixedDatum

theorem assemble_mixed_locus_properties (a : OptimalSubvarietyInputs) (y : LieAndAnalyticInputs) (d : FormCharacterization) : SpecialSubvarietyAxioms := fun g r B => by
  refine ⟨fun 𝔲 s x h => ?_, fun l x => ⟨fun h => ⟨⟨h.1.left_combined_of_linear_input a.l, compatible_of_admissible h.2⟩, fun z => and_congr h.1.mem_lie_domain_iff_admissible
    ⟨fun u => ⟨u.1, h.2.2.1, by simpa using add_mem u.2 h.2.2.2⟩, fun u => ⟨u.1, sub_mem u.2.2 h.2.2.2⟩⟩⟩, fun h =>
    ⟨⟨MixedShimura2.mem_own_lie_domain _ h.1.1, h.2.1, by simp⟩, fun z u => mem_domain_of_paired_point u.1.1 u.2.1, fun z u => ?_, fun k h' => ?_⟩⟩⟩
  · obtain ⟨m, n, e, -⟩ := ((a.l.hMatrixInput g r).2.2 _ h.1).2.2.2.2.2 𝔲 s
    refine ⟨⟨m, admissible_minimal_subspace (paired_point_mem_domain h)⟩, ⟨n, bot_compatible (paired_point_mem_domain h)⟩, ?_, ?_⟩
    · rw [mixed_dim_eq_kernel_add_projected a n.2.1, ignoreExtra, bot_inf_eq, locus_dim_bot, inf_eq_left.2 (vertical_le_kernel_and_valid a n.2.1).1]; exact e
    · rw [hull_dim_eq_kernel_add_sd a d s h, (block_projection_dim_and_locus a (m.left_combined_of_linear_input a.l)).2.1, project_hull_eq_partner a s h.1, Siegel2.sd]; omega
  · obtain ⟨n, e, -⟩ := (a.l.hPartitionInput g r _ _ h.1).2.1 _ u.1
    obtain ⟨f1, f2, -⟩ := mixed_projection_maps_locus_onto a d h
    have m := ((y.energyBounds _ _ _ f1).1 _ (f2 z u)).2
    have m' := kernel_inf_dim_constant_on_locus a h.1 u.1
    refine ⟨⟨n, ((y.energyBounds _ _ _ h.2).1 _ u.2).1⟩, Set.ext fun w => and_congr (by rw [e]) (and_congr_right fun _ =>
      ⟨fun v => by simpa using add_mem v u.2.2, fun v => by simpa using sub_mem v u.2.2⟩),
      by rw [mixed_dim_eq_kernel_add_projected a h.1.2.1, mixed_dim_eq_kernel_add_projected a h.1.2.1, m, m'], fun 𝔲 v => ?_⟩
    have s := (vertical_le_kernel_and_valid a fun A t => h.1.2.1 A (v t)).2
    rw [hull_dim_eq_kernel_add_sd a d s (mem_domain_of_paired_point u.1.1 u.2.1), hull_dim_eq_kernel_add_sd a d s (mem_domain_of_paired_point h.1.1 h.2.1), mixed_dim_eq_kernel_add_projected a h.1.2.1,
      mixed_dim_eq_kernel_add_projected a (l := l ⊓ specialHull 𝔲 x) fun A t => h.1.2.1 A t.1]
    have e1 : _ + MixedShimura2.hFinMod ((l ⊓ specialHull 𝔲 x).1 ⊓ blockKernel g r) x.1 = _ := kernel_hull_inf_dim_balance a d y B h.1 u.1 v v
    have e2 := sd_inf_dim_balance y f1 (f2 z u)
    have e3 := MixedShimura2.locus_dim_mono (inf_le_inf_right (blockKernel g r) (inf_le_left (a := l.1) (b := MixedShimura2.specialHull 𝔲 z.1))) z.1
    have eventually_chart_bound := locus_dim_mono (y := B.flipFirstBlock z) (inf_le_left (a := ignoreExtra l) (b := B.E.partner (B.flipFirstBlock z)))
    have hPeriodLe : B.E.hFinMod (ignoreExtra (l ⊓ specialHull 𝔲 x)) (B.flipFirstBlock x) ≤ B.E.hFinMod (ignoreExtra l ⊓ B.E.partner (B.flipFirstBlock x)) (B.flipFirstBlock x) :=
      locus_dim_mono (le_inf (mixed_projection_mono inf_le_left) fun _ t => t.1.2)
    omega
  · obtain ⟨n, e⟩ := inf_compatible_and_locus_inter a h h'
    obtain ⟨f1, f2, hFirstProjectionComp⟩ := mixed_projection_maps_locus_onto a d h
    obtain ⟨g1, g2, hSecondProjectionComp⟩ := mixed_projection_maps_locus_onto a d n
    have e1 : MixedShimura2.hFinMod ((l ⊓ k).1 ⊓ blockKernel g r) x.1 ≤ _ := MixedShimura2.locus_dim_mono (inf_le_inf_right (blockKernel g r) (inf_le_left (a := l.1) (b := k.1))) x.1
    have e2 := locus_dim_mono (y := B.flipFirstBlock x) (mixed_projection_mono (inf_le_left (a := l) (b := k)))
    have q : ∀ T, MixedShimura2.TorsionMatrixCompatibility l.1 T → MixedShimura2.TorsionMatrixCompatibility k.1 T → (MixedShimura2.lieLocus l.1 T ∩ MixedShimura2.lieLocus (blockKernel g r) T ⊆ MixedShimura2.lieLocus k.1 T ↔
        MixedShimura2.hFinMod (l.1 ⊓ blockKernel g r) T ≤ MixedShimura2.hFinMod ((l ⊓ k).1 ⊓ blockKernel g r) T) := fun T s t => by
      obtain ⟨s', e, -⟩ := (a.l.hPartitionInput g r _ _ s).2.2.2.1 _ (block_kernel_compatible a s.1)
      rw [← e, ((a.l.hPartitionInput g r _ _ s').2.2.2.1 _ t).2.2.2.1, inf_right_comm]; rfl
    rw [mixed_dim_eq_kernel_add_projected a h.1.2.1, mixed_dim_eq_kernel_add_projected a n.1.2.1]
    refine ⟨n, e, by omega, fun s => add_le_add ((q _ h.1 h'.1).1 fun T u => (@s (T, x.2) ⟨u.1, ?_⟩).1)
      ((y.energyBounds _ _ _ f1).2.1 _ g1 fun v u => ?_).1, fun s z u => ?_⟩
    · have := ((projected_comap_dim_and_locus (B := B) a d (block_kernel_compatible a h.1.1)).2.2 T u.2).2
      rw [show toGeometricPoint3 B (blockKernel g r) = ⊥ from le_bot_iff.1 fun b t => B.sum_single_mul_eq.1 (((LieSubalgebra.mem_bot _).1
        (project_lift_le a (block_projection_mono (block_kernel_le_lift a) t))).trans B.ρ.map_zero.symm), real_span_bot] at this
      rw [show B.flipFirstBlock (T, x.2) = B.flipFirstBlock x from congrArg (LinearGroup.prob B.e · x.2) (sub_eq_zero.1 this)]
      exact ⟨h.2.1, by simp⟩
    · obtain ⟨z, t, rfl⟩ := hFirstProjectionComp v u
      exact g2 z (e.ge ⟨t, s t⟩)
    · have v := (((y.energyBounds _ _ _ g1).2.1 _ f1 (locus_mono (mixed_projection_mono inf_le_left))).2 (by omega)).ge (f2 z u)
      obtain ⟨w, t, c⟩ := hSecondProjectionComp _ v
      obtain ⟨t1, t2⟩ := e.le t
      obtain ⟨n1, c1, -⟩ := (a.l.hPartitionInput g r _ _ h.1).2.1 _ t1.1
      obtain ⟨neg_one_zpow_mul_self3, c2, -⟩ := (a.l.hPartitionInput g r _ _ h'.1).2.1 _ t2.1
      refine ⟨c2.le ((q _ n1 neg_one_zpow_mul_self3).2 (by rw [kernel_inf_dim_constant_on_locus a h.1 t1.1, kernel_inf_dim_constant_on_locus a n.1 t.1]; omega) ⟨c1.ge u.1, mem_kernel_locus_of_tau_eq a t.1.1 u.1.1
        (B.sum_single_mul_eq.2.2.2.2.1.injOn u.1.1.2 t.1.1.2 ?_)⟩), c ▸ t2.2⟩
      exact flip_inl.symm.trans (c ▸ flip_inl)

theorem second_coordinate_slice_properties (a : OptimalSubvarietyInputs) (d : FormCharacterization) : ProjectionDimensionBound := fun g r B l x k h e => by
  have e' : ∀ w, w ∈ project2 k ↔ LinearGroup.prob B.e 0 w ∈ project2 l.2 := fun w => by
    simp only [mem_real_span_iff_rho_add_central, e, comp_paired_vector, show ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ (0 : Vec2 B.IsDirectSumDecomposition.n ℝ) = 0 from fun φ => funext fun _ => φ.map_zero]
  have n : B.D.TorsionMatrixCompatibility k x.2 := ⟨(mem_domain_of_paired_point h.1.1 h.2.1).2, fun b u c v => (e _).2 (by
    simpa only [B.levelPowerOperator_prod.1, block_diagonal_mulVec_pair, mulVec_zero] using h.2.2.1 _ ((e b).1 u) _ ((e c).1 v)), fun b u => (e' _).2 (by
    simpa only [flipFirstBlock, B.levelPowerOperator_prod.1, block_diagonal_mulVec_pair, mulVec_zero] using ad_mulVec_mem_of_generators h.2.2.2 _ ((e' _).1 (cast_mem_realSpan u)))⟩
  obtain ⟨n', m, -⟩ := projected_comap_dim_and_locus (B := B) a d h.1
  have := finrank_le_add_of_kernel_injection (W := project2 (ignoreExtra l) ⊓ B.E.pp (B.flipFirstBlock x)) (W₁ := project2 (toGeometricPoint3 B l.1) ⊓ B.IsDirectSumDecomposition.pp (B.π (MixedShimura2.tau2 x.1))) (W₂ := project2 k ⊓ B.D.pp x.2)
    (LinearMap.funLeft ℝ ℝ (B.e ∘ .inl)) (LinearMap.funLeft ℝ ℝ (B.e ∘ .inr))
    (fun w u => ⟨(mem_real_coordinate_comap_iff (w := w)).1 (realSpan_inf.le u.1).2, flip_inl (x := x) ▸ (left_projection_preserves_bracket B.levelPowerOperator_prod).pp u.2⟩) fun w u v => ⟨by
      obtain ⟨b, c, rfl⟩ := exists_paired_vector B.e w
      obtain rfl : b = 0 := (paired_vector_comp_left b c).symm.trans v
      have := (right_projection_preserves_bracket B.levelPowerOperator_prod).pp u.2
      rw [flipFirstBlock, paired_vector_comp_right, paired_vector_comp_right] at this
      show LinearGroup.prob B.e 0 c ∘ (B.e ∘ .inr) ∈ _
      rw [paired_vector_comp_right]; exact ⟨(e' c).2 (realSpan_inf.le u.1).1, this⟩, eq_zero_of_both_projections_zero v⟩
  rw [finrank_inf_pp_eq_two_mul (mixed_projection_maps_locus_onto a d h).1, finrank_inf_pp_eq_two_mul n', finrank_inf_pp_eq_two_mul n] at this
  exact ⟨n, by rw [mixed_dim_eq_kernel_add_projected a h.1.2.1]; omega⟩

theorem assemble_mixed_locus_bounds (a : OptimalSubvarietyInputs) (y : LieAndAnalyticInputs) : BoundedComplexityFiniteness := fun g r B => by
  obtain ⟨m1, hSecondBound, -⟩ := a.l.closureProp g r
  refine ⟨fun l x h => ?_, fun P c₀ c N p => ?_⟩
  · obtain ⟨N, u⟩ := m1 l.1
    obtain ⟨N', v⟩ := (y.overflow_le_bucket_capacity _ _ _ h.2).1
    exact ⟨max N N', MixedShimura2.budget_mono2 u (le_max_left _ _), N', le_max_right _ _, v⟩
  · obtain ⟨𝒩, f, k⟩ := hSecondBound c N p
    refine ⟨𝒩 ×ˢ ⋃ N' ∈ Set.Iic N, {U | B.E.PrimePowerOrbitLocalSpec U N' ∧ ∃ y, B.E.IntegralChangeOfBasis P c y ∧ B.E.TorsionMatrixCompatibility U y},
      f.prod ((Set.finite_Iic N).biUnion fun N' _ => y.find _ P c N' p), fun l x u ⟨s, N', s', t⟩ => ?_⟩
    obtain ⟨k1_2, k2⟩ := k l.1 x.1 u.1 s
    refine ⟨fun h => ⟨k1_2 h.1, Set.mem_biUnion s' ⟨t, _, u.2.2, compatible_of_admissible h.2⟩⟩, fun h => ?_⟩
    obtain ⟨𝔩, v1, v2, v3, hLieWitness⟩ := k2 h.1
    exact ⟨(𝔩, l.2), ⟨v1, Set.mem_biUnion s' ⟨t, _, u.2.2, h.2⟩⟩, v2, rfl, ⟨v3, h.2⟩, hLieWitness⟩

theorem assemble_doubled_locus_consequence (a : OptimalSubvarietyInputs) (y : LieAndAnalyticInputs) (d : FormCharacterization) : LiftDimensionFormula := by
  rintro g r B E' e' h l 𝔮 qPrime 𝔲 uPrime t x ⟨T', y'⟩ s u q ⟨n, w, q', w', p⟩
  change Vec2 B.E.n ℝ at y'
  dsimp only at w q' w' p
  have neg_one_zpow_mul_self3 := ((y.energyBounds _ _ _ n.2).1 _ w').1
  have hTermEqZero := partner_inf_dim_zero w'.1 p
  refine ⟨?_, (sd_inf_dim_balance y n.2 w').trans (by rw [hTermEqZero, add_zero]), fun x'' v =>
    eq_of_common_centralizer_witness y neg_one_zpow_mul_self3 ⟨v.2.2.2.1.1, by simpa using sub_mem v.2.2.2.1.2 w'.2⟩ p v.2.2.2.2⟩
  have u₁ := s.le.2.2.2.trans inf_le_right
  obtain ⟨c₁, s₁⟩ := vertical_le_kernel_and_valid a fun A v => n.1.2.1 A (u₁ v)
  have s₀ := (vertical_le_kernel_and_valid a fun A v => n.1.2.1 A (u v)).2
  have n1 := ((a.l.hPartitionInput g r _ _ n.1).2.1 _ w).1
  have m := (hull_admissible a s₀ n.1.1).left_combined_of_linear_input a.l
  obtain ⟨p1, -, p2⟩ := projected_comap_dim_and_locus (B := B) a d n.1
  have e1 := (a.l.indepBound g r _ _ _ _ _ _ _ s u q w q').1
  have e2 := hull_inf_dim_balance a n.1 w u u₁
  have e3 : _ + MixedShimura2.hFinMod ((l ⊓ specialHull 𝔲 x).1 ⊓ blockKernel g r) x.1 = _ := kernel_hull_inf_dim_balance a d y B n.1 w u u₁
  have eventually_chart_bound := (hull_and_inf_dim_decomposition (B := B) a d y n1 s₁).2
  have hPeriodLe : _ ≤ MixedShimura2.hFinMod (l.1 ⊓ MixedShimura2.specialHull uPrime T' ⊓ blockKernel g r) T' := (((a.l.hMatrixInput g r).2.2 _ w.1).2.2.2.2.2 _ s₁).2.2.1.ge.trans
    (MixedShimura2.locus_dim_mono (le_inf (le_inf u₁ le_sup_right) c₁) T')
  have G : B.flipFirstBlock x ∘ LinearGroup.prob e' (B.e ∘ .inl) id = LinearGroup.prob e' (B.π (MixedShimura2.tau2 x.1)) (B.flipFirstBlock x) := by rw [comp_paired_vector, flip_inl]; rfl
  have hFirstPair := (h.2.1 _ _).2 ⟨p1.1, n.2.1⟩
  have G2 := (h.2.1 _ _).2 ⟨mem_X w.1, w'.1⟩
  have hSpecialization := fun V => partner_inf_dim_coordinate_comap (V := V) (paired_section_preserves_bracket h (left_projection_preserves_bracket B.levelPowerOperator_prod)) (right_projection_preserves_bracket h) (fun i => paired_vector_apply_right i) n.2.1 (G ▸ hFirstPair)
  rw [G] at hSpecialization
  have hPointBound := sd_inf_dim_balance y (compatible_inf ((left_projection_preserves_bracket h).left_combined_of_linear_input hFirstPair (by rwa [paired_vector_comp_left])) ((right_projection_preserves_bracket h).left_combined_of_linear_input hFirstPair (by rw [paired_vector_comp_right]; exact n.2)))
    ⟨G2, realSpan_inf.ge ⟨mem_real_coordinate_comap_iff.2 (by rw [Pi.sub_comp, paired_vector_comp_left, paired_vector_comp_left]; exact (p2 _ w).2), mem_real_coordinate_comap_iff.2 (by rw [Pi.sub_comp, paired_vector_comp_right, paired_vector_comp_right]; exact w'.2)⟩⟩
  have hSdEq : E'.sd (LinearGroup.prob e' (B.π (MixedShimura2.tau2 x.1)) (B.flipFirstBlock x)) = B.E.sd (B.flipFirstBlock x) := by
    simpa only [Datum2.sd, scaledBoxBudget, Submodule.comap_top, top_inf_eq] using hSpecialization ⊤
  rw [hSpecialization, hSdEq, dim_zero_of_trivial_pp_inter (y := LinearGroup.prob e' (B.π (MixedShimura2.tau2 T')) y') fun v b c => by
    obtain ⟨b, b'⟩ := realSpan_inf.le b
    have b1 := mem_real_coordinate_comap_iff.1 (realSpan_le_realSpan_iff.2 ((left_projection_preserves_bracket h).partner (by rw [paired_vector_comp_left]; exact mem_X w.1)) b')
    have hProjectionMem := mem_real_coordinate_comap_iff.1 (realSpan_le_realSpan_iff.2 ((right_projection_preserves_bracket h).partner (by rw [paired_vector_comp_right]; exact w'.1)) b')
    have c1 := (left_projection_preserves_bracket h).pp c
    have c2 := (right_projection_preserves_bracket h).pp c
    rw [paired_vector_comp_left] at b1 c1
    rw [paired_vector_comp_right] at hProjectionMem c2
    exact eq_zero_of_both_projections_zero (real_span_bot.le (mem_smaller_of_dim_le (bot_compatible (mem_X w.1)) (compatible_inf (projected_comap_dim_and_locus a d n1).1 (compatible_of_admissible (admissible_minimal_subspace (mem_X w.1)))) bot_le
      (by omega) (realSpan_inf.ge ⟨mem_real_coordinate_comap_iff.1 (realSpan_inf.le b).1, b1⟩) c1)) (real_span_bot.le (mem_smaller_of_dim_le (bot_compatible w'.1)
      (compatible_inf neg_one_zpow_mul_self3 (compatible_of_admissible (admissible_minimal_subspace w'.1))) bot_le (by omega) (realSpan_inf.ge ⟨mem_real_coordinate_comap_iff.1 (realSpan_inf.le b).2, hProjectionMem⟩) c2)),
    show scaledBoxBudget (LinearGroup.prob e' (B.e ∘ .inl) id) (scaledBoxBudget (e' ∘ .inl) (toGeometricPoint3 B l.1) ⊓ scaledBoxBudget (e' ∘ .inr) l.2) = ignoreExtra l from Submodule.ext fun b => by
      show (b ∘ LinearGroup.prob e' (B.e ∘ .inl) id) ∘ (e' ∘ .inl) ∈ toGeometricPoint3 B l.1 ∧ (b ∘ LinearGroup.prob e' (B.e ∘ .inl) id) ∘ (e' ∘ .inr) ∈ l.2 ↔ _
      rw [comp_paired_vector, paired_vector_comp_left, paired_vector_comp_right]; exact and_comm] at hPointBound
  have hInfProjectionEq : B.E.hFinMod (ignoreExtra (l ⊓ specialHull 𝔲 x)) (B.flipFirstBlock x) = B.E.hFinMod (ignoreExtra l ⊓ B.E.partner (B.flipFirstBlock x)) (B.flipFirstBlock x) := by
    refine le_antisymm (locus_dim_mono (le_inf (mixed_projection_mono inf_le_left) fun _ t => t.1.2)) (dim_le_of_real_pp_inclusion fun v b c => ?_)
    obtain ⟨b, b'⟩ := realSpan_inf.le b
    have b1 := mem_real_coordinate_comap_iff.1 (realSpan_le_realSpan_iff.2 ((left_projection_preserves_bracket B.levelPowerOperator_prod).partner (by rw [flip_inl]; exact p1.1)) b')
    have c1 := (left_projection_preserves_bracket B.levelPowerOperator_prod).pp c
    rw [flip_inl] at b1 c1
    rw [← hull_comap_eq_partner a d s₀ n.1.1] at b1
    exact realSpan_inf.ge ⟨realSpan_inf.ge ⟨(realSpan_inf.le b).1, b'⟩, mem_real_coordinate_comap_iff.2 (mem_smaller_of_dim_le (projected_comap_dim_and_locus a d (lie_inf_compatible a n.1 m)).1 (compatible_inf p1 (projected_comap_dim_and_locus a d m).1)
      (le_inf (projected_comap_mono inf_le_left) (projected_comap_mono inf_le_right)) (projected_inf_dim_eq_inf_dim a d y n.1 m).ge (realSpan_inf.ge ⟨mem_real_coordinate_comap_iff.1 (realSpan_inf.le b).2, b1⟩) c1)⟩
  have hUpperDimensionEq : hFinMod (B := B.up h) (specialHull uPrime (T', y')) (T', y') = MixedShimura2.hFinMod (MixedShimura2.specialHull uPrime T' ⊓ blockKernel g r) T' + E'.sd (LinearGroup.prob e' (B.π (MixedShimura2.tau2 T')) y') :=
    hull_dim_eq_kernel_add_sd (B := B.up h) a d s₁ ⟨w.1, w'.1⟩
  rw [hUpperDimensionEq, hull_dim_eq_kernel_add_sd a d s₀ (mem_domain_of_paired_point n.1.1 n.2.1), mixed_dim_eq_kernel_add_projected a (l := l ⊓ specialHull 𝔲 x) fun A t => n.1.2.1 A t.1]
  omega
end MixedShimura3.L
