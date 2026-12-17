/- Reading edition
Defines a compatibility relation between subspaces and points along rational linear maps,
proves it is preserved by composition, restriction and inversion, and transports flatness
and representation properties.
-/

import P.PureShimura.M.MinimalIdealProjectorsOfKillingForm
import P.PureShimura.K.KernelBoundFromMinimalSubspaces
import P.PureShimura.P.PeriodRepresentationAlongDomain
import P.PureShimura.P.ProductDatumSubspaceLevels
import P.PureShimura.G.GraphSubspacesOfProductDomains
import P.PureShimura.E.ExponentialOrbitDescriptions
import P.PureShimura.C.CentralizerKillingOrthogonality
import P.PureShimura.G.GraphSubspacesOfProductData
import P.Siegel.C.ComplexStructureOfSiegelPoints

set_option autoImplicit false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.R
open Matrix Module PureShimura2.L PureShimura2.LinearGroup PureShimura2.E
variable {D D' D'' : Datum2} {U V : RationalSubspace D.n} {U' : RationalSubspace D'.n} {x y : Vec2 D.n ℝ} {y' : Vec2 D'.n ℝ} {y'' : Vec2 D''.n ℝ} {α : SymplecticGrowth D D'} {β : SymplecticGrowth D' D''}

def IsIntertwiner (D D' : Datum2) (U : RationalSubspace D.n) (α : SymplecticGrowth D D') (y : Vec2 D.n ℝ) (y' : Vec2 D'.n ℝ) : Prop :=
  y' ∈ D'.X ∧ ∀ x ∈ U, (∀ x' ∈ U, α *ᵥ (ad D.L ℚ x *ᵥ x') = ad D'.L ℚ (α *ᵥ x) *ᵥ (α *ᵥ x')) ∧
  ad D'.L ℝ y' *ᵥ countable_algebraicClosure_rat (α *ᵥ x) = realMatrix α *ᵥ (ad D.L ℝ y *ᵥ countable_algebraicClosure_rat x)
theorem forall_mem_map_of_forall {P : Vec2 D'.n ℚ → Prop} (h : ∀ a ∈ U, P (α.mulVecLin a)) : ∀ x ∈ U.map α.mulVecLin, P x := fun _ ⟨a, u, e⟩ => e ▸ h a u
theorem IsIntertwiner.mono (h : IsIntertwiner D D' U α y y') (l : V ≤ U) : IsIntertwiner D D' V α y y' :=
  ⟨h.1, fun a u => ⟨fun b v => (h.2 a (l u)).1 b (l v), (h.2 a (l u)).2⟩⟩
theorem IsIntertwiner.real_ceiling_bound (h : IsIntertwiner D D' U α y y') : ∀ w ∈ project2 U, ad D'.L ℝ y' *ᵥ realMatrix α *ᵥ w = realMatrix α *ᵥ ad D.L ℝ y *ᵥ w := by
  simp only [mulVec_mulVec]
  exact DomainOrbitGeometry.eq_on_realSpan_of_eq_rat fun a u => by rw [← mulVec_mulVec, ← mulVec_mulVec, realMatrix_mulVec_cast, (h.2 a u).2]
theorem IsIntertwiner.comp (h : IsIntertwiner D D' U α y y') (h' : IsIntertwiner D' D'' U' β y' y'') (l : ∀ a ∈ U, α *ᵥ a ∈ U') : IsIntertwiner D D'' U (β * α) y y'' :=
  ⟨h'.1, fun a u => by
    simp only [ratMatrixToReal_mul, ← mulVec_mulVec]
    exact ⟨fun b v => by rw [(h.2 a u).1 b v, (h'.2 _ (l a u)).1 _ (l b v)], by rw [(h'.2 _ (l a u)).2, (h.2 a u).2]⟩⟩
theorem IsIntertwiner.symm (h : IsIntertwiner D D' U α y y') (o : D.TorsionMatrixCompatibility U y) (i : ∀ a ∈ U, α *ᵥ a = 0 → a = 0) :
    ∃ β : SymplecticGrowth D' D, (∀ a ∈ U, β *ᵥ α *ᵥ a = a) ∧ IsIntertwiner D' D (U.map α.mulVecLin) β y' y := by
  obtain ⟨f, e⟩ := (α.mulVecLin.comp U.subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun a u =>
    Subtype.ext (i a a.2 u))
  have k : ∀ a ∈ U, LinearMap.toMatrix' (U.subtype.comp f) *ᵥ α *ᵥ a = a := fun a u =>
    (LinearMap.toMatrix'_mulVec _ _).trans (congrArg Subtype.val (LinearMap.congr_fun e ⟨a, u⟩))
  refine ⟨_, k, o.1, forall_mem_map_of_forall fun a u => ⟨forall_mem_map_of_forall fun b v => ?_, ?_⟩⟩
  · rw [mulVecLin_apply, mulVecLin_apply, ← (h.2 a u).1 b v, k a u, k b v, k _ (o.2.1 a u b v)]
  · rw [mulVecLin_apply, k a u, (h.2 a u).2, mulVec_mulVec (_ *ᵥ _), DomainOrbitGeometry.eq_on_realSpan_of_eq_rat (B := 1) (fun b v => by
      rw [← mulVec_mulVec, realMatrix_mulVec_cast, realMatrix_mulVec_cast, k b v, one_mulVec]) _ (o.2.2 a u), one_mulVec]
theorem IsIntertwiner.hConv2 (h : IsIntertwiner D D' U α y y') (t : D.IsMinimalLie U y) : D'.IsMinimalLie (U.map α.mulVecLin) y' := by
  refine ⟨⟨h.1, forall_mem_map_of_forall fun a u => forall_mem_map_of_forall fun b v => ⟨_, t.1.2.1 a u b v, (h.2 a u).1 b v⟩,
    forall_mem_map_of_forall fun a u => (map_real_span_mem α).ge ⟨_, t.1.2.2 a u, (h.2 a u).2.symm⟩⟩, fun W s l =>
    Submodule.map_le_iff_le_comap.2 ((t.2 (U ⊓ W.comap α.mulVecLin) (fun a u b v => ⟨t.1.2.1 a u.1 b v.1,
      show α *ᵥ _ ∈ W from (h.2 a u.1).1 b v.1 ▸ s _ u.2 _ v.2⟩) fun w m => realSpan_inf.ge ⟨m.1, mem_realSpan_comap_iff.2 (l ⟨(map_real_span_mem α).ge
        ⟨w, m.1, rfl⟩, -(realMatrix α *ᵥ ad D.L ℝ y *ᵥ w), ?_⟩)⟩).trans inf_le_right)⟩
  rw [map_neg, mulVecLin_apply, h.real_ceiling_bound _ (PrimeFiltrationFamily.ad_mulVec_mem_real_span t.1 m.1), ad_sq_on_pp_eq_neg t.1.1 m.2, mulVec_neg, neg_neg]
theorem compatible_of_hom (h : D.Hom D' α) (u : y ∈ D.X) : IsIntertwiner D D' U α y (realMatrix α *ᵥ y) :=
  have k : ∀ a b, α *ᵥ ad D.L ℚ a *ᵥ b = ad D'.L ℚ (α *ᵥ a) *ᵥ α *ᵥ b := fun a b => by rw [mulVec_mulVec, h.1, mulVec_mulVec]
  ⟨h.2 y u, fun a _ => ⟨fun b _ => k a b, isChartPlace.eq_of_rat_dual_comp_eq fun φ => by rw [functional_comp_ad_mulVec, functional_comp_realMatrix_mulVec, functional_comp_realMatrix_mulVec, functional_comp_ad_mulVec, k]⟩⟩
theorem compatible_one_of_mem (u : x ∈ D.subspaceSlice (D.lieCenter U) y) : IsIntertwiner D D U 1 y x := ⟨u.1, fun a v => by
  simp only [one_mulVec, realMatrix_one, implies_true, true_and]
  rw [← sub_eq_zero, ← sub_mulVec, ← ad_sub, ad_mul_vec_antisymm, mem_realSpan_centralizer_iff.1 u.2 _ (cast_mem_realSpan v), neg_zero]⟩
theorem compatible_of_galois_values (hCombined3 : IntegralScalingHeightBound) (overflow_le_bucket_capacity : F.SpecialLieStructure) (m0 : FrobeniusNorm) (k : K) (height_bound_of_offdiag : MinimalLieDomainGaloisTransport) (productCompatibility_holds : ProductCompatibility3) (pc : hasSizeBound) {C : D.ThetaFamilyData} {C' : D'.ThetaFamilyData} {σ u v}
    (r : UniformPowerComparison D D' U α y y') (m : C.GaloisCompatibleData σ y y u) (m' : C'.GaloisCompatibleData σ y' y' v) : congruentIntertwinerOn u v U α α := by
  obtain ⟨E, e, P, h, i, co⟩ := pc D D' C C'
  obtain ⟨G, g⟩ := (productCompatibility_holds D D' E e h).1 U α
  have mp := (i σ _ _ fun N => shiftedVertexProduct e (u N) (v N)).2 ⟨y, y, u, y', y', v, m, m', rfl, rfl, fun _ _ => congr_refl2⟩
  have c := CoordinateAgreement.integer_steps_of_galois_flat hCombined3 overflow_le_bucket_capacity m0 k height_bound_of_offdiag co mp ((((productCompatibility_holds D D' E e h).2.2 U α G g).2.2 y y').2 r)
  rw [mapsSubspace_iff_baseChange (P.wf _ _ _ _ mp).2.2.2.1, SubmoduleModel.seq_block_diag_comm] at c
  refine (intertwinerOn_iff_baseChange (C.wf _ _ _ _ m).2.2.2.1 (C'.wf _ _ _ _ m').2.2.2.1).2 fun z a => And.right ((SubmoduleModel.mem_graph_extend_iff g).1 ?_)
  rw [← SubmoduleModel.block_diagonal_mulVec_pair]
  exact c _ ((SubmoduleModel.mem_graph_extend_iff g).2 ⟨a, rfl⟩)

variable (D U y) in
def HasSymplecticRepresentation : Prop := ∃ (g : ℕ) (ρ : Vec2 D.n ℚ →ₗ[ℚ] Siegel2.MatrixFamily g ℚ) (τ : Siegel2.CoordinateFamily g), τ ∈ Siegel2.siegelProof g ∧ Set.InjOn ρ U ∧
  (∀ x ∈ U, Siegel2.IsInfinitesimallySymplectic (ρ x) ∧ ∀ x' ∈ U, ρ (ad D.L ℚ x *ᵥ x') = ρ x * ρ x' - ρ x' * ρ x) ∧ ∃ r : Vec2 D.n ℝ →ₗ[ℝ] Siegel2.MatrixFamily g ℝ,
    (∀ x, r (countable_algebraicClosure_rat x) = Siegel2.toR (ρ x)) ∧ ∀ x ∈ project2 U, Siegel2.hcLe2 τ * r x - r x * Siegel2.hcLe2 τ = (2 : ℝ) • r (ad D.L ℝ y *ᵥ x)
theorem diagonalIntertwinerBounds_iff : IsMinimalFlat D U y ↔ D.IsMinimalLie U y ∧ U ≤ D.partner y ∧ ∀ V ≤ U, V ≠ ⊥ → D.IsMinimalLie V y → ¬ HasSymplecticRepresentation D V y :=
  and_congr_right' (and_congr_right' (forall₃_congr fun _ _ _ => ⟨fun h t ⟨g, ρ, τ, r⟩ => h g ρ τ ⟨t, r⟩,
    fun h g ρ τ r => h r.1 ⟨g, ρ, τ, r.2⟩⟩))
theorem IsIntertwiner.sum_inclusion_projection (h : IsIntertwiner D D' U α y y') (i : ∀ a ∈ U, α *ᵥ a = 0 → a = 0) (l : ∀ a ∈ U, α *ᵥ a ∈ U') (s : HasSymplecticRepresentation D' U' y') : HasSymplecticRepresentation D U y := by
  obtain ⟨g, ρ, τ, s1, s2, hSProp, r, hRProp, hLast⟩ := s
  exact ⟨g, ρ.comp α.mulVecLin, τ, s1, fun a u b v e => sub_eq_zero.1 (i _ (sub_mem u v) ((mulVec_sub _ _ _).trans
    (sub_eq_zero.2 (s2 (l a u) (l b v) e)))), fun a u => ⟨(hSProp _ (l a u)).1, fun b v => (congrArg ρ ((h.2 a u).1 b v)).trans
      ((hSProp _ (l a u)).2 _ (l b v))⟩, r.comp (realMatrix α).mulVecLin, fun a => (congrArg r (realMatrix_mulVec_cast α a)).trans (hRProp _), fun w u =>
        (hLast _ (mem_realSpan_comap_iff.1 (realSpan_le_realSpan_iff.2 l u))).trans (congrArg (fun z => (2 : ℝ) • r z) (h.real_ceiling_bound w u))⟩
theorem boundedWeightRep_top_of_hermitian (on : HermitianTransfer.HermitianPointsHaveDomainLifts) {g m : ℕ} {J : Vec2 D.n ℝ} (c : HermitianTransfer.PeriodRepresentation D.L J g m) (h : y ∈ hermitianDomain2 D.L J) : HasSymplecticRepresentation D ⊤ y := by
  obtain ⟨c⟩ := Top.U.periodRepresentation_of_mem_domain Siegel2.complex_structure_properties on c h
  let φ : Siegel2.MatrixFamily g ℚ →+* Siegel2.MatrixFamily g ℝ := (Rat.castHom ℝ).mapMatrix
  refine ⟨g, Fintype.linearCombination ℚ c.ρ, c.τ₀, c.mem, ((injective_iff_map_eq_zero _).2 fun a u =>
    funext (Fintype.linearIndependent_iff.1 c.ind a u)).injOn,
    fun a _ => ⟨?_, fun b _ => sum_ad_smul_eq_commutator _ c.lie a b⟩, Fintype.linearCombination ℝ fun k => φ (c.ρ k), fun a => ?_, fun w _ => ?_⟩
  · simp only [Siegel2.IsInfinitesimallySymplectic, Fintype.linearCombination_apply, transpose_sum, transpose_smul, Finset.sum_mul, Finset.mul_sum,
      smul_mul_assoc, mul_smul_comm, ← Finset.sum_add_distrib, ← smul_add, c.hRhoSymp, smul_zero, Finset.sum_const_zero]
  · ext; simp [Fintype.linearCombination_apply, φ, Siegel2.toR, countable_algebraicClosure_rat, Matrix.sum_apply]
  · have := sum_ad_smul_eq_commutator (L := D.L) (fun k => φ (c.ρ k)) (fun i j => by
      rw [← map_mul, ← map_mul, ← map_sub, c.lie]
      ext; simp [φ, Matrix.sum_apply]) y w
    rw [← (((Siegel2.complex_structure_properties g).1 _ c.mem).2.2.2.2 _).1 c.hcLe2, Fintype.linearCombination_apply, Fintype.linearCombination_apply, this,
      add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (Commute.sum_left _ _ _ fun k _ => (Commute.sum_right _ _ _ fun i _ =>
        (Commute.map ((c.lieCenter k).1 i) φ).smul_right _).smul_left _ : Commute (∑ k, c.t k • (c.z k).map Rat.cast) _).eq,
      add_sub_add_right_eq_sub, smul_sub]
    rfl
theorem IsIntertwiner.map9 (h : IsIntertwiner D D' U α y y') (e : IsMinimalFlat D U y) (i : ∀ a ∈ U, α *ᵥ a = 0 → a = 0) (l : U.map α.mulVecLin ≤ D'.partner y') :
    IsMinimalFlat D' (U.map α.mulVecLin) y' := by
  obtain ⟨β, b1, hBeta⟩ := h.symm e.1.1 i
  refine diagonalIntertwinerBounds_iff.2 ⟨h.hConv2 e.1, l, fun V u v t s => ?_⟩
  have k : ∀ w ∈ V, β *ᵥ w ∈ U ∧ α *ᵥ β *ᵥ w = w := fun w m => (u m).elim fun a p => by
    rw [← p.2, mulVecLin_apply, b1 a p.1]; exact ⟨p.1, rfl⟩
  have l' : V.map β.mulVecLin ≤ U := Submodule.map_le_iff_le_comap.2 fun w m => (k w m).1
  exact (diagonalIntertwinerBounds_iff.1 e).2.2 _ l' (fun z => v (eq_bot_iff.2 fun w m => (k w m).2.symm.trans ((congrArg _ (z.le ⟨w, m, rfl⟩)).trans
    (mulVec_zero _)))) ((hBeta.mono u).hConv2 t) ((h.mono l').sum_inclusion_projection (fun a m => i a (l' m))
      (forall_mem_map_of_forall fun w m => (k w m).2.symm ▸ m) s)
theorem partner_le2 (h : D.IsAdmissibleExtension V y) : D.partner y ≤ V := sInf_le h.2
theorem partner_map_le_of_hom (h : D.Hom D' α) (u : y ∈ D.X) : (D.partner y).map α.mulVecLin ≤ D'.partner (realMatrix α *ᵥ y) :=
  have a := admissible_minimal_subspace (h.2 y u)
  Submodule.map_le_iff_le_comap.2 (partner_le2 ⟨u, fun b v c w => show α *ᵥ _ ∈ D'.partner _ from
    ((compatible_of_hom (U := ⊤) h u).2 b trivial).1 c trivial ▸ a.2.1 _ v _ w, mem_realSpan_comap_iff.2 a.2.2⟩)
theorem mem_commutatorPreimage_iff {a : Vec2 D.n ℚ} : a ∈ commutatorPreimage D U V ↔ ∀ b ∈ U, ad D.L ℚ a *ᵥ b ∈ V := by
  simp only [commutatorPreimage, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply, ad_mul_vec_antisymm a, neg_mem_iff]
theorem commutatorPreimage_admissible (h : D.TorsionMatrixCompatibility V y) : D.IsAdmissibleExtension (commutatorPreimage D V V) y :=
  ⟨h.1, fun a u b v => mem_commutatorPreimage_iff.2 fun c w => by
    rw [← sub_eq_of_eq_add (base_scale_input a b c)]
    exact sub_mem (mem_commutatorPreimage_iff.1 u _ (mem_commutatorPreimage_iff.1 v c w)) (mem_commutatorPreimage_iff.1 v _ (mem_commutatorPreimage_iff.1 u c w)),
    mem_real_span_iff_rho_add_central.2 fun φ => mem_commutatorPreimage_iff.2 ((compat_iff.1 h).2.2 φ)⟩
theorem commutatorPreimage_le_sup_centralizer (h : D.TorsionMatrixCompatibility V y) : commutatorPreimage D V V ≤ V ⊔ D.lieCenter V := fun a u => by
  obtain ⟨v, v1, v2⟩ := exists_killing_orthogonal_projection V (fun _ => PrimeFiltrationFamily.trace_form_nondegenerate h) a
  refine Submodule.mem_sup.2 ⟨v, v1, a - v, mem_centralizer_iff2.2 fun b w => PrimeFiltrationFamily.trace_form_nondegenerate h ?_ fun c m => ?_, add_sub_cancel _ _⟩
  · rw [mulVec_sub, ad_mul_vec_antisymm]
    exact sub_mem (neg_mem (mem_commutatorPreimage_iff.1 u b w)) (h.2.1 b w v v1)
  · rw [killing_ad_mulVec_left, v2 _ (h.2.1 b w c m), neg_zero]
abbrev IsMinimalFlat2 (D : Datum2) (y : Vec2 D.n ℝ) : RationalSubspace D.n → Prop := Minimal fun V => D.IsMinimalLie V y ∧ V ≠ ⊥
theorem split (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (minLie : F.MinimalLieDomainProperties) (t : D.IsMinimalLie U y) (l : U ≤ D.partner y) (d : U ≠ ⊥) :
    ∃ V V', IsMinimalFlat2 D y V ∧ D.IsMinimalLie V' y ∧ V' ≤ D.lieCenter V ∧ U = V ⊔ V' ∧ V' < U := by
  obtain ⟨V, v, m⟩ := exists_minimal_le_of_wellFoundedLT (fun V => D.IsMinimalLie V y ∧ V ≠ ⊥) U ⟨t, d⟩
  have o := m.1.1.1
  have o' := compatible_inf t.1 (overflow_le_bucket_capacity D V y o).2.2.2.1
  obtain ⟨V', a1, a2, a3⟩ := (minLie D _ y).1 o'
  have hULeSup : U ≤ V ⊔ U ⊓ D.lieCenter V := fun a u => by
    obtain ⟨b, b1, c, c1, rfl⟩ := Submodule.mem_sup.1 (commutatorPreimage_le_sup_centralizer o (partner_le2 (commutatorPreimage_admissible o) (l u)))
    exact Submodule.add_mem_sup b1 ⟨(U.add_mem_iff_right (v b1)).1 u, c1⟩
  have hInfLeReduce : project2 (U ⊓ D.lieCenter V) ⊓ D.pp y ≤ project2 V' := (Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (realSpan_le_realSpan_iff.2 a1)) (by
    rw [finrank_inf_pp_eq_two_mul o', finrank_inf_pp_eq_two_mul a2.1]
    exact Nat.mul_le_mul_left 2 ((energyBounds D _ y o').2.1 V' a2.1 a3.ge).1)).ge.trans inf_le_left
  refine ⟨V, V', m, a2, a1.trans inf_le_right, le_antisymm (t.2 _ (fun a u b w => ?_) fun w u => ?_) (sup_le v (a1.trans inf_le_left)),
    (a1.trans inf_le_left).lt_of_ne fun e => m.1.2 (eq_bot_iff.2 (((minLie D V y).2 m.1.1).2.1.ge.trans (Submodule.span_le.2 ?_)))⟩
  · obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 u
    obtain ⟨b, q, b', q', rfl⟩ := Submodule.mem_sup.1 w
    rw [ad_add, add_mulVec, mulVec_add, mulVec_add, mem_centralizer_iff2.1 (a1 q').2 a p, ad_mul_vec_antisymm a' b, mem_centralizer_iff2.1 (a1 p').2 b q, add_zero, neg_zero,
      zero_add]
    exact Submodule.add_mem_sup (o.2.1 a p b q) (a2.1.2.1 a' p' b' q')
  · obtain ⟨b, b1, c, c1, rfl⟩ := Submodule.mem_sup.1 (realSpan_sup.le (realSpan_le_realSpan_iff.2 hULeSup u.1))
    rw [realSpan_sup, ← neg_mem_iff, ← ad_sq_on_pp_eq_neg o.1 u.2, mulVec_add, mulVec_add]
    exact Submodule.add_mem_sup (PrimeFiltrationFamily.ad_mulVec_mem_real_span o (PrimeFiltrationFamily.ad_mulVec_mem_real_span o b1)) (hInfLeReduce ⟨PrimeFiltrationFamily.ad_mulVec_mem_real_span o' (PrimeFiltrationFamily.ad_mulVec_mem_real_span o' c1), _, rfl⟩)
  · rintro _ ⟨a, p, b, q, rfl⟩
    exact mem_centralizer_iff2.1 (a1 (e.ge (v q))).2 a p
theorem diagonalIntertwinerBounds_of_le (e : IsMinimalFlat D U y) (t : D.IsMinimalLie V y) (l : V ≤ U) : IsMinimalFlat D V y := ⟨t, l.trans e.2.1, fun W u => e.2.2 W (u.trans l)⟩

end PureShimura2.GeometricPointStabilizers.R
