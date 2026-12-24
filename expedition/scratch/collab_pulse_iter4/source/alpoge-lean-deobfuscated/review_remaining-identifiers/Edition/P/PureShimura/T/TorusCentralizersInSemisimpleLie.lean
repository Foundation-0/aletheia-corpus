/- Reading edition
Shows elements commuting with a suitable torus point fix its toral subalgebra and lie in
the adjoint algebra it generates, and that commuting regular torus elements force
membership in the torus.
-/

import P.PureShimura.A.AlgebraicGroupStructuralInputs
import P.PureShimura.F.FrobeniusWeightHypothesisStatements
import P.PureShimura.R.RationalSubspaceRealSpans
import P.PureShimura.N.NilpotentAdjointAndWeylMonomials
import P.PureShimura.D.DiagonalizableMatricesAndRegularElements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.BinaryField
open Matrix PureShimura2.L PureShimura2.LatticeModel
open Transfer4 (WeightedLieData)

variable {n l : ℕ} {L : LieLattice2 n} {D : Datum2} {𝔱 : RationalSubspace D.n} {x : Vec2 D.n ℝ}
theorem of_killing_det_ne_zero (h : (killingMatrix2 L ℚ).det ≠ 0) : IsLieStructure L.c := ⟨fun _ _ => ad_mul_vec_antisymm, fun _ _ => ad_bracket_eq_commutator, fun K _ _ y e => eq_zero_of_mulVec_eq_zero (M := killingMatrix2 L K) (by
  rw [show killingMatrix2 L K = (algebraMap ℚ K).mapMatrix (killingMatrix2 L ℚ) by ext; simp [killingMatrix2], ← RingHom.map_det]
  exact (map_ne_zero _).2 h) (funext fun i => by simpa using (killing_eq_trace_ad_mul _ y).trans (e (Pi.single i 1)))⟩
theorem point2 (h : x ∈ D.X) : x ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ h
theorem structureConsts_of_mem (h : x ∈ D.X) : IsLieStructure D.L.c := of_killing_det_ne_zero (killing_det_ne_zero (point2 h))
theorem hasHomogeneousRepresentation_map3 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {g : SquareMatrix n R} (h : harm L g) : harm L (g.map φ) := fun y => by
  rw [pi_eq_sum_univ' y]
  simp only [mulVec_sum, mulVec_smul, ad_sum, ad_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  have := congrArg (Matrix.map · φ) (h (Pi.single i 1))
  simp only [Matrix.map_mul] at this
  rw [show Pi.single i 1 = φ ∘ Pi.single i 1 from funext fun a => by simp [Pi.single_apply, apply_ite φ], ← map_comp_mulVec2]
  exact (congrArg _ (ad_map_ringHom (c := L.c) φ _).symm).trans (this.trans (congrArg (· * _) (ad_map_ringHom (c := L.c) φ _)))
theorem structureMatrix_mulVec_eq_zero (h : isAdmissibleTorusPoint D 𝔱 x) : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, structureMatrix3 D.L.c ℚ a *ᵥ b = 0 := fun a p b q => (h.2 b).1 q a p
theorem left_combined_of_linear_input (h : isAdmissibleTorusPoint D 𝔱 x) (z) (e : ∀ a ∈ 𝔱, structureMatrix3 D.L.c ℚ a *ᵥ z ∈ 𝔱) : z ∈ 𝔱 := (h.2 z).2 fun a p => by_contra fun q => by
  have m : ad D.L ℚ a *ᵥ z ∈ 𝔱 := e a p
  have hAdZero : (ad D.L ℚ a *ᵥ z) ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ ad D.L ℚ a *ᵥ z = 0 := by
    rw [killing_ad_mulVec_left, (h.2 _).1 m a p, mulVec_zero, dotProduct_zero, neg_zero]
  generalize ad D.L ℚ a *ᵥ z = w at q m hAdZero
  have hAdKernel : ad D.L ℝ x *ᵥ countable_algebraicClosure_rat w = 0 := by
    rw [ad_mul_vec_antisymm, neg_eq_zero]
    exact ad_mulVec_mem_of_generators (W := ⊥) (fun b r => by rw [ad_cast_mulVec_cast, (h.2 b).1 r w m]; exact funext fun _ => Rat.cast_zero) x h.1.2.2
  have := (point2 h.1.1).2.dotProduct_mulVec_pos (x := countable_algebraicClosure_rat w) fun t => q (funext fun i => Rat.cast_eq_zero.1 (congrFun t i))
  rw [neg_mulVec, ← mulVec_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, hAdKernel, mulVec_zero, smul_zero, add_zero,
    one_mulVec, star_trivial, dotProduct_neg, show countable_algebraicClosure_rat w ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ countable_algebraicClosure_rat w = (w ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ w : ℚ) by
      simp [countable_algebraicClosure_rat, killingMatrix2, mulVec, dotProduct], hAdZero] at this
  simp at this
theorem inner_frame_apply_eq_matrix_sum {F : Type} [Field F] [CharZero F] {g : SquareMatrix n F} (h : IsLieStructure L.c) (a : inUnipotentClosure L g) :
    g.map (algebraMap F (AlgebraicClosure F)) ∈ LocalChartModel _ L.c :=
  Submonoid.closure_le.2 (by rintro _ ⟨x, b, rfl⟩; exact h.frame_chart_exists b) a
theorem fixes_of_commute (h : isAdmissibleTorusPoint D 𝔱 x) {δ} (hm : harm D.L δ) (u : δ.det ≠ 0) (fx : ∀ a ∈ 𝔱, δ *ᵥ a = a)
    (hFlatRep : ∀ m : ℕ, 0 < m → ∀ a, δ ^ m *ᵥ a = a → a ∈ 𝔱) (F : Type) [Field F] [CharZero F] (g : SquareMatrix D.n F) (i : inUnipotentClosure D.L g)
    (r : g * δ.map (algebraMap ℚ F) = δ.map (algebraMap ℚ F) * g) (a) (m : a ∈ 𝔱) : g *ᵥ (algebraMap ℚ F ∘ a) = algebraMap ℚ F ∘ a := by
  have q := structureConsts_of_mem h.1.1
  obtain ⟨t, t1, t2, hEstimate13⟩ := q.sector_and_auxiliary_inputs 𝔱 (structureMatrix_mulVec_eq_zero h) (left_combined_of_linear_input h)
  replace i := inner_frame_apply_eq_matrix_sum q i
  obtain ⟨k, _, _, _, ψ, i⟩ : ∃ (k : Type) (_ : Field k) (_ : CharZero k) (_ : IsAlgClosed k) (ψ : F →+* k), g.map ψ ∈ LocalChartModel k D.L.c :=
    ⟨_, _, inferInstance, inferInstance, _, i⟩
  have e : ψ.comp (algebraMap ℚ F) = algebraMap ℚ k := Subsingleton.elim _ _
  have := q.torus_fixing_statement (t := algebraMap ℚ k ∘ t) (δ := δ.map (algebraMap ℚ k)) (v := algebraMap ℚ k ∘ a) (by rw [← ad_map_ringHom]; exact hEstimate13.map _)
    (fun u v a b => q.structureMatrix_mulVec_eq_zero_extend (structureMatrix_mulVec_eq_zero h) u (mem_extension_of_kernel_subset t2 (by rwa [ad_map_ringHom])) v (mem_extension_of_kernel_subset t2 (by rwa [ad_map_ringHom]))) (hasHomogeneousRepresentation_map3 _ hm)
    ((algebraMap ℚ k).map_det δ ▸ (map_ne_zero _).2 u :)
    (fun v a => by rw [← sub_one_mulVec_eq_zero_iff, ← map_sub_one]; exact quarterMin (fun v b => sub_one_mulVec_eq_zero_iff.2 (fx v (t2 v b))) v (by rwa [ad_map_ringHom]))
    (fun j hJMem v a => by
      rw [← ad_map_ringHom]
      exact quarterMin (fun v b => structureMatrix_mulVec_eq_zero h t t1 v (hFlatRep j hJMem v (sub_one_mulVec_eq_zero_iff.1 b))) v (by rwa [map_sub_one, Matrix.map_pow])) i
    (by rw [← e]; exact Matrix.map_mul.symm.trans ((congrArg (Matrix.map · ψ) r.symm).trans Matrix.map_mul))
    (by rw [← ad_map_ringHom, down2, structureMatrix_mulVec_eq_zero h t t1 a m])
  rw [← e, ← sub_one_mulVec_eq_zero_iff, ← map_sub_one] at this
  exact sub_one_mulVec_eq_zero_iff.1 ((down2 ψ).1 this)
theorem torus_fixing_statement : TorusFixesAndRegularElement := fun D 𝔱 x h => ⟨fun δ a b => fixes_of_commute h a.1.1 a.2.1 a.2.2 b, by
  have q := structureConsts_of_mem h.1.1
  obtain ⟨t, t1, t2, hEstimate13⟩ := q.sector_and_auxiliary_inputs 𝔱 (structureMatrix_mulVec_eq_zero h) (left_combined_of_linear_input h)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) t
  choose z hz using hb
  have hBNeZero : ((b : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero b)
  have e : matrixCentralizer z = ((b : ℤ) : ℚ) • t := funext fun i => (hz i).trans (zsmul_eq_mul _ _)
  refine ⟨z, e ▸ 𝔱.smul_mem _ t1, ?_⟩
  rw [e, ad_smul]
  refine (Fintype.card_fin _).ge.trans ((hEstimate13.smul hBNeZero).indexWeight (fun v p => t2 v ?_) ((eq_or_ne t 0).imp (fun p => ?_) fun p => ⟨t, p, ?_⟩))
  · rwa [smul_mulVec, smul_eq_zero_iff_right hBNeZero] at p
  · rw [p, structureMatrix_eq_linear, map_zero, smul_zero]
  · rw [smul_mulVec, q.structureMatrix_mulVec_self, smul_zero]⟩
theorem torsionPointsProof : TorusCentralizerInAdjoin := fun D 𝔱 x h => by
  obtain ⟨t, t1, t2, hEstimate13⟩ := (structureConsts_of_mem h.1.1).sector_and_auxiliary_inputs 𝔱 (structureMatrix_mulVec_eq_zero h) (left_combined_of_linear_input h)
  refine ⟨t, t1, fun F _ _ g a b => SubFamily.right_base_of_compatible_forms (A := structureMatrix3 D.L.c F (algebraMap ℚ F ∘ t)) (by rw [← ad_map_ringHom]; exact hEstimate13.map _) ?_ fun v p =>
    sub_one_mulVec_eq_zero_iff.1 (mulVec_eq_zero_on_extension (fun y r => sub_one_mulVec_eq_zero_iff.2 (b y r)) (mem_extension_of_kernel_subset t2 (by rwa [ad_map_ringHom])))⟩
  have := a.2 (ratVecCast F t)
  rw [b t t1] at this
  exact this.symm
theorem galois_statement_of_inputs (hTransInv : hasTranslationInvariantSize.FixingEndomorphismProperties) : InertiaAutoFixesIntegral := fun D y hy d δ F _ _ hk tr i c => by
  obtain ⟨-, ⟨hm, -⟩, β, -, -, e, -⟩ := hk
  have u : δ.det ≠ 0 := left_ne_zero_of_mul ((det_mul δ β).symm.trans_ne (by rw [e, det_one]; exact one_ne_zero))
  obtain ⟨s, M, M0, f, z⟩ := (structureConsts_of_mem hy).galois_statement_of_inputs hm u (hTransInv D y hy δ hm u tr).2.1
  have hPowFix : ∀ {R : Type} [CommRing R] {g : SquareMatrix D.n R} {a} (m : ℕ), g *ᵥ a = a → g ^ m *ᵥ a = a := fun m p => by
    induction m with
    | zero => rw [pow_zero, one_mulVec]
    | succ m ih => rw [pow_succ, ← mulVec_mulVec, p, ih]
  have hp : ∀ m : ℕ, harm D.L (δ ^ m) := fun m => by
    induction m with
    | zero => exact fun x => by simp
    | succ m ih => rw [pow_succ]; exact ih.mul hm
  have c' : ∀ a ∈ LinearMap.ker (δ ^ M - 1).mulVecLin, ∀ b ∈ LinearMap.ker (δ ^ M - 1).mulVecLin, ad D.L ℚ a *ᵥ b = 0 :=
    fun a p b q => c M M0 a b (sub_one_mulVec_eq_zero_iff.1 p) (sub_one_mulVec_eq_zero_iff.1 q)
  have h : isAdmissibleTorusPoint D (LinearMap.ker (δ ^ M - 1).mulVecLin) y := ⟨⟨hy, fun a p b q => c' a p b q ▸ zero_mem _,
    mem_real_span_iff_rho_add_central.2 fun φ => sub_one_mulVec_eq_zero_iff.2 (hPowFix M ((functional_comp_realMatrix_mulVec φ δ y).symm.trans (congrArg _ tr)))⟩, fun b => ⟨fun q a p => c' a p b q, z b⟩⟩
  have k := fun a p => fixes_of_commute h (hp M) (by rw [det_pow]; exact pow_ne_zero _ u) (fun a => sub_one_mulVec_eq_zero_iff.1)
    (fun m m0 a p => f (M * m) (mul_pos M0 m0) a (sub_one_mulVec_eq_zero_iff.2 (by rwa [pow_mul]))) F (δ.map (algebraMap ℚ F)) i
    (by rw [← Matrix.map_mul, ← Matrix.map_mul, ← pow_succ, ← pow_succ']) a p
  refine ⟨_, h, fun m m0 => ⟨fun a => ⟨fun p => f m m0 a (sub_one_mulVec_eq_zero_iff.2 p), fun p => hPowFix m ?_⟩, fun x => ?_⟩⟩
  · exact sub_one_mulVec_eq_zero_iff.1 ((down2 (algebraMap ℚ F)).1 (by rw [map_sub_one, sub_one_mulVec_eq_zero_iff]; exact k a p))
  · obtain ⟨a, w, p, q⟩ := exists_iterated_contraction (s m) x
    exact ⟨a, f m m0 a p, w, q⟩

open FiniteGrowthAlgebra
variable {H : WeightedLieData n l} {F : Type} [Field F] [CharZero F] {g : SquareMatrix n F}
theorem std_properties (σ : Std H) (R : Type) [CommRing R] [Algebra ℚ R] : IsGoodRing H R ∧ SecondAuxIndex.AdmissibleRing H R ∧ ControlAssignment H R :=
  have u : ∀ c : ℕ, IsUnit (c.factorial : R) := fun c =>
    map_natCast (algebraMap ℚ R) _ ▸ (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit.map (algebraMap ℚ R)
  let ⟨c, _, a⟩ := σ.std_properties; let ⟨d, b⟩ := exists_controlAssignment_of_factorial_unit (H := H)
  ⟨(a c le_rfl R (u c)).1, (a c le_rfl R (u c)).2, b d le_rfl R (u d)⟩
theorem standard_group_le_automorph (σ : Std H) : G H ⊤ (⊤ : Subring F) ≤ LocalChartModel F H.L.c := by
  have γ := (std_properties σ (hVolumeBound F)).1
  have p : ∀ {η g}, η ∈ G H ⊤ (⊤ : Subring (hVolumeBound F)) → (evalZero3 F).toRingHom.mapMatrix η = 1 → (evalOne2 F).toRingHom.mapMatrix η = g →
    g ∈ LocalChartModel F H.L.c := fun a b c => ⟨_, (γ.mem_lieAut_of_mem_G a).1, (γ.mem_lieAut_of_mem_G a).2, b, c⟩
  obtain ⟨s, h0, h1⟩ : ∃ s, evalZero3 F s = 0 ∧ evalOne2 F s = 1 := ⟨_, (evalZero_algebraMap .X).trans Polynomial.eval_X, (evalOne_algebraMap .X).trans Polynomial.eval_X⟩
  refine sup_le (add_bound_le_pow fun ν u _ _ => ?_) (unipotentSubmonoid_le fun i a b z _ => p (rootElt_mem_G a b (a := s * algebraMap F _ z) trivial) ?_ ?_)
  · obtain ⟨v, hUnitEq⟩ := isUnit_of_evals_ne_zero (1 + s * (algebraMap F _ u - 1)) (by simp [h0]) (by simp [h1])
    exact p (T_le_G (torusElt_mem_T ν (u := v) trivial trivial))
      (by rw [mapMatrix_tensorPow, ← tensorPow_one (H := H) ν]; exact congrArg _ (Units.ext (by simp [hUnitEq, h0])))
      (by rw [mapMatrix_tensorPow]; exact congrArg _ (Units.ext (by simp [hUnitEq, h1])))
  · rw [mapMatrix_root _ γ.two, ← rootElt_zero (H := H) i]; exact congrArg _ (by simp [h0])
  · rw [mapMatrix_root _ γ.two]; exact congrArg _ (by simp [h1])
theorem mem_torus_of_weight_condition (σ : Std H) {A : Type} [AddCommGroup A] (χ : (Fin l → ℤ) →+ A) (unipotentCriterion_holds : ∀ i, H.wt i ≠ 0 → ∀ m : ℕ, 0 < m → m • χ (H.wt i) ≠ 0)
    (h : g ∈ G H ⊤ (⊤ : Subring F)) (e : ∀ a b, g a b ≠ 0 → χ (H.wt a) = χ (H.wt b)) : g ∈ T H ⊤ := by
  obtain ⟨γ, δ, -⟩ := std_properties σ F
  obtain ⟨g', -, u, -⟩ := γ.G_le_units h
  have o : ∀ i, (1 : SquareMatrix n F)ᵀ i = Pi.single i 1 := fun i => funext fun a => (Pi.single_apply i 1 a).symm
  have := fixes_zero_weight_vector_of_grading (of_killing_det_ne_zero σ.killingMatrix2).inj (P := 1) (P' := 1) (mul_one _) (fun i => χ (H.wt i))
    (fun i p => unipotentCriterion_holds i fun q => p (by rw [q, map_zero])) (fun i a b p => by
      rw [one_mul, mul_one, o] at p
      have q : H.L.c i a b ≠ 0 := fun q => p ((congrFun₂ (coeff_operator_eigen_eq (H := H) i) a b).trans (by simp [q]))
      exact ⟨by rw [H.inducedMap i b a q, map_add], fun z => (SecondAuxIndex.eq_and_wt_ne_zero_of_structureConst (by_contra fun w => unipotentCriterion_holds i w 1 one_pos (by rwa [one_smul])) q).1⟩)
    (standard_group_le_automorph σ h) fun a b p => by rw [one_mul, mul_one]; exact by_contra fun q => p (e a b q)
  refine δ.tor (γ.mem_lieAut_of_mem_G h).2 u (δ.perm_apply_eq_of_fixes_torsion (γ.mem_lieAut_of_mem_G h).2 (Matrix.ext fun a b => ?_)) fun _ => trivial
  rw [SecondAuxIndex.HasIntegralGrading, mul_diagonal]
  split_ifs with p
  · have := congrFun (this b (by rw [p, map_zero])) a
    rw [o, mulVec_single_one] at this
    rw [mul_one, diagonal_apply]
    refine this.trans ((Pi.single_apply _ _ _).trans ?_)
    split_ifs with q r
    exacts [rfl, (r (q ▸ p)).elim, rfl]
  · rw [mul_zero, diagonal_apply]
    split_ifs with q r
    exacts [(p (q ▸ r)).elim, rfl, rfl]
theorem eq_zero_of_trace_commute : RegularTorusCentralizer := fun n l H σ F _ _ t ht unipotentCriterion_holds g hg e => by
  obtain ⟨u, -, rfl⟩ := SecondAuxIndex.mem_torus_iff.1 ht
  refine mem_torus_of_weight_condition σ (AddMonoidHom.mk' (fun v => Additive.ofMul (SecondAuxIndex.selectCoordinateBlock u v)) (SecondAuxIndex.selectCoordinateBlock_add u)) (fun i p m m0 q => unipotentCriterion_holds i p m m0 ?_) hg
    fun a b p => Units.ext (mul_left_cancel₀ p ?_)
  · rw [SecondAuxIndex.torusElement2, diagonal_apply_eq]; exact congrArg Units.val q
  · have := congrFun₂ e a b
    rw [SecondAuxIndex.torusElement2, mul_diagonal, diagonal_mul] at this
    exact (mul_comm _ _).trans this.symm

end PureShimura2.BinaryField
