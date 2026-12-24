/- Reading edition
Studies centralizers of subspaces under adjoint action, proves Killing-form nondegeneracy
and kernel decomposition criteria, and derives centralizer splitting statements from
minimal Lie domain properties.
-/

import P.PureShimura.L.LAdicRepresentationStatementLibrary
import P.PureShimura.J.JordanDecompositionAndIdeals
import P.PureShimura.M.MinimalIdealProjectorsOfKillingForm
import P.PureShimura.E.ExponentialAdjointAutomorphisms

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace PureShimura2.EffectiveLieBound.CentralizersAndDiscriminants
open Matrix PureShimura2.L PureShimura2.LT PureShimura2.LT.A.K PureShimura2.GeometricPointStabilizers.R Filter Topology
open Algebra (adjoin commute_of_mem_adjoin_singleton_of_commute commute_of_mem_adjoin_self)
open GeometricPointStabilizers (centralizerSet lieNormalizer spectrumCard toFamily2 HasExactLevel)
open SubdataAndModularForms (hMem8)
variable {n : ℕ} {L : LieLattice2 n} {A B M N X e ω : SquareMatrix n ℂ} {S W : centralizerSet n ℂ} {a b u v w x : Vec2 n ℂ} {μ : ℂ}

theorem isNilpotent_of_spectrum_zero (h : ∀ μ ∈ spectrum ℂ A, μ = 0) : IsNilpotent A := by
  have e := (IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic
  rw [Multiset.eq_replicate_card.2 fun μ m => h μ (mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots m))] at e
  exact ⟨A.charpoly.roots.card, by simpa using (congrArg (Polynomial.aeval A) e).symm.trans A.aeval_self_charpoly⟩
theorem nilpotent_eigen_zero (h : IsNilpotent N) (e : N *ᵥ v = μ • v) : N *ᵥ v = 0 := by
  obtain ⟨k, h⟩ := h
  have := aeval_actsByEval N (.X ^ k) μ v e
  simp only [map_pow, Polynomial.aeval_X, h, zero_mulVec, Polynomial.eval_pow, Polynomial.eval_X] at this
  rw [e]
  exact smul_eq_zero.2 ((smul_eq_zero.1 this.symm).imp_left eq_zero_of_pow_eq_zero)
theorem mulVec_comm_of_commute (c : Commute A B) (v : Vec2 n ℂ) : A *ᵥ B *ᵥ v = B *ᵥ A *ᵥ v := by
  rw [mulVec_mulVec, c.eq, mulVec_mulVec]
theorem exists_common_eigenvector (c : Commute B A) (m : μ ∈ spectrum ℂ B) : ∃ w, w ≠ 0 ∧ B *ᵥ w = μ • w ∧ ∃ χ : ℂ, A *ᵥ w = χ • w := by
  obtain ⟨v, z, e⟩ := mem_spectrum_iff_exists_eigenvector2.1 m
  obtain ⟨w, p, q⟩ := exists_eigenvector_in_invariant (A := A) (W := LinearMap.eqLocus B.mulVecLin (μ • (.id : Vec2 n ℂ →ₗ[ℂ] Vec2 n ℂ)))
    (fun w (k : B *ᵥ w = μ • w) => show B *ᵥ A *ᵥ w = μ • A *ᵥ w by rw [mulVec_comm_of_commute c, k, mulVec_smul]) e z
  exact ⟨w, q.1, p, q.2⟩
theorem one2 (c : Commute A B) (h : ∀ z : ℂ, spectrumCard (A + z • B) ≤ spectrumCard A) : ∃ M ∈ adjoin ℂ {A}, IsNilpotent (B - M) := by
  obtain ⟨P, hP⟩ : ∃ P : Set (ℂ × ℂ), ∀ p, p ∈ P ↔ ∃ v, v ≠ 0 ∧ A *ᵥ v = p.1 • v ∧ B *ᵥ v = p.2 • v := ⟨setOf _, fun _ => Iff.rfl⟩
  have f : P.Finite := (A.finite_spectrum.prod B.finite_spectrum).subset fun p m => ((hP p).1 m).elim fun v k =>
    ⟨mem_spectrum_iff_exists_eigenvector2.2 ⟨v, k.1, k.2.1⟩, mem_spectrum_iff_exists_eigenvector2.2 ⟨v, k.1, k.2.2⟩⟩
  obtain ⟨z, hz⟩ := (f.image2 (fun p q : ℂ × ℂ => (p.1 - q.1) / (q.2 - p.2)) f).exists_notMem
  have i : Set.InjOn Prod.fst P := Set.injOn_of_ncard_image_eq (le_antisymm (Set.ncard_image_le f)
    ((Set.ncard_le_ncard_of_injOn (fun p => p.1 + z * p.2) (fun p m => ((hP p).1 m).elim fun v k => mem_spectrum_iff_exists_eigenvector2.2 ⟨v, k.1, by
      rw [add_mulVec, smul_mulVec, k.2.1, k.2.2, add_smul, mul_smul]⟩) (fun p m q m' (t : _ + _ = _ + _) => by
        have : q.2 = p.2 := by_contra fun k => hz ⟨p, m, q, m', (div_eq_iff (sub_ne_zero.2 k)).2 (by linear_combination t)⟩
        exact Prod.ext (by rw [this] at t; exact add_right_cancel t) this.symm) (A + z • B).finite_spectrum).trans
      ((h z).trans (Set.ncard_le_ncard (fun χ m => by
        obtain ⟨w, a, b, l, d⟩ := exists_common_eigenvector c m
        exact ⟨(χ, l), (hP _).2 ⟨w, a, b, d⟩, rfl⟩) (f.image _))))) f
  obtain ⟨M, m, k⟩ := exists_mem_adjoin_eigen_action A fun χ => (Function.invFunOn Prod.fst P χ).2
  refine ⟨M, m, isNilpotent_of_spectrum_zero fun μ t => ?_⟩
  obtain ⟨w, a, b, χ, d⟩ := exists_common_eigenvector (c.symm.sub_left (commute_of_mem_adjoin_self m).symm) t
  rw [sub_mulVec, k χ w d, sub_eq_iff_eq_add, ← add_smul] at b
  exact add_eq_right.1 (congrArg Prod.snd (i.leftInvOn_invFunOn ((hP (χ, _)).2 ⟨w, a, d, b⟩))).symm
theorem right_base_of_compatible_forms (hXComm : Commute X A) (cN : Commute N A) (k : IsNilpotent N) (h : ∃ M ∈ adjoin ℂ {A}, IsNilpotent (X - M))
    (h' : ∃ M ∈ adjoin ℂ {A}, IsNilpotent (N + X - M)) : (N * X).trace = 0 := by
  obtain ⟨M, m, h⟩ := h
  obtain ⟨M', m', h'⟩ := h'
  have z : ∀ {P Q : SquareMatrix n ℂ}, Commute P Q → IsNilpotent Q → (P * Q).trace = 0 := fun c q =>
    (isNilpotent_trace_of_isNilpotent (c.isNilpotent_mul_left q)).eq_zero
  have c := fun {Y} => commute_of_mem_adjoin_singleton_of_commute (a := Y) m
  have c' := fun {Y} => commute_of_mem_adjoin_singleton_of_commute (a := Y) m'
  have d := c' (c (.refl A)).symm
  have t1 := z ((Commute.refl X).sub_right (c hXComm)) h
  have hEstimate13 := z ((Commute.refl _).sub_right (c' (cN.add_left hXComm))) h'
  have hTrace := z ((c (cN.add_left hXComm)).symm.sub_right d) h'
  have hTraceEq := z ((c' hXComm).symm.sub_right d.symm) h
  simp only [mul_sub, mul_add, add_mul, trace_add, trace_sub, trace_mul_comm X N, (c hXComm).eq, (c' hXComm).eq, (c' cN).eq, d.eq,
    z (c cN).symm k, z (c' cN).symm k, z (.refl N) k] at t1 hEstimate13 hTrace hTraceEq
  linear_combination (hEstimate13 - t1 + hTraceEq - hTrace) / 2
theorem eq_zero_of_joint_eigen (d : extendedDegree A) (d' : extendedDegree B) (c : Commute B A) (h : ∀ (μ ν : ℂ) v, A *ᵥ v = μ • v → B *ᵥ v = ν • v → M *ᵥ v = 0) : M = 0 := by
  classical
  refine d.ext fun μ v e => ?_
  obtain ⟨P, m, k⟩ := exists_mem_adjoin_eigen_action A fun t => if t = μ then 1 else 0
  have p : A * P = μ • P := d.ext fun t w f => by
    rw [← mulVec_mulVec, smul_mulVec, k t w f, mulVec_smul, f]
    by_cases q : t = μ <;> simp [q]
  have q : M * P = 0 := d'.ext fun ν w f => by
    rw [← mulVec_mulVec, zero_mulVec]
    exact h μ ν _ (by rw [mulVec_mulVec, p, smul_mulVec]) (by
      rw [mulVec_comm_of_commute (commute_of_mem_adjoin_singleton_of_commute m c), f, mulVec_smul])
  simpa [← mulVec_mulVec, k μ v e] using congrArg (· *ᵥ v) q
theorem joinedRays (h : ∀ᶠ t in 𝓝 (0 : ℂ), (A + t • B).det = 0) : (A + B).det = 0 := by
  have d : Differentiable ℂ fun t : ℂ => (A + t • B).det := by
    simp only [det_apply', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  simpa using congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun t _ => d.analyticAt t) (analyticOnNhd_const (v := 0)) h) 1
open scoped Matrix.Norms.Operator in
theorem exists_finite_valuation_conditions (a : Vec2 n ℂ →ₗ[ℂ] SquareMatrix n ℂ) (h : ∀ v, M *ᵥ v + a v *ᵥ u = v) : ∀ᶠ x in 𝓝 u, ∃ v, NormedSpace.exp (a v) *ᵥ (u + M *ᵥ v) = x := by
  let B : SquareMatrix n ℂ →L[ℂ] Vec2 n ℂ →L[ℂ] Vec2 n ℂ := (toLin'.trans LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap
  have h1 : HasStrictFDerivAt NormedSpace.exp (1 : SquareMatrix n ℂ →L[ℂ] SquareMatrix n ℂ) (a.toContinuousLinearMap 0) :=
    (map_zero a.toContinuousLinearMap).symm ▸ hasStrictFDerivAt_exp_zero
  obtain ⟨f, f1, f2⟩ : ∃ f : Vec2 n ℂ →L[ℂ] Vec2 n ℂ, (∀ v, f v = M *ᵥ v + a v *ᵥ u) ∧
      HasStrictFDerivAt (fun v => NormedSpace.exp (a v) *ᵥ (u + M *ᵥ v)) f 0 := ⟨_, fun v => by simp [B, add_comm]; rfl,
    ((B.hasStrictFDerivAt.comp 0 (h1.comp 0 a.toContinuousLinearMap.hasStrictFDerivAt)).clm_apply
      ((B M).hasStrictFDerivAt.const_add u) :)⟩
  have := f2.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun v => ⟨v, (f1 v).trans (h v)⟩)
  rw [map_zero, NormedSpace.exp_zero, mulVec_zero, add_zero, one_mulVec] at this
  exact this.ge range_mem_map

variable (L S) in
def natSmulCancels : centralizerSet n ℂ := ⨅ a ∈ S, LinearMap.ker (ad L ℂ a).mulVecLin
theorem mem_centralizer_iff4 : x ∈ natSmulCancels L S ↔ ∀ a ∈ S, ad L ℂ a *ᵥ x = 0 := by
  simp only [natSmulCancels, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply]
theorem eq_zero_of_orthogonal_centralizer (s : hasBoundedSpanningSet L S) (m : x ∈ natSmulCancels L S) (h : ∀ y ∈ natSmulCancels L S, bounded_generated_field_properties L x y = 0) : x = 0 := by
  obtain ⟨c, c1, c2, hInv⟩ := s.inv
  exact hInv x (h _ (mem_centralizer_iff4.2 fun a k => hInv _ (by
    rw [show c (ad L ℂ a *ᵥ c x) = 0 from (c1 a x).trans (mem_centralizer_iff4.1 m _ (c2 a k)), bounded_generated_field_properties, mulVec_zero, dotProduct_zero])))
theorem form_vanishes_of_kernel (d : extendedDegree (ad L ℂ a)) (N : ∀ y ∈ W, ad L ℂ a *ᵥ y ∈ W) (k : ad L ℂ a *ᵥ x = 0)
    (h : ∀ y ∈ W, ad L ℂ a *ᵥ y = 0 → bounded_generated_field_properties L x y = 0) : ∀ y ∈ W, bounded_generated_field_properties L x y = 0 := by
  intro y m
  obtain ⟨M, p, q⟩ := d.exists_iterated_contraction
  have := h _ (sub_mem m (diagonal_equalizer_stable p N _ (N y m))) (q y).1
  rwa [bounded_generated_field_properties, mulVec_sub, dotProduct_sub, (q y).2, sub_eq_add_neg, ← killing_ad_mulVec_left, k, zero_dotProduct, add_zero] at this
variable (L S e) in
def HasIntegralGrading : Prop := e * e = e ∧ (∀ a b, bounded_generated_field_properties L (e *ᵥ a) b = bounded_generated_field_properties L a (e *ᵥ b)) ∧ LinearMap.range e.mulVecLin = S
theorem HasIntegralGrading.mem_hom_iff_intertwines (p : HasIntegralGrading L e S) : x ∈ S ↔ e *ᵥ x = x := by
  exact ⟨fun m => (p.2.2.ge m).elim fun y k => by rw [← k, mulVecLin_apply, mulVec_mulVec, p.1], fun k => p.2.2.le ⟨x, k⟩⟩
theorem HasIntegralGrading.le (p : HasIntegralGrading L e S) (x : Vec2 n ℂ) : e *ᵥ x ∈ S := by
  exact p.2.2.le ⟨x, rfl⟩
theorem HasIntegralGrading.stabilizer_proj_eq_of_cond_indep (p : HasIntegralGrading L e W) (s : hasBoundedSpanningSet L S) (N : ∀ y ∈ W, ad L ℂ a *ᵥ y ∈ W) : Commute (ad L ℂ a) e := by
  refine ext_iff_mulVec.2 fun x => s.ext fun y => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← p.mem_hom_iff_intertwines.1 (N _ (p.le x)), p.2.1, p.2.1, bounded_generated_field_properties, bounded_generated_field_properties, killing_ad_mulVec_left, killing_ad_mulVec_left]
  exact congrArg _ ((p.2.1 _ _).trans (congrArg _ (p.mem_hom_iff_intertwines.1 (N _ (p.le y)))))
theorem ad_ratCast (x : Vec2 n ℚ) : ad L ℂ (hLowBound3 n x) = hMem8 (ad L ℚ x) := by
  change ad L ℂ (fun i => (x i : ℂ)) = _
  ext i j; simp [ad, hMem8, Matrix.sum_apply]
theorem ad_mulVec_comp_eq_zero (φ : ℂ →ₗ[ℚ] ℚ) {x : Vec2 n ℚ} (h : ad L ℂ (hLowBound3 n x) *ᵥ w = 0) : ad L ℚ x *ᵥ (φ ∘ w) = 0 := by
  rw [ad_ratCast] at h
  exact funext fun i => by simpa [hMem8, mulVec, dotProduct, ← Rat.smul_def] using congrArg φ (congrFun h i)
theorem mem_kernel_sup_centralizer (s : hasBoundedSpanningSet L S) (d : extendedDegree (ad L ℂ a)) (N : ∀ y ∈ S, ad L ℂ a *ᵥ y ∈ S) (m : x ∈ S)
    (r : ∀ w, ad L ℂ x *ᵥ w = 0 → w ∈ S ⊔ natSmulCancels L S) (h : ∀ t ∈ S, ad L ℂ a *ᵥ t = 0 → ad L ℂ t *ᵥ b = 0) :
    b ∈ S ⊓ LinearMap.ker (ad L ℂ a).mulVecLin ⊔ natSmulCancels L S := by
  obtain ⟨e, hProj : HasIntegralGrading L e S⟩ := proj (M := S) fun w => s.newNodes
  obtain ⟨g, hProjSup : HasIntegralGrading L g (S ⊔ natSmulCancels L S)⟩ := proj (L := L) (M := S ⊔ natSmulCancels L S) fun w k t => by
    obtain ⟨y, p, c, q, rfl⟩ := Submodule.mem_sup.1 k
    obtain rfl := s.newNodes p fun z o => by
      have := t z (Submodule.mem_sup_left o)
      rwa [bounded_generated_field_properties, add_dotProduct, show c ⬝ᵥ _ = 0 from s.remaining_condition c (mem_centralizer_iff4.1 q) z o, add_zero] at this
    exact eq_zero_of_orthogonal_centralizer s (add_mem (zero_mem _) q) fun z o => t z (Submodule.mem_sup_right o)
  have cg : ∀ z ∈ S, Commute (ad L ℂ z) g := fun z k => hProjSup.stabilizer_proj_eq_of_cond_indep s fun y o => by
    obtain ⟨y, p, c, q, rfl⟩ := Submodule.mem_sup.1 o
    rw [mulVec_add, mem_centralizer_iff4.1 q z k, add_zero]
    exact Submodule.mem_sup_left (s.sub z k y p)
  obtain ⟨u, u1, hLeMul3⟩ := exists_scaled_trace_projection s.sub (fun w => s.newNodes) N
  replace hLeMul3 : ∀ y ∈ S, ad L ℂ a *ᵥ y = ad L ℂ u *ᵥ y := fun y k => by
    rw [← sub_eq_zero, ← sub_mulVec, ← ad_sub, (hLeMul3 y k).2]
  have hEq := (hLeMul3 u u1).trans (ad_mulVec_self u)
  suffices k : b - g *ᵥ b = 0 by
    obtain ⟨y, p, c, q, rfl⟩ := Submodule.mem_sup.1 (hProjSup.mem_hom_iff_intertwines.2 (sub_eq_zero.1 k).symm)
    refine Submodule.add_mem_sup ⟨p, (hLeMul3 y p).trans ?_⟩ q
    rw [← h u u1 hEq, mulVec_add, mem_centralizer_iff4.1 q u u1, add_zero]
  by_contra z
  obtain ⟨M, p, q⟩ := d.exists_iterated_contraction
  have ce := hProj.stabilizer_proj_eq_of_cond_indep s N
  have o := exists_finite_valuation_conditions (M := 1 - M * ad L ℂ a * e) (u := u) (adLinear L ℂ ∘ₗ (-(M * e)).mulVecLin) fun v => by
    change _ + ad L ℂ (-(M * e) *ᵥ v) *ᵥ u = v
    rw [ad_mul_vec_antisymm, neg_mulVec, mulVec_neg, neg_neg, ← mulVec_mulVec, ← hLeMul3 _ (diagonal_equalizer_stable p N _ (hProj.le v)), ← (q _).2, sub_mulVec, one_mulVec,
      ← mulVec_mulVec, ← mulVec_mulVec, sub_add_cancel]
  have t : Tendsto (fun t : ℂ => u + t • (x - u)) (𝓝 0) (𝓝 u) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have gg : g * (1 - g) = 0 := by rw [mul_sub, mul_one, hProjSup.1, sub_self]
  obtain ⟨w, hwNe, k⟩ := exists_mulVec_eq_zero_iff.2 (joinedRays (A := g + ad L ℂ u * (1 - g)) (B := ad L ℂ (x - u) * (1 - g))
    ((t.eventually o).mono fun t ⟨v, k⟩ => by
      obtain ⟨y, hyMem, k⟩ : ∃ y ∈ S, NormedSpace.exp (ad L ℂ y) *ᵥ (u + (1 - M * ad L ℂ a * e) *ᵥ v) = u + t • (x - u) :=
        ⟨-(M * e) *ᵥ v, by rw [neg_mulVec, ← mulVec_mulVec]; exact neg_mem (diagonal_equalizer_stable p N _ (hProj.le v)), k⟩
      have hZero34 : g *ᵥ NormedSpace.exp (ad L ℂ y) *ᵥ (b - g *ᵥ b) = 0 := by
        rw [← mulVec_comm_of_commute (cg y hyMem).exp_left, mulVec_sub, mulVec_mulVec, hProjSup.1, sub_self, mulVec_zero]
      refine exists_mulVec_eq_zero_iff.1 ⟨NormedSpace.exp (ad L ℂ y) *ᵥ (b - g *ᵥ b), fun k => z (by
        rw [← one_mulVec (b - _), ← mul_eq_one_comm.1 (exp_mul_exp_neg (ad L ℂ y)), ← mulVec_mulVec, k, mulVec_zero]), ?_⟩
      rw [add_assoc, ← smul_mul_assoc, ← add_mul, ← ad_smul, ← ad_add, ← hProj.mem_hom_iff_intertwines.1 (add_mem u1 (S.smul_mem t (sub_mem m u1))), ← k,
        ← mulVec_comm_of_commute (hProj.stabilizer_proj_eq_of_cond_indep s (s.sub y hyMem)).exp_left, add_mulVec, hZero34, zero_add, ← mulVec_mulVec, sub_mulVec 1 g, hZero34, sub_zero, one_mulVec,
        ← harm.monoElt (exp_ad_intertwines_ad y), mulVec_sub, mulVec_comm_of_commute (cg _ (hProj.le _)), h _ (hProj.le _) (by
          rw [mulVec_add, hProj.mem_hom_iff_intertwines.1 u1, mulVec_add, hEq, zero_add, sub_mulVec, one_mulVec, mulVec_sub, ← mulVec_mulVec, ← mulVec_mulVec,
            hProj.mem_hom_iff_intertwines.1 (diagonal_equalizer_stable p N _ (N _ (hProj.le v))), (q _).1]), mulVec_zero, sub_zero, mulVec_zero]))
  rw [add_assoc, ← add_mul, ← ad_add, add_sub_cancel] at k
  have hZero34 := congrArg (g *ᵥ ·) k
  simp only [mulVec_mulVec, mul_add, ← mul_assoc, ← (cg x m).eq, hProjSup.1, mulVec_zero] at hZero34
  rw [mul_assoc, gg, mul_zero, add_zero] at hZero34
  rw [add_mulVec, ← mulVec_mulVec, sub_mulVec, hZero34, zero_add, sub_zero, one_mulVec] at k
  exact hwNe ((hProjSup.mem_hom_iff_intertwines.1 (r w k)).symm.trans hZero34)

variable {D : Datum2} {V : RationalSubspace D.n}
theorem degreeBlock_center_eq : degreeBlock (D.lieCenter V) = natSmulCancels D.L (degreeBlock V) := by
  refine le_antisymm (fun x m => mem_centralizer_iff4.2 fun a k => (span_le_of_real_mem (S := ⊥)).2 (fun y (z : y = 0) => (congrArg _ z).trans (map_zero (hLowBound3 D.n)))
    (bracket_mem_complexSpan (W' := ⊥) (fun a k b m => mem_centralizer_iff2.1 m a k) a k x m)) fun x m => mem_rationalSpan_iff_forall_functional.2 fun φ => mem_centralizer_iff2.2 fun a k =>
      ad_mulVec_comp_eq_zero φ (mem_centralizer_iff4.1 m _ (mem_degreeBlock2 k))
theorem exists_central_agreement {a : Vec2 D.n ℂ} {X : SquareMatrix D.n ℂ} (m : X ∈ curve_valuation_ratio_cases D (ad D.L ℂ a)) : ∃ ω, (∀ x, Commute ω (ad D.L ℂ x)) ∧
    ∀ b, ad D.L ℂ a *ᵥ b = 0 → X *ᵥ b = ω *ᵥ b := by
  induction m using Algebra.adjoin_induction with
  | mem X m =>
    obtain rfl | ⟨ω, k, rfl⟩ := m
    · exact ⟨0, fun _ => .zero_left _, fun b k => k.trans (zero_mulVec b).symm⟩
    · refine ⟨_, fun x => (span_le_of_real_mem (W := ⊤) (S := LinearMap.eqLocus (LinearMap.mulLeft ℂ (hMem8 ω) ∘ₗ adLinear D.L ℂ)
        (LinearMap.mulRight ℂ (hMem8 ω) ∘ₗ adLinear D.L ℂ))).2 (fun x _ => ?_) (mem_rationalSpan_iff_forall_functional.2 fun _ => trivial), fun _ _ => rfl⟩
      change hMem8 ω * ad D.L ℂ _ = ad D.L ℂ _ * hMem8 ω
      rw [ad_ratCast]
      exact (Matrix.map_mul (f := Rat.castHom ℂ)).symm.trans ((congrArg hMem8 (k x)).trans (Matrix.map_mul (f := Rat.castHom ℂ)))
  | algebraMap r => exact ⟨_, fun _ => Algebra.commute_algebraMap_left r _, fun _ _ => rfl⟩
  | add X Y _ _ p q =>
    exact p.elim fun ω p => q.elim fun ω' q => ⟨ω + ω', fun x => (p.1 x).add_left (q.1 x), fun b k => by
      rw [add_mulVec, add_mulVec, p.2 b k, q.2 b k]⟩
  | mul X Y _ _ p q =>
    exact p.elim fun ω p => q.elim fun ω' q => ⟨ω * ω', fun x => (p.1 x).mul_left (q.1 x), fun b k => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, q.2 b k, p.2 _ (by rw [← mulVec_comm_of_commute (q.1 a), k, mulVec_zero])]⟩
theorem centralizer_split_of_minimal (minLie : F.MinimalLieDomainProperties) : StripCentralizerStructure := by
  intro D U y a hAdmissible57 ⟨x, m, r⟩ ⟨N, d, k⟩
  have s := semisimple_complexSpan hAdmissible57.1 ((minLie D _ y).2 hAdmissible57).2.1.ge
  replace d := diagonalizable_of_separable_minpoly d
  rw [degreeBlock_center_eq]
  refine ⟨fun b h t p => ?_, fun b h => mem_kernel_sup_centralizer s d (mem_normalizer_iff4.1 N) (mem_degreeBlock2 m) (fun w z => ?_) fun t p q => h t ⟨p, q⟩⟩
  · obtain ⟨ω, c, e⟩ := exists_central_agreement (k t p.1 p.2)
    have o : ∀ b, ad D.L ℂ (ω *ᵥ b) = ω * ad D.L ℂ b := fun b => ext_iff_mulVec.2 fun v => by
      rw [ad_mul_vec_antisymm, ← mulVec_comm_of_commute (c v), ad_mul_vec_antisymm v, mulVec_neg, neg_neg, mulVec_mulVec]
    refine s.auxNode fun v => form_vanishes_of_kernel (W := ⊤) d (fun _ _ => trivial) (by rw [e b h, ← mulVec_comm_of_commute (c a), h, mulVec_zero])
      (fun v _ q => self_eq_neg.1 ((killing_ad_mulVec_left t b v).trans (congrArg _ ?_))) v trivial
    rw [bounded_generated_field_properties, e b h, e v q, killing_eq_trace_ad_mul, killing_eq_trace_ad_mul, o, o, ← mul_assoc, (c b).eq]
  · rw [← degreeBlock_center_eq]
    refine (span_le_of_real_mem (W := toFamily2 D U ⊔ D.lieCenter (toFamily2 D U))).2 (fun v o => ?_) (mem_rationalSpan_iff_forall_functional.2 fun φ => r _ (ad_mulVec_comp_eq_zero φ z))
    obtain ⟨v, p, c, q, rfl⟩ := Submodule.mem_sup.1 o
    exact (map_add (hLowBound3 D.n) v c).symm ▸ Submodule.add_mem_sup (mem_degreeBlock2 p) (mem_degreeBlock2 q)
theorem kernel_split_of_minimal (minLie : F.MinimalLieDomainProperties) (hScaledBound : CentralIdempotentDecomposition) : GenericElementIsStrip := by
  refine fun D U y a hAdmissible57 N sep h => ⟨N, sep, fun b m k => ?_⟩
  have s := semisimple_complexSpan hAdmissible57.1 ((minLie D _ y).2 hAdmissible57).2.1.ge
  have d := diagonalizable_of_separable_minpoly sep
  replace N := mem_normalizer_iff4.1 N
  generalize degreeBlock (toFamily2 D U) = S at *
  obtain ⟨-, E, e1, e2, hE, -⟩ := hScaledBound D
  have c : ∀ ε ∈ E, ∀ x, Commute ε (ad D.L ℂ x) := fun ε p => ((e1 ε).1 p).2.1
  have c' : ∀ ε ∈ E, ∀ b, ad D.L ℂ a *ᵥ b = 0 → Commute (ε * ad D.L ℂ a) (ε * ad D.L ℂ b) := fun ε p b k =>
    ((Commute.refl ε).mul_right (c ε p b)).mul_left ((c ε p a).symm.mul_right (commute_ad_of_ad_eq_zero k))
  have o := fun ε p b (m : b ∈ S) k => one2 (c' ε p b k) fun z => by
    rw [← mul_smul_comm, ← mul_add, ← ad_smul, ← ad_add]
    exact h ε ((e1 ε).1 p) _ (S.smul_mem z m)
  obtain ⟨t, t1, t2, hEstimate13⟩ := exists_jordan_semisimple_part D.mem b
  have z : ∀ v, ad D.L ℂ b *ᵥ v = 0 → ad D.L ℂ v *ᵥ (b - t) = 0 := fun v q => ad_swap_eq_zero (by
    rw [ad_sub, sub_mulVec, q, ad_eq_zero_of_mem_adjoin D.mem t1 q, sub_self])
  obtain ⟨u, u1, hLeMul3⟩ := exists_scaled_trace_projection (z := b - t) s.sub (fun w => s.newNodes) fun w q => by
    rw [ad_sub, sub_mulVec]; exact sub_mem (s.sub b m w q) (diagonal_equalizer_stable t1 (s.sub b m) w q)
  obtain rfl := sub_eq_zero.1 (eq_zero_of_orthogonal_centralizer s (mem_centralizer_iff4.2 fun w q => ad_swap_eq_zero (hLeMul3 w q).2) fun v q => by
    rw [bounded_generated_field_properties, killing_symm, mulVec_sub, dotProduct_sub]
    exact sub_eq_zero.2 ((killing_eq_zero_of_nilpotent (z v (mem_centralizer_iff4.1 q b m)) hEstimate13).trans (s.remaining_condition v (mem_centralizer_iff4.1 q) u u1).symm))
  have k' := z a (ad_swap_eq_zero k)
  obtain rfl := sub_eq_zero.1 (s.newNodes u1 (form_vanishes_of_kernel d N k' fun v p q => by
    rw [bounded_generated_field_properties, killing_eq_trace_ad_mul, ← one_mul (_ * _), ← e2, Finset.sum_mul, trace_sum]
    refine Finset.sum_eq_zero fun ε r => .trans (congrArg _ ?_) (right_base_of_compatible_forms (c' ε r v q).symm (c' ε r _ k').symm
      ((c ε r _).isNilpotent_mul_left hEstimate13) (o ε r v p q) (by
        rw [← mul_add, ← ad_add]; exact o ε r _ (add_mem u1 p) (by rw [mulVec_add, k', q, add_zero])))
    rw [(c ε r _).symm.mul_mul_mul_comm, ((e1 ε).1 r).1]))
  rw [← mul_one (ad D.L ℂ b), ← e2, Finset.mul_sum]
  refine sum_mem fun ε r => ?_
  have i := ((e1 ε).1 r).1
  have g : ε ∈ curve_valuation_ratio_cases D (ad D.L ℂ a) := (Submodule.span_le (p := (curve_valuation_ratio_cases D (ad D.L ℂ a)).toSubmodule)).2
    (fun _ q => Algebra.subset_adjoin (.inr q)) (hE.le (Submodule.subset_span r))
  obtain ⟨M, p, q⟩ := o ε r b m k
  obtain ⟨ψ, f⟩ := exists_eigenfunction_of_mem_adjoin p
  have l : ∀ x (μ : ℂ) v, ad D.L ℂ x *ᵥ v = μ • v → (ε * ad D.L ℂ x) *ᵥ ε *ᵥ v = μ • ε *ᵥ v := fun x μ v j => by
    rw [← mulVec_mulVec, ← mulVec_comm_of_commute (c ε r x), mulVec_mulVec _ ε, i, j, mulVec_smul]
  have := eq_zero_of_joint_eigen (M := (ε * ad D.L ℂ b - M) * ε) d t2 (commute_ad_of_ad_eq_zero k).symm fun μ ν v j j' => by
    rw [← mulVec_mulVec]
    exact nilpotent_eigen_zero (μ := ν - ψ μ) q (by rw [sub_mulVec, l b ν v j', f μ _ (l a μ v j), sub_smul])
  rw [sub_mul, (c ε r b).eq, mul_assoc, i, sub_eq_zero] at this
  exact this ▸ mul_mem (Algebra.adjoin_le (Set.singleton_subset_iff.2 (mul_mem g (Algebra.subset_adjoin (.inl rfl)))) p) g

end PureShimura2.EffectiveLieBound.CentralizersAndDiscriminants
