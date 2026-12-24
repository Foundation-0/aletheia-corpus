/- Reading edition
Uses a root decomposition over ℂ to show vectors killed by the Cartan part lie in it, root
vectors lie outside, and central elements lie in the complex span of integral generators.
-/

import P.PureShimura.T.TorusScalingAndHeightAssembly
import P.PureShimura.M.MinimalIdealProjectorsOfKillingForm

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.ComplexRootDecomposition
open Matrix Finset PureShimura2.L PureShimura2.LT PureShimura2.GeometricPointStabilizers.R HeightsFromUniform
open SubdataAndModularForms (hMem8)
variable {n : ℕ} {L : LieLattice2 n} {T S : Submodule ℂ (Vec2 n ℂ)} (R : RootDecomposition L T) {a y : Vec2 n ℂ} {e w M : SquareMatrix n ℂ}

theorem exists_smul_eq_proj (j : Fin R.m) (y : Vec2 n ℂ) : ∃ t : ℂ, t • R.z j = R.π j *ᵥ y := Submodule.mem_span_singleton.1 ((R.dec y).2 j)
theorem proj_monoElt (h : a ∈ T) (j : Fin R.m) (y : Vec2 n ℂ) : R.π j *ᵥ monoElt L a y = R.α j a • R.π j *ᵥ y := by
  rw [monoElt, ad_eq_sum_root_proj R h, mulVec_sum, sum_eq_single j (fun k _ d => ?_) (by simp)]
  · obtain ⟨t, e⟩ := exists_smul_eq_proj R j y
    rw [← e, mulVec_smul, mulVec_smul, (R.consequence_of_common_and_shared j).2.1]
  · obtain ⟨t, e⟩ := exists_smul_eq_proj R k y
    rw [← e, mulVec_smul, mulVec_smul, (R.consequence_of_common_and_shared k).2.2.1 j d.symm, smul_zero, smul_zero]
theorem alpha_vanishes_on_grade_two (j : Fin R.m) : R.α j (ad L ℂ (R.z j) *ᵥ R.z (R.conjIndex2 j)) = 2 := ((R.co j).2.2 j).1.trans (by rw [(R.co j).2.1]; norm_num)
theorem mem_cartan_of_proj_zero (h : ∀ j, R.π j *ᵥ y = 0) : y ∈ T := by simpa [h] using (R.dec y).1
include R in
theorem hMemT3 (h : ∀ s ∈ T, monoElt L s y = 0) : y ∈ T := mem_cartan_of_proj_zero R fun j => by
  have := proj_monoElt R (R.co j).1 j y
  rw [h _ (R.co j).1, mulVec_zero, alpha_vanishes_on_grade_two] at this
  exact (smul_eq_zero.1 this.symm).resolve_left two_ne_zero
theorem hu4 (j : Fin R.m) : R.z j ∉ T := fun m => (R.consequence_of_common_and_shared j).1 ((R.consequence_of_common_and_shared j).2.1.symm.trans ((R.consequence_of_common_and_shared j).2.2.2 _ m))
theorem joinedRays {i : Fin R.m} (h : ∀ s ∈ T, monoElt L s y = R.α i s • y) : y = R.π i *ᵥ y := by
  have k : ∀ j, j ≠ i → R.π j *ᵥ y = 0 := fun j d => by_contra fun z => d (R.inj _ _ fun s m => smul_left_injective ℂ z
    ((proj_monoElt R m j y).symm.trans (by rw [h s m, mulVec_smul])))
  have := (h _ (R.co i).1).symm.trans (ad_eq_sum_root_proj R (R.co i).1 y)
  rw [sum_eq_single i (fun j _ d => by rw [k j d, smul_zero]) (by simp), alpha_vanishes_on_grade_two] at this
  exact smul_right_injective _ two_ne_zero this
theorem gradedProjector (i : M * M = M) (c : ∀ s ∈ T, ∀ x, M *ᵥ monoElt L s x = monoElt L s (M *ᵥ x)) (j : Fin R.m) :
    M *ᵥ R.z j = R.z j ∨ M *ᵥ R.z j = 0 := by
  obtain ⟨t, k⟩ := exists_smul_eq_proj R j (M *ᵥ R.z j)
  rw [← joinedRays R fun s m => by rw [← c s m, monoElt, ((R.norm_charpoly_root_le s m).2 j).1, mulVec_smul]] at k
  have := congrArg (M *ᵥ ·) k
  simp only [mulVec_smul, mulVec_mulVec, i] at this
  by_cases z : M *ᵥ R.z j = 0
  · exact Or.inr z
  · rw [smul_left_injective ℂ z (this.trans (one_smul _ _).symm), one_smul] at k
    exact Or.inl k.symm
include R in
theorem congruence_invariant_ideal_of_inputs (h : a ∈ T) (t : ⨆ i : ℤ, wt L a i = ⊤) : ∃ c, residualTerm2 L c a := by
  have k : ∀ j, ∃ k : ℤ, R.α j a = k := fun j => by_contra fun d => (R.consequence_of_common_and_shared j).1 ((R.consequence_of_common_and_shared j).2.1.symm.trans
    ((t.ge.trans (iSup_le fun i y m => (proj_zero_or_root_eq_weight R h m j).resolve_right fun e => d ⟨i, e⟩) :
      _ ≤ LinearMap.ker (R.π j).mulVecLin) trivial))
  choose k hk using k
  refine ⟨∑ j, (k j).natAbs, top_unique fun y _ => ?_⟩
  rw [← sub_add_cancel y (∑ j, R.π j *ᵥ y)]
  refine add_mem (Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by constructor <;> omega) (mem_wt_iff2.2 (by
    rw [(R.norm_charpoly_root_le a h).1 _ (R.dec y).1, Int.cast_zero, zero_smul])))) (sum_mem fun j _ => Submodule.mem_iSup_of_mem (k j)
      (Submodule.mem_iSup_of_mem ?_ (mem_wt_iff2.2 ?_)))
  · have := single_le_sum (f := fun j => (k j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)
    constructor <;> omega
  · obtain ⟨t, e⟩ := exists_smul_eq_proj R j y
    rw [← e, mulVec_smul, ((R.norm_charpoly_root_le a h).2 j).1, hk, smul_comm]
theorem weight_bound_one_of_ad_cube (h : ad L ℂ a ^ 3 = ad L ℂ a) : residualTerm2 L 1 a := top_unique fun y _ => by
  have k : ad L ℂ a *ᵥ ad L ℂ a *ᵥ ad L ℂ a *ᵥ y = ad L ℂ a *ᵥ y := by rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', h]
  have m : ∀ (i : ℤ) x, |i| ≤ 1 → ad L ℂ a *ᵥ x = (i : ℂ) • x → x ∈ ⨆ i ∈ Set.Icc (-(1 : ℕ) : ℤ) (1 : ℕ), wt L a i := fun i x p q =>
    Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem (abs_le.1 p) (mem_wt_iff2.2 q))
  rw [show y = (y - ad L ℂ a *ᵥ ad L ℂ a *ᵥ y) + (2 : ℂ)⁻¹ • ((ad L ℂ a *ᵥ ad L ℂ a *ᵥ y + ad L ℂ a *ᵥ y) +
    (ad L ℂ a *ᵥ ad L ℂ a *ᵥ y - ad L ℂ a *ᵥ y)) by module]
  exact add_mem (m 0 _ (by simp) (by rw [mulVec_sub, k]; simp)) (Submodule.smul_mem _ _ (add_mem
    (m 1 _ (by simp) (by rw [mulVec_add, k, add_comm, Int.cast_one, one_smul]))
    (m (-1) _ (by simp) (by rw [mulVec_sub, k, Int.cast_neg, Int.cast_one, neg_one_smul, neg_sub]))))
theorem first_joint_of_inputs {k : GL (Fin n) ℂ} (g : k ∈ G L ℂ) (a b : Vec2 n ℂ) : bounded_generated_field_properties L (k.1 *ᵥ a) b = bounded_generated_field_properties L a (k⁻¹.1 *ᵥ b) := transpose_killing_comm_iff.1 (by
  rw [← harm.killingMatrix2 (show harm L k.1 from g.1.1) k.mul_inv, mul_assoc _ k.1, k.mul_inv, mul_one, harm.killingMatrix2 (show harm L k.1 from g.1.1) k.mul_inv]) a b
theorem involution_commutes_of_adjoint (s : hasBoundedSpanningSet L S) (i : ∀ a, w *ᵥ w *ᵥ a = a) (o : ∀ a b, bounded_generated_field_properties L (w *ᵥ a) b = bounded_generated_field_properties L a (w *ᵥ b)) {f : Vec2 n ℂ →+ Vec2 n ℂ}
    {f' : Vec2 n ℂ → Vec2 n ℂ} (k : ∀ a b, bounded_generated_field_properties L a (f' b) = 0 → bounded_generated_field_properties L (f a) b = 0) (p : ∀ b, w *ᵥ b = b → w *ᵥ f b = f b)
    (p' : ∀ b, w *ᵥ b = b → w *ᵥ f' b = f' b) (a : Vec2 n ℂ) : w *ᵥ f a = f (w *ᵥ a) := by
  have q : ∀ b, w *ᵥ (b + w *ᵥ b) = b + w *ᵥ b := fun b => by rw [mulVec_add, i, add_comm]
  have h1 := p _ (q a)
  have h2 : f (a - w *ᵥ a) + w *ᵥ f (a - w *ᵥ a) = 0 := s.auxNode fun b => by
    have := k (a - w *ᵥ a) (b + w *ᵥ b) ((sub_dotProduct _ _ _).trans (sub_eq_zero.2 ((o a _).trans (by rw [p' _ (q b)])).symm))
    rwa [bounded_generated_field_properties, add_dotProduct, show (w *ᵥ _) ⬝ᵥ _ = _ from o _ b, ← dotProduct_add, ← mulVec_add]
  rw [map_add, mulVec_add] at h1
  rw [map_sub, mulVec_sub] at h2
  linear_combination (norm := module) (2 : ℂ)⁻¹ • (h1 + h2)
theorem restrictedStabilizer (h : RestIndex L S e) (s : hasBoundedSpanningSet L S) {k : GL (Fin n) ℂ} (g : k ∈ G L ℂ) (a0 : a ≠ 0) (a1 : e *ᵥ a = a) (f : k.1 *ᵥ a = a)
    (m : ∀ x b, e *ᵥ b = b → e *ᵥ monoElt L (k.1 *ᵥ e *ᵥ x) b = monoElt L (k.1 *ᵥ e *ᵥ x) b) (b : Vec2 n ℂ) :
    e *ᵥ k.1 *ᵥ e *ᵥ b = k.1 *ᵥ e *ᵥ b :=
  h.min (LinearMap.eqLocus (e.mulVecLin ∘ₗ k.1.mulVecLin) k.1.mulVecLin) (fun x u b v r => by
    change e *ᵥ k.1 *ᵥ _ = k.1 *ᵥ _
    rw [h.act2 s (s.sub x u) r, monoElt, harm.monoElt (show harm L k.1 from g.1.1)]
    exact m x _ v) a (by change e *ᵥ k.1 *ᵥ a = k.1 *ᵥ a; rw [f, a1]) a1 a0 b
theorem complexMatrix_mulVec_eq_zero_of_ker_le {m m' : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {B : Matrix (Fin m') (Fin n) ℚ} (h : ∀ b, A *ᵥ b = 0 → B *ᵥ b = 0)
    (k : hMem8 A *ᵥ y = 0) : hMem8 B *ᵥ y = 0 :=
  conj_mem_degreeBlock (W := LinearMap.ker A.mulVecLin) (V := ⊥) (fun b m => (complexMatrix_mulVec_ratToComplex B b).trans (by rw [h b m, map_zero])) y
    (mem_rationalSpan_iff_forall_functional.2 fun φ => funext fun i => by
      simpa [hMem8, mulVec, dotProduct, map_sum, ← Rat.smul_def] using congrArg φ (congrFun k i))
theorem center_mem_complex_span {D : Datum2} {ω : SquareMatrix D.n ℂ} (h : ω ∈ lieCenter D.L ℂ) : ω ∈ Submodule.span ℂ (hMem8 '' W.boundedIntegralGeneratorData D) := by
  classical
  let B := Module.Basis.ofVectorSpace ℚ ℂ
  rw [show ω = ∑ b ∈ univ.biUnion fun p : _ × _ => (B.repr (ω p.1 p.2)).support, B b • hMem8 (ω.map (B.coord b)) from ext fun i j => by
    rw [← B.linearCombination_repr (ω i j), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
      (subset_biUnion_of_mem (fun p : _ × _ => (B.repr (ω p.1 p.2)).support) (mem_univ (i, j))) _ (by simp), Matrix.sum_apply]
    exact sum_congr rfl fun b _ => (Rat.smul_def _ _).trans (mul_comm _ _)]
  refine sum_mem fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun x => ext fun i j => ?_, rfl⟩)
  have := congrArg (B.coord b) (congrFun₂ (h (hLowBound3 _ x)) i j)
  simp only [ad_ratToComplex, mul_apply, map_apply, map_sum, ← Algebra.smul_def, mul_comm (ω _ _), map_smul, smul_eq_mul] at this
  simpa only [mul_apply, map_apply, mul_comm (B.coord b _)] using this

end PureShimura2.PadicLevelBounds.ComplexRootDecomposition
