/- Reading edition
Describes orbits of a domain point as images under exponentials of adjoint maps from a
stable subspace, via exponential series in closed subspaces and intertwining identities,
then assembles a transport statement.
-/

import P.PureShimura.G.GaloisCorrespondenceAxiomsAndReductions
import P.PureShimura.C.CayleyParametrizationOfDomain
import P.PureShimura.K.KillingProjectionsAndAnalyticLines

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LinearGroup.DomainOrbitGeometry
open Matrix PureShimura2.L
open NormedSpace (exp)
section
variable {n n' : ℕ} {V : Submodule ℝ (Vec2 n ℝ)} {A : SquareMatrix n ℝ} {y : Vec2 n ℝ}
open scoped Matrix.Norms.Operator in
theorem hasSum_exp_sub (A : SquareMatrix n ℝ) (y : Vec2 n ℝ) :
    HasSum (fun k : ℕ => ((k + 1).factorial : ℝ)⁻¹ • A ^ k *ᵥ A *ᵥ y) (exp A *ᵥ y - y) := by
  have := (hasSum_nat_add_iff' 1).2 ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).map (mulVec.addMonoidHomLeft y)
    (continuous_id.matrix_mulVec continuous_const))
  simp [pow_succ, smul_mulVec, mulVec.addMonoidHomLeft] at this ⊢
  exact this
variable (h : ∀ v ∈ V, A *ᵥ v ∈ V) (e : A *ᵥ y ∈ V)
include h e
theorem mem_subring_of_mem_span_pow (k : ℕ) : A ^ k *ᵥ A *ᵥ y ∈ V := by
  induction k with
  | zero => rwa [pow_zero, one_mulVec]
  | succ k i => rw [pow_succ', ← mulVec_mulVec]; exact h _ i
theorem exp_sub_mem : exp A *ᵥ y - y ∈ V := V.closed_of_finiteDimensional.mem_of_tendsto (hasSum_exp_sub A y).tendsto_sum_nat
  (.of_forall fun _ => sum_mem fun k _ => V.smul_mem _ (mem_subring_of_mem_span_pow h e k))
theorem intertwine_exp_sub {α : Matrix (Fin n') (Fin n) ℝ} {A' : SquareMatrix n' ℝ} {y' : Vec2 n' ℝ} (a : ∀ v ∈ V, α *ᵥ A *ᵥ v = A' *ᵥ α *ᵥ v)
    (b : α *ᵥ A *ᵥ y = A' *ᵥ y') : α *ᵥ (exp A *ᵥ y - y) = exp A' *ᵥ y' - y' := by
  have k : ∀ k : ℕ, α *ᵥ A ^ k *ᵥ A *ᵥ y = A' ^ k *ᵥ A' *ᵥ y' := fun k => by
    induction k with
    | zero => rwa [pow_zero, pow_zero, one_mulVec, one_mulVec]
    | succ k i => rw [pow_succ', pow_succ', ← mulVec_mulVec, ← mulVec_mulVec, a _ (mem_subring_of_mem_span_pow h e k), i]
  refine ((hasSum_exp_sub A y).map α.mulVecLin (continuous_const.matrix_mulVec continuous_id)).unique ?_
  simpa only [Function.comp_def, mulVecLin_apply, mulVec_smul, k] using hasSum_exp_sub A' y'
end
variable {D : Datum2} {x y Y : Vec2 D.n ℝ} {U : RationalSubspace D.n}
theorem exists_exp_orbit_rep {V : Submodule ℝ (Vec2 D.n ℝ)} (h : y ∈ D.X) (s : Lie.Sub D.L V) (hV : ∀ x ∈ V, ad D.L ℝ y *ᵥ x ∈ V)
    (a : x ∈ D.X) (m : x - y ∈ V) : ∃ Y ∈ V, weightAt D.L y Y ∧ x = exp (ad D.L ℝ Y) *ᵥ y := by
  have hp := mem_periods_of_mem_domain h
  rw [← component_eq_domain h, (hermitianDomain_complexModel_eq_image hp).1] at a
  obtain ⟨b, hbMem, rfl⟩ := a
  replace m := (cayley_sub_mem_iff hp hbMem s hV).1 m
  obtain ⟨c⟩ := nonempty_of_posDef_selfAdjoint (hodgeMetric_posDef2 hp) (hbMem.1.sym hp)
  obtain ⟨t, t1, o, k⟩ := spec hp hbMem.1 c
  replace k : b = diagonalEqualizer D.L y (fun a : t => c.E a *ᵥ y) Subtype.val := k
  have := o.change_support_weight_bound hp Subtype.val (fun a => Real.log ((1 + a.1) / (1 - a.1))) fun a => by
    have := eigenvalue_pos_of_posDef_mul (hodgeMetric_posDef2 hp) hbMem.2 (a := 1 - a.1) (by
      rw [sub_mulVec, one_mulVec, c.mulVec_proj_eigen, sub_smul, one_smul]) (t1 _ a.2).2
    rw [Real.exp_log (div_pos (add_pos one_pos (t1 _ a.2).1) this), mul_div_cancel₀ _ this.ne']
  rw [← k] at this
  refine ⟨_, sum_mem fun a _ => V.smul_mem _ ?_, diagonal_sum_anti_fixed hp _, ((cayley_eq_iff hbMem).2 this).symm⟩
  have cm : c.E a * ad D.L ℝ b = ad D.L ℝ b * c.E a := by
    have := (Commute.all (fun x => by classical exact if x = a.1 then (1 : ℝ) else 0) id).map c.F
    rwa [c.id] at this
  have e1 : c.E a *ᵥ y ∈ V := by
    rw [← V.smul_mem_iff (t1 _ a.2).1.ne', ← c.mulVec_proj_eigen, mulVec_mulVec, ← cm, ← mulVec_mulVec, ad_mul_vec_antisymm]
    exact c.diagonal_equalizer_stable (s b m) _ _ (neg_mem (hV b m))
  refine V.smul_mem _ (s _ e1 _ ?_)
  rw [twistMatrix, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  exact add_mem e1 (V.smul_mem _ (hV _ (hV _ e1)))
theorem ad_mulVec_mem_realSpan (h : D.TorsionMatrixCompatibility U y) (m : Y ∈ project2 U) : ad D.L ℝ Y *ᵥ y ∈ project2 U := by
  rw [ad_mul_vec_antisymm]; exact neg_mem (ad_mulVec_mem_of_generators h.2.2 Y m)
theorem exp_mem_orbit (h : D.TorsionMatrixCompatibility U y) (m : Y ∈ project2 U) : exp (ad D.L ℝ Y) *ᵥ y ∈ D.subspaceSlice U y :=
  ⟨exp_ad_mem_hermitianDomain Y h.1, exp_sub_mem (realSpan_isSub h.2.1 Y m) (ad_mulVec_mem_realSpan h m)⟩
theorem orbit_eq_exp_image : LeafIsExpOrbit := fun _ _ _ h _ => ⟨fun m => let ⟨Y, a, _, b⟩ := exists_exp_orbit_rep h.1 (realSpan_isSub h.2.1) (ad_mulVec_mem_of_generators h.2.2) m.1 m.2; ⟨Y, a, b⟩,
  fun ⟨_, a, b⟩ => b ▸ exp_mem_orbit h a⟩
theorem eq_on_realSpan_of_eq_rat {n n' : ℕ} {U : RationalSubspace n} {A B : Matrix (Fin n') (Fin n) ℝ} (h : ∀ x ∈ U, A *ᵥ countable_algebraicClosure_rat x = B *ᵥ countable_algebraicClosure_rat x) :
    ∀ x ∈ project2 U, A *ᵥ x = B *ᵥ x := (realSpan_le_iff (W := LinearMap.eqLocus A.mulVecLin B.mulVecLin)).2 h
theorem reduction_holds : LinearLeafMapIntoTarget := by
  intro D D' U α y y₁ ⟨h, h₁, r⟩ x m
  obtain ⟨Y, a, rfl⟩ := (orbit_eq_exp_image D U y h.1 x).1 m
  rw [intertwine_exp_sub (A' := ad D'.L ℝ (realMatrix α *ᵥ Y)) (y' := y₁) (realSpan_isSub h.1.2.1 Y a) (ad_mulVec_mem_realSpan h.1 a) (fun v c => ?_) ?_, add_sub_cancel]
  · exact exp_ad_mem_hermitianDomain _ h₁
  · rw [ad_mul_vec_antisymm, ad_mul_vec_antisymm (realMatrix α *ᵥ Y), mulVec_neg, mulVec_mulVec, mulVec_mulVec]
    refine congrArg _ (eq_on_realSpan_of_eq_rat (fun w d => ?_) Y a)
    rw [← mulVec_mulVec, ← mulVec_mulVec, realMatrix_mulVec_cast, (r w d).2]
  · rw [mulVec_mulVec, mulVec_mulVec]
    refine eq_on_realSpan_of_eq_rat (fun z c => ?_) v c
    rw [← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_antisymm, ad_mul_vec_antisymm (realMatrix α *ᵥ Y), mulVec_neg, mulVec_mulVec, mulVec_mulVec]
    refine congrArg _ (eq_on_realSpan_of_eq_rat (fun w d => ?_) Y a)
    rw [← mulVec_mulVec, ← mulVec_mulVec, ad_cast_mulVec_cast, realMatrix_mulVec_cast, realMatrix_mulVec_cast, realMatrix_mulVec_cast, ad_cast_mulVec_cast, (r z c).1 w d]

end PureShimura2.LinearGroup.DomainOrbitGeometry
