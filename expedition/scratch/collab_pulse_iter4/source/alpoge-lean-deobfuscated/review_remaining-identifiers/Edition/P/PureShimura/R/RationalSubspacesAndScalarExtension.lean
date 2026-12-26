/- Reading edition
Relates rational matrix actions on a rational subspace to their actions on its scalar
extension, giving fixed point, membership and adjoint closure transfers, then assembles an
inverse transport statement.
-/

import P.PureShimura.W.WeightPolynomialsAndNilpotentExponentials
import P.PureShimura.A.AlgebraicGroupStructuralInputs
import P.PureShimura.F.FrobeniusWeightHypothesisStatements
import P.PureShimura.A.ArithmeticActionsOnLieDomains

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.B
open Matrix Polynomial
open L (harm)
variable {n m : ℕ} {L : LieLattice2 n} {K : Type} [Field K] {U V W : RationalSubspace n} {A B π : SquareMatrix n ℚ} {x y : Vec2 n K}

theorem intertwine_aeval2 {A : SquareMatrix n K} {B : SquareMatrix m K} {W : Matrix (Fin m) (Fin n) K} (h : W * A = B * W) (P : K[X]) :
    W * aeval A P = aeval B P * W := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_smul, Matrix.smul_mul, intertwine_pow2 h]
theorem proj (hk : (killingMatrix2 L ℚ).det ≠ 0) (nd : ∀ w ∈ U, (∀ a ∈ U, w ⬝ᵥ killingMatrix2 L ℚ *ᵥ a = 0) → w = 0) :
    ∃ π : SquareMatrix n ℚ, (∀ x, π *ᵥ x ∈ U) ∧ (∀ a ∈ U, π *ᵥ a = a) ∧ πᵀ * killingMatrix2 L ℚ = killingMatrix2 L ℚ * π := by
  choose u hu using fun i => (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (toBilin' (killingMatrix2 L ℚ)).domRestrict₁₂ U U)
    Subspace.dual_finrank_eq.symm).1 ((injective_iff_map_eq_zero _).2 fun w e => Subtype.ext (nd _ w.2 fun a m =>
      (toBilin'_apply' _ _ _).symm.trans (LinearMap.congr_fun e ⟨a, m⟩))) (toBilin' (killingMatrix2 L ℚ) (Pi.single i 1) ∘ₗ U.subtype)
  obtain ⟨π, p1, p2⟩ : ∃ π : SquareMatrix n ℚ, (∀ x, π *ᵥ x ∈ U) ∧ ∀ a ∈ U, πᵀ *ᵥ killingMatrix2 L ℚ *ᵥ a = killingMatrix2 L ℚ *ᵥ a :=
    ⟨(of fun i => (u i).1)ᵀ, fun x => by
      rw [mulVec_transpose, vecMul_eq_sum]; exact sum_mem fun i _ => U.smul_mem _ (u i).2, fun a m => funext fun i =>
      (toBilin'_apply' (killingMatrix2 L ℚ) (u i).1 a).symm.trans ((LinearMap.congr_fun (hu i) ⟨a, m⟩).trans
        ((toBilin'_apply' (killingMatrix2 L ℚ) (Pi.single i 1) a).trans (single_one_dotProduct _ _)))⟩
  have hKillingSymm : (killingMatrix2 L ℚ)ᵀ = killingMatrix2 L ℚ := PureShimura2.L.matrix_ext_of_dot_mul_vec fun a b => by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, PureShimura2.L.killing_eq_trace_ad_mul, PureShimura2.L.killing_eq_trace_ad_mul, trace_mul_comm]
  have e : πᵀ * killingMatrix2 L ℚ * π = killingMatrix2 L ℚ * π := ext_iff_mulVec.2 fun x => by simp only [← mulVec_mulVec, p2 _ (p1 x)]
  have e' := congrArg transpose e
  rw [transpose_mul, transpose_mul, transpose_mul, hKillingSymm, transpose_transpose, ← mul_assoc, e] at e'
  exact ⟨π, p1, fun a m => mulVec_injective_of_det_ne_zero hk (by rw [mulVec_mulVec, e', ← mulVec_mulVec, p2 a m]), e'.symm⟩
variable [CharZero K]
theorem aeval_map_eq_zero {P : ℚ[X]} (h : aeval A P = 0) : aeval (A.map (Rat.cast : ℚ → K)) (P.map (algebraMap ℚ K)) = 0 := by
  rw [aeval_map_algebraMap, show A.map Rat.cast = (Algebra.ofId ℚ K).mapMatrix A from
    Matrix.ext fun _ _ => (eq_ratCast (algebraMap ℚ K) _).symm, aeval_algHom_apply, h, map_zero]
theorem map_mulVec_cast2 (A : SquareMatrix n ℚ) (x : Vec2 n ℚ) : A.map Rat.cast *ᵥ ratVecCast K x = ratVecCast K (A *ᵥ x) :=
  funext fun i => ((Rat.castHom K).map_mulVec A x i).symm
theorem comp_mulVec_map2 (φ : K →ₗ[ℚ] ℚ) (A : SquareMatrix n ℚ) (x : Vec2 n K) : φ ∘ (A.map Rat.cast *ᵥ x) = A *ᵥ (φ ∘ x) := by
  funext i
  show φ (∑ j, (A i j : K) * x j) = ∑ j, A i j * φ (x j)
  rw [_root_.map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [← Rat.smul_def, φ.map_smul, smul_eq_mul]
theorem mulVec_mem_of_mem_span {S : Submodule K (Vec2 n K)} {g : SquareMatrix n K} (h : ∀ a ∈ U, g *ᵥ ratVecCast K a ∈ S) (m : x ∈ baseChangeSpan K U) : g *ᵥ x ∈ S :=
  (Submodule.span_le (p := S.comap g.mulVecLin)).2 (by rintro _ ⟨a, m, rfl⟩; exact h a m) m
theorem fixes_cone_of_fixes_rational (h : ∀ a ∈ U, A *ᵥ a = a) (m : x ∈ baseChangeSpan K U) : A.map Rat.cast *ᵥ x = x := by
  have := mulVec_mem_of_mem_span (S := ⊥) (g := A.map Rat.cast - 1) (fun a m => by
    rw [sub_mulVec, map_mulVec_cast2, h a m, one_mulVec, sub_self]; exact zero_mem _) m
  rwa [Submodule.mem_bot, sub_mulVec, one_mulVec, sub_eq_zero] at this
theorem mem_cone_of_fixed (h : ∀ a, A *ᵥ a = a → a ∈ U) (e : A.map Rat.cast *ᵥ x = x) : x ∈ baseChangeSpan K U :=
  PureShimura2.L.mem_span_iff_functionals.2 fun φ => h _ (by rw [← comp_mulVec_map2, e])
theorem ad_mulVec_mem_of_rational {S : Submodule K (Vec2 n K)} (h : ∀ a ∈ U, ∀ b ∈ U, ratVecCast K (ad L ℚ a *ᵥ b) ∈ S) (m : x ∈ baseChangeSpan K U) (m' : y ∈ baseChangeSpan K U) :
    ad L K x *ᵥ y ∈ S := mulVec_mem_of_mem_span (fun a u => by
  rw [PureShimura2.L.ad_mul_vec_antisymm]
  exact neg_mem (mulVec_mem_of_mem_span (fun b v => by
    rw [show ad L K (ratVecCast K a) = _ from (ad_map_ringHom (Rat.castHom K) a).symm]; exact (map_mulVec_cast2 (K := K) _ b).symm ▸ h a u b v) m)) m'

theorem inverseTransport_of_fixing (boundInput : hasTranslationInvariantSize.FixingEndomorphismProperties) : InverseTransportPreservesSpan := fun D U y 𝔱 x ρ hU ⟨a₀, u1, hA0Bound⟩ mt it hInvariant F _ _ a g ha e hg z hz => by
  have hk := PureShimura2.L.killing_det_ne_zero (R := ℚ) D.mem
  obtain ⟨π, p1, p2, hProjCond⟩ := proj hk fun w => PrimeFiltrationFamily.trace_form_nondegenerate (PrimeFiltrationFamily.compatible_of_admissible hU)
  have hFixedMem : ∀ a, π *ᵥ a = a → a ∈ U := fun a e => e ▸ p1 a
  have sep := (boundInput D x mt.1.1 ρ it.1.1 it.2.1 (LinearMap.mem_eqLocus.1 ((PureShimura2.L.realSpan_le_iff (W := LinearMap.eqLocus (realMatrix ρ).mulVecLin .id)).2
    (fun a m => (PureShimura2.L.realMatrix_mulVec_cast ρ a).trans (congrArg countable_algebraicClosure_rat (it.2.2 a m))) mt.1.2.2))).2.1
  have i := mul_nonsing_inv a ((isUnit_iff_isUnit_det a).1 ha.1)
  obtain ⟨K, _, _, _, ⟨ι⟩⟩ : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K), Nonempty (F →+* K) :=
    ⟨AlgebraicClosure F, inferInstance, inferInstance, inferInstance, ⟨algebraMap _ _⟩⟩
  have c1 : ∀ A : SquareMatrix D.n ℚ, ι.mapMatrix (A.map Rat.cast) = A.map Rat.cast := fun A => Matrix.ext fun _ _ => map_ratCast ι _
  have c2 : ∀ (A : SquareMatrix D.n F) v, ι ∘ (A *ᵥ v) = ι.mapMatrix A *ᵥ (ι ∘ v) := fun A v => funext (ι.map_mulVec A v)
  have hCastComm : ∀ v : Vec2 D.n ℚ, ι ∘ ratVecCast F v = ratVecCast K v := fun v => funext fun _ => map_ratCast ι _
  refine mem_cone_of_fixed hFixedMem (ι.injective.comp_left (show ι ∘ _ = ι ∘ _ from ?_))
  replace hg : ∀ z ∈ U, ι.mapMatrix g *ᵥ ratVecCast K z ∈ baseChangeSpan K U := fun z m => mem_cone_of_fixed hFixedMem (by
    rw [← hCastComm, ← c2, ← c1, ← c2, fixes_cone_of_fixes_rational p2 (hg z m)])
  replace e := congrArg ι.mapMatrix e
  replace i := congrArg ι.mapMatrix i
  replace ha : Lie.isAutomorphismMatrix D.L (ι.mapMatrix a) := isAutomorphism_map ι ha
  rw [map_mul, map_mul, c1] at e
  rw [map_mul, map_one] at i
  rw [c2, c2, c1, hCastComm]
  generalize ι.mapMatrix a = a, ι.mapMatrix a⁻¹ = b, ι.mapMatrix g = g at hg e i ha
  have hMulVecInj := mulVec_injective_of_isUnit ha.1
  have hProjMem : ∀ v : Vec2 D.n K, π.map Rat.cast *ᵥ v ∈ baseChangeSpan K U := fun v => PureShimura2.L.mem_span_iff_functionals.2 fun φ => by rw [comp_mulVec_map2]; exact p1 _
  have hProjAbsorb : ∀ A : SquareMatrix D.n K, (∀ v ∈ baseChangeSpan K U, A *ᵥ v ∈ baseChangeSpan K U) → π.map Rat.cast * (A * π.map Rat.cast) = A * π.map Rat.cast :=
    fun A h => ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, ← mulVec_mulVec, fixes_cone_of_fixes_rational p2 (h _ (hProjMem v))]
  have f1 : ∀ m : ℕ, 0 < m → ∀ v, g ^ m *ᵥ v = v → a *ᵥ v ∈ baseChangeSpan K 𝔱 := fun m o v c => mem_cone_of_fixed (hInvariant m o) (by
    rw [show (ρ ^ m).map Rat.cast = ρ.map Rat.cast ^ m from map_pow (Rat.castHom K).mapMatrix ρ m, mulVec_mulVec, ← intertwine_pow2 e.symm,
      ← mulVec_mulVec, c])
  have f2 : ∀ v, a *ᵥ v ∈ baseChangeSpan K 𝔱 → g *ᵥ v = v := fun v c => hMulVecInj (by rw [mulVec_mulVec, ← e, ← mulVec_mulVec, fixes_cone_of_fixes_rational it.2.2 c])
  have k : (Rat.castHom K).mapMatrix (killingMatrix2 D.L ℚ) = killingMatrix2 D.L K := Matrix.ext fun _ _ => Rat.cast_intCast _
  have r := isAutomorphism_map (Rat.castHom K) (⟨(isUnit_iff_isUnit_det ρ).2 it.2.1.isUnit, it.1.1⟩ : Lie.isAutomorphismMatrix D.L ρ)
  refine mulVec_eq_self_of_lieAut_fixed (g := g) hk (by simpa only [one_mul] using hProjAbsorb 1 fun v m => by rwa [one_mulVec]) ?_ (fun u => hProjAbsorb _ fun v => ad_mulVec_mem_of_rational
    (fun a m b m' => Submodule.subset_span ⟨_, hU.2.1 a m b m', rfl⟩) (hProjMem u)) ((map_mulVec_cast2 π a₀).trans (congrArg _ (p2 _ u1)))
    (fun b c => fixes_cone_of_fixes_rational p2 (PureShimura2.L.mem_span_iff_functionals.2 fun φ => hA0Bound _ ?_)) ?_ ?_ (hProjAbsorb g fun _ => mulVec_mem_of_mem_span hg) (fun m o v c => f2 v (f1 m o v c))
    (fun v w c c' => hMulVecInj ?_) (f2 _ ?_)
  · have := congrArg (Rat.castHom K).mapMatrix hProjCond
    rwa [map_mul, map_mul, k] at this
  · rw [← comp_mulVec_map2, show (ad D.L ℚ a₀).map Rat.cast = ad D.L K (ratVecCast K a₀) from ad_map_ringHom (Rat.castHom K) a₀, c]
    exact funext fun _ => φ.map_zero
  · rw [← one_mul g, ← mul_eq_one_comm.1 i, mul_assoc, ← e]
    exact ⟨(IsUnit.of_mul_eq_one_right _ i).mul (r.1.mul ha.1), harm.mul (harm.inv2 ha.2 i) (harm.mul r.2 ha.2)⟩
  · refine (Module.End.isSemisimple_of_squarefree_aeval_eq_zero (f := toLinAlgEquiv' g) (sep.map (f := algebraMap ℚ K)).squarefree
      ?_).iSup_eigenspace_eq_top
    rw [aeval_algHom_apply, ha.1.mul_left_cancel ((intertwine_aeval2 e.symm _).trans (by
      rw [aeval_map_eq_zero (minpoly.aeval ℚ ρ), zero_mul, mul_zero]) : _ = a * 0), map_zero]
  · rw [harm.monoElt ha.2, mulVec_zero]
    exact ad_mulVec_mem_of_rational (S := ⊥) (fun a m b m' => by rw [(mt.2 b).1 m' a m]; exact funext fun _ => Rat.cast_zero)
      (f1 1 one_pos v (by rwa [pow_one])) (f1 1 one_pos w (by rwa [pow_one]))
  · rw [mulVec_mulVec, i, one_mulVec]
    exact Submodule.subset_span ⟨z, hz, rfl⟩

end PureShimura2.LatticeModel.B
