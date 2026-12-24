/- Reading edition
Shows that complex embeddings of ℚ_ℓ commute with adjoint actions, and builds integral
idempotent projectors onto adjoint kernels with norm estimates for elements fixing that
kernel.
-/

import P.PureShimura.P.PadicExponentialAndSmallAutomorphisms
import P.PureShimura.S.SpectralCalculusLieAutomorphisms
import P.PureShimura.I.IntegralEigenprojectorsAndPadicBounds
import P.PureShimura.S.SemisimpleChevalleyGenerators

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.EffectiveLieBound.IsCheapDecodable
open Matrix PureShimura2.L PureShimura2.E.TorsionApproximation Finset IsUltrametricDist
open GeometricPointStabilizers (EntriesBounded2 centralizerSet lieNormalizer hHeightAux4)
open PadicLevelBounds (Place2 RationalPeriodMap logT)
open A (hNBoundReal norm_mulVec_le2 norm_mulVec_le_of_norm_le_one norm_ad_le norm_sub_le_of_le_of_le norm_add_le_of_le4 mem_normalizer_iff4 exists_quasi_inverse_of_ad ad_annihilates_of_mem_adjoin projection_mulVec_of_mem mulVec_mem_of_integralGrading)
variable {n l : ℕ} [Fact l.Prime] {L : LieLattice2 n} {a x : Vec2 n ℚ_[l]} {g N N' : SquareMatrix n ℚ_[l]} {r : ℝ} {J : Vec2 n ℝ}

theorem comp_mulVec2 {κ : ℚ_[l] →+* ℂ} (A : SquareMatrix n ℚ_[l]) (x : Vec2 n ℚ_[l]) : κ ∘ (A *ᵥ x) = A.map κ *ᵥ (κ ∘ x) := funext fun i => κ.map_mulVec A x i
theorem comp_ad_mulVec2 {κ : ℚ_[l] →+* ℂ} (x y : Vec2 n ℚ_[l]) : κ ∘ (ad L ℚ_[l] x *ᵥ y) = ad L ℂ (κ ∘ x) *ᵥ (κ ∘ y) :=
  (comp_mulVec2 _ _).trans (congrArg (· *ᵥ _) (ad_map_ringHom κ x))
theorem quarterMin (κ : ℚ_[l] →+* ℂ) (P : centralizerSet n ℂ) (h : ∀ x : Vec2 n ℚ_[l], κ ∘ x ∈ P) (y : Vec2 n ℂ) : y ∈ P := by
  rw [pi_eq_sum_univ' y]
  refine sum_mem fun i _ => P.smul_mem _ (Set.mem_of_eq_of_mem (funext fun j => ?_) (h (Pi.single i 1)))
  simp [Pi.single_apply, apply_ite κ]
theorem exists_eigenvalue_of_mem_adjoin {A B : SquareMatrix n ℂ} (h : B ∈ Algebra.adjoin ℂ {A}) (μ : ℂ) : ∃ β : ℂ, ∀ x, A *ᵥ x = μ • x → B *ᵥ x = β • x := by
  induction h using Algebra.adjoin_induction with
  | mem B m => exact ⟨μ, m ▸ fun _ => id⟩
  | algebraMap c => exact ⟨c, fun x _ => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]⟩
  | add B C _ _ u v => exact u.elim fun β u => v.elim fun γ v => ⟨β + γ, fun x e => by rw [add_mulVec, u x e, v x e, add_smul]⟩
  | mul B C _ _ u v => exact u.elim fun β u => v.elim fun γ v => ⟨γ * β, fun x e => by rw [← mulVec_mulVec, v x e, mulVec_smul, u x e, mul_smul]⟩
theorem exists_kernel_projector_of_split (t : truncWittVars L a) : ∃ E Q : SquareMatrix n ℚ_[l], ‖E‖ ≤ 1 ∧ ad L ℚ_[l] a * E = 0 ∧ E * ad L ℚ_[l] a = 0 ∧ E + ad L ℚ_[l] a * Q = 1 ∧
    E + Q * ad L ℚ_[l] a = 1 := by
  obtain ⟨Q, hBoundedDefinable, hExistsScalars, hCentral⟩ := exists_quasi_inverse_of_ad t
  have c : ad L ℚ_[l] a * Q = Q * ad L ℚ_[l] a := hCentral (Subalgebra.centralizer _ {ad L ℚ_[l] a}) (by rintro _ rfl; rfl) _ rfl
  exact ⟨_, Q, norm_sub_le_of_le_of_le (A.unitBallSubring n l).one_mem ((norm_mul_le_of_norm_le_one ((norm_ad_le a).trans t.1) Q).trans hBoundedDefinable), hExistsScalars, by rw [← hExistsScalars, sub_mul, mul_sub, mul_assoc, ← c]; simp,
    sub_add_cancel _ _, by rw [← c, sub_add_cancel]⟩
theorem ratIndicator (hIndexJ : J ∈ periodPoints2 L) (κ : ℚ_[l] →+* ℂ) (t : truncWittVars L a) (h : harm L g) (fx : ∀ x ∈ tensor2 L a, g *ᵥ x = x) (μ : ℂ) :
    ∃ c : ℂ, ∀ x, ad L ℂ (κ ∘ a) *ᵥ x = μ • x → g.map κ *ᵥ x = c • x := by
  obtain ⟨E, Q, -, e1, e2, -, hEProp⟩ := exists_kernel_projector_of_split t
  have hA : ad L ℂ (κ ∘ a) = κ.mapMatrix (ad L ℚ_[l] a) := (ad_map_ringHom κ a).symm
  have hKernelFixed : ∀ y, ad L ℂ (κ ∘ a) *ᵥ y = 0 → E.map κ *ᵥ y = y := fun y e => by
    have := congrArg (κ.mapMatrix · *ᵥ y) hEProp
    simp only [map_add, map_mul, map_one, add_mulVec, ← mulVec_mulVec, ← hA, e, mulVec_zero, add_zero, one_mulVec] at this
    exact this
  have k : ∀ y, ad L ℂ (κ ∘ a) *ᵥ y = 0 → g.map κ *ᵥ y = y ∧ ad L ℂ y ∈ Algebra.adjoin ℂ {ad L ℂ (κ ∘ a)} := fun y e => hKernelFixed y e ▸
    quarterMin κ ((LinearMap.eqLocus (g.map κ).mulVecLin .id ⊓ (Algebra.adjoin ℂ {ad L ℂ (κ ∘ a)}).toSubmodule.comap (adLinear L ℂ)).comap
      (E.map κ).mulVecLin) (fun x => by
        have m : E *ᵥ x ∈ tensor2 L a := A.mem_tensor_iff2.2 (by rw [mulVec_mulVec, e1, zero_mulVec])
        rw [Submodule.mem_comap, mulVecLin_apply, ← comp_mulVec2]
        refine ⟨(comp_mulVec2 _ _).symm.trans (congrArg (κ ∘ ·) (fx _ m)), show ad L ℂ (fun i => κ ((E *ᵥ x) i)) ∈ Algebra.adjoin ℂ _ from ad_map_ringHom (L := L) κ (E *ᵥ x) ▸ ?_⟩
        refine Algebra.adjoin_induction (p := fun B _ => κ.mapMatrix B ∈ Algebra.adjoin ℂ {ad L ℂ (κ ∘ a)}) (fun B e => Algebra.subset_adjoin ?_)
          (fun c => ?_) (fun _ _ _ _ u v => by rw [map_add]; exact add_mem u v) (fun _ _ _ _ u v => by rw [map_mul]; exact mul_mem u v)
          (t.2.1 _ m)
        · exact (congrArg _ e).trans hA.symm
        · refine Set.mem_of_eq_of_mem (Matrix.ext fun i j => ?_) (Subalgebra.algebraMap_mem _ (κ c))
          simp [algebraMap_matrix_apply, apply_ite κ]) y
  rcases eq_or_ne μ 0 with rfl | m
  · exact ⟨1, fun x e => (k x (e.trans (zero_smul _ _))).1.trans (one_smul _ _).symm⟩
  by_cases z : ∃ x, x ≠ 0 ∧ ad L ℂ (κ ∘ a) *ᵥ x = μ • x
  swap
  · exact ⟨0, fun x e => by rw [not_not.1 fun n => z ⟨x, n, e⟩, mulVec_zero, smul_zero]⟩
  obtain ⟨x, x0, e⟩ := z
  have ln : ∀ y, ad L ℂ (κ ∘ a) *ᵥ y = μ • y → ∃ c : ℂ, c • x = y := fun y q => by
    letI := LT.hModLoc L ℂ
    letI := LT.la L ℂ
    haveI := LT.isKilling_of_period L ℂ hIndexJ
    refine joinedRays (a := κ ∘ a) (fun b u => (hKernelFixed _ u).symm.trans ((mulVec_mulVec _ _ _).trans ?_)) (fun b u => exists_eigenvalue_of_mem_adjoin (k b u).2) m x0 e q
    rw [hA, ← RingHom.mapMatrix_apply, ← map_mul, e2, map_zero, zero_mulVec]
  obtain ⟨c, hc⟩ := ln (g.map κ *ᵥ x) (by rw [← mulVec_smul, ← e, harm.monoElt (g := g.map κ) (isAut_map_ringHom κ h), (k _ (ad_mulVec_self _)).1])
  refine ⟨c, fun y q => ?_⟩
  obtain ⟨d, rfl⟩ := ln y q
  rw [mulVec_smul, ← hc, smul_comm]
open Classical in
theorem proj (projectiveNumerator : PadicLevelBounds.BoundedSplitPrimeForPairs) (hIndexJ : J ∈ periodPoints2 L) (t : truncWittVars L a) (h : hHeightAux4 L g) (fx : ∀ x ∈ tensor2 L a, g *ᵥ x = x) (hrZeroCond : 0 < r) (r1 : r ≤ 1) :
    ∃ P : SquareMatrix n ℚ_[l], ‖P‖ ≤ 1 ∧ P * P = P ∧ Pᵀ * killingMatrix2 L ℚ_[l] = killingMatrix2 L ℚ_[l] * P ∧
      (∀ x y, P *ᵥ x = x → P *ᵥ y = y → P *ᵥ ad L ℚ_[l] x *ᵥ y = ad L ℚ_[l] x *ᵥ y) ∧ (∀ M, Commute (ad L ℚ_[l] a) M → Commute P M) ∧
      ‖(g - 1) * P‖ ≤ r ∧ ∀ x, ‖x - P *ᵥ x‖ ≤ r⁻¹ * ‖g *ᵥ x - x‖ := by
  obtain ⟨⟨v⟩, it, -⟩ := projectiveNumerator l
  choose χ hχ using ratIndicator hIndexJ v.κ t h.1.2 fx
  obtain ⟨f, f1, f2, hFProp⟩ := t.2.2
  have hA : ad L ℂ (v.κ ∘ a) = v.κ.mapMatrix (ad L ℚ_[l] a) := (ad_map_ringHom v.κ a).symm
  have nm : ∀ (M : SquareMatrix n ℚ_[l]) s, 0 ≤ s → (RationalPeriodMap v.toVal s (v.κ.mapMatrix M) ↔ ‖M‖ ≤ s) := fun M s p =>
    (forall₂_congr fun i j => by rw [← v.nm]; rfl).trans (matrix_norm_le_iff p).symm
  obtain ⟨O, hO⟩ : ∃ O : Subring ℂ, ∀ z, z ∈ O ↔ v.ν z ≤ 1 := ⟨{
    carrier := {z | v.ν z ≤ 1}, mul_mem' := fun p q => (v.ν.map_mul _ _).trans_le (mul_le_one₀ p (v.ν.nonneg _) q), one_mem' := v.ν.map_one.le
    add_mem' := fun p q => (v.add7 _ _).trans (max_le p q), zero_mem' := v.ν.map_zero.trans_le zero_le_one
    neg_mem' := fun p => (v.ν.map_neg _).trans_le p }, fun _ => Iff.rfl⟩
  obtain ⟨S, p, p1, p2⟩ := exists_integral_spectral_decomposition O (A := ad L ℂ (v.κ ∘ a)) (fun i j => (hO _).2 (hA ▸ (nm _ _ zero_le_one).2 ((norm_ad_le a).trans t.1) i j))
    (f1.map (algebraMap ℤ ℂ)) (by
      rw [Polynomial.aeval_map_algebraMap, hA]
      exact (Polynomial.aeval_algHom_apply v.κ.mapMatrix.toIntAlgHom _ f).trans ((congrArg _ f2).trans (map_zero _))) fun μ z => by
      rw [Polynomial.eval_map_algebraMap] at z
      obtain ⟨u, w⟩ := unit' v.add7 (it v.toVal) (by rw [← map_natCast v.κ, v.nm]; exact PureShimura2.E.TorsionApproximation.trace_duality_and_real_span) f1 hFProp z
      rw [Polynomial.derivative_map, Polynomial.eval_map_algebraMap, hO, hO, map_inv₀]
      exact ⟨u, v.ν.pos_iff.1 (one_pos.trans_le w), inv_le_one_of_one_le₀ w⟩
  have hEigen : ∀ μ ∈ S, ∀ x, ad L ℂ (v.κ ∘ a) *ᵥ p μ *ᵥ x = μ • p μ *ᵥ x := fun μ m x => by rw [mulVec_mulVec, (p2 μ m).2, smul_mulVec]
  have ex : ∀ P : centralizerSet n ℂ, (∀ (μ : ℂ) x, ad L ℂ (v.κ ∘ a) *ᵥ x = μ • x → x ∈ P) → ∀ x, x ∈ P := fun P e x => by
    rw [← one_mulVec x, ← p1, sum_mulVec]
    exact sum_mem fun μ m => e μ _ (hEigen μ m x)
  have em : ∀ B B' : SquareMatrix n ℂ, (∀ (μ : ℂ) x, ad L ℂ (v.κ ∘ a) *ᵥ x = μ • x → B *ᵥ x = B' *ᵥ x) → B = B' := fun B B' e =>
    ext_of_mulVec_single fun i => ex (LinearMap.eqLocus B.mulVecLin B'.mulVecLin) e _
  have hG : harm L (v.κ.mapMatrix g) := isAut_map_ringHom v.κ h.1.2
  obtain ⟨F, hF⟩ : ∃ F : (ℂ → ℂ) → SquareMatrix n ℂ, ∀ φ (c : ℂ) x, g.map v.κ *ᵥ x = c • x → F φ *ᵥ x = φ c • x :=
    ⟨fun φ => LinearMap.toMatrix' (AuxiliaryBounds.Φ (g.map v.κ).mulVecLin φ), fun φ c x e => (LinearMap.toMatrix'_mulVec _ x).trans (AuxiliaryBounds.phi_apply_of_eigenvector φ e)⟩
  have lm : ∀ φ s, 0 ≤ s → (∀ c, v.ν (φ c) ≤ s) → RationalPeriodMap v.toVal s (F φ) := fun φ s s0 e i j => by
    rw [← mul_one (F φ), ← p1, mul_sum, Matrix.sum_apply]
    refine PadicLevelBounds.nu_sum_le _ s0 fun μ m => ?_
    rw [show F φ * p μ = φ (χ μ) • p μ from ext_of_mulVec_single fun i => by rw [← mulVec_mulVec, hF φ _ _ (hχ μ _ (hEigen μ m _)), smul_mulVec]]
    exact (map_mul _ _ _).trans_le ((mul_le_of_le_one_right (v.ν.nonneg _) ((hO _).1 ((p2 μ m).1 i j))).trans (e _))
  obtain ⟨ι, hι⟩ : ∃ ι : ℂ → ℂ, ∀ c, ι c = if v.ν (c - 1) < r then 1 else 0 := ⟨_, fun _ => rfl⟩
  have hP := fun μ x e => (hF ι _ x (hχ μ x e)).trans (congrArg (· • x) (hι _))
  choose P hMapEq55 using fun i j => v.fix (F ι i j) fun σ d => congrFun₂ (em ((F ι).map σ) (F ι) fun μ x e => by
    have k : ∀ (M : SquareMatrix n ℂ) y, M.map σ *ᵥ σ ∘ y = σ ∘ (M *ᵥ y) := fun M y => funext fun i => (σ.toRingHom.map_mulVec M y i).symm
    obtain ⟨y, rfl⟩ : ∃ y, σ ∘ y = x := ⟨σ.symm ∘ x, funext fun _ => σ.apply_symm_apply _⟩
    obtain ⟨c, hc⟩ := σ.surjective (χ μ)
    have := k (g.map v.κ) y
    rw [show (g.map v.κ).map σ = g.map v.κ from Matrix.ext fun i j => d _, hχ μ _ e, ← hc] at this
    rw [hP μ _ e, k, hF ι c y (funext fun i => σ.injective ((congrFun this i).symm.trans (map_mul σ _ _).symm)), hι, ← hc, ← v.iso σ d,
      map_sub, map_one]
    split_ifs <;> simp) i j
  replace hMapEq55 : v.κ.mapMatrix (of P) = F ι := Matrix.ext hMapEq55
  have inj : Function.Injective (v.κ.mapMatrix : SquareMatrix n ℚ_[l] → _) := Matrix.map_injective v.κ.injective
  have hConj : ∀ x, v.κ ∘ (of P *ᵥ x) = F ι *ᵥ v.κ ∘ x := fun x => hMapEq55 ▸ comp_mulVec2 _ x
  refine ⟨of P, (nm _ _ zero_le_one).1 (hMapEq55 ▸ lm ι 1 zero_le_one fun c => by rw [hι]; split_ifs <;> simp), inj ?_, inj ?_,
    fun x y u w => v.κ.injective.comp_left ?_, fun M c => inj ?_, (nm _ _ hrZeroCond.le).1 ?_, fun x => ?_⟩
  · rw [map_mul, hMapEq55]
    refine em _ _ fun μ x e => ?_
    rw [← mulVec_mulVec, hP μ x e, mulVec_smul, hP μ x e]
    split_ifs <;> simp
  · have hInvClose : ∀ c c', c * c' = 1 → v.ν (c - 1) < r → v.ν (c' - 1) < r := fun c c' e u => by
      have w := v.add7 c (1 - c)
      rw [add_sub_cancel, map_one, v.ν.map_sub, le_max_iff] at w
      replace w := w.resolve_right (u.trans_le r1).not_ge
      rw [← e, ← mul_one_sub, map_mul, v.ν.map_sub] at u
      exact (le_mul_of_one_le_left (v.ν.nonneg _) w).trans_lt u
    rw [map_mul, map_mul, killingMatrix_mapMatrix, show v.κ.mapMatrix (of P)ᵀ = (v.κ.mapMatrix (of P))ᵀ from rfl, hMapEq55]
    refine em _ _ fun μ y q => dotProduct_eq _ _ (ex (LinearMap.eqLocus (dotProductBilin ℂ ℂ _) (dotProductBilin ℂ ℂ _)) fun ν x e => ?_)
    have k := congrArg (x ⬝ᵥ · *ᵥ y) (hG.killingMatrix2 (g' := v.κ.mapMatrix g⁻¹) (by rw [← map_mul, mul_nonsing_inv g ((isUnit_iff_isUnit_det g).1 h.1.1), map_one]))
    simp only [← mulVec_mulVec, dotProduct_mulVec x (_)ᵀ, vecMul_transpose, RingHom.mapMatrix_apply, hχ μ y q, hχ ν x e, mulVec_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc, mul_left_eq_self₀] at k
    change _ ⬝ᵥ x = _ ⬝ᵥ x
    rw [dotProduct_comm, dotProduct_comm _ x, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x (_)ᵀ, vecMul_transpose, hP μ y q, hP ν x e,
      mulVec_smul, smul_dotProduct, dotProduct_smul]
    rcases k with k | k
    · rw [if_congr ⟨hInvClose _ _ k, hInvClose _ _ ((mul_comm _ _).trans k)⟩ rfl rfl]
    · rw [k, smul_zero, smul_zero]
  · change v.κ ∘ _ = v.κ ∘ _
    rw [hConj, comp_ad_mulVec2, ← u, ← w, hConj, hConj, mulVec_mulVec _ (ad _ _ _), mulVec_mulVec]
    refine congrArg (· *ᵥ _) (ex (LinearMap.eqLocus (LinearMap.mulLeft ℂ (F ι) ∘ₗ LinearMap.mulRight ℂ (F ι) ∘ₗ adLinear L ℂ ∘ₗ (F ι).mulVecLin)
      (LinearMap.mulRight ℂ (F ι) ∘ₗ adLinear L ℂ ∘ₗ (F ι).mulVecLin)) (fun μ x e => em _ _ fun ν y q => ?_) _)
    change (F ι * (ad L ℂ (F ι *ᵥ x) * F ι)) *ᵥ y = (ad L ℂ (F ι *ᵥ x) * F ι) *ᵥ y
    rw [← mulVec_mulVec, ← mulVec_mulVec, hP μ x e, hP ν y q]
    split_ifs with c c'
    · rw [one_smul, one_smul, hF ι (χ μ * χ ν) _ ((hG.monoElt x y).trans (by
        rw [RingHom.mapMatrix_apply, hχ μ x e, hχ ν y q, ad_smul, smul_mulVec, mulVec_smul, smul_smul])), hι, if_pos, one_smul]
      rw [show χ μ * χ ν - 1 = (χ μ - 1) * (χ ν - 1) + (χ μ - 1 + (χ ν - 1)) by ring]
      exact (v.add7 _ _).trans_lt (max_lt ((map_mul _ _ _).trans_lt ((mul_le_of_le_one_right (v.ν.nonneg _) (c'.le.trans r1)).trans_lt c))
        ((v.add7 _ _).trans_lt (max_lt c c')))
    all_goals simp [ad_zero]
  · rw [map_mul, map_mul, hMapEq55]
    refine em _ _ fun μ x e => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, hP μ x e, mulVec_smul, hP μ]
    rw [mulVec_mulVec, hA, ← map_mul, c.eq, map_mul, ← mulVec_mulVec, ← hA, e, mulVec_smul]
  · rw [map_mul, map_sub, map_one, hMapEq55, em ((_ - 1) * F ι) (F fun c => ι c * (c - 1)) fun μ x e => by
      rw [← mulVec_mulVec, hF _ _ x (hχ μ x e), hF _ _ x (hχ μ x e), mulVec_smul, sub_mulVec, one_mulVec, RingHom.mapMatrix_apply, hχ μ x e,
        mul_smul, sub_smul, one_smul]]
    refine lm _ _ hrZeroCond.le fun c => ?_
    rw [hι]
    split_ifs with u <;> simp [hrZeroCond.le, le_of_lt, u]
  · have k := (lm (fun c => (1 - ι c) / (c - 1)) r⁻¹ (by positivity) fun c => by
      rw [hι]
      split_ifs with u
      · simp [hrZeroCond.le]
      · simpa using inv_anti₀ hrZeroCond (not_lt.1 u)).mul_vec_eq_of_cm_fixed_torsion (x := v.κ ∘ ((g - 1) *ᵥ x)) (fun i => (v.nm _).trans_le (norm_le_pi_norm _ i))
      (by positivity) (norm_nonneg _)
    rw [comp_mulVec2, mulVec_mulVec, em (F _ * _) ((1 - of P).map v.κ) fun μ x e => ?_, ← comp_mulVec2, sub_mulVec, sub_mulVec, one_mulVec] at k
    · exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (v.nm _).symm.trans_le (k i)
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_sub, map_sub, map_one, hMapEq55, ← mulVec_mulVec, sub_mulVec, sub_mulVec, one_mulVec,
      RingHom.mapMatrix_apply, hχ μ x e, mulVec_sub, mulVec_smul, hF _ _ x (hχ μ x e), hP μ x e, smul_smul, ← sub_smul, ← sub_one_mul, hι]
    split_ifs with u
    · simp
    · rw [mul_div_cancel₀ _ fun z => u (by rwa [z, map_zero])]; simp
end PureShimura2.EffectiveLieBound.IsCheapDecodable
