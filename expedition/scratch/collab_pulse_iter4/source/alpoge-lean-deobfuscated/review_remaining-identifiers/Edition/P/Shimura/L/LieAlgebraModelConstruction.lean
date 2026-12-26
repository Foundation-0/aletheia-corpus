/- Reading edition
Constructs, for each rational parabolic Lie algebra, an injective adjoint-compatible
coordinate representation with integral lattice. It also uses idempotent trace facts to
produce a model with prescribed central element and unipotent piece.
-/

import P.Shimura.M.MixedPeriodDomainsAndIndexedForms
import P.MixedShimura.M.MixedSiegelJacobiWeaklySpecialFramework
import P.PureShimura.G.GaloisCorrespondenceAxiomsAndReductions
import P.PureShimura.S.StructureConstantAdjointAlgebra

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.FinalAssembly.LieAlgebraModels
open Matrix PureShimura2 PureShimura2.L Module
open Siegel2 (MatrixFamily intToRat IsInfinitesimallySymplectic)
open MixedShimura2 (toSubmodule2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem exists_integral_lie_lattice_model {G : ℕ} (𝔭 : Siegel2.Lie G) : ∃ (n : ℕ) (L : LieLattice2 n) (ρ : Vec2 n ℚ →ₗ[ℚ] MatrixFamily G ℚ), Function.Injective ρ ∧
    (∀ A, A ∈ 𝔭 ↔ ∃ x, ρ x = A) ∧ (∀ x, (∃ b, x = matrixCentralizer b) ↔ ∃ B, ρ x = intToRat B) ∧ ∀ x y, ρ (ad L ℚ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x := by
  let q : MatrixFamily G ℤ →+* MatrixFamily G ℚ := (Int.castRingHom ℚ).mapMatrix
  let M := (𝔭.toSubmodule.restrictScalars ℤ).comap q.toIntAlgHom.toLinearMap
  let b := finBasis ℤ M
  let T : M →ₗ[ℤ] M →ₗ[ℤ] M := .mk₂ ℤ (fun x y => ⟨x.1 * y.1 - y.1 * x.1, show q _ ∈ 𝔭 by
      rw [map_sub, map_mul, map_mul]; exact 𝔭.lie_mem x.2 y.2⟩) (fun _ _ _ => Subtype.ext (by simp [add_mul, mul_add]; abel))
    (fun _ _ _ => Subtype.ext (by simp [smul_sub, -zsmul_eq_mul])) (fun _ _ _ => Subtype.ext (by simp [add_mul, mul_add]; abel))
    fun _ _ _ => Subtype.ext (by simp [smul_sub, -zsmul_eq_mul])
  let L : LieLattice2 _ := ⟨fun i => LinearMap.toMatrix b b (T (b i)), fun i j k => by
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, ← Finsupp.neg_apply, ← map_neg]
    exact congrArg (b.repr · k) (Subtype.ext (neg_sub _ _).symm), fun i j => by
    simp only [LinearMap.toMatrix_apply, ← map_smul, ← map_sum, b.sum_repr, ← LinearMap.toMatrix_mul, ← map_sub]
    exact congrArg _ (LinearMap.ext fun z => Subtype.ext (by simp [T]; noncomm_ring))⟩
  let ρ := Fintype.linearCombination ℚ fun i => q (b i)
  have hRhoApply : ∀ x, ρ x = ∑ i, x i • q (b i) := Fintype.linearCombination_apply _ _
  have hRhoRepr : ∀ m : M, ρ (matrixCentralizer (b.repr m)) = q m := fun m => by
    conv_rhs => rw [← b.sum_repr m, AddSubmonoidClass.coe_finset_sum, map_sum]
    exact (hRhoApply _).trans <| Finset.sum_congr rfl fun k _ => ((map_zsmul q (b.repr m k) (b k).1).trans (Int.cast_smul_eq_zsmul ℚ _ _).symm).symm
  have hRhoInj2 : Function.Injective ρ := (injective_iff_map_eq_zero ρ).2 fun x e => funext (Fintype.linearIndependent_iff.1
    ((LinearIndependent.iff_fractionRing ℤ ℚ).1
    (b.linearIndependent.map' (q.toIntAlgHom.toLinearMap ∘ₗ M.subtype) (LinearMap.ker_eq_bot.2
      ((Matrix.map_injective Int.cast_injective).comp Subtype.val_injective)))) x ((hRhoApply x).symm.trans e))
  have hRhoMem : ∀ x, ρ x ∈ 𝔭 := fun x => hRhoApply x ▸ sum_mem fun i _ => 𝔭.smul_mem _ (b i).2
  refine ⟨_, L, ρ, hRhoInj2, fun A => ⟨fun h => ?_, fun ⟨x, e⟩ => e ▸ hRhoMem x⟩, fun x => ⟨?_, fun ⟨B, e⟩ =>
    ⟨_, hRhoInj2 (e.trans (hRhoRepr ⟨B, show intToRat B ∈ 𝔭 from e ▸ hRhoMem x⟩).symm)⟩⟩, fun x y => ?_⟩
  · obtain ⟨d, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun i : _ × _ => A i.1 i.2
    choose B e using e
    have : q (of fun i j => B (i, j)) = (d.1 : ℚ) • A := Matrix.ext fun i j => (e (i, j)).trans (zsmul_eq_mul _ _)
    exact ⟨(d.1 : ℚ)⁻¹ • matrixCentralizer (b.repr ⟨_, show q _ ∈ 𝔭 from this ▸ 𝔭.smul_mem _ h⟩), by
      rw [map_smul, hRhoRepr, this, inv_smul_smul₀ (Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero d))]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, (congrArg (ρ ∘ matrixCentralizer) (b.equivFun.apply_symm_apply a).symm).trans (hRhoRepr _)⟩
  · rw [hRhoApply, hRhoApply, hRhoApply]
    refine sum_ad_smul_eq_commutator _ (fun i j => ?_) x y
    rw [← map_mul, ← map_mul, ← map_sub]
    exact (hRhoRepr (T (b i) (b j))).symm.trans ((hRhoApply _).trans (Finset.sum_congr rfl fun k _ => by simp [L, matrixCentralizer, LinearMap.toMatrix_apply]))
theorem exists_pth_power_decomp (D : Datum2) (f : Vec2 D.n ℚ →ₗ[ℚ] ℚ) (h : ∀ x y, f (ad D.L ℚ x *ᵥ y) = 0) (x) : f x = 0 := by
  have u := (isUnit_iff_isUnit_det _).2 (killing_det_ne_zero (R := ℚ) D.mem).isUnit
  obtain ⟨z, e⟩ := mulVec_surjective_iff_isUnit.2 u fun j => f (Pi.single j 1)
  have k : ∀ x, f x = x ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ z := fun x => by
    rw [e, LinearMap.pi_apply_eq_sum_univ]
    exact Finset.sum_congr rfl fun j _ => congrArg (x j * f ·) (funext fun i => by simp [Pi.single_apply, eq_comm])
  rw [k, eq_zero_of_ad_eq_zero (L := D.L) (x := z) D.mem (Matrix.ext_iff_mulVec.2 fun x => mulVec_injective_iff_isUnit.2 u
    (dotProduct_eq _ _ fun y => ?_)), mulVec_zero, dotProduct_zero]
  rw [dotProduct_comm, ad_mul_vec_antisymm, mulVec_neg, dotProduct_neg, ← killing_ad_mulVec_left, ← k, h]; simp
theorem trace_nonneg_and_eq_zero_of_idempotent {n : ℕ} {P : SquareMatrix n ℚ} (h : P * P = P) : 0 ≤ P.trace ∧ (P.trace = 0 → P = 0) := by
  rw [← trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ ((toLin'_mul _ _).symm.trans (by rw [h]))).trace]
  exact ⟨Nat.cast_nonneg _, fun z => toLin'.map_eq_zero_iff.1 (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 (Nat.cast_eq_zero.1 z)))⟩
theorem idempotent_of_cubic_of_trace_sq_eq_zero {n : ℕ} {A : SquareMatrix n ℚ} (h : A * A * A + (2 : ℚ) • A = (3 : ℚ) • (A * A)) (z : (A * A).trace = 0) : A * A = A := by
  have e := congrArg (· * A) h
  simp only [add_mul, smul_mul_assoc] at e
  have a := trace_nonneg_and_eq_zero_of_idempotent (P := (2 : ℚ) • A - A * A) (by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, ← mul_assoc]; linear_combination (norm := module) e - h)
  have b := trace_nonneg_and_eq_zero_of_idempotent (P := (2 : ℚ)⁻¹ • (A * A - A)) (by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, ← mul_assoc]; linear_combination (norm := module) (4 : ℚ)⁻¹ • (e + h))
  simp only [trace_sub, trace_smul, z, smul_eq_mul] at a b
  exact sub_eq_zero.1 ((smul_eq_zero.1 (b.2 (by linarith [a.1, b.1]))).resolve_left (by norm_num))
theorem exists_lie_algebra_model (m1 : MixedShimura2.LieBlockAlgebraStatement) (hPullCompat : MixedShimura2.MumfordTateAlgebraStatement) (sp : LinearGroup.SiegelModelExists) (g r) (𝔲 : MixedShimura2.Sub r) : ∃ (n : ℕ) (D : ActionCompatibilityData n) (ρ : Vec2 n ℚ →ₗ[ℚ] MatrixFamily (g + r) ℚ),
    Function.Injective ρ ∧ (∀ A, MixedShimura2.IsParabolicInfinitesimal A ↔ ∃ x, ρ x = A) ∧ (∀ x, (∃ b, x = matrixCentralizer b) ↔ ∃ B, ρ x = intToRat B) ∧
      (∀ x y, ρ (ad D.L ℚ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x) ∧ ρ D.w = -MixedShimura2.lowerRightBlock2 g r ∧ ∀ x, x ∈ D.u ↔ ρ x ∈ MixedShimura2.modular_uniform_below_budget g 𝔲 := by
  obtain ⟨e1, e2, hM1Part, -⟩ := m1 g r
  obtain ⟨-, ⟨𝔭, hp, -⟩, -⟩ := hPullCompat g r
  obtain ⟨n, L, ρ, hRhoInj2, hRhoMul, it, hRhoSpec⟩ := exists_integral_lie_lattice_model 𝔭
  obtain ⟨D, ϱ, _, -, s1, -, s2, -⟩ := sp g
  have s0 : IsInfinitesimallySymplectic (0 : MatrixFamily g ℚ) := (s1 _).2 (zero_mem _)
  have li := fun t c c' a a' v v' S S' => (e1 ℚ c c' t a a' v v' S S').1
  have z0 : toSubmodule2 (0 : ℚ) 0 (0 : MixedShimura2.IsPowerProductForm g r ℚ) 0 = 0 := by simpa using li 1 0 0 0 0 0 0 0 0
  have hSmulSubmodule : ∀ (t c : ℚ) a (v : MixedShimura2.IsPowerProductForm g r ℚ) S, t • toSubmodule2 c a v S = toSubmodule2 (t * c) (t • a) (t • v) (t • S) := fun t c a v S => by
    simpa [z0] using li t 0 c 0 a 0 v 0 S
  have ex : ∀ c a, IsInfinitesimallySymplectic a → ∃ x, ρ x = toSubmodule2 c a 0 0 := fun c a h =>
    (hRhoMul _).1 ((hp _).2 (((e2 ℚ _ c).2 ⟨a, 0, 0, h, isSymm_zero, rfl⟩).imp_right fun k => ⟨_, k⟩))
  have pa : ∀ x, ∃ c a v S, IsInfinitesimallySymplectic a ∧ ρ x = toSubmodule2 c a v S := fun x =>
    let ⟨h, c, k⟩ := (hp _).1 ((hRhoMul _).2 ⟨x, rfl⟩)
    let ⟨a, v, S, p, _, q⟩ := (e2 ℚ _ (-c)).1 ⟨h, by rwa [neg_neg]⟩
    ⟨_, a, v, S, p, q⟩
  obtain ⟨w, hw⟩ := ex (-1) 0 s0
  have hAdAction : ∀ {x c a v S}, IsInfinitesimallySymplectic a → ρ x = toSubmodule2 c a v S → ρ (ad L ℚ w *ᵥ x) = toSubmodule2 0 0 v ((2 : ℚ) • S) := fun h e => by
    rw [hRhoSpec, hw, e, (e1 ℚ _ _ 0 _ _ _ _ _ _).2.2.2.2 s0 h]; simp [MixedShimura2.scaledBoxBudget]
  have hAdCubic : ad L ℚ w * ad L ℚ w * ad L ℚ w + (2 : ℚ) • ad L ℚ w = (3 : ℚ) • (ad L ℚ w * ad L ℚ w) := Matrix.ext_iff_mulVec.2 fun x => hRhoInj2 (by
    obtain ⟨c, a, v, S, h, e⟩ := pa x
    rw [add_mulVec, smul_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, map_add, map_smul, map_smul,
      hAdAction s0 (hAdAction s0 (hAdAction h e)), hAdAction s0 (hAdAction h e), hAdAction h e, li, hSmulSubmodule]
    congr 1 <;> first | module | simp)
  choose ψ hψ using fun z => ex 0 (ϱ z) ((s1 _).2 ⟨z, rfl⟩)
  have hPairing := exists_pth_power_decomp D ⟨⟨fun z => ψ z ⬝ᵥ killingMatrix2 L ℚ *ᵥ w, fun z z' => by
      rw [← add_dotProduct, hRhoInj2 (show ρ (ψ (z + z')) = ρ (ψ z + ψ z') by simpa [hψ] using (li 1 0 0 (ϱ z) (ϱ z') 0 0 0 0).symm)]⟩, fun t z => by
      simp only [hRhoInj2 (show ρ (ψ (t • z)) = ρ (t • ψ z) by simp [hψ, hSmulSubmodule]), smul_dotProduct, RingHom.id_apply]⟩ fun z z' => by
    have h := fun z => (s1 _).2 ⟨z, rfl⟩
    show ψ _ ⬝ᵥ _ = 0
    rw [hRhoInj2 (show ρ (ψ _) = ρ (ad L ℚ (ψ z) *ᵥ ψ z') by
      rw [hRhoSpec, hψ, hψ, hψ, s2, (e1 ℚ _ _ 0 _ _ _ _ _ _).2.2.2.2 (h z) (h z')]; simp [MixedShimura2.scaledBoxBudget]), killing_ad_mulVec_left, ad_mul_vec_antisymm,
      hRhoInj2 (show ρ (ad L ℚ w *ᵥ ψ z) = ρ 0 by rw [hAdAction (h z) (hψ z), smul_zero, z0, map_zero])]
    simp
  refine ⟨n, ⟨L, w, (MixedShimura2.modular_uniform_below_budget g 𝔲).toSubmodule.comap ρ, ?_, fun x p k s q => by_contra fun z => ?_, fun x p => hRhoInj2 ?_⟩, ρ, hRhoInj2,
    fun A => (hp A).symm.trans (hRhoMul A), it, hRhoSpec, by rw [hw, MixedShimura2.lowerRightBlock2, ← neg_one_smul ℚ (toSubmodule2 _ _ _ _), hSmulSubmodule]; simp, fun _ => Iff.rfl⟩
  · rw [← one_add_one_eq_two]
    simp only [mul_sub, sub_mul, mul_add, mul_one]
    linear_combination (norm := module) hAdCubic
  · replace p : ad L ℚ w *ᵥ x = 0 := p.trans (by simp)
    replace q : ad L ℚ w *ᵥ s = (2 : ℚ) • s := q
    obtain ⟨c, a, v, S, h, e⟩ := pa x
    obtain ⟨-, -, rfl, i⟩ := (e1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 ((hAdAction h e).symm.trans (by rw [p, map_zero, ← z0]))
    obtain rfl := (smul_eq_zero.1 i).resolve_left two_ne_zero
    obtain ⟨y, rfl⟩ := (s1 a).1 h
    obtain ⟨c', a', v, S, h', e'⟩ := pa s
    have f := hAdAction h' e'
    have f' := hAdAction s0 f
    rw [q, mulVec_smul, map_smul, f, hSmulSubmodule] at f'
    obtain rfl : v = 0 := by linear_combination (norm := module) ((e1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 f').2.2.1
    rw [hRhoInj2 (show ρ x = ρ (ψ y + -c • w) by rw [map_add, map_smul, hψ, hw, li, e]; simp), add_dotProduct, show ψ y ⬝ᵥ _ = 0 from hPairing y,
      zero_add, smul_dotProduct, smul_eq_zero, neg_eq_zero, killing_eq_trace_ad_mul] at k
    refine z ((smul_eq_zero.1 (k.elim (fun k => hRhoInj2 ?_) fun k => ?_)).resolve_left (two_ne_zero' ℚ))
    · rw [← mulVec_smul, ← q, hRhoSpec, e, f, (e1 ℚ _ _ 0 _ _ _ _ _ _).2.2.2.2 h s0, k]; simp [MixedShimura2.scaledBoxBudget, z0]
    · have := congrArg (· *ᵥ s) (idempotent_of_cubic_of_trace_sq_eq_zero hAdCubic k)
      simp only [← mulVec_mulVec, q, mulVec_smul] at this
      rw [← mulVec_smul, show (2 : ℚ) • s = 0 by linear_combination (norm := module) this, mulVec_zero]
  · obtain ⟨S, -, e⟩ := (hM1Part 𝔲 _).1 p
    exact (hAdAction s0 e).trans (by rw [map_smul, e, hSmulSubmodule]; simp)

end MixedShimura3.FinalAssembly.LieAlgebraModels
