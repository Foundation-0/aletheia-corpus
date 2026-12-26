/- Reading edition
Records denominator bounds for complex matrices under sums and automorphisms, rational
span membership criteria, Lie subalgebra spans, and derives point-stabilizer properties
from Galois-fixed field membership.
-/

import P.PureShimura.R.RootDecompositionCellAssignment
import P.PureShimura.F.FiltrationApproximationDescent
import P.PureShimura.S.SimpleStabilizerAndPullback
import P.PureShimura.R.RationalSubspaceRealSpans

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.CellAssignment
open Matrix Polynomial NumberField
open E (ComplexSubfield)
open Transfer4 (Lower2)
open W (reindexRat)
open SubdataAndModularForms (hMem8)

section
variable {a b c : Type} {p q n m k : ℕ}
theorem integralDenom_mul [Fintype b] {A : Matrix a b ℂ} {B : Matrix b c ℂ} (x : IsIntegralWithDenom p A) (y : IsIntegralWithDenom q B) : IsIntegralWithDenom (p * q) (A * B) := fun i j => by
  rw [Nat.cast_mul, mul_smul, ← Matrix.mul_smul, ← Matrix.smul_mul]
  exact IsIntegral.sum _ fun k _ => (x i k).mul (y k j)
theorem integralDenom_map {A : Matrix a b ℂ} (x : IsIntegralWithDenom q A) (σ : IsIntegralAutomorph) : IsIntegralWithDenom q (A.map σ) := fun i j => by
  simpa using (x i j).map (σ : ℂ →+* ℂ).toIntAlgHom
theorem denom_sum {ι : Type} {s : Finset ι} {A : ι → Matrix a b ℂ} (x : ∀ i ∈ s, IsIntegralWithDenom q (A i)) : IsIntegralWithDenom q (∑ i ∈ s, A i) := fun i j => by
  rw [Finset.smul_sum, Matrix.sum_apply]; exact IsIntegral.sum _ fun k m => x k m i j
theorem exists_int_of_denom {A : SquareMatrix n ℚ} (x : IsIntegralWithDenom q (hMem8 A)) : ∃ B, Transfer4.queryKey B = (q : ℚ) • A := by
  choose B h using fun i j => exists_int_eq_of_isIntegral (r := q * A i j) (by simpa [hMem8] using x i j)
  exact ⟨of B, Matrix.ext h⟩
theorem reindexRat_mul (A : Matrix (Fin n) (Fin m) ℚ) (B : Matrix (Fin m) (Fin k) ℚ) (y : Vec2 k ℝ) : reindexRat A (reindexRat B y) = reindexRat (A * B) y :=
  (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ y) (mul_supported (Rat.castHom ℝ) A B).symm)
theorem ratVec_mem_span_iff {U : RationalSubspace n} {x : Vec2 n ℚ} : Rat.castHom ℂ ∘ x ∈ degreeBlock U ↔ x ∈ U :=
  ⟨fun h => PureShimura2.L.cast_mem_realSpan_iff.1 (PureShimura2.L.mem_real_span_iff_rho_add_central.2 fun φ => by
    simpa [Function.comp_def, countable_algebraicClosure_rat] using PureShimura2.L.mem_rationalSpan_iff_forall_functional.1 h (φ ∘ₗ Complex.reLm.restrictScalars ℚ)),
  fun h => Submodule.subset_span ⟨x, h, funext fun i => Complex.ofReal_ratCast _⟩⟩
theorem span_le_of_real_mem {U : RationalSubspace n} {V : Submodule ℂ (Vec2 n ℂ)} (h : ∀ x ∈ U, Rat.castHom ℂ ∘ x ∈ V) : degreeBlock U ≤ V := Submodule.span_le.2 <| by
  rintro _ ⟨x, m, rfl⟩
  exact (congrArg (· ∈ V) (funext fun i => Complex.ofReal_ratCast (x i))).mpr (h x m)
theorem span_lie_sub_of_sub {D : Datum2} {U : RationalSubspace D.n} (h : D.Sub U) : Lie.Sub D.L (degreeBlock U) := fun x p y r => by
  rw [Lie.monoElt, PureShimura2.L.ad_mul_vec_antisymm]
  refine neg_mem (span_le_of_real_mem (V := (degreeBlock U).comap (ad D.L ℂ y).mulVecLin) (fun x p => show ad D.L ℂ y *ᵥ _ ∈ degreeBlock U from ?_) p)
  rw [PureShimura2.L.ad_mul_vec_antisymm]
  refine neg_mem (span_le_of_real_mem (V := (degreeBlock U).comap (ad D.L ℂ _).mulVecLin) (fun y r => show ad D.L ℂ _ *ᵥ _ ∈ degreeBlock U from ?_) r)
  rw [← scaleFilter, ← modularAction]; exact ratVec_mem_span_iff.2 (h x p y r)
end

variable {D D₁ : Datum2} {F : ComplexSubfield} {ε : SquareMatrix D.n ℂ} {q : ℕ} (b : GaloisTransferData D D₁ F ε q)
theorem termIndex (σ : IsIntegralAutomorph) : b.J'.map σ * hMem8 (height_mul2 ℚ b.ι) = ε.map σ := by
  rw [← ratMatrix_map_aut σ, ← mul_supported, show hMem8 (height_mul2 ℚ b.ι) = height_mul2 ℂ b.ι from Matrix.ext fun _ _ => Rat.cast_intCast _]
  have := congrArg (b.J' * ·) b.conj_mul_eq2.2.2.2.1
  simp only [← Matrix.mul_assoc, b.conj_mul_eq2.1, b.conj_mul_eq2.2.2.1] at this
  rw [this]
theorem denominator_bound_of_conjugation {A : FiniteGrowthAlgebra D₁.n} {t : GL (Fin D.n) ℂ} (u : b.Upper A t.1) {p : ℕ} (p0 : 0 < p) (x : IsIntegralWithDenom p t.1) (y : IsIntegralWithDenom p t⁻¹.1) :
    Lower2 (q * (p * q)) A.1 := by
  have H {B : SquareMatrix D₁.n ℚ} {s} (e : b.J' * hMem8 B = s * b.J') (x : IsIntegralWithDenom p s) := exists_int_of_denom (A := B) (q := q * (p * q)) (by
    rw [hSumExpand3 b (hMem8 B)]
    exact denom_sum fun σ _ => integralDenom_mul (integralDenom_map b.rat.2.2.1 σ) (by rw [← ratMatrix_map_aut σ, ← mul_supported, e]; exact integralDenom_map (integralDenom_mul x b.rat.2.2.2.1) σ))
  obtain ⟨B, hB⟩ := H u.2 x
  obtain ⟨B', hB'⟩ := H (B := A⁻¹.1) (by
    rw [← Matrix.one_mul (b.J' * _), ← t.inv_mul, Matrix.mul_assoc, ← Matrix.mul_assoc t.1, ← u.2, Matrix.mul_assoc,
      show hMem8 A.1 * hMem8 A⁻¹.1 = 1 from (GeneralLinearGroup.map (Rat.castHom ℂ) A).mul_inv, Matrix.mul_one]; rfl) y
  have := b.quarterMin.2.1
  exact ⟨by positivity, ((isUnit_iff_isUnit_det _).1 A.isUnit).ne_zero, B, B', hB, Matrix.coe_units_inv A ▸ hB'⟩
theorem ext_map {K K' : Type} [Field K] [Field K'] (f : K →+* K') (A : SquareMatrix D.n K) : (b.ext K A).map f = b.ext K' (A.map f) := by
  rw [GaloisTransferData.ext, ← RingHom.mapMatrix_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RingHom.mapMatrix_apply, mul_supported, mul_supported]
  congr 1
  · exact congrArg (· * A.map f) (Matrix.ext fun _ _ => map_intCast f _)
  · exact Matrix.ext fun _ _ => map_intCast f _
theorem mem_congruence_of_congr (hE : ResiduePowerLifting) (hA : arithmeticGroupFacts) (hε : ε ∈ lieCenter D.L ℂ) (M : ℕ) (M0 : 0 < M) (hCubeMul : 3 ∣ M) :
    ∀ γ ∈ D.level2 M, ∃ β ∈ D₁.level2 M, height_mul2 ℚ b.ι * Transfer4.queryKey γ.1 = Transfer4.queryKey β.1 * height_mul2 ℚ b.ι := fun γ m => by
  obtain ⟨a, c⟩ := (((hA D).2.1 M _ M0).2 hCubeMul).1 ⟨γ, m, rfl⟩
  obtain ⟨Φ, hΦ⟩ := (hE _ _ _ _ _ b hε).1 ℚ (Rat.castHom ℂ)
  have e := (hΦ ⟨_, a.1⟩).2.1
  have hBaseMemX : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨β, p, r⟩ := (((hA D₁).2.1 M (Φ ⟨_, a.1⟩).1 M0).2 hCubeMul).2 ⟨((hA D₁).1 _ (Φ _).2).2.2 ⟨_, b.quarterMin.2.2.1.2.2.2.1 _ hBaseMemX, by
    rw [reindexRat_mul, e, ← reindexRat_mul]; exact b.quarterMin.2.2.1.2.2.2.1 _ ((((hA D).1 _ a.1).2.1.1 a).2.2.2 _ hBaseMemX)⟩, fun l => by
      have H (k : G D.L ℚ) (h : RationalPeriodMap (padicVal l) 1 (shiftedCoordEval l k.1).1 ∧ RationalPeriodMap (padicVal l) |‖(M : ℚ_[l])‖| ((shiftedCoordEval l k.1).1 - 1)) :
          RationalPeriodMap (padicVal l) 1 (shiftedCoordEval l (Φ k).1).1 ∧ RationalPeriodMap (padicVal l) |‖(M : ℚ_[l])‖| ((shiftedCoordEval l (Φ k).1).1 - 1) := by
        rw [show (shiftedCoordEval l (Φ k).1).1 = b.ext _ (shiftedCoordEval l k.1).1 from (congrArg (Matrix.map · _) (hΦ k).1).trans (ext_map b _ _), ext_sub_one]
        exact ⟨matBound_ext b one_pos.le h.1, matBound_ext b (abs_nonneg _) h.2⟩
      refine mem_congruence_iff.2 ⟨map_mem_lieGroup2 _ (Φ _).2, H _ (mem_congruence_iff.1 (c l)).2.1, ?_⟩
      simpa only [map_inv, Subgroup.coe_inv] using H ⟨_, a.1⟩⁻¹ (mem_congruence_iff.1 (c l)).2.2⟩
  rw [← r] at e
  exact ⟨β, p, e.symm⟩

theorem stabilizers_of_galois_fixed (fx : ∀ (F : ComplexSubfield) [FiniteDimensional ℚ F] z, (∀ σ : IsIntegralAutomorph, IsRelated2 F σ (.refl ℂ) → σ z = z) → z ∈ F) : GeometricPointStabilizers.SimpleStabilizerAssembly := by
  intro hC hO hT hR hD hB hE hA D hDBound
  obtain ⟨tConst, hT⟩ := hT D
  obtain ⟨rConst, hR⟩ := hR D hDBound
  obtain ⟨q₀, q0, hC⟩ := hC D.n
  obtain ⟨dConst, hD⟩ := hD ((D.n + q₀ + 1) ^ (D.n + q₀ + 1))
  obtain ⟨bConst, hB⟩ := hB D hDBound ((D.n + q₀ + 1) ^ (D.n + q₀ + 1))
  refine ⟨bConst, (((tConst + 2) * rConst + 2) * dConst + 2) * bConst + ((tConst + 2) * rConst + (((tConst + 2) * rConst + 2) * dConst + 2) * bConst) + 1, fun y U B am down2 hMax2 => ?_⟩
  obtain ⟨x, 𝔱, δ, tr, le⟩ := hT y U B am down2 hMax2
  obtain ⟨R, q, hq, hRoots, dg, hRest⟩ := hR _ _ _ _ _ _ _ tr
  obtain ⟨P0, r1, r2⟩ := mul_cyclotomic_roots_integral_unit (minpoly.ne_zero_of_finite ℚ δ) q0 hRest
  obtain ⟨M, hMDef⟩ : ∃ M : ComplexSubfield, M = .adjoin ℚ ((minpoly ℚ δ * (X ^ q₀ - C 1)).rootSet ℂ) := ⟨_, rfl⟩
  obtain ⟨⟨S, hSDeg, hS⟩, fd, rk, cm⟩ := kerFixedField (d := D.n + q₀) P0 (natDegree_mul_le.trans (by
    rw [natDegree_X_pow_sub_C]; omega)) hRoots.pt.2.1 r2 hMDef
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ q₀ := ⟨_, Complex.isPrimitiveRoot_exp q₀ q0.ne'⟩
  have hZetaMem : ζ ∈ M := hMDef ▸ IntermediateField.subset_adjoin _ _ ((r1 ζ).2 (.inr hζ.pow_eq_one))
  have hRootMem (j) : entriesInField M (R.π j) := fun a c => hMDef ▸ IntermediateField.adjoin.mono ℚ _ _ (fun z m => (r1 z).2 (.inl m)) ((hRoots.pr j).2.2.1 a c)
  have hZetaNe := hζ.ne_zero q0.ne'
  have hIntegralPow (k : ℤ) : IsIntegral ℤ (ζ ^ k) := IsIntegral.of_pow q0 (by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, hζ.pow_eq_one, _root_.one_zpow]; exact isIntegral_one)
  obtain ⟨F, hFLe, mF⟩ : ∃ F : ComplexSubfield, F ≤ M ∧ ∀ z, z ∈ F ↔ z ∈ M ∧ star z = z := ⟨M ⊓ realSubfield, inf_le_left, fun _ => Iff.rfl⟩
  have hRealDescend {A : SquareMatrix D.n ℂ} (p : entriesInField M A) (r : A.map (starRingAut : IsIntegralAutomorph) = A) : entriesInField F A := fun a c => (mF _).2 ⟨p a c, congrFun (congrFun r a) c⟩
  haveI : FiniteDimensional ℚ F := .of_injective (IntermediateField.inclusion hFLe).toLinearMap (IntermediateField.inclusion hFLe).injective
  haveI : NumberField F := ⟨⟩
  haveI : NumberField M := ⟨⟩
  have πs (j) : (R.π j).map (starRingAut : IsIntegralAutomorph) = R.π (R.conjIndex2 j) := (hRoots.pr j).2.2.2.2.1
  have hBlockMono : degreeBlock 𝔱 ≤ degreeBlock U := Submodule.span_mono (Set.image_mono le)
  have hBlockMem {a} (m : a ∈ degreeBlock U) := proj_zero_or_root_mem_of_invariant R (fun s p => span_lie_sub_of_sub am.2.1 s (hBlockMono p)) m
  obtain ⟨i⟩ : Nonempty (Fin R.m) := not_isEmpty_iff.1 fun e => hDBound.1 (comp_injective4 Complex.ofRealHom (((PureShimura2.L.eq_zero_of_ad_eq_zero D.mem
    (ext_of_mulVec2 fun a => ((R.norm_charpoly_root_le _ (mem_of_proj_vanish_or_mem R le_rfl e.elim)).1 _ (mem_of_proj_vanish_or_mem R le_rfl e.elim)).trans (zero_mulVec a).symm))).trans (valuation_pointX_nonneg_of_torsion _).symm))
  obtain ⟨ε, hε, e1, e2, hEpsSpec⟩ := exists_central_idempotent_for_root R D.mem i
  have hEpsFix {j} (h : ε *ᵥ R.z j = R.z j) : ε * R.π j = R.π j := ext_of_mulVec2 fun a => by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 ((R.dec a).2 j)
    rw [← mulVec_mulVec, ← ht, mulVec_smul, h]
  have hEpsConj (σ : IsIntegralAutomorph) (g : IsRelated2 F σ (.refl ℂ)) : ε * ε.map σ = ε := (hEpsSpec _ (lie_center_map_aut σ hε) 1 (by
    have p : (R.π i + R.π (R.conjIndex2 i)) *ᵥ R.z i = R.z i := by
      rw [add_mulVec, (R.consequence_of_common_and_shared i).2.1, (R.consequence_of_common_and_shared i).2.2.1 _ fun e => by have := cartan_entry_opposite_neg R i i; rw [e, (R.co i).2.1] at this; omega, add_zero]
    have r : (R.π i + R.π (R.conjIndex2 i)).map σ = R.π i + R.π (R.conjIndex2 i) := map_eq_of_agree_on_entries (hRealDescend (A := R.π i + R.π (R.conjIndex2 i)) (fun a c => add_mem (hRootMem _ a c) (hRootMem _ a c)) (by
      rw [Matrix.map_add _ (map_add _), πs, πs, oppositeRoot_involutive R i, add_comm])) g
    rw [one_smul, ← p, mulVec_mulVec, ← r, ← mul_supported, mul_add, hEpsFix e1, hEpsFix e2])).trans (one_smul _ _)
  obtain ⟨D₁, Y, n1, hY, ⟨b⟩⟩ := hB F ε ⟨inferInstance, fun z m σ => ⟨(mF _).2 ⟨(cm z (hFLe m) σ).1, by
      rw [← (cm z (hFLe m) σ).2, ((mF z).1 m).2]⟩, ((mF z).1 m).2⟩⟩ ((LinearMap.finrank_le_finrank_of_injective
      (f := (IntermediateField.inclusion hFLe).toLinearMap) (IntermediateField.inclusion hFLe).injective).trans rk)
    (fun a c => fx F _ fun σ g => congrFun (congrFun (show ε.map σ = ε by
      rw [← hEpsConj σ.symm fun z m => σ.symm_apply_eq.2 (g z m).symm, mul_supported, map_symm_map4, center_commute D (lie_center_map_aut σ hε) hε, hEpsConj σ g,
        hEpsConj σ.symm fun z m => σ.symm_apply_eq.2 (g z m).symm]) a) c) (hEpsConj _ agree_refl)
    (fun z => (R.consequence_of_common_and_shared i).1 (by rw [← e1, z, zero_mulVec])) hε fun ω c => (commutes_proj_of_commutes_ad R (fun s _ => c s) i).2.imp (hEpsSpec ω c)
  have hAction {A : SquareMatrix D.n ℂ} {u : Fin R.m → ℤ} (p : ∀ s ∈ degreeBlock 𝔱, A *ᵥ s = s) (h : ∀ j, A *ᵥ R.z j = ζ ^ u j • R.z j) : IsIntegralWithDenom q A := fun a c => by
    rw [eq_one_add_sum_of_root_scaling R p h, smul_add]
    refine IsIntegral.add ((isIntegral_natCast q).mul ?_) (denom_sum (fun j _ a c => ?_) a c)
    · rw [one_apply]; split_ifs; exacts [isIntegral_one, isIntegral_zero]
    · rw [smul_comm]; exact ((hIntegralPow _).sub isIntegral_one).mul ((hRoots.pr j).2.1 a c)
  have : ∀ j, ∃ A : FiniteGrowthAlgebra D₁.n, (D₁.Hom D₁ A.1 ∧ Lower2 (Y * (q * Y)) A.1) ∧ ∀ a, (a ∈ U → A.1 *ᵥ height_mul2 ℚ b.ι *ᵥ a = height_mul2 ℚ b.ι *ᵥ a) ∧
      (A.1 *ᵥ height_mul2 ℚ b.ι *ᵥ a = height_mul2 ℚ b.ι *ᵥ a → R.π j *ᵥ ε *ᵥ (Rat.castHom ℂ ∘ a) = 0 ∨ R.z j ∈ degreeBlock U) := fun j => by
    obtain ⟨ν, n1, hDivisible⟩ : ∃ ν, (R.z j ∉ degreeBlock U → ¬ (q₀ : ℤ) ∣ ν ⬝ᵥ (R.A · j)) ∧ ∀ k, R.z k ∈ degreeBlock U → (q₀ : ℤ) ∣ ν ⬝ᵥ (R.A · k) := by
      by_cases h : R.z j ∈ degreeBlock U
      · exact ⟨0, fun n => absurd h n, fun _ _ => by simp⟩
      · refine (hC _ (isAlgebraicOverCoords_mono4 R) (fun j k => R.A k j) _ j (fun j k => ((R.co k).2.2 j).2) (mt (hO _ _ _ R _ ⟨_, D.mem⟩ (span_lie_sub_of_sub am.2.1)
          (fun k m => (hBlockMem (conj_mem_degreeBlock starRingAut m) _).resolve_left ?_) j) h)).imp fun ν p => ⟨fun _ => p.1, p.2⟩
        rw [← πs, ← modularAction, (R.consequence_of_common_and_shared k).2.1, ← valuation_pointX_nonneg_of_torsion (starRingAut : IsIntegralAutomorph)]; exact mt (comp_injective4 _) (R.consequence_of_common_and_shared k).1
    obtain ⟨t, g, t1, t2⟩ := exists_torus_elt_with_weights R ν hZetaNe
    have hTFixes : ∀ s ∈ degreeBlock U, t.1 *ᵥ s = s := fun s m => mem_of_proj_vanish_or_mem R (W := LinearMap.eqLocus t.1.mulVecLin .id) t1 fun k =>
      (hBlockMem m k).imp_right fun p => (t2 k).trans (by rw [(hζ.zpow_eq_one_iff_dvd _).2 (hDivisible k p), one_smul]; rfl)
    obtain ⟨A, u⟩ := (hE _ _ _ _ _ b hε).2.1 t g (by
      rw [eq_one_add_sum_of_root_scaling R t1 t2]
      refine hRealDescend (fun a c => add_mem (by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]) ?_) ?_
      · rw [Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (sub_mem (zpow_mem hZetaMem _) (one_mem _)) (hRootMem k a c)
      · rw [Matrix.map_add _ (map_add _), cartan_eq_neg_one]
        refine congrArg _ ((map_sum (starRingAut : IsIntegralAutomorph).mapMatrix _ _).trans ((Finset.sum_congr rfl fun k _ => Matrix.ext fun a c => ?_).trans
          (Equiv.sum_comp (oppositeRoot_involutive R).toPerm _)))
        have := congrFun (congrFun (πs k) a) c
        simp [← this, cartan_entry_opposite_neg, dotProduct, ← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one q0.ne')])
    have fU : ∀ s ∈ degreeBlock U, hMem8 A.1 *ᵥ hMem8 (height_mul2 ℚ b.ι) *ᵥ s = hMem8 (height_mul2 ℚ b.ι) *ᵥ s := fun s m => vec_eq_of_conj_proj_eq b fun σ => by
      rw [mulVec_mulVec, up b u, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, termIndex, ← mul_supported, ← (mem_G_iff.1 g).2 _ hε, ← comp_symm_apply_vec σ s, ← modularAction, ← modularAction,
        ← mulVec_mulVec, hTFixes _ (conj_mem_degreeBlock σ.symm m)]
    have rc {k l} (C : Matrix (Fin k) (Fin l) ℚ) (w) : Complex.ofRealHom ∘ reindexRat C w = hMem8 C *ᵥ (Complex.ofRealHom ∘ w) :=
      (modularAction _ _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _))
    have hBMem := b.quarterMin.2.2.1.2.2.2.1 y am.1
    refine ⟨A, ⟨(((hA D₁).1 A u.1).2.1.1 (((hA D₁).1 A u.1).2.2 ⟨_, hBMem, ?_⟩)).2.2, denominator_bound_of_conjugation b u hRoots.pt.2.1 (hAction t1 t2)
      (hAction (u := fun k => -(ν ⬝ᵥ (R.A · k))) (fun s m => mem_stabilizer_iff3.1 (inv_mem (mem_stabilizer_iff3.2 (t1 s m)))) fun k => ?_)⟩,
      fun a => ⟨fun m => comp_injective4 (Rat.castHom ℂ) (by rw [modularAction, modularAction]; exact fU _ (ratVec_mem_span_iff.2 m)), fun e => or_iff_not_imp_right.2 fun n => ?_⟩⟩
    · rwa [comp_injective4 Complex.ofRealHom (x := reindexRat A.1 (reindexRat _ y)) (y := reindexRat _ y) (by
        rw [rc, rc]
        exact fU _ (PureShimura2.L.mem_rationalSpan_iff_forall_functional.2 fun φ => PureShimura2.L.mem_real_span_iff_rho_add_central.1 am.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)))]
    · rw [_root_.zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero _ hZetaNe), ← mulVec_smul, ← t2, mulVec_mulVec, t.inv_mul, one_mulVec]
    · have e' : t.1 *ᵥ ε *ᵥ (Rat.castHom ℂ ∘ a) = ε *ᵥ (Rat.castHom ℂ ∘ a) := by
        have p : b.J' * hMem8 (height_mul2 ℚ b.ι) = ε := termIndex b (.refl ℂ)
        rw [← p, ← mulVec_mulVec, mulVec_mulVec _ t.1, ← u.2, ← mulVec_mulVec]
        exact congrArg _ (by have := congrArg (Rat.castHom ℂ ∘ ·) e; simp only [modularAction] at this; exact this)
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 ((R.dec (ε *ᵥ (Rat.castHom ℂ ∘ a))).2 j)
      have := congrArg (R.π j *ᵥ ·) e'
      simp only [mulVec_mulVec _ (R.π j) t.1] at this
      rw [← (commutes_proj_of_commutes_ad R (fun s m => by rw [(mem_G_iff.1 g).1, t1 s m]) j).1, ← mulVec_mulVec, ← hs, mulVec_smul, t2, smul_comm] at this
      rw [← hs]
      exact by_contra fun z => n1 n ((hζ.zpow_eq_one_iff_dvd _).1 (smul_left_injective ℂ z (this.trans (one_smul _ _).symm)))
  choose A a1 a2 using this
  have quarterMin := b.quarterMin.2.2.1
  have h1 := scale2 le_rfl hq
  have hBSpec := b.quarterMin.2.1
  refine ⟨D₁, height_mul2 ℚ b.ι, Y, Y * (q * Y), R.m, fun j => (A j).1, b.quarterMin.1, n1, ⟨quarterMin.1.imp fun _ p => ⟨p.1, p.2.1.trans hBSpec, p.2.2⟩, quarterMin.2⟩,
    add_mul_mul_le_pow_succ h1 (scale2 (scale2 h1 (hD M F S q rk hSDeg hFLe hS)) hY), (a1 i).2.1, a1, fun a => ⟨fun m j => (a2 j a).1 m, fun h => ratVec_mem_span_iff.1 ?_⟩,
    mem_congruence_of_congr b hE hA hε⟩
  have m := mem_of_proj_vanish_or_mem R hBlockMono fun j => (a2 j a).2 (h j)
  obtain ⟨I, hI⟩ := exists_left_inverse2 quarterMin.2.1
  refine mem_of_proj_vanish_or_mem R hBlockMono fun j => or_iff_not_imp_right.2 fun n => ?_
  rw [← one_mulVec (_ *ᵥ _), ← cartan_eq_neg_one (Rat.castHom ℂ), ← hI, mul_supported, ← mulVec_mulVec]
  refine (congrArg _ (vec_eq_of_conj_proj_eq b fun σ => ?_)).trans (mulVec_zero _)
  have := (hBlockMem (conj_mem_degreeBlock σ m) j).resolve_right n
  rw [modularAction, mulVec_mulVec, ← (commutes_proj_of_commutes_ad R (fun s _ => lie_center_map_aut σ hε s) j).1, ← termIndex b, show σ ∘ Rat.castHom ℂ ∘ a = Rat.castHom ℂ ∘ a from
    funext fun _ => map_ratCast σ _, ← mulVec_mulVec, ← mulVec_mulVec] at this
  exact this.trans (mulVec_zero _).symm
end PureShimura2.PadicLevelBounds.CellAssignment
