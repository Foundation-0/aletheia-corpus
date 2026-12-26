/- Reading edition
Relates integer matrix maps to shifted unit lattices and decomposes growth rates to
compare Frobenius lift images and intersections with dimensions.
-/

module

public import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimatesPart2
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.Auxiliary.L.LocalMapDefectsAndReduction
public import P.Auxiliary.S.SaturatedSubmoduleGrowthRates
public import P.Auxiliary.L.LatticeGrowthRateViaShifts
public import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMapsPart2
public import P.Auxiliary.R.RelativeSizeCalculusDimension

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone PrimeCoordinates

theorem int_matrix_cast_from_cols2 (R : Type) [CommRing R] {ι ι' κ : Type} (a : Matrix κ ι ℤ) (b : Matrix κ ι' ℤ) :
    intMatrixCast R (Matrix.fromCols a b) = Matrix.fromCols (intMatrixCast R a) (intMatrixCast R b) := by
  ext i j
  cases j <;> rfl

theorem proj_left_eq_coordinate_matrix (ι κ : Type) [DecidableEq ι] [DecidableEq κ] : projLeft ι κ = coordinateMatrix ℤ (Sum.inl : ι → ι ⊕ κ) := by
  ext i j
  simp [projLeft, coordinateMatrix]

theorem int_matrix_cast_inl_eq (R : Type) [CommRing R] (ι κ : Type) [DecidableEq ι] [DecidableEq κ] :
    intMatrixCast R (projLeft ι κ) = coordinateMatrix R (Sum.inl : ι → ι ⊕ κ) := by
  ext i j
  simp [intMatrixCast, projLeft, coordinateMatrix]

theorem tensor_pow_one_eq_map_prime_smul {A : ArithmeticModel} (P : Nat.Primes) (κ : Type) [Fintype κ] [DecidableEq κ] :
    (A.pl P).T.scale2 1 ((A.pl P).T.o.pow κ) = ((A.pl P).T.o.pow κ).map (((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ)) := by
  have hmem : (A.pl P).T.o.pow κ ∈ (A.pl P).T.C κ := (Closed2.saturated_origin_pow_growth_rate (T := (A.pl P).T) (ι := κ)).1.1
  have hP : ((P : ℕ) : ℤ) ≠ 0 := by exact_mod_cast P.2.ne_zero
  rw [A.shiftOverlap P _ hmem _ hP]
  have h1 : padicValInt (P : ℕ) ((P : ℕ) : ℤ) = 1 := padicValInt.self P.2.one_lt
  rw [h1]
  norm_num

theorem rel_tensor_pow_one_ne_top (T : Closed2) {ι : Type} [Fintype ι] {B : T.Sub ι} (hB : B ≤ T.o.pow ι) :
    T.rel B (T.scale2 1 (T.o.pow ι)) ≠ ⊤ := by
  have h := (Closed2.saturated_origin_pow_growth_rate (T := T) (ι := ι)).1.rel_tensor_self (t := 1) zero_le_one
  refine ne_top_of_le_ne_top ?_ (T.rel_mono_left hB _)
  rw [h]
  exact ENNReal.ofReal_ne_top

theorem growth_map_frobenius_lift_le_dim {A : ArithmeticModel} (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.pl P).T.growthRate ((A.placeImage P S).map t) ≤ FiniteRankModel.size2 (M := (A.res P).M) ((A.red P S).map (intMatrixCast _ t)) := by
  set T := (A.pl P).T with hT
  set u : Matrix κ (ι ⊕ κ) ℤ := Matrix.fromCols t (((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ)) with hu
  set S₂ : A.M.Sub (ι ⊕ κ) := S.blockSum ⊤ with hS₂
  have hPCastRatNeZero : ((P : ℕ) : ℚ) ≠ 0 := by exact_mod_cast P.2.ne_zero
  have hmem : T.o.pow κ ∈ T.C κ := (Closed2.saturated_origin_pow_growth_rate (T := T) (ι := κ)).1.1
  have hMapSTwoEqTop : S₂.map (intMatrixCast ℚ u) = ⊤ := by
    refine le_antisymm le_top ?_
    rw [SubmoduleModel.Sub.le_iff_pointwise]
    intro z _
    rw [SubmoduleModel.Sub.mem_map2]
    refine ⟨Sum.elim 0 (((P : ℕ) : ℚ)⁻¹ • z), ?_, ?_⟩
    · rw [SubmoduleModel.Sub.mem_prod2]
      refine ⟨?_, ?_⟩
      · exact S.1.zero_mem
      · simp
    · rw [int_matrix_cast_from_cols2, arithmeticAction_fromCols]
      funext k
      simp only [Pi.add_apply, arithmeticAction_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, _root_.smul_zero,
        Finset.sum_const_zero, zero_add, Pi.smul_apply, _root_.smul_smul]
      rw [Finset.sum_eq_single k]
      · simp only [intMatrixCast, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
          Int.cast_natCast, mul_inv_cancel₀ hPCastRatNeZero, _root_.one_smul]
      · intro b _ hb
        simp only [intMatrixCast, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hb), smul_eq_mul,
          mul_zero, Int.cast_zero, zero_mul, _root_.zero_smul]
      · intro h
        exact absurd (Finset.mem_univ k) h
  have hCastPSmulOneZero : intMatrixCast (algClosureZMod P) (((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ)) = 0 := by
    ext i j
    simp only [intMatrixCast, Matrix.map_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul]
  have hReducedMapsEq : (A.red P S₂).map (intMatrixCast (algClosureZMod P) u) = (A.red P S).map (intMatrixCast (algClosureZMod P) t) := by
    rw [hS₂, A.red_add, ArithmeticModel.red_top, hu, int_matrix_cast_from_cols2, hCastPSmulOneZero, SubmoduleModel.Sub.map_blockSum_fromCols,
      SubmoduleModel.Sub.map_zero2, sup_bot_eq]
  have hLiftMap3 : (A.placeImage P S₂).map u = (A.placeImage P S).map t ⊔ T.scale2 1 (T.o.pow κ) := by
    rw [hS₂, A.blockSum3, ArithmeticModel.lift_top2, hu, SubmoduleModel.Sub.map_blockSum_fromCols, tensor_pow_one_eq_map_prime_smul]
  have key := (A.red_shift_bounds P u S₂).2
  rw [hMapSTwoEqTop, ArithmeticModel.red_top, ArithmeticModel.lift_top2, hReducedMapsEq, hLiftMap3] at key
  set Y := (A.placeImage P S).map t with hYDef
  set Z := (A.red P S).map (intMatrixCast (algClosureZMod P) t) with blockMatrix
  set tensorSub := T.scale2 1 (T.o.pow κ) with hPermDef
  have hY : Y ≤ T.o.pow κ := RelShift.map_le_pow_of_le t (A.pure2 P S).1.2.1
  have hπ : tensorSub ≤ T.o.pow κ := T.pow_le_pow_of_le 1 zero_le_one _ hmem
  have hRelJoinSplit : T.rel (T.o.pow κ) tensorSub = T.rel (T.o.pow κ) (Y ⊔ tensorSub) + T.rel Y tensorSub := by
    rw [T.rel_add le_sup_right (sup_le hY hπ), T.rel_sup_left]
  have hR1 : (A.res P).M.rel (⊤ : (A.res P).M.Sub κ) ⊥ =
      (A.res P).M.rel ⊤ Z + (A.res P).M.rel Z ⊥ := (A.res P).M.rel_add bot_le le_top
  have f2 : T.rel (T.o.pow κ) tensorSub ≠ ⊤ := rel_tensor_pow_one_ne_top T (le_refl (T.o.pow κ))
  have hResRelEq : (A.res P).M.rel (⊤ : (A.res P).M.Sub κ) ⊥ = T.rel (T.o.pow κ) tensorSub := by
    have e1 : FiniteRankModel.size2 (M := (A.res P).M) (⊤ : (A.res P).M.Sub κ) = T.growthRate (T.o.pow κ) := by
      rw [← ArithmeticModel.red_top P (A := A) (ι := κ), A.dim_red, ← (A.pure2 P ⊤).2, ArithmeticModel.lift_top2]
    have f1 := FiniteRankModel.rel_ne_top (M := (A.res P).M) (⊤ : (A.res P).M.Sub κ) ⊥
    rw [← ENNReal.toReal_eq_toReal_iff' f1 f2]
    exact e1
  have hb : T.rel (T.o.pow κ) (Y ⊔ tensorSub) ≠ ⊤ := ne_top_of_le_ne_top f2 (hRelJoinSplit ▸ le_self_add)
  have hle : T.rel Y tensorSub ≤ (A.res P).M.rel Z ⊥ := by
    have h : T.rel (T.o.pow κ) (Y ⊔ tensorSub) + T.rel Y tensorSub ≤ T.rel (T.o.pow κ) (Y ⊔ tensorSub) + (A.res P).M.rel Z ⊥ := by
      calc T.rel (T.o.pow κ) (Y ⊔ tensorSub) + T.rel Y tensorSub = (A.res P).M.rel ⊤ Z + (A.res P).M.rel Z ⊥ := by
            rw [← hRelJoinSplit, ← hResRelEq, hR1]
        _ ≤ T.rel (T.o.pow κ) (Y ⊔ tensorSub) + (A.res P).M.rel Z ⊥ := by gcongr
    exact (ENNReal.add_le_add_iff_left hb).1 h
  exact ENNReal.toReal_mono (FiniteRankModel.rel_ne_top _ _) hle

theorem tensor_pow_one_le_comap {A : ArithmeticModel} (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (t : Matrix κ ι ℤ) :
    (A.pl P).T.scale2 1 ((A.pl P).T.o.pow ι) ≤ ((A.pl P).T.scale2 1 ((A.pl P).T.o.pow κ)).comap2 t := by
  rw [tensor_pow_one_eq_map_prime_smul, tensor_pow_one_eq_map_prime_smul, ← SubmoduleModel.Sub.map_le_iff_le_comap2, SubmoduleModel.Sub.map_map2]
  have hc : t * (((P : ℕ) : ℤ) • (1 : Matrix ι ι ℤ)) = (((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ)) * t := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hc, ← SubmoduleModel.Sub.map_map2]
  exact SubmoduleModel.Sub.map_mono2 _ (RelShift.map_le_pow_of_le t le_rfl)

theorem growth_eq_map_add_inf_comap {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {X : T.Sub ι} (hX : T.isIntegralSaturated X)
    (t : Matrix κ ι ℤ) (hπ : T.scale2 1 (T.o.pow ι) ≤ (T.scale2 1 (T.o.pow κ)).comap2 t) :
    T.growthRate X = T.growthRate (X.map t) + T.growthRate (X ⊓ (T.scale2 1 (T.o.pow κ)).comap2 t) := by
  set tensorPowIota := T.scale2 1 (T.o.pow ι) with hIotaEq4
  set tensorPowKappa := T.scale2 1 (T.o.pow κ) with hPiKappa
  set W := X ⊓ tensorPowKappa.comap2 t with hW
  have h1 : X ⊓ tensorPowIota ≤ W := inf_le_inf_left X hπ
  have h2 : W ≤ X := inf_le_left
  have hsum : T.rel X tensorPowIota = T.rel (X.map t) tensorPowKappa + T.rel W tensorPowIota := by
    rw [← T.rel_refl X tensorPowIota, T.rel_add h1 h2, T.rel_refl X, T.rel_map_eq_rel_comap]
    congr 1
    apply T.rel_eq_of_inf_eq
    rw [← inf_assoc, inf_eq_left.2 h2]
  have hfin : T.rel X tensorPowIota ≠ ⊤ := rel_tensor_pow_one_ne_top T hX.2.1
  have ha : T.rel (X.map t) tensorPowKappa ≠ ⊤ := ne_top_of_le_ne_top hfin (hsum ▸ le_self_add)
  have hb : T.rel W tensorPowIota ≠ ⊤ := ne_top_of_le_ne_top hfin (hsum ▸ le_add_self)
  show (T.rel X tensorPowIota).toReal = (T.rel (X.map t) tensorPowKappa).toReal + (T.rel W tensorPowIota).toReal
  rw [hsum, ENNReal.toReal_add ha hb]

theorem growth_frobenius_inf_comap_le_dim {A : ArithmeticModel} (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.pl P).T.growthRate (A.placeImage P S ⊓ ((A.pl P).T.scale2 1 ((A.pl P).T.o.pow κ)).comap2 t) ≤
      FiniteRankModel.size2 (M := (A.res P).M) (A.red P S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast (algClosureZMod P) t) ⊥) := by
  set T := (A.pl P).T with hT
  set u' : Matrix κ (ι ⊕ κ) ℤ := Matrix.fromCols t (-(((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ))) with hu'
  set K : A.M.Sub (ι ⊕ κ) := S.blockSum ⊤ ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast ℚ u') ⊥ with hK
  have hA := growth_map_frobenius_lift_le_dim P (projLeft ι κ) K
  have hLiftEq5 : A.placeImage P K = (A.placeImage P S).blockSum (T.o.pow κ) ⊓ SubmoduleModel.Sub.comap2 u' ⊥ := by
    rw [hK, show S.blockSum ⊤ ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast ℚ u') ⊥ = ArithmeticModel.infKer u' (S.blockSum ⊤) from rfl,
      ArithmeticModel.lift_kernel P u' _, A.blockSum3, ArithmeticModel.lift_top2]
  have h1 : A.placeImage P S ⊓ (T.scale2 1 (T.o.pow κ)).comap2 t ≤ (A.placeImage P K).map (projLeft ι κ) := by
    letI : Module ℤ T.W := T.mod
    rw [hLiftEq5, SubmoduleModel.Sub.le_iff_pointwise]
    intro x hx
    have hxMemLeft : x ∈ (A.placeImage P S).1 := SubmoduleModel.Sub.le_iff_pointwise.1 inf_le_left hx
    have hxt : x ∈ ((T.scale2 1 (T.o.pow κ)).comap2 t).1 := SubmoduleModel.Sub.le_iff_pointwise.1 inf_le_right hx
    rw [SubmoduleModel.Sub.mem_comap2, tensor_pow_one_eq_map_prime_smul, SubmoduleModel.Sub.mem_map2] at hxt
    obtain ⟨y, hy, hyx⟩ := hxt
    rw [SubmoduleModel.Sub.mem_map2]
    refine ⟨Sum.elim x y, ?_, ?_⟩
    · have hm1 : Sum.elim x y ∈ ((A.placeImage P S).blockSum (T.o.pow κ)).1 := by
        rw [SubmoduleModel.Sub.mem_prod2]
        exact ⟨hxMemLeft, hy⟩
      have hOneLeMSq : Sum.elim x y ∈ (SubmoduleModel.Sub.comap2 u' (⊥ : T.Sub κ)).1 := by
        rw [SubmoduleModel.Sub.mem_comap2, arithmeticAction_fromCols]
        show act2 T.W t x + act2 T.W (-(((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ))) y ∈ (⊥ : T.Sub κ).1
        rw [arithmeticAction_neg_apply, hyx, add_neg_cancel]
        exact Submodule.zero_mem _
      rw [SubmoduleModel.Sub.val_inf]
      exact ⟨hm1, hOneLeMSq⟩
    · rw [proj_left_eq_coordinate_matrix, coordinateMatrix_action]
      rfl
  have h2 : (A.red P K).map (intMatrixCast (algClosureZMod P) (projLeft ι κ)) ≤
      A.red P S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast (algClosureZMod P) t) ⊥ := by
    have hK' := ArithmeticModel.red_inf_comap_le P u' (S.blockSum ⊤) ⊥
    rw [A.red_add, ArithmeticModel.red_top, ArithmeticModel.red_bot] at hK'
    refine (SubmoduleModel.Sub.map_mono2 _ hK').trans ?_
    rw [SubmoduleModel.Sub.le_iff_pointwise]
    intro x hx
    rw [SubmoduleModel.Sub.mem_map2] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    have hzMemLeft : z ∈ ((A.red P S).blockSum ⊤).1 := SubmoduleModel.Sub.le_iff_pointwise.1 inf_le_left hz
    have hz2 : z ∈ (SubmoduleModel.Sub.comap2 (intMatrixCast (algClosureZMod P) u') ⊥).1 := SubmoduleModel.Sub.le_iff_pointwise.1 inf_le_right hz
    rw [SubmoduleModel.Sub.val_inf]
    rw [SubmoduleModel.Sub.mem_prod2] at hzMemLeft
    rw [SubmoduleModel.Sub.mem_comap2, int_matrix_cast_from_cols2, arithmeticAction_fromCols] at hz2
    have hpr : act2 (A.res P).M.W (intMatrixCast (algClosureZMod P) (projLeft ι κ)) z = fun i => z (.inl i) := by
      rw [int_matrix_cast_inl_eq, coordinateMatrix_action]
    rw [hpr]
    have h0 : intMatrixCast (algClosureZMod P) (-(((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ))) = 0 := by
      ext i j
      simp only [intMatrixCast, Matrix.map_apply, Matrix.neg_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Int.cast_neg, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul, neg_zero]
    rw [h0, arithmeticAction_zero_apply, add_zero] at hz2
    have hOneLeMSq : (fun i => z (.inl i)) ∈ (SubmoduleModel.Sub.comap2 (intMatrixCast (algClosureZMod P) t) (⊥ : (A.res P).M.Sub κ)).1 := by
      rw [SubmoduleModel.Sub.mem_comap2]
      exact hz2
    exact ⟨hzMemLeft.1, hOneLeMSq⟩
  have hW : T.growthRate (A.placeImage P S ⊓ (T.scale2 1 (T.o.pow κ)).comap2 t) ≤ T.growthRate ((A.placeImage P K).map (projLeft ι κ)) :=
    ENNReal.toReal_mono (rel_tensor_pow_one_ne_top T (RelShift.map_le_pow_of_le _ (A.pure2 P K).1.2.1))
      (T.rel_mono_left h1 _)
  exact hW.trans (hA.trans ((FiniteRankModel.dim_strictMono (M := (A.res P).M)).monotone h2))

theorem dim_growth_frobenius_map_comparison {A : ArithmeticModel} (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    FiniteRankModel.size2 (M := (A.res P).M) ((A.red P S).map (intMatrixCast _ t)) = (A.pl P).T.growthRate ((A.placeImage P S).map t) := by
  apply le_antisymm
  · have hsplit := FiniteRankModel.dim_eq_map_add_ker (M := (A.res P).M) (intMatrixCast (algClosureZMod P) t) (A.red P S)
    have hrk := growth_eq_map_add_inf_comap (A.pure2 P S).1 t (tensor_pow_one_le_comap P t)
    have hk := growth_frobenius_inf_comap_le_dim P t S
    have hlg : FiniteRankModel.size2 (M := (A.res P).M) (A.red P S) = (A.pl P).T.growthRate (A.placeImage P S) := by
      rw [A.dim_red, (A.pure2 P S).2]
    linarith
  · exact growth_map_frobenius_lift_le_dim P t S

end ZeroEstimates
