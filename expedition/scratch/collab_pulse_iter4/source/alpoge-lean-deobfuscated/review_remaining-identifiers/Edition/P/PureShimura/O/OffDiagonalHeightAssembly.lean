/- Reading edition
Combines a weight-height estimate, a lattice kernel bound and an exception-rate estimate
to prove an assembled height statement with polynomially growing constants.
-/

import P.PureShimura.T.TaggedRowsPullbackAssembly
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.E.ExplicitModularApproximationStatements
import P.PureShimura.O.OppositeFlagPairingUniformBound
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.logDisc
open Matrix PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.SubdataAndModularForms.A
open NormedSpace (exp)
open W (isIrreducibleDatum IsTrivialOn realSquareMatrix reindexRat hasBoundedDenominator)
open EntrywiseAnalyticAt.P (base_point_mem_domain)
open Siegel2 (MatrixFamily toR intMatrixToReal2 IsInfinitesimallySymplectic)
variable {H D : Datum2} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {z : Vec2 D.n ℝ} {l l' : SquareMatrix D.n ℚ} {g : ℕ}
variable (s : FixedLocusEmbedding D l' H φ z)
include s
omit s
theorem offdiag_height_statement_holds (w : ReductionTheoryBounds) (hKernel10 : IntegralKernelBasisBounds) (exceptionRateNNReal : SmallPointNearFixedLocus) : approximableRestrictionExplicit := fun q' n g q => by
  obtain ⟨c₁, exceptionRateNNReal⟩ := exceptionRateNNReal n
  obtain ⟨c₂, hC2Bound⟩ := U.opposite_flag_pair_uniform_bound w hKernel10 n
  refine ⟨n * 2 + 1 + (2 * c₁ + 2) * c₂ + ⌈q'⌉₊, fun D l r τ B hDown s d C l' H φ z f i _ dl S ⟨o, hZeroBounded, hOneLeI, hDerivEval⟩ k => ?_⟩
  have h := equivariantEmbedding_of_sub S k
  have fx : ∀ y ∈ H.X, realMatrix φ *ᵥ y + z ∈ IsTrivialOn D (realSquareMatrix l') := fun y m => S.commutant_bound_of_pow_sub.subset ⟨y, m, rfl⟩
  obtain ⟨⟨f1, f2⟩, hFirstSpec, hSecondSpec⟩ := fixed_of_fixedSet_subset S f, fixed_of_fixedSet_subset S subset_rfl
  choose e e0 e1 e2 using C.inv.2.2.2.1
  choose R hR using fun i a b => ((e2 i a b).trans (Finset.dvd_prod_of_mem e (Finset.mem_univ i)))
  have hProdPos : 0 < ∏ i, e i := Finset.prod_pos fun i _ => e0 i
  have hProdLe : ∏ i, e i ≤ (B + 2) ^ n := (Finset.prod_le_pow_card _ _ (B + 2) fun i _ => (e1 i).trans (by omega)).trans
    (Nat.pow_le_pow_right (by omega) (by simpa using hDown))
  generalize ∏ i, e i = E at hR hProdPos hProdLe
  replace hR : ∀ i a b, (E : ℚ) * r i a b = (R i a b * (r i a b).num : ℤ) := fun i a b => by
    rw [hR i a b]; push_cast; rw [mul_right_comm, Rat.den_mul_eq_num, mul_comm]
  have hPowMono : ∀ {a b}, a ≤ b → (B + 2) ^ a ≤ (B + 2) ^ b := Nat.pow_le_pow_right (by omega)
  have hBLePow : B ≤ (B + 2) ^ 1 := by simp
  obtain ⟨ζ, Z, hTraceOrthBounds, hTopGram, hThreeTermRatio⟩ := C.lieCenter
  obtain ⟨y, hOneLeY, y2, -⟩ := exceptionRateNNReal D B hDown s d B l' _ i dl (fx _ base_point_mem_domain)
  obtain ⟨v, a, a1, a2⟩ := hC2Bound D B hDown s d ((B + B + 2) ^ c₁ + B) ![l, l'] y (by positivity) (Fin.forall_fin_two.2
    ⟨⟨C.inv.1, GaloisTransferData.denomBound_mono C.inv.2.2.1 le_add_self, (f hOneLeY).2⟩, i, GaloisTransferData.denomBound_mono dl le_add_self, hOneLeY.2⟩) (GaloisTransferData.spreadGain_mono y2 le_self_add)
  simp only [Fin.forall_fin_two, cons_val_zero, cons_val_one] at a1 a2
  let ρ : Vec2 D.n ℝ →ₗ[ℝ] MatrixFamily g ℝ := Fintype.linearCombination ℝ fun k => toR (r k)
  have A1 : ∀ j, ∃ A : MatrixFamily g ℤ, intMatrixToReal2 A = (E : ℝ) • ρ (frameZeroSet (a j)) := fun j => ⟨of fun b c => ∑ i, a j i * (R i b c * (r i b c).num),
    Matrix.ext fun b c => by
      simp only [ρ, intMatrixToReal2, toR, Fintype.linearCombination_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, of_apply, smul_eq_mul,
        Finset.mul_sum, Int.cast_sum, Int.cast_mul (a j _)]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm]; exact congrArg₂ _ (Rat.cast_intCast _).symm (by exact_mod_cast (hR i b c).symm)⟩
  choose A A1 using A1
  have cm : ∀ j u, realSquareMatrix l *ᵥ u = u → realSquareMatrix l' *ᵥ u = u → intMatrixToReal2 (A j) * ρ u = ρ u * intMatrixToReal2 (A j) := fun j u p p' => by
    have := (C.lie u _ p (a1 j).1.1.2).2
    rw [(a2 u ⟨p, p'⟩).1 j, show taggedConsistencyRows D r 0 = 0 from ρ.map_zero, sub_eq_zero] at this
    rw [A1, smul_mul_assoc, mul_smul_comm]; exact congrArg _ this.symm
  have hCommOfCast : ∀ M N : MatrixFamily g ℤ, intMatrixToReal2 M * intMatrixToReal2 N = intMatrixToReal2 N * intMatrixToReal2 M → M * N = N * M := fun M N e => Matrix.map_injective
    (Int.cast_injective (α := ℝ)) ((Matrix.map_mul (f := Int.castRingHom ℝ)).trans (e.trans (Matrix.map_mul (f := Int.castRingHom ℝ)).symm))
  have hZCommA : ∀ M ∈ Z, ∀ j, M * A j = A j * M := fun M m j => hCommOfCast _ _ (by
    rw [A1, smul_mul_assoc, mul_smul_comm]; exact congrArg _ ((hTopGram M m).2.2.2 _ (a1 j).1.1.2))
  have nn : ∀ y v, hPolar D (realMatrix φ *ᵥ y + z) (realMatrix φ *ᵥ v) = q' * hPolar H y v := fun y v => by
    rw [hPolar, ← vecMul_transpose _ v, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec,
      show (realMatrix φ)ᵀ * D.twistedKillingForm (realMatrix φ *ᵥ y + z) * realMatrix φ = _ from h.extendModuli y, smul_mulVec, dotProduct_smul]; rfl
  refine ⟨⟨⟨by simp, rfl, by simp, fun y m => by simpa using m⟩, mul_one _, ⟨1, one_pos, hPowMono (Nat.zero_le _), fun i j => by
    rw [one_apply]; split_ifs <;> rfl⟩, fun k => ⟨E, hProdPos, hProdLe.trans (hPowMono (by omega)), fun b c => ?_⟩, mul_pos C.inv.2.2.2.2 (hqSuccPos S k)⟩,
    fun x x' _ _ => ?_, ⟨ζ + (2 : ℝ) • ρ z, Z ∪ Set.range A, add_mem (Submodule.span_mono (Set.image_mono Set.subset_union_left) hTraceOrthBounds)
      (Submodule.smul_mem _ _ (Submodule.mem_comap.1 (Submodule.span_le.2 ?_ ((a2 z ⟨f2, hSecondSpec⟩).2 fun j => exists_level_separating_family S i (a1 j).1.2.1)))), ?_,
      fun y m => ⟨(hThreeTermRatio _ (f (fx y m.1))).1, ?_⟩⟩, fun y m u _ => ⟨?_, fun t => ?_⟩⟩
  · obtain rfl : o = 1 := by omega
    rw [← Int.natCast_dvd_natCast, show (∑ i, φ i k • r i) b c = Rat.divInt (∑ i, (φ i k).num * (R i b c * (r i b c).num)) E by
      rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast hProdPos.ne'), Matrix.sum_apply, Finset.sum_mul, Int.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Int.cast_mul, ← hR, Rat.coe_int_num_of_den_eq_one (Nat.dvd_one.1 (hDerivEval i k))]; simp; ring]
    exact Rat.den_dvd _ _
  · simp only [tagged_rows_pullback, ← intertwines_mulVec (h.hom x)]
    exact C.lie _ _ (f1 x) (f1 x')
  · rintro _ ⟨j, rfl⟩
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hProdPos.ne' : (E : ℝ) ≠ 0)).1 (Submodule.subset_span ⟨_, .inr ⟨j, rfl⟩,
      (A1 j).trans (ρ.map_smul _ _).symm⟩)
  · rintro M (m | ⟨j, rfl⟩)
    · exact ⟨(hTopGram M m).1.trans (Nat.cast_le.2 (hBLePow.trans (hPowMono (by omega)))), (hTopGram M m).2.1, by
        rintro N (t | ⟨j, rfl⟩); exacts [(hTopGram M m).2.2.1 N t, hZCommA M m j], fun x _ => tagged_rows_pullback r x ▸ (hTopGram M m).2.2.2 _ (f1 x)⟩
    obtain ⟨p1, p2⟩ := symplectic_of_cast_and_trace (A := A j) (by
      rw [A1, IsInfinitesimallySymplectic, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add]
      exact smul_eq_zero_of_right _ (C.lie _ _ (a1 j).1.1.2 f2).1)
    refine ⟨Int.cast_le (R := ℝ).1 ?_, p1, ?_, fun x _ => tagged_rows_pullback r x ▸ cm j _ (f1 x) (hFirstSpec x)⟩
    · have t := ((C.trace_height_bound y (f hOneLeY) _ (a1 j).1.1.2).2 ((a2 y ⟨(f hOneLeY).2, hOneLeY.2⟩).1 j)).trans (mul_le_mul_of_nonneg_left (a1 j).2 B.cast_nonneg)
      rw [p2, A1, smul_pow, trace_smul, ← smul_neg, smul_eq_mul]
      refine (mul_le_mul_of_nonneg_left t (sq_nonneg _)).trans ?_
      have u : (B + B + 2) ^ c₁ ≤ (B + 2) ^ (2 * c₁) := (Nat.pow_le_pow_left (by nlinarith) _).trans_eq (pow_mul _ 2 _).symm
      have : E ^ 2 * (B * (B + ((B + B + 2) ^ c₁ + B) + 2) ^ c₂) ≤ _ := (Nat.mul_le_mul (Nat.pow_le_pow_left hProdLe 2) (Nat.mul_le_mul hBLePow
        (Nat.pow_le_pow_left (show _ ≤ (B + 2) ^ (2 * c₁ + 2) by
          rw [pow_add]; nlinarith [Nat.le_mul_of_pos_right B (show 0 < (B + 2) ^ (2 * c₁) by positivity), Nat.one_le_pow (2 * c₁) (B + 2)
            (by omega), Nat.zero_le (B * B * (B + 2) ^ (2 * c₁))]) _))).trans
        ((le_of_eq (by rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← add_assoc])).trans (hPowMono (Nat.le_add_right _ ⌈q'⌉₊)))
      exact_mod_cast this
    · rintro N (t | ⟨j', rfl⟩)
      exacts [(hZCommA N t j).symm, hCommOfCast _ _ (by rw [A1 j', mul_smul_comm, smul_mul_assoc, cm j _ (a1 j').1.1.2 (a1 j').1.2.2])]
  · rw [tagged_rows_pullback]
    exact (hThreeTermRatio _ (f (fx y m.1))).2.trans ((congrArg ((2 : ℝ) • · + ζ) (ρ.map_add _ _)).trans (by
      rw [smul_add, add_assoc, add_comm _ ζ]; rfl))
  · rintro ⟨u, rfl⟩
    rw [tagged_rows_pullback, mulVecLin_apply, (C.trace_height_bound _ (f (fx y m.1)) _ (f1 _)).1 ⟨_, intertwines_mulVec (h.ad_affine_intertwines y) u⟩, nn, Rat.cast_mul, mul_assoc]
  · rw [tagged_rows_pullback]
    refine ((C.trace_height_bound _ (f (fx y m.1)) _ (f1 _)).2 (by rw [intertwines_mulVec (h.ad_affine_intertwines y), t, mulVec_zero])).trans ?_
    rw [nn, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (show (q' : ℝ) ≤ (⌈q'⌉₊ : ℕ) by exact_mod_cast Nat.le_ceil q')
      B.cast_nonneg).trans ?_) (GaloisTransferData.domainPairMatrix_nonneg m.1 u)
    exact_mod_cast (Nat.mul_le_mul hBLePow (GaloisTransferData.scale_le_level_bound _ B)).trans ((pow_add _ _ _).ge.trans (hPowMono (by omega)))
end PureShimura2.ModularFunctionBounds.logDisc
