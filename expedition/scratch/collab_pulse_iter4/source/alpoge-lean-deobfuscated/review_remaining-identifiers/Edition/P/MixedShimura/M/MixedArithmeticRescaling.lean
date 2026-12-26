/- Reading edition
Relates rank structures of rescaled lattice points, finds nonvanishing compatible theta
coefficients, reduces integer matrix actions modulo a digit bound, and assembles the mixed
arithmetic bound statements.
-/

import P.Siegel.T.ThetaDualLatticeBound
import P.Siegel.P.PolynomialGrowthAndVandermondeBounds
import P.MixedShimura.R.RankStructureAndGaloisThetaTwists
import P.MixedShimura.E.EffectiveSymplecticProductReduction
import P.MixedShimura.T.ThetaCoordinateValuationBounds

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.K
open Matrix Complex Siegel2
open Siegel2.uniformHeightOrSubspace (AuxVar2 toFamily2 signMatrix basisThreePointLimit intToComplex IsCharacteristicCover)
open MixedShimura2.MixedArithmeticBounds (thetaFourierTerm supCoordinateValuation RulePiece)
open Siegel2.FrobeniusProjectiveFiltration (encodedChartWitness)
variable {g r M : ℕ}

theorem optimal_statement_holds : PointedDifferentialAlgebra.LevelCompatibilityFromExt := by
  rintro ⟨-, -, -, -, -, ⟨-, -, -, good, hActivityWeight, gc⟩, -, hComp, -⟩ g
  obtain ⟨M₀, p, h⟩ := good g
  refine ⟨M₀, p, fun M hM hDiv r T k σ ⟨hT, _, hz, hk⟩ hσ => ?_⟩
  obtain ⟨c, 𝒯, G⟩ := h M hM hDiv
  have B := hActivityWeight g r M c 𝒯 G
  obtain ⟨T₁, u, m, -, -, s, s0, hs⟩ := gc g r M hM G.is_galois_of_algebraic_alg_closed σ (by
    rw [Siegel2.IsKeyConsistent.thetaComparison_eq_pow_four, map_pow]; exact congrArg (· ^ 4) (hσ _ hz)) T hT
  obtain ⟨c₀, n0⟩ := (B.off T hT).2 none
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, e⟩ := B.sep T₁ m.tgt T hT ⟨_, div_ne_zero n0 (mul_ne_zero s0 n1), funext fun c => by
    have := hσ _ (hk c (none, c₀))
    rw [map_div₀, div_eq_div_iff n1 n0] at this
    rw [hs, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  obtain ⟨ε, e0, e1, e2⟩ : ∃ ε : SubFamily (g + r), FixesLowVectors ε ∧ CongruentMod (2 * M) (castBlock ε.1) 1 ∧ act2 γ.1 T₁ = act2 ε.1 T₁ := by
    obtain a | ⟨rfl, a⟩ := (B.hLiftCongr γ hγ).1
    · exact ⟨γ, ((B.mem γ).1 hγ).1, a, rfl⟩
    · exact ⟨⟨-γ.1, SymplecticGroup.neg_mem γ.2⟩, fun j => j.elim0, IsKeyConsistent.nearInteger_neg_of_neg_one a, (IsKeyConsistent.action_neg2 _ _).symm⟩
  have hArithmeticAction : GaloisThetaTransport2 σ T (act2 ε.1 T₁) fun N => ε.1 * u N := ((hComp g r).1 _ _ _ _ m).2.1 _ _ _
    ((hComp g r).2 ε e0 (CongruenceAndGaloisLifting.matrix_congr_of_dvd (G.grading_rep.2.1.mul_left 2) e1) T₁ m.tgt)
  exact ⟨_, (e.trans e2).symm ▸ hArithmeticAction⟩

theorem rank_structure_of_scaled_point (b1 : hBOne) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) {N : ℕ} (hN : 0 < N) (x : SymplecticIndex g → ℤ) (m : Fin r → ℤ) :
    thetaFourierTerm T (ThetaMatrixArithmetic.survives N x) m = rankStructure T fun i => ((toGeometricPoint3 x + up (-(N : ℤ) • m) : AuxVar2 (g + r)) i : ℚ) / N := by
  have hNCastNe : (N : ℚ) ≠ 0 := by positivity
  have := ((b1 g r).1 T hT).1 (fun i => x i / N) 0 fun l => m l
  simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Pi.zero_apply, Rat.cast_zero] at this
  rw [show (fun _ : Fin r => (0 : ℂ)) = 0 from rfl, add_zero] at this
  refine this.symm.trans (congrArg (rankStructure T) (ext_of_four_parts (fun i => by simp [e3, up]) (fun i => by simp [e3, up])
    (fun i => by simp [e3, up]) fun i => ?_))
  simp [e3, up]; field_simp

theorem rank_structure_rescale {q : ℕ} (hq : 0 < q) (N : ℕ) (T : CoordinateFamily (g + r)) (a : AuxVar2 (g + r)) :
    (rankStructure T fun i => (a i : ℚ) / N) = rankStructure T fun i => (((q : ℤ) • a : AuxVar2 (g + r)) i : ℚ) / (q * N : ℕ) := by
  have : (q : ℚ) ≠ 0 := by positivity
  congr 1; funext i
  simp only [Pi.smul_apply, smul_eq_mul]; push_cast
  rw [mul_div_mul_left _ _ this]

theorem exists_compatible_nonzero_coeff (h4 : 4 ∣ M) (hM : 0 < M) (c₀ : LayeredIndex g M) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r)
    (n0 : MixedShimura2.co M T (none, c₀) ≠ 0) (o : UpperIndex r) (m : AuxVar2 g) : ∃ c : LayeredIndex g M, Siegel2.uniformHeightOrSubspace.SchemeClass m c ∧ MixedShimura2.co M T (o, c) ≠ 0 := by
  obtain ⟨q, hq⟩ := h4
  have S := theta_axioms_of_mem IsKeyConsistent.theta_value_property_holds (Nat.mul_pos hM one_pos) c₀ hT n0
  obtain ⟨e, he⟩ := S.nz ((-(4 * (M * (1 : ℕ))) : ℤ) • up (pairIndicator3 o) + (M : ℤ) • toGeometricPoint3 m)
  have : ∀ i, ∃ (c : Fin 4) (k : ℤ), m i + 2 * e i = (c : ℕ) + 4 * k := fun i =>
    ⟨⟨((m i + 2 * e i) % 4).toNat, by omega⟩, (m i + 2 * e i) / 4, by simp only; omega⟩
  choose c k h using this
  have hq' : (M : ℤ) = 4 * q := by exact_mod_cast hq
  let c' : LayeredIndex g M := fun i => ⟨q * c i, (Nat.mul_lt_mul_of_pos_left (Fin.is_lt _) (by omega)).trans_eq (by omega)⟩
  have hc : ∀ i, ((c' i : ℕ) : ℤ) = q * (c i : ℕ) := fun i => Nat.cast_mul _ _
  refine ⟨c', fun i => ⟨e i - 2 * k i, by rw [hc, hq']; linear_combination (-4 * q : ℤ) * h i⟩, fun z => he ?_⟩
  have := S.remaining_condition ((-(4 * (M * (1 : ℕ))) : ℤ) • up (pairIndicator3 o) + (4 * (1 : ℕ) : ℤ) • toGeometricPoint3 fun i => ((c' i : ℕ) : ℤ)) k
  rw [scaled_value_eq_normalized_coefficient hM one_pos, F.embed2, z, zero_div, mul_zero] at this
  refine Eq.trans (congrArg _ ?_) this
  simp only [add_assoc, ← embed_zsmul, ← to_geometric_point_add]
  congr 2; funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc]; push_cast
  rw [hq']; linear_combination (4 * q : ℤ) * h i

theorem exists_subset_of_nonzero_coefficients (h4 : 4 ∣ M) (hM : 0 < M) (c₀ : LayeredIndex g M) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r)
    (n0 : MixedShimura2.co M T (none, c₀) ≠ 0) : ∃ U, isCoveringSet U ∧ ∀ c ∈ U, MixedShimura2.co M T c ≠ 0 := by
  classical
  choose f f1 f2 using fun e => exists_compatible_nonzero_coeff h4 hM c₀ hT n0 none (basisThreePointLimit e)
  refine ⟨Finset.univ.filter fun c => MixedShimura2.co M T c ≠ 0, ⟨⟨Finset.univ.image f, ⟨?_, fun a => ?_⟩, fun c hc => ?_⟩,
    fun o => (exists_compatible_nonzero_coeff h4 hM c₀ hT n0 o 0).imp fun c h => by simpa using h.2⟩, fun c hc => (Finset.mem_filter.1 hc).2⟩
  · rw [Finset.card_image_of_injective _ fun e e' h => funext fun i => Fin.ext ?_]
    · simp [pow_add, ← mul_pow]
    · obtain ⟨k, hk⟩ := f1 e i
      obtain ⟨k', hk'⟩ := f1 e' i
      rw [h] at hk
      have : basisThreePointLimit e i - basisThreePointLimit e' i = 2 * (k' - k) := mul_left_cancel₀ (Nat.cast_ne_zero.2 hM.ne' : (M : ℤ) ≠ 0)
        (by linear_combination hk' - hk)
      have a := (e i).2
      have b := (e' i).2
      simp only [basisThreePointLimit] at this
      omega
  · refine ⟨_, Finset.mem_image_of_mem f (Finset.mem_univ fun i => ⟨(a i % 2).toNat, by omega⟩), fun i => ?_⟩
    obtain ⟨k, hk⟩ := f1 (fun i => ⟨(a i % 2).toNat, by omega⟩) i
    have : basisThreePointLimit (fun i => (⟨(a i % 2).toNat, by omega⟩ : Fin 2)) i = a i - 2 * (a i / 2) := by simp only [basisThreePointLimit]; omega
    exact ⟨k - a i / 2, by rw [this] at hk; linear_combination hk⟩
  · obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hc
    simpa using f2 e

theorem map_sum_le_pow_card_mul {Γ ι : Type} [LinearOrderedCommGroupWithZero Γ] {ν : ℂ →*₀ Γ} {t γ : Γ} (h : RulePiece ν t) (s : Finset ι)
    {f : ι → ℂ} (hf : ∀ i, ν (f i) ≤ γ) : ν (∑ i ∈ s, f i) ≤ t ^ s.card * γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, pow_succ', mul_assoc]
    exact (h.2 _ _).trans (mul_le_mul' le_rfl (max_le ((hf i).trans (le_mul_of_one_le_left' (one_le_pow₀ h.1))) ih))

theorem mixed_bounds_first_holds : MixedArithmeticBounds.EvaluationBoundFromTransfer := by
  rintro ⟨-, -, -, -, -, ⟨-, b1, -⟩, -⟩ tr - g
  obtain ⟨e, gb⟩ := exists_theta_valuation_growth IsKeyConsistent.theta_value_property_holds tr
  refine ⟨(Fintype.card (SymplecticIndex g → Fin 2) + (g + 1)) * e, fun r M h4 hM T hT c₀ n0 N n x m hN hm Γ _ ν t hp => ?_⟩
  rw [← (((b1 g r).1 T hT).2.2.2 M (none, c₀)).2] at n0 ⊢
  obtain ⟨p, hR⟩ := @Finite.exists_max _ _ _ ⟨(0, (none, c₀), (none, c₀))⟩ _
    fun p : Fin 2 × PreservesUpper g r M × PreservesUpper g r M => ν (![1, 1 / 2] p.1 * coordinateRatio (MixedShimura2.co M T) p.2)
  obtain ⟨R, hREq⟩ : ∃ R, R = ν (![1, 1 / 2] p.1 * coordinateRatio (MixedShimura2.co M T) p.2) := ⟨_, rfl⟩
  rw [← hREq] at hR
  have hCoordRatioLe : ∀ a b, ν (MixedShimura2.co M T a / MixedShimura2.co M T b) ≤ R := fun a b => (congrArg ν (one_mul _).symm).trans_le (hR (0, a, b))
  have r1 : 1 ≤ R := by have := hCoordRatioLe (none, c₀) (none, c₀); rwa [div_self n0, map_one] at this
  have r2 : ν (1 / 2) ≤ R := (congrArg ν (by simp [coordinateRatio, n0])).trans_le (hR (1, (none, c₀), (none, c₀)))
  have relativeMass : 0 < M * N := Nat.mul_pos hM hN
  have := (gb g r M c₀ h4 hM T hT n0 N hN Γ ν ⊤ (R ^ g * t ^ Fintype.card (SymplecticIndex g → Fin 2)) R
    (one_le_mul (one_le_pow₀ r1) (one_le_pow₀ hp.1)) r1 (fun _ => trivial)
    (fun k => ⟨trivial, (pow_eq_one_iff_of_nonneg zero_le' (n := 32 * (M * N) ^ 2) (by positivity)).1 (by
      rw [← map_pow, root_of_unity_pow_eq_one2 relativeMass, map_one])⟩) (fun x _ y _ => map_mul _ x y) (fun x _ f _ e => by
      obtain ⟨i, hi⟩ := Finite.exists_max fun i => ν (f i)
      refine ⟨i, ?_⟩
      rw [show x = (1 / 2) ^ g * ∑ i, f i by rw [← e, ← mul_assoc, ← mul_pow]; simp, map_mul, map_pow, mul_assoc]
      exact mul_le_mul' (pow_le_pow_left' r2 g) (map_sum_le_pow_card_mul hp _ hi)) (fun a => by
      obtain ⟨m, hm⟩ := (theta_axioms_of_mem IsKeyConsistent.theta_value_property_holds relativeMass c₀ hT n0).nz a
      exact ⟨(2 : ℤ) • m, (map_ne_zero ν).2 (by rwa [embed_zsmul, ← mul_smul, mul_comm _ (2 : ℤ)])⟩) (fun c => hCoordRatioLe _ _)
    ((exists_subset_of_nonzero_coefficients h4 hM c₀ hT n0).imp fun U h => ⟨h.1, fun c hc => le_of_eq_of_le (by
      rw [← map_mul, F.embed2, div_mul_div_cancel₀ (h.2 c hc), div_self n0, map_one]) (mul_le_mul' (hCoordRatioLe (none, c₀) c) le_rfl)⟩)
    ((M : ℤ) • ((4 : ℕ) : ℤ) • (toGeometricPoint3 x + up (-(N : ℤ) • m))) n (sum_abs_upper_tail_zsmul_le M (by
      simp only [Pi.smul_apply, Pi.add_apply, geometric_point_inr_nat_add, up, Sum.elim_inr, Fin.addCases_right, zero_add, smul_eq_mul, abs_mul,
        abs_neg, Nat.abs_cast, ← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg N)) (by norm_num)))).1
  rw [truncated_theta_smul_eq hM, IsKeyConsistent.truncatedPower_eq_ratio, ← rank_structure_rescale four_pos, ← rank_structure_of_scaled_point b1 hT hN, ← mul_assoc, ← pow_succ', mul_pow, ← pow_mul,
    ← pow_mul, mul_comm] at this
  refine Finset.sup_le fun i _ => ?_
  rw [Subsingleton.elim i 0, mul_assoc]
  refine this.trans (mul_le_mul' (pow_le_pow_right₀ hp.1 (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    ((pow_le_pow_right₀ r1 (Nat.mul_le_mul_right _ (Nat.le_add_left _ (Fintype.card (SymplecticIndex g → Fin 2))))).trans ?_))
  rw [hREq, ← map_pow]
  exact Finset.le_sup (f := fun p : Fin 2 × PreservesUpper g r M × PreservesUpper g r M => ν ((![1, 1 / 2] p.1 * coordinateRatio (MixedShimura2.co M T) p.2) ^ _))
    (Finset.mem_univ p)

open Classical in
def mulVecFixingUpperTail {K : ℕ} (d : SymplecticIndex (g + r) × SymplecticIndex (g + r) → Fin K) (a : AuxVar2 (g + r)) : AuxVar2 (g + r) := fun i =>
  if ∃ j, i = .inr (Fin.natAdd g j) then a i else ((Matrix.of fun i j => ((d (i, j)).1 : ℤ)) *ᵥ a) i

theorem exists_digit_reduction {K : ℕ} (K0 : 0 < K) {A : MatrixFamily (g + r) ℤ}
    (row : ∀ j, A (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1) :
    ∃ d : SymplecticIndex (g + r) × SymplecticIndex (g + r) → Fin K, ∀ a, (∀ i, (K : ℤ) ∣ (A *ᵥ a) i - mulVecFixingUpperTail d a i) ∧ IsKeyConsistent.segmentProfile (A *ᵥ a) = IsKeyConsistent.segmentProfile (mulVecFixingUpperTail d a) := by
  have exists_injective_family_of_distinct_fibers : ∀ x : ℤ, 0 ≤ x % K := fun x => Int.emod_nonneg _ (by positivity)
  refine ⟨fun p => ⟨(A p.1 p.2 % K).toNat, (Int.toNat_lt (exists_injective_family_of_distinct_fibers _)).2 (Int.emod_lt_of_pos _ (by positivity))⟩,
    fun a => ⟨fun i => ?_, (IsKeyConsistent.tail_mulVec_eq row a).trans (funext fun j => (if_pos ⟨j, rfl⟩).symm)⟩⟩
  rw [mulVecFixingUpperTail]
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    exact ⟨0, by rw [mul_zero, sub_eq_zero]; exact congrFun (IsKeyConsistent.tail_mulVec_eq row a) j⟩
  · refine FrobeniusInputs.dvd_mulVec_sub_of_congr (fun i j => ?_) a i
    rw [Matrix.sub_apply, of_apply, Int.toNat_of_nonneg (exists_injective_family_of_distinct_fibers _)]
    exact Int.dvd_self_sub_emod

theorem mixed_bounds_second_holds : MixedArithmeticBounds.EvaluationFieldBoundFromExt := by
  rintro ⟨-, -, -, -, -, ⟨-, b1, -⟩, -⟩ g r M hM
  classical
  obtain ⟨c, hc⟩ := ((encodedChartWitness.const 2).mul (encodedChartWitness.id2.pow 2)).mul (((encodedChartWitness.const 2).mul (((encodedChartWitness.const M).mul encodedChartWitness.id2).pow 2)).pow
    (Fintype.card (SymplecticIndex (g + r) × SymplecticIndex (g + r))))
  refine ⟨c, fun T k _ N 𝓜 hN mk => ?_⟩
  have hT := (mk (RingEquiv.refl ℂ) fun _ _ => rfl).choose_spec.src
  have relativeMass : 0 < M * N := Nat.mul_pos hM hN
  have p2 : 0 < 2 * N ^ 2 := by positivity
  have : NeZero (2 * N ^ 2) := ⟨p2.ne'⟩
  have pr := FrobeniusInputs.isPrimitiveRoot_ex_inv p2
  let s : AuxVar2 (g + r) → ℂ := fun a => rankStructure T fun i => (a i : ℚ) / (M * N : ℕ)
  let κ := LayeredIndex g M × (SymplecticIndex g → Fin (2 * N ^ 2)) × 𝓜
  let a₁ : κ → AuxVar2 (g + r) := fun p => (M : ℤ) • (toGeometricPoint3 (fun i => ((p.2.1 i : ℕ) : ℤ)) + up (-(N : ℤ) • p.2.2.1))
  let a₀ : κ → AuxVar2 (g + r) := fun p => (N : ℤ) • IsKeyConsistent.charVector (none, p.1)
  obtain ⟨k', fd, le, rk, mem⟩ := ThetaMatrixArithmetic.paired_row_product_of_base_input ThetaMatrixArithmetic.exists_galois_enclosure_with_lifts k (Option κ)
    (fun o => o.elim (ex (1 / (2 * N ^ 2 : ℕ))) fun p => s (a₁ p) / s (a₀ p))
    (Finset.univ.image fun (d : Fin (2 * N ^ 2) × (SymplecticIndex (g + r) × SymplecticIndex (g + r) → Fin (2 * (M * N) ^ 2))) o =>
      o.elim (ex (1 / (2 * N ^ 2 : ℕ)) ^ d.1.1) fun p => s (mulVecFixingUpperTail d.2 (a₁ p)) / s (mulVecFixingUpperTail d.2 (a₀ p))) fun σ hσ => by
    obtain ⟨u, m⟩ := mk σ hσ
    obtain ⟨z, z0, hz⟩ := m.val
    obtain ⟨d, hd⟩ := exists_digit_reduction (K := 2 * (M * N) ^ 2) (by positivity) (m.row (2 * (M * N) ^ 2))
    have e : ∀ a, σ (s a) = z * s (mulVecFixingUpperTail d a) := fun a =>
      (hz _ _ (by positivity) dvd_rfl a).trans (congrArg _ (IsKeyConsistent.target_matches hT.1 relativeMass (hd a).1 (hd a).2))
    obtain ⟨i, hi, hRootPowEq⟩ := pr.eq_pow_of_pow_eq_one (ξ := σ (ex (1 / (2 * N ^ 2 : ℕ)))) (by
      rw [← map_pow, pr.pow_eq_one, map_one])
    refine Finset.mem_image.2 ⟨(⟨i, hi⟩, d), Finset.mem_univ _, funext fun o => ?_⟩
    cases o with
    | none => exact hRootPowEq
    | some p => simp only [Option.elim_some]; rw [map_div₀, e, e, mul_div_mul_left _ _ z0]
  refine ⟨k', fd, le, rk.trans (Nat.mul_le_mul_left _ (Finset.card_image_le.trans (le_trans ?_ (hc (N + 2) (by omega))))),
    mem none, fun c₀ x m hm => ?_⟩
  · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    beta_reduce
    gcongr <;> omega
  · have exists_injective_family_of_distinct_fibers : ∀ x : ℤ, 0 ≤ x % (2 * N ^ 2 : ℕ) := fun x => Int.emod_nonneg _ (by positivity)
    let x' : SymplecticIndex g → Fin (2 * N ^ 2) := fun i => ⟨(x i % (2 * N ^ 2 : ℕ)).toNat,
      (Int.toNat_lt (exists_injective_family_of_distinct_fibers _)).2 (Int.emod_lt_of_pos _ (by positivity))⟩
    have d : ∀ i, ((2 * N ^ 2 : ℕ) : ℤ) ∣ x i - (x' i : ℕ) := fun i => by
      rw [Int.toNat_of_nonneg (exists_injective_family_of_distinct_fibers _)]; exact Int.dvd_self_sub_emod
    clear_value x'
    choose y hy using d
    rw [← (((b1 g r).1 T hT).2.2.2 M (none, c₀)).2, rank_structure_of_scaled_point b1 hT hN, IsKeyConsistent.coeff_eq_theta hM, rank_structure_rescale hN M, mul_comm N,
      IsKeyConsistent.target_matches hT.1 hN (b := toGeometricPoint3 (fun i => ((x' i : ℕ) : ℤ)) + up (-(N : ℤ) • m)) (fun i => ⟨toGeometricPoint3 y i, by
        rw [show x = (fun i => ((x' i : ℕ) : ℤ)) + ((2 * N ^ 2 : ℕ) : ℤ) • y from funext fun i => eq_add_of_sub_eq' (hy i),
          to_geometric_point_add, embed_zsmul]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩) (funext fun j => by simp), rank_structure_rescale hM N]
    exact mem (some (c₀, x', ⟨m, hm⟩))

end MixedShimura2.Special2.K
