/- Reading edition
Introduces integer shear matrices acting through the weight block, computes their action
on the symplectic pairing, and shows rational subspaces contain matrices approximable by
congruent integer matrices.
-/

import P.MixedShimura.I.InertiaActionOnThetaValues
import P.MixedShimura.M.MonodromyAndPlaceCountingInputs
import P.Siegel.V.ValuationGaloisDescentBounds

set_option autoImplicit false

noncomputable section
namespace MixedShimura2.ValuationGaloisDescent
open Matrix Siegel2 Siegel2.ValuationGaloisDescent MixedShimura2.Special2
open Siegel2.uniformHeightOrSubspace (AuxVar2 toFamily2 intToComplex placeDividesInt)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

lemma exists_common_int_denominator {ι ι' : Type} [Finite ι] [Finite ι'] (f : Matrix ι ι' ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ z : Matrix ι ι' ℤ, ∀ i j, (z i j : ℚ) = d * f i j := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun p : ι × ι' => f p.1 p.2
  choose z hz using hb
  exact ⟨b, nonZeroDivisors.coe_ne_zero b, fun i j => z (i, j), fun i j => by simpa using hz (i, j)⟩
lemma cast_mem_of_congruent_approx {G l : ℕ} (l1 : 1 < l) (U : Submodule ℚ (MatrixFamily G ℚ)) (A : MatrixFamily G ℤ)
    (h : ∀ n, ∃ B, intToRat B ∈ U ∧ CongruentMod (l ^ n) A B) : intToRat A ∈ U := by
  by_contra c
  obtain ⟨φ, h1, h2⟩ := U.exists_dual_map_eq_bot_of_notMem c inferInstance
  obtain ⟨d, d0, z, hz⟩ := exists_common_int_denominator fun i j => φ (single i j 1)
  have k : ∀ C : MatrixFamily G ℤ, ((∑ i, ∑ j, C i j * z i j : ℤ) : ℚ) = d * φ (intToRat C) := fun C => by
    rw [matrix_eq_sum_single (intToRat C)]
    simp only [map_sum, Finset.mul_sum, Int.cast_sum, Int.cast_mul, hz]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show single i j (intToRat C i j) = (C i j : ℚ) • single i j (1 : ℚ) by simp [intToRat], map_smul, smul_eq_mul]; ring
  have hKA := k A
  generalize ∑ i, ∑ j, A i j * z i j = t at hKA
  obtain ⟨B, hB, e⟩ := h t.natAbs
  obtain ⟨C, rfl⟩ := matrix_congr_iff_exists_smul.1 e
  have b : φ (intToRat B) = 0 := (Submodule.mem_bot ℚ).1 (h2 ▸ Submodule.mem_map_of_mem hB)
  have t0 : t ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (Int.cast_ne_zero.2 d0) h1 (hKA.symm.trans Int.cast_zero)
  rw [int_matrix_to_rat_add, int_matrix_to_rat_zsmul, map_add, b, zero_add, map_smul, smul_eq_mul, mul_left_comm, ← k, ← Int.cast_mul,
    Int.cast_inj] at hKA
  have := Nat.le_of_dvd (Int.natAbs_pos.2 t0) (Int.natCast_dvd.1 ⟨_, hKA⟩ : l ^ t.natAbs ∣ t.natAbs)
  exact (Nat.lt_pow_self l1).not_ge this

def centralBlockEmbedding (g : ℕ) (S : ReducedFourVertexData r ℤ) : MatrixFamily (g + r) ℤ := reindex (e3 g r) (e3 g r) (fromBlocks 0 0 0 (fromBlocks 0 S 0 0))
lemma shearMatrix_mulVec (S : ReducedFourVertexData r ℤ) (x : AuxVar2 (g + r)) : centralBlockEmbedding g S *ᵥ x = ∑ i, (S *ᵥ wt x) i • low ℤ g i := by
  have e : ∀ p, (centralBlockEmbedding g S *ᵥ x) (e3 g r p) = ∑ q, fromBlocks 0 0 0 (fromBlocks 0 S 0 0) p q * x (e3 g r q) := fun p => by
    change ∑ q, centralBlockEmbedding g S (e3 g r p) q * x q = _
    rw [← (e3 g r).sum_comp]; simp [centralBlockEmbedding]
  refine ext_of_pp_grading_wt ?_ ?_ ?_
  · simp only [map_sum, map_smul, pp_low, smul_zero, Finset.sum_const_zero]
    ext i; exact (e (.inl i)).trans (by simp [Fintype.sum_sum_type])
  · simp only [map_sum, map_smul, lowPart_low]
    rw [← pi_eq_sum_univ']
    ext i; exact (e (.inr (.inl i))).trans (by simp [Fintype.sum_sum_type, mulVec, dotProduct, wt])
  · simp only [map_sum, map_smul, wt_low, smul_zero, Finset.sum_const_zero]
    ext i; exact (e (.inr (.inr i))).trans (by simp [Fintype.sum_sum_type])
lemma pairing_shearMatrix (S : ReducedFourVertexData r ℤ) (x y : AuxVar2 (g + r)) : toFamily2 (centralBlockEmbedding g S *ᵥ x) y = -(wt y ⬝ᵥ S *ᵥ wt x) := by
  rw [pairing_eq_pure_add_cross, shearMatrix_mulVec]
  simp only [map_sum, map_smul, pp_low, wt_low, lowPart_low, smul_zero, Finset.sum_const_zero]
  rw [← pi_eq_sum_univ', pairing_zero_left5, zero_dotProduct, zero_add, zero_sub, dotProduct_comm]
lemma cast_shearMatrix_eq_smul {S : ReducedFourVertexData r ℤ} {κ : ReducedFourVertexData r ℚ} {d : ℤ} (h : ∀ i j, (S i j : ℚ) = d * κ i j) :
    intToRat (centralBlockEmbedding g S) = (d : ℚ) • toSubmodule2 0 0 0 κ := by
  ext p q
  obtain ⟨p | p | p, rfl⟩ := (e3 g r).surjective p <;> obtain ⟨q | q | q, rfl⟩ := (e3 g r).surjective q <;>
    simp [intToRat, centralBlockEmbedding, toSubmodule2, matrixBlock, h]
lemma fiberPerm {G : ℕ} (N : MatrixFamily G ℤ) (x y : AuxVar2 G) :
    toFamily2 (N *ᵥ x) y + toFamily2 x (N *ᵥ y) = x ⬝ᵥ (Nᵀ * J (Fin G) ℤ + J (Fin G) ℤ * N) *ᵥ y := by
  rw [toFamily2, toFamily2, ← vecMul_transpose N x, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, add_mulVec, dotProduct_add]
lemma wt_single_cases (p : SymplecticIndex (g + r)) : wt (Pi.single p 1) = 0 ∨ ∃ j, p = e3 g r (.inr (.inr j)) ∧
    wt (Pi.single p 1) = Pi.single j 1 := by
  obtain ⟨p | p | p, rfl⟩ := (e3 g r).surjective p
  · exact .inl (by ext j; simp [wt])
  · exact .inl (by ext j; simp [wt])
  · exact .inr ⟨p, rfl, by ext j; simp [wt, Pi.single_apply]⟩
lemma dvd_entry_of_pairing_congruences {L : ℤ} (c2 : IsCoprime L 2) {N : MatrixFamily (g + r) ℤ} (h1 : ∀ x y, L ∣ toFamily2 (N *ᵥ x) y - toFamily2 (N *ᵥ y) x)
    (h2 : ∀ x o, wt x = pairSupportIndicator o → L ∣ toFamily2 (N *ᵥ x) x) (i p : SymplecticIndex (g + r)) : L ∣ N i p := by
  have one : ∀ p : SymplecticIndex (g + r), ∃ o, wt (Pi.single p 1 : AuxVar2 (g + r)) = pairSupportIndicator o := fun p => by
    rcases wt_single_cases p with h | ⟨j, -, h⟩
    · exact ⟨none, h⟩
    · obtain ⟨o, e⟩ := exists_pair_eq_single j; exact ⟨o, h.trans e.symm⟩
  have k : ∀ q, L ∣ toFamily2 (N *ᵥ Pi.single p 1) (Pi.single q 1) := fun q => by
    obtain ⟨o, ho⟩ := one p
    obtain ⟨o', ho'⟩ := one q
    by_cases c : p = q
    · subst c; exact h2 _ o ho
    obtain ⟨ord, h⟩ : ∃ o, wt (Pi.single p 1 + Pi.single q 1 : AuxVar2 (g + r)) = pairSupportIndicator o := by
      rw [map_add]
      rcases wt_single_cases p with a | ⟨j, a, a'⟩
      · exact ⟨o', by rw [a, zero_add, ho']⟩
      rcases wt_single_cases q with b | ⟨j', b, b'⟩
      · exact ⟨o, by rw [b, add_zero, ho]⟩
      obtain ⟨o, e⟩ := exists_pair_eq_single_add (i := j) (i' := j') (by rintro rfl; exact c (a.trans b.symm))
      exact ⟨o, by rw [a', b', e]⟩
    have := dvd_add (dvd_sub (dvd_sub (h2 _ _ h) (h2 _ _ ho)) (h2 _ _ ho')) (h1 (Pi.single p 1) (Pi.single q 1))
    rw [mulVec_add, pairing_add_left4, pairing_add_right2, pairing_add_right2] at this
    exact c2.dvd_of_dvd_mul_left (by convert this using 1; ring)
  have := dvd_of_dvd_symplectic_pairing (l := L) (d := N *ᵥ Pi.single p 1) (fun n => by
    rw [toFamily2]
    refine Finset.dvd_sum fun q _ => dvd_mul_of_dvd_right ?_ _
    have := (k q).neg_right
    rwa [← pairing_antisymm, toFamily2, single_one_dotProduct] at this) i
  simpa using this
lemma graph_eq_low {T : CoordinateFamily (g + r)} (h : (periodBasisMatrix T).det ≠ 0) (j : Fin r) : inducedMap T *ᵥ low ℂ g j ≠ 0 := by
  have e : periodBasisMatrix T *ᵥ Pi.single (.inr (Fin.natAdd g j)) 1 = low ℂ g j := by ext a; simp [periodBasisMatrix]
  have e' : (fromBlocks (Complex.I • 1) 0 0 (-Complex.I • 1) : MatrixFamily (g + r) ℂ) *ᵥ Pi.single (.inr (Fin.natAdd g j)) 1 =
      -Complex.I • Pi.single (.inr (Fin.natAdd g j)) 1 := by
    ext (a | a) <;> simp [one_apply, Pi.single_apply]
    split_ifs <;> simp
  intro c
  rw [← e, mulVec_mulVec, inducedMap, nonsing_inv_mul_cancel_right _ _ (Ne.isUnit h), ← mulVec_mulVec, e', mulVec_smul, e] at c
  simpa [low] using congrFun c (.inl (Fin.natAdd g j))

theorem ackermannBound2 (sys : ThetaTorsionAxiomsStatement) (hStep61 : TameRamificationLevelStatement) (hPullData : ComplexStructureEquivariance) (hPullCompat : MumfordTateAlgebraStatement) : boundedRowTransition := by
  intro g M lw r T k _ y O π c κ a hPeriod hYM hGauss hValPi hPiNeZero sym hEntrywise hV
  obtain ⟨d, d0, S, hS⟩ := exists_common_int_denominator κ
  have hDNeZero : (d : ℚ) ≠ 0 := by exact_mod_cast d0
  rw [← inv_smul_smul₀ hDNeZero (toSubmodule2 0 0 0 κ), ← cast_shearMatrix_eq_smul hS]
  refine (MixedShimura2.partner T).smul_mem _ ?_
  rcases isEmpty_or_nonempty (Fin r) with hr | ⟨⟨j₀⟩⟩
  · rw [cast_shearMatrix_eq_smul (κ := κ) (d := 0) fun i => hr.elim i, Int.cast_zero, zero_smul]; exact zero_mem _
  have hT := hPeriod.1
  have hPiCNeZero : (π : ℂ) ≠ 0 := by exact_mod_cast hPiNeZero
  have hValNeZero5 := (Valuation.ne_zero_iff O.valuation).2 hPiCNeZero
  have n0 : MixedShimura2.co M T (none, c none) ≠ 0 := fun e => by
    have := (hV ⟨(j₀, j₀), le_rfl⟩).2
    rw [e, div_zero, map_zero] at this
    exact zpow_ne_zero _ hValNeZero5 this.symm
  have hValPos := zero_lt_iff.2 ((Valuation.ne_zero_iff O.valuation).2 n0)
  obtain ⟨κ', hKappaSpec, hκ, v2, -, -⟩ := level2 (L := 1) (O := O) lw.1 (by simpa using hYM)
  have hValMax : ∀ o c', O.valuation (thetaCoord (c none) T (o, c')) ≤ O.valuation (thetaCoord (c none) T (o, c o)) := fun o c' => by
    simp only [thetaCoord, F.embed2, map_div₀]; exact (div_le_div_iff_of_pos_right hValPos).2 (hEntrywise o c')
  have one : O.valuation (thetaCoord (c none) T (none, c none)) = 1 := by rw [thetaCoord, F.embed2, div_self n0, map_one]
  have G := growth_of_pure_bounds O.valuation sys hT n0 hκ hKappaSpec (fun c' => (hValMax none c').trans one.le) fun b => by
    obtain ⟨c', h1, h2⟩ := hGauss b
    refine ⟨c', h1, le_antisymm ((hValMax none c').trans one.le) ?_⟩
    rw [thetaCoord, F.embed2, map_div₀, one_le_div₀ hValPos]; exact h2 _
  have hv' : ∀ o : UpperIndex r, ∃ j : ℤ, O.valuation (thetaCoord (c none) T (o, c o)) = O.valuation (π : ℂ) ^ j ∧
      pairSupportIndicator o ⬝ᵥ S *ᵥ pairSupportIndicator o = d * j := by
    rintro (_ | o)
    · exact ⟨0, by rw [one, zpow_zero], by rw [mul_zero]; exact zero_dotProduct _⟩
    · refine ⟨a o, (hV o).2, Int.cast_injective (α := ℚ) ?_⟩
      rw [Int.cast_mul, ← (hV o).1]
      simp only [pairIndicatorQuadraticValue, dotProduct, mulVec, Int.cast_sum, Int.cast_mul, hS, pairIndicator_cast_eq, Finset.mul_sum, pairIndicator,
        Option.elim_some]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hSSymm : Sᵀ = S := by
    ext i j
    exact Int.cast_injective (α := ℚ) (by rw [transpose_apply, hS, hS, sym.apply])
  obtain ⟨p, p0, vp⟩ := exists_nat_valuation_lt_one2 O (isAlgebraic_of_mem_base k π.2) hPiCNeZero hValPi
  obtain ⟨u, E⟩ := exists_heightOneSpectrum_valuation_isEquiv (O.comap (algebraMap k ℂ)) p0 (by rw [valuation_comap_lt_one_iff]; simpa using vp)
  obtain ⟨ϖ, hϖ⟩ := u.valuation_exists_uniformizer k
  have lt : ∀ x : k, O.valuation (x : ℂ) < 1 ↔ u.valuation k x < 1 := fun x =>
    (valuation_comap_lt_one_iff O (algebraMap k ℂ) x).symm.trans E.lt_one_iff_lt_one
  obtain ⟨a₁, a0, ha⟩ : ∃ a₁ : ℕ, 0 < a₁ ∧ u.valuation k π = u.valuation k (ϖ ^ a₁) := by
    have z := (Valuation.ne_zero_iff (u.valuation k)).2 hPiNeZero
    have := (lt π).1 hValPi
    rw [← WithZero.exp_log z, ← WithZero.exp_zero, WithZero.exp_lt_exp] at this
    refine ⟨(-WithZero.log (u.valuation k π)).toNat, by omega, ?_⟩
    rw [map_pow, hϖ, ← WithZero.exp_nsmul, nsmul_eq_mul, Int.toNat_of_nonneg (by omega), mul_neg_one, neg_neg,
      WithZero.exp_log z]
  obtain ⟨l, hl, lp⟩ := Nat.exists_infinite_primes (a₁ + p + M + 2 * (g + r) + 1)
  have hValL : O.valuation (l : ℂ) = 1 := le_antisymm (valuation_natCast_le_one18 _ l) (not_lt.1 fun c => by
    have := Nat.le_of_dvd (by omega) (prime_dvd_of_valuation_lt_one3 _ lp c vp); omega)
  have hCommMem : ∀ A : MatrixFamily (g + r) ℤ, intToRat A ∈ beta2 ⊥ T → intToRat (centralBlockEmbedding g S * A - A * centralBlockEmbedding g S) ∈ beta2 ⊥ T := fun A hA =>
    cast_mem_of_congruent_approx lp.one_lt (beta2 ⊥ T).toSubmodule _ fun n => by
      obtain ⟨N, s, cs, ⟨hNSpec, -⟩, hOrthoSum, hq⟩ := hStep61 g r M lw (c none) T k y ⊥ l n a₁ O π ϖ hPeriod n0
        (fun S h => by rw [(Submodule.mem_bot ℚ).1 h]; exact isSymm_zero) lp (by omega)
        (by rw [map_mul, hYM, hValL, one_mul]) ϖ.2
        (fun e => WithZero.exp_ne_zero (hϖ.symm.trans (by rw [show ϖ = 0 from Subtype.ext e, map_zero])))
        ((lt ϖ).2 (by rw [hϖ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num))
        (fun x hx h => (comap_valuation_le_iff14 O (algebraMap k ℂ) ⟨x, hx⟩ ϖ).1 ((E _ _).2 (by
          simpa [hϖ] using pow_le_exp_neg_of_lt_one ((lt ⟨x, hx⟩).1 h) 1)))
        (by simpa using (comap_valuation_eq_iff2 O (algebraMap k ℂ) _ _).1 (E.eq_iff.2 ha))
        (fun e => by have := Nat.le_of_dvd a0 e; omega)
      have lo : Odd (l ^ n) := (lp.odd_of_ne_two (by omega)).pow
      generalize l ^ n = L at cs hNSpec hOrthoSum hq lo ⊢
      have hLoNe := lo.pos.ne'
      obtain ⟨valuationData2, hValuationSpec3⟩ := truncated_block_and_nonvanishing sys hLoNe hT n0
      obtain ⟨ψ, t⟩ := valuationData2.exists_valuation_maxima O.valuation hValuationSpec3 (by omega) v2
      obtain ⟨C, hC⟩ := (matrix_congr_iff_exists_smul (N := L) (A := Nᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * N) (B := 0)).1
        fun i j => by rw [sub_zero]; exact hNSpec i j
      have z := dvd_entry_of_pairing_congruences (L := L) (N := d • N + s • centralBlockEmbedding g S)
        (by obtain ⟨k, hk⟩ := lo; exact ⟨1, -k, by rw [hk]; push_cast; ring⟩) (fun x y => by
          have := fiberPerm N x y
          rw [hC, zero_add, smul_mulVec, dotProduct_smul, smul_eq_mul, pairing_antisymm (N *ᵥ y) x] at this
          have s2 : wt y ⬝ᵥ S *ᵥ wt x = wt x ⬝ᵥ S *ᵥ wt y := by
            rw [dotProduct_mulVec, ← mulVec_transpose, hSSymm, dotProduct_comm]
          simp only [add_mulVec, smul_mulVec, pairing_add_left4, pairing_smul_left4, pairing_shearMatrix]
          exact ⟨d * (x ⬝ᵥ C *ᵥ y), by linear_combination d * this - s * s2⟩) fun x o hx => by
          obtain ⟨j, hJMem, hJSpec⟩ := hv' o
          obtain ⟨η, hη⟩ := t.ex ((4 : ℤ) • x)
          obtain ⟨b, t', hBSpec, e⟩ := hq x η (L ^ 2) j ⟨by positivity, by
            rw [hη, t.max_eq_of_weight_eq (by omega) (majorant_embed_eq_one _ sys hT n0 v2 G hLoNe t) (b := (4 : ℤ) • weightLift g (pairSupportIndicator o))
              (by rw [map_smul, map_smul, wt_weightVector, hx]), majorant_pow_eq_max_valuation _ sys hT n0 hκ hKappaSpec v2 G hLoNe t o _ (hValMax o), hJMem]⟩
          obtain ⟨w, hw⟩ := hBSpec.symm.dvd_of_dvd_mul_left (z := s * j - toFamily2 (N *ᵥ x) x) ⟨b, mul_left_cancel₀
            (pow_ne_zero 2 (by omega : (L : ℤ) ≠ 0)) (by push_cast at e; linear_combination e)⟩
          simp only [add_mulVec, smul_mulVec, pairing_add_left4, pairing_smul_left4, pairing_shearMatrix, hx]
          exact ⟨-(d * w), by linear_combination (-d) * hw - s * hJSpec⟩
      obtain ⟨Z, hZEq⟩ := (matrix_congr_iff_exists_smul (N := L) (A := d • N + s • centralBlockEmbedding g S) (B := 0)).1 fun i j => by rw [sub_zero]; exact z i j
      obtain ⟨B, hB, e⟩ := hOrthoSum A hA
      obtain ⟨Y, hY⟩ := matrix_congr_iff_exists_smul.1 e
      obtain ⟨α, β, hCoeff⟩ := cs
      refine ⟨(-(α * d)) • B, int_matrix_to_rat_zsmul _ B ▸ (beta2 ⊥ T).smul_mem _ hB,
        matrix_congr_iff_exists_smul.2 ⟨α • (Z * A - A * Z - d • Y) + β • (centralBlockEmbedding g S * A - A * centralBlockEmbedding g S), ?_⟩⟩
      have h1 := congrArg (· * A) hZEq
      have h2 := congrArg (A * ·) hZEq
      simp only [add_mul, mul_add, zero_add, smul_mul_assoc, mul_smul_comm] at h1 h2
      have h3 := congrArg (· • (centralBlockEmbedding g S * A - A * centralBlockEmbedding g S)) hCoeff
      linear_combination (norm := module) α • h1 - α • h2 - (α * d) • hY - h3
  have adm := ((hPullCompat g r).2.2 T hT).1
  obtain ⟨A', hA', ne⟩ : ∃ A ∈ MixedShimura2.partner T, A *ᵥ low ℚ g j₀ ≠ 0 := by
    by_contra! c
    refine graph_eq_low (hPullData g r T hT).1 j₀ (Submodule.span_induction (p := fun X _ => X *ᵥ low ℂ g j₀ = 0) ?_ (zero_mulVec _)
      (fun X Y _ _ a b => by rw [add_mulVec, a, b, add_zero]) (fun t X _ a => by rw [smul_mulVec, a, smul_zero]) adm.2.2)
    rintro _ ⟨A, hA, rfl⟩
    ext i
    have := congrFun (c A hA) i
    simpa [low, MixedShimura2.toC] using this
  obtain ⟨e, e0, A, hA⟩ := exists_common_int_denominator A'
  have eA : intToRat A = (e : ℚ) • A' := by ext i j; exact hA i j
  have hAMem : intToRat A ∈ MixedShimura2.partner T := eA ▸ (MixedShimura2.partner T).smul_mem _ hA'
  obtain ⟨hAdm, t, ht⟩ := adm.2.1 _ hAMem
  have t0 : t ≠ 0 := fun c => ne (by
    have := ht j₀
    rw [c, zero_smul, eA, smul_mulVec, smul_eq_zero] at this
    exact this.resolve_left (by exact_mod_cast e0))
  obtain ⟨t, rfl⟩ : ∃ t' : ℤ, (t' : ℚ) = t :=
    ⟨A (.inl (Fin.natAdd g j₀)) (.inl (Fin.natAdd g j₀)), by simpa [low, intToRat] using congrFun (ht j₀) (.inl (Fin.natAdd g j₀))⟩
  have a1 : ∀ j, A *ᵥ low ℤ g j = t • low ℤ g j := fun j => funext fun i => Int.cast_injective (α := ℚ) (by
    simpa [low, intToRat, Pi.single_apply] using congrFun (ht j) i)
  have hCastEq : ∀ X : MatrixFamily (g + r) ℤ, intToRat X = (Int.castRingHom ℚ).mapMatrix X := fun _ => rfl
  have a2 : Aᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * A = 0 :=
    Matrix.map_injective (Int.cast_injective (α := ℚ)) (by
      change intToRat _ = intToRat _
      have hJCast : intToRat (J (Fin (g + r)) ℤ) = J (Fin (g + r)) ℚ := by
        ext (i | i) (j | j) <;> simp [intToRat, J, one_apply]
      rw [hCastEq, hCastEq, map_add, map_mul, map_mul, map_zero, ← hCastEq (J _ _), hJCast]; exact hAdm)
  have a3 : ∀ x, wt (A *ᵥ x) = (-t) • wt x := fun x => funext fun j => by
    have := fiberPerm A x (low ℤ g j)
    rw [a2, zero_mulVec, dotProduct_zero, a1, pairing_smul_right4] at this
    simp only [pairing_eq_pure_add_cross, pp_low, wt_low, lowPart_low, pairing_zero_right3, dotProduct_zero, dotProduct_single_one] at this
    rw [Pi.smul_apply, smul_eq_mul]; linear_combination this
  have hCommEq : centralBlockEmbedding g S * A - A * centralBlockEmbedding g S = (-(2 * t)) • centralBlockEmbedding g S := ext_iff_mulVec.2 fun x => by
    have hAEigen : A *ᵥ (centralBlockEmbedding g S *ᵥ x) = t • centralBlockEmbedding g S *ᵥ x := by
      simp only [shearMatrix_mulVec, mulVec_sum, mulVec_smul, a1, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
    have hLevelEigen : centralBlockEmbedding g S *ᵥ (A *ᵥ x) = (-t) • centralBlockEmbedding g S *ᵥ x := by
      simp only [shearMatrix_mulVec, a3, mulVec_smul, Finset.smul_sum, Pi.smul_apply, smul_assoc]
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hAEigen, hLevelEigen, smul_mulVec]; module
  have back : ∀ 𝔥 : Lie (g + r), intToRat (centralBlockEmbedding g S * A - A * centralBlockEmbedding g S) ∈ 𝔥 → intToRat (centralBlockEmbedding g S) ∈ 𝔥 := fun 𝔥 h => by
    have := 𝔥.smul_mem ((-(2 * t) : ℤ) : ℚ)⁻¹ h
    rwa [hCommEq, int_matrix_to_rat_zsmul, inv_smul_smul₀ (by push_cast; exact neg_ne_zero.2 (mul_ne_zero two_ne_zero t0))] at this
  have mu : specialHull ⊥ T = MixedShimura2.partner T := sup_eq_left.2 (LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, h, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 h]; simp))
  have hBack := ((LieSubalgebra.mem_inf _ _ _).1 (back _ (hCommMem A ((LieSubalgebra.mem_inf _ _ _).2
    ⟨(specialHull ⊥ T).le_normalizer (mu.ge hAMem), LieSubalgebra.subset_lieSpan (adm.2.1 _ hAMem)⟩)))).1
  rw [mu] at hBack
  refine back _ ?_
  rw [hCastEq, map_sub, map_mul, map_mul]
  exact (LieSubalgebra.mem_normalizer_iff _ _).1 hBack _ hAMem

end MixedShimura2.ValuationGaloisDescent
