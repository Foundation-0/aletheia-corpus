/- Reading edition
For y² = x³ + x + 2 with x transcendental and τⁿ = c(x + 1)ᵐ, where c ≠ 0
and 0 < 2m < n, proves the genus is at least two. The regularity argument
checks the twisted differential at valuation rings containing the base field.
-/

import P.Arithmetic.E.ExceptionalQuadrupleFiniteness
import P.Arithmetic.P.PlaneOcticReductionStatements

noncomputable section

namespace ArithmeticCore.PlaneOctic2

open NumberField IsDedekindDomain Height Module ArithmeticCore.DiophantineExamples ArithmeticCore.DiophantineExamples.Field ArithmeticCore.PadicCubicGrowth ArithmeticCore.GaussNorm

namespace twisted_differential_regular

theorem eq_div_smul_of_smul_eq {L M : Type} [Field L] [AddCommGroup M] [_root_.Module L M] {a b : L}
    {v w : M} (ha : a ≠ 0) (h : a • w = b • v) : w = (b / a) • v := by
  rw [div_eq_inv_mul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ ha, one_smul]

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem kaehlerD_ne_zero_of_transcendental (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (hC : IsCurveFunctionField k L)
    (x : L) (hx : Transcendental k x) : KaehlerDifferential.D k L x ≠ 0 := by
  obtain ⟨⟨t, ht, hfin⟩, -⟩ := hC
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have hti : AlgebraicIndependent k (fun _ : Unit => t) :=
    algebraicIndependent_unique_type_iff.mpr ht
  have hxi : AlgebraicIndependent k (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.mpr hx
  have hTranscendenceBasisT : IsTranscendenceBasis k (fun _ : Unit => t) := by
    rw [hti.isTranscendenceBasis_iff_isAlgebraic]
    have : FiniteDimensional (IntermediateField.adjoin k (Set.range fun _ : Unit => t)) L := by
      rw [Set.range_const]; exact hfin
    have : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range fun _ : Unit => t)) L :=
      Algebra.IsAlgebraic.of_finite _ _
    exact Algebra.IsAlgebraic.trans _ (IntermediateField.adjoin k (Set.range fun _ : Unit => t)) _
  have hxb : IsTranscendenceBasis k (fun _ : Unit => x) :=
    AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite hxi
      (by rw [← hTranscendenceBasisT.cardinalMk_eq_trdeg])
  have : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range fun _ : Unit => x)) L :=
    hxb.isAlgebraic_field
  have : Algebra.IsSeparable (IntermediateField.adjoin k (Set.range fun _ : Unit => x)) L :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale (IntermediateField.adjoin k (Set.range fun _ : Unit => x)) L :=
    .of_isSeparable _ L
  have : Algebra.FormallyEtale (Algebra.adjoin k (Set.range fun _ : Unit => x))
      (IntermediateField.adjoin k (Set.range fun _ : Unit => x)) :=
    .of_isLocalization (nonZeroDivisors _)
  have : Algebra.FormallyEtale (Algebra.adjoin k (Set.range fun _ : Unit => x)) L :=
    .comp _ (IntermediateField.adjoin k (Set.range fun _ : Unit => x)) L
  let e := hxi.aevalEquiv
  let δ : Derivation k (Algebra.adjoin k (Set.range fun _ : Unit => x))
      (Algebra.adjoin k (Set.range fun _ : Unit => x)) :=
    Derivation.mk' (e.toLinearMap ∘ₗ (MvPolynomial.pderiv ()).toLinearMap ∘ₗ e.symm.toLinearMap)
      (fun a b => by
        simp [Derivation.leibniz])
  let xA : Algebra.adjoin k (Set.range fun _ : Unit => x) :=
    ⟨x, Algebra.subset_adjoin ⟨(), rfl⟩⟩
  have heX : e (MvPolynomial.X ()) = xA := Subtype.ext (by simp [e, xA])
  have hδ : δ xA = 1 := by
    rw [← heX]
    change e (MvPolynomial.pderiv () (e.symm (e (MvPolynomial.X ())))) = 1
    simp
  intro h
  have h1 := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap k
    (Algebra.adjoin k (Set.range fun _ : Unit => x)) L xA
  rw [show algebraMap (Algebra.adjoin k (Set.range fun _ : Unit => x)) L xA = x from rfl, h,
    map_zero] at h1
  have h2 := congrArg (fun z => TensorProduct.rid (Algebra.adjoin k (Set.range fun _ : Unit => x)) L
    (LinearMap.lTensor L δ.liftKaehlerDifferential z)) h1
  simp [hδ] at h2

variable {k L : Type} [Field k] [Field L] [Algebra k L]

def S (O : ValuationSubring L) : Submodule k Ω[L⁄k] :=
  Submodule.span k {s | ∃ c ∈ O, ∃ u ∈ O, s = c • KaehlerDifferential.D k L u}

theorem smul_D_mem_span {O : ValuationSubring L} {c u : L} (hc : c ∈ O) (hu : u ∈ O) :
    c • KaehlerDifferential.D k L u ∈ S (k := k) O :=
  Submodule.subset_span ⟨c, hc, u, hu, rfl⟩

theorem smul_mem' {O : ValuationSubring L} {a : L} (ha : a ∈ O) {ω : Ω[L⁄k]}
    (hω : ω ∈ S (k := k) O) : a • ω ∈ S (k := k) O := by
  induction hω using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hz
    rw [smul_smul]; exact smul_D_mem_span (mul_mem ha hc) hu
  | zero => rw [smul_zero]; exact zero_mem _
  | add z w _ _ hz hw => rw [smul_add]; exact add_mem hz hw
  | smul r z _ hz => rw [smul_comm]; exact Submodule.smul_mem _ r hz

theorem valuation_algebraMap_eq_one {O : ValuationSubring L} (hO : ∀ c : k, algebraMap k L c ∈ O) {c : k}
    (hc : c ≠ 0) : O.valuation (algebraMap k L c) = 1 := by
  have h1 := (O.valuation_le_one_iff _).mpr (hO c)
  have h2 := (O.valuation_le_one_iff _).mpr (hO c⁻¹)
  have h0 : 0 < O.valuation (algebraMap k L c) := by
    rw [Valuation.pos_iff]; simpa using hc
  rw [map_inv₀, map_inv₀, inv_le_one₀ h0] at h2
  exact le_antisymm h1 h2

theorem valuation_natCast_eq_one [CharZero k] {O : ValuationSubring L} (hO : ∀ c : k, algebraMap k L c ∈ O) {N : ℕ}
    (hN : N ≠ 0) : O.valuation (N : L) = 1 := by
  rw [← map_natCast (algebraMap k L)]; exact valuation_algebraMap_eq_one hO (by exact_mod_cast hN)

theorem valuation_add_eq_one_of_lt {O : ValuationSubring L} {b e : L} (hb : O.valuation b = 1)
    (he : O.valuation e < 1) : O.valuation (b + e) = 1 := by
  rw [Valuation.map_add_eq_of_lt_left _ (hb ▸ he), hb]

theorem valuation_mul_lt_one2 {O : ValuationSubring L} {s a : L} (hs : O.valuation s < 1) (ha : a ∈ O) :
    O.valuation (s * a) < 1 := by
  rw [map_mul]
  exact (mul_le_one' le_rfl ((O.valuation_le_one_iff a).mpr ha)).trans_lt hs

theorem inv_mem' {O : ValuationSubring L} {b : L} (hb : O.valuation b = 1) : b⁻¹ ∈ O :=
  (O.valuation_le_one_iff _).mp (by rw [map_inv₀, hb, inv_one])

theorem mem_valuation_subring_of_sq_mem2 {O : ValuationSubring L} {y : L} (h : y ^ 2 ∈ O) : y ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rwa [map_pow, pow_le_one_iff two_ne_zero] at h

theorem inv_y_smul_D_mem_span [CharZero k] {x y : L} (hP : y ^ 2 = x ^ 3 + x + 2) (hy : y ≠ 0)
    (hDy4 : KaehlerDifferential.D k L y =
      ((3 * x ^ 2 + 1) / (2 * y)) • KaehlerDifferential.D k L x)
    (O : ValuationSubring L) :
    y⁻¹ • KaehlerDifferential.D k L x ∈ S (k := k) O := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  by_cases hx : x ∈ O
  · have hyMem64 : y ∈ O := mem_valuation_subring_of_sq_mem2 (by
      rw [hP]; exact add_mem (add_mem (pow_mem hx 3) hx) (ofNat_mem O 2))
    have hs : y⁻¹ = (56 : L)⁻¹ * (2 * (3 * x ^ 2 - 9 * x + 2) * ((3 * x ^ 2 + 1) / (2 * y))
        - (9 * x - 27) * y) := by
      field_simp
      linear_combination (9 * x - 27) * hP
    have he : y⁻¹ • KaehlerDifferential.D k L x = (56 : k)⁻¹ •
        ((2 * (3 * x ^ 2 - 9 * x + 2)) • KaehlerDifferential.D k L y +
          (-(9 * x - 27) * y) • KaehlerDifferential.D k L x) := by
      rw [← algebraMap_smul L ((56 : k)⁻¹), hDy4, hs]
      simp only [map_inv₀, map_ofNat]
      module
    rw [he]
    exact Submodule.smul_mem _ _ (add_mem
      (smul_D_mem_span (mul_mem (ofNat_mem O 2) (add_mem (sub_mem (mul_mem (ofNat_mem O 3) (pow_mem hx 2))
        (mul_mem (ofNat_mem O 9) hx)) (ofNat_mem O 2))) hyMem64)
      (smul_D_mem_span (mul_mem (neg_mem (sub_mem (mul_mem (ofNat_mem O 9) hx) (ofNat_mem O 27))) hyMem64) hx))
  · have hOneLtValX : 1 < O.valuation x := not_le.mp (fun h => hx ((O.valuation_le_one_iff x).mp h))
    have hx0 : x ≠ 0 := by rintro rfl; exact hx O.zero_mem
    have hInvMem : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
    have hValInvXLtOne : O.valuation x⁻¹ < 1 := by
      rw [map_inv₀, inv_lt_one₀ (zero_lt_one.trans hOneLtValX)]; exact hOneLtValX
    have hv1 : O.valuation (1 + x⁻¹ * (x⁻¹ + 2 * x⁻¹ ^ 2)) = 1 :=
      valuation_add_eq_one_of_lt (map_one _) (valuation_mul_lt_one2 hValInvXLtOne (add_mem hInvMem (mul_mem (ofNat_mem O 2) (pow_mem hInvMem 2))))
    have hValInvXExprEqOne : O.valuation (-1 + x⁻¹ * (x⁻¹ + 4 * x⁻¹ ^ 2)) = 1 :=
      valuation_add_eq_one_of_lt (by simp) (valuation_mul_lt_one2 hValInvXLtOne (add_mem hInvMem (mul_mem (ofNat_mem O 4) (pow_mem hInvMem 2))))
    have hIdentity18 : -1 + x⁻¹ * (x⁻¹ + 4 * x⁻¹ ^ 2) = (4 + x - x ^ 3) / x ^ 3 := by
      field_simp; ring
    have hden : 4 + x - x ^ 3 ≠ 0 := by
      intro h0
      rw [hIdentity18, h0, zero_div, map_zero] at hValInvXExprEqOne
      exact zero_ne_one hValInvXExprEqOne
    have hu : x / y ∈ O := by
      apply mem_valuation_subring_of_sq_mem2
      have : (x / y) ^ 2 = x⁻¹ * (1 + x⁻¹ * (x⁻¹ + 2 * x⁻¹ ^ 2))⁻¹ := by
        rw [div_pow, hP]; field_simp; ring
      rw [this]; exact mul_mem hInvMem (inv_mem' hv1)
    have hc : 2 * y ^ 2 / (4 + x - x ^ 3) ∈ O := by
      have : 2 * y ^ 2 / (4 + x - x ^ 3) =
          2 * (1 + x⁻¹ * (x⁻¹ + 2 * x⁻¹ ^ 2)) * (-1 + x⁻¹ * (x⁻¹ + 4 * x⁻¹ ^ 2))⁻¹ := by
        rw [hP, hIdentity18]; field_simp; ring
      rw [this]
      exact mul_mem (mul_mem (ofNat_mem O 2) (add_mem (one_mem O) (mul_mem hInvMem
        (add_mem hInvMem (mul_mem (ofNat_mem O 2) (pow_mem hInvMem 2)))))) (inv_mem' hValInvXExprEqOne)
    have hInvYIdentity : y⁻¹ = 2 * y ^ 2 / (4 + x - x ^ 3) *
        (y⁻¹ ^ 2 * (y - x * ((3 * x ^ 2 + 1) / (2 * y)))) := by
      field_simp
      linear_combination (-2) * hP
    have he : y⁻¹ • KaehlerDifferential.D k L x =
        (2 * y ^ 2 / (4 + x - x ^ 3)) • KaehlerDifferential.D k L (x / y) := by
      rw [Derivation.leibniz_div, hDy4]
      conv_lhs => rw [hInvYIdentity]
      module
    rw [he]; exact smul_D_mem_span hc hu

theorem inv_y_tau_explicit_identity {L : Type} [Field L] [CharZero L] {x y τ M R : L} (hP : y ^ 2 = x ^ 3 + x + 2)
    (hy : y ≠ 0) (hTauNe9 : τ ≠ 0) (hX : x + 1 ≠ 0) (hN : 2 * M + R + 1 ≠ 0)
    (hE : (R + 1) * ((x + 1) ^ 2 - 3 * (x + 1) + 4) +
      (2 * M + R + 1) * (x + 1) * (2 * (x + 1) - 3) ≠ 0) :
    (y * τ)⁻¹ = 2 * (2 * M + R + 1) / ((R + 1) * ((x + 1) ^ 2 - 3 * (x + 1) + 4) +
      (2 * M + R + 1) * (x + 1) * (2 * (x + 1) - 3)) *
      (τ⁻¹ ^ 2 * (τ * ((3 * x ^ 2 + 1) / (2 * y)) -
        y * (M * τ / ((2 * M + R + 1) * (x + 1))))) := by
  have h1 : τ⁻¹ ^ 2 * (τ * ((3 * x ^ 2 + 1) / (2 * y)) -
      y * (M * τ / ((2 * M + R + 1) * (x + 1)))) =
      ((R + 1) * ((x + 1) ^ 2 - 3 * (x + 1) + 4) + (2 * M + R + 1) * (x + 1) * (2 * (x + 1) - 3)) /
        (2 * (2 * M + R + 1)) * (y * τ)⁻¹ := by
    field_simp
    linear_combination (-2 * M) * hP
  rw [h1, ← mul_assoc, div_mul_div_comm, mul_comm (2 * (2 * M + R + 1)),
    div_self (mul_ne_zero hE (mul_ne_zero two_ne_zero hN)), one_mul]

theorem inv_y_tau_smul_D_mem_span [CharZero k] {x y τ : L} {c : k} {m n : ℕ} (hP : y ^ 2 = x ^ 3 + x + 2) (hy : y ≠ 0)
    (hX : x + 1 ≠ 0) (hTauNe9 : τ ≠ 0) (hc : c ≠ 0) (hm : 0 < m) (hmn : 2 * m < n)
    (hτ : τ ^ n = c • (x + 1) ^ m)
    (hDy4 : KaehlerDifferential.D k L y =
      ((3 * x ^ 2 + 1) / (2 * y)) • KaehlerDifferential.D k L x)
    (hDTau2 : KaehlerDifferential.D k L τ =
      ((m : L) * τ / ((n : L) * (x + 1))) • KaehlerDifferential.D k L x)
    (O : ValuationSubring L) (hO : ∀ c : k, algebraMap k L c ∈ O) :
    (y * τ)⁻¹ • KaehlerDifferential.D k L x ∈ S (k := k) O := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  by_cases hTauMem28 : τ⁻¹ ∈ O
  · rw [mul_inv, mul_comm, ← smul_smul]; exact smul_mem' hTauMem28 (inv_y_smul_D_mem_span hP hy hDy4 O)
  have hValTauLtOne : O.valuation τ < 1 := by
    have : 1 < O.valuation τ⁻¹ := not_le.mp (fun h => hTauMem28 ((O.valuation_le_one_iff _).mp h))
    rwa [map_inv₀, one_lt_inv₀ ((Valuation.pos_iff _).mpr hTauNe9)] at this
  have hValXAddOneLtOne : O.valuation (x + 1) < 1 := by
    have h1 : O.valuation τ ^ n = O.valuation (x + 1) ^ m := by
      rw [← map_pow, hτ, Algebra.smul_def, map_mul, valuation_algebraMap_eq_one hO hc, one_mul, map_pow]
    rw [← pow_lt_one_iff hm.ne', ← h1, pow_lt_one_iff (by omega)]; exact hValTauLtOne
  have hXAddOneMem : x + 1 ∈ O := (O.valuation_le_one_iff _).mp hValXAddOneLtOne.le
  have hXMem : x ∈ O := by simpa using sub_mem hXAddOneMem (one_mem O)
  have hyMem64 : y ∈ O := mem_valuation_subring_of_sq_mem2 (by
    rw [hP]; exact add_mem (add_mem (pow_mem hXMem 3) hXMem) (ofNat_mem O 2))
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  have hq : O.valuation ((x + 1) ^ 2 - 3 * (x + 1) + 4) = 1 := by
    have h4 : O.valuation (4 : L) = 1 := by exact_mod_cast valuation_natCast_eq_one hO (N := 4) (by norm_num)
    rw [show (x + 1) ^ 2 - 3 * (x + 1) + 4 = 4 + (x + 1) * ((x + 1) - 3) by ring]
    exact valuation_add_eq_one_of_lt h4 (valuation_mul_lt_one2 hValXAddOneLtOne (sub_mem hXAddOneMem (ofNat_mem O 3)))
  have hρ : y / τ ∈ O := by
    have hIdentity18 : (y / τ) ^ (2 * (2 * m + r + 1)) * (algebraMap k L c) ^ 2 =
        (x + 1) ^ (r + 1) * ((x + 1) ^ 2 - 3 * (x + 1) + 4) ^ (2 * m + r + 1) := by
      have hy2 : y ^ 2 = (x + 1) * ((x + 1) ^ 2 - 3 * (x + 1) + 4) := by rw [hP]; ring
      rw [Algebra.smul_def] at hτ
      rw [div_pow, pow_mul, pow_mul' τ, hy2, hτ, mul_pow, mul_pow]
      have hc' : algebraMap k L c ≠ 0 := by simpa using hc
      field_simp
      ring
    apply (O.valuation_le_one_iff _).mp
    have := congrArg O.valuation hIdentity18
    rw [map_mul, map_pow, map_pow, valuation_algebraMap_eq_one hO hc, one_pow, mul_one, map_mul, map_pow, map_pow,
      hq, one_pow, mul_one] at this
    rw [← pow_le_one_iff (n := 2 * (2 * m + r + 1)) (by omega), this]
    exact pow_le_one' hValXAddOneLtOne.le _
  push_cast at hDTau2
  have hNO : 2 * (m : L) + r + 1 ∈ O :=
    add_mem (add_mem (mul_mem (ofNat_mem O 2) (natCast_mem O m)) (natCast_mem O r)) (one_mem O)
  have hE : O.valuation (((r : L) + 1) * ((x + 1) ^ 2 - 3 * (x + 1) + 4) +
      (2 * (m : L) + r + 1) * (x + 1) * (2 * (x + 1) - 3)) = 1 := by
    have h4 : O.valuation (((4 * (r + 1) : ℕ) : L)) = 1 := valuation_natCast_eq_one hO (by omega)
    rw [show ((r : L) + 1) * ((x + 1) ^ 2 - 3 * (x + 1) + 4) +
        (2 * (m : L) + r + 1) * (x + 1) * (2 * (x + 1) - 3) = ((4 * (r + 1) : ℕ) : L) +
        (x + 1) * (((r : L) + 1) * ((x + 1) - 3) + (2 * (m : L) + r + 1) * (2 * (x + 1) - 3))
        by push_cast; ring]
    refine valuation_add_eq_one_of_lt h4 (valuation_mul_lt_one2 hValXAddOneLtOne (add_mem (mul_mem (add_mem (natCast_mem O r) (one_mem O))
      (sub_mem hXAddOneMem (ofNat_mem O 3))) (mul_mem hNO
        (sub_mem (mul_mem (ofNat_mem O 2) hXAddOneMem) (ofNat_mem O 3)))))
  have hDenomNeZero : ((r : L) + 1) * ((x + 1) ^ 2 - 3 * (x + 1) + 4) +
      (2 * (m : L) + r + 1) * (x + 1) * (2 * (x + 1) - 3) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hE; exact zero_ne_one hE
  have hN : 2 * (m : L) + r + 1 ≠ 0 := by exact_mod_cast (by omega : 2 * m + r + 1 ≠ 0)
  have he : (y * τ)⁻¹ • KaehlerDifferential.D k L x = (2 * (2 * (m : L) + r + 1) /
      (((r : L) + 1) * ((x + 1) ^ 2 - 3 * (x + 1) + 4) +
        (2 * (m : L) + r + 1) * (x + 1) * (2 * (x + 1) - 3))) •
      KaehlerDifferential.D k L (y / τ) := by
    rw [Derivation.leibniz_div, hDy4, hDTau2]
    conv_lhs => rw [inv_y_tau_explicit_identity hP hy hTauNe9 hX hN hDenomNeZero]
    module
  rw [he]
  exact smul_D_mem_span (by rw [div_eq_mul_inv]; exact mul_mem (mul_mem (ofNat_mem O 2) hNO) (inv_mem' hE))
    hρ

end twisted_differential_regular

theorem twisted_differential_regular : GenusObstructionFromFiniteDimension := by
  intro hF k L _ _ _ _ P τ c m n hC hP hx hc hm hmn hτ
  obtain ⟨x, y⟩ := P
  simp only [affineEllipticPoints, Set.mem_ofPred_eq] at hP
  simp only at hx hτ
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have : FiniteDimensional k (regularDifferentials2 k L) := hF k L hC
  have hy : y ≠ 0 := by
    rintro rfl
    apply hx
    refine ⟨Polynomial.X ^ 3 + Polynomial.X + Polynomial.C 2, fun h => ?_, ?_⟩
    · have := congrArg (Polynomial.eval 0) h; simp at this
    · have h2 : algebraMap k L 2 = 2 := map_ofNat _ 2
      simp; linear_combination -hP + h2
  have hX : x + 1 ≠ 0 := by
    intro h0; apply hx
    rw [show x = algebraMap k L (-1) by rw [map_neg, map_one]; linear_combination h0]
    exact isAlgebraic_algebraMap _
  have hTauNe9 : τ ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega), Algebra.smul_def, eq_comm, mul_eq_zero] at hτ
    rcases hτ with h | h
    · exact hc (by simpa using h)
    · exact hX (pow_eq_zero_iff hm.ne' |>.mp h)
  have hDifferentialX := twisted_differential_regular.kaehlerD_ne_zero_of_transcendental k L hC x hx
  have hDy4 : KaehlerDifferential.D k L y =
      ((3 * x ^ 2 + 1) / (2 * y)) • KaehlerDifferential.D k L x := by
    apply twisted_differential_regular.eq_div_smul_of_smul_eq (mul_ne_zero two_ne_zero hy)
    have h := congrArg (KaehlerDifferential.D k L) hP
    have h2 : KaehlerDifferential.D k L (2 : L) = 0 := by
      simpa using (KaehlerDifferential.D k L).map_natCast 2
    rw [Derivation.leibniz_pow, map_add, map_add, Derivation.leibniz_pow, h2] at h
    norm_num at h
    linear_combination (norm := module) h
  have hDTau2 : KaehlerDifferential.D k L τ =
      ((m : L) * τ / ((n : L) * (x + 1))) • KaehlerDifferential.D k L x := by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have h := congrArg (KaehlerDifferential.D k L) hτ
    rw [Derivation.leibniz_pow, Derivation.map_smul, Derivation.leibniz_pow, map_add,
      Derivation.map_one_eq_zero, add_zero] at h
    simp only [Nat.add_sub_cancel] at h
    rw [← algebraMap_smul L c] at h
    have h2 : (((n' : L) + 1) * τ ^ n') • KaehlerDifferential.D k L τ =
        (algebraMap k L c * ((m' : L) + 1) * (x + 1) ^ m') • KaehlerDifferential.D k L x := by
      linear_combination (norm := module) h
    have hSuccMulTauPowNeZero : ((n' : L) + 1) * τ ^ n' ≠ 0 :=
      mul_ne_zero (by exact_mod_cast n'.succ_ne_zero) (pow_ne_zero _ hTauNe9)
    rw [twisted_differential_regular.eq_div_smul_of_smul_eq hSuccMulTauPowNeZero h2]
    congr 1
    rw [Algebra.smul_def] at hτ
    have hn1 : (n' : L) + 1 ≠ 0 := by exact_mod_cast n'.succ_ne_zero
    push_cast
    field_simp
    linear_combination (-1) * hτ
  have mem_maxIdeal_iff : y⁻¹ • KaehlerDifferential.D k L x ∈ regularDifferentials2 k L := by
    simp only [regularDifferentials2, Submodule.mem_iInf]
    exact fun O _ => twisted_differential_regular.inv_y_smul_D_mem_span hP hy hDy4 O
  have mem_span_iff2 : (y * τ)⁻¹ • KaehlerDifferential.D k L x ∈ regularDifferentials2 k L := by
    simp only [regularDifferentials2, Submodule.mem_iInf]
    exact fun O hO => twisted_differential_regular.inv_y_tau_smul_D_mem_span hP hy hX hTauNe9 hc hm hmn hτ hDy4 hDTau2 O hO
  have hli : LinearIndependent k ![(⟨_, mem_maxIdeal_iff⟩ : regularDifferentials2 k L), ⟨_, mem_span_iff2⟩] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h := congrArg Subtype.val hab
    simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_zero] at h
    rw [← algebraMap_smul L a, ← algebraMap_smul L b, smul_smul, smul_smul, ← add_smul,
      smul_eq_zero] at h
    have h' : algebraMap k L a * τ + algebraMap k L b = 0 := by
      rcases h with h | h
      · field_simp at h; linear_combination h
      · exact absurd h hDifferentialX
    by_cases ha : a = 0
    · subst ha
      simp only [map_zero, zero_mul, zero_add] at h'
      exact ⟨rfl, by simpa using h'⟩
    · exfalso; apply hx
      have ha' : algebraMap k L a ≠ 0 := by simpa using ha
      have hTauEqMappedRatio : τ = algebraMap k L (-b / a) := by
        rw [map_div₀, map_neg]; field_simp; linear_combination h'
      have hXAddOnePowEqMap : (x + 1) ^ m = algebraMap k L (c⁻¹ * (-b / a) ^ n) := by
        have hc' : algebraMap k L c ≠ 0 := by simpa using hc
        rw [map_mul, map_pow, ← hTauEqMappedRatio, hτ, Algebra.smul_def, map_inv₀]; field_simp
      have hXAddOneAlgebraic : IsAlgebraic k (x + 1) := IsAlgebraic.of_pow hm (hXAddOnePowEqMap ▸ isAlgebraic_algebraMap _)
      simpa using hXAddOneAlgebraic.sub (isAlgebraic_one (R := k))
  have := hli.fintype_card_le_finrank
  simpa [genus2] using this

end ArithmeticCore.PlaneOctic2
