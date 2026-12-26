/- Reading edition
Combines nonarchimedean estimates for rational numbers with specialization of inverses and
valuation lifting to derive logarithmic derivative corrections at sufficiently large
primes.
-/

module
public import P.Vojta.L.LogDerivativeCorrectionStatements
public import P.Vojta.E.EndpointWeightAndGermBasicsPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open Matrix ArithmeticCore.V.Vojta
open Fintype (card)

private theorem locally_realizable_shift_level {F : Type} [Field F] (𝒢 : Germ F) {a X L L₁ k k₁ : ℕ} (h : 𝒢.Admissible4 a X L k)
    (hL : L ≤ L₁) (hc : L₁ + endpointCutWeight a k₁ ≤ L + endpointCutWeight a k) : 𝒢.Admissible4 a X L₁ k₁ :=
  ⟨h.1, h.2.1.trans hL, h.2.2.1, fun H hH hs =>
    h.2.2.2 H hH (small_mono10 (by have := h.2.2.1; omega) le_rfl (size_mono10 hc) hs)⟩

private theorem le_towerBound (r a : ℕ) : a ≤ elimSizeBound r a := by
  unfold elimSizeBound
  refine (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) a).le.trans
    (Nat.pow_le_pow_right (by norm_num) ?_)
  exact (by omega : Nat.log 2 a + 1 ≤ Nat.log 2 a + 6).trans (Nat.le_mul_of_pos_left _ (by positivity))

private theorem two_mul_le_two_pow (n : ℕ) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have := Nat.lt_two_pow_self (n := n)
    omega

section LogAnalysis
variable {F : Type} [Field F] (w : AbsoluteValue F ℝ) {q : ℕ}

private theorem nonarchimedean_int_cast_le_one2 (hw : IsNonarchimedean w) (n : ℤ) : w (n : F) ≤ 1 :=
  hw.apply_intCast_le_one (by simp) (by simp) (fun a => by simp)

private theorem abs_int_eq_one_of_not_dvd (hq : q.Prime) (hw : IsNonarchimedean w) (hwq : w q < 1)
    (m : ℤ) (hm : ¬ (q : ℤ) ∣ m) : w (m : F) = 1 := by
  have hp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  obtain ⟨x, y, hxy⟩ := (Irreducible.coprime_iff_not_dvd hp.irreducible).mpr hm
  have h1 : ((x : F) * q + (y : F) * m) = 1 := by
    have := congrArg (Int.cast : ℤ → F) hxy
    push_cast at this
    exact this
  have h2 : (1 : ℝ) ≤ max (w ((x : F) * q)) (w ((y : F) * m)) := by
    have := hw ((x : F) * q) ((y : F) * m)
    rw [h1, map_one] at this
    exact this
  have h3 : w ((x : F) * q) < 1 := by
    rw [map_mul]
    calc w (x : F) * w q ≤ 1 * w q := by
          gcongr
          exact nonarchimedean_int_cast_le_one2 w hw x
      _ < 1 := by simpa using hwq
  have h4 : 1 ≤ w ((y : F) * m) := by
    rcases le_max_iff.mp h2 with h | h
    · exact absurd h (not_le.mpr h3)
    · exact h
  have h5 : w ((y : F) * m) ≤ w (m : F) := by
    rw [map_mul]
    calc w (y : F) * w m ≤ 1 * w m := by
          gcongr
          exact nonarchimedean_int_cast_le_one2 w hw y
      _ = w m := one_mul _
  exact le_antisymm (nonarchimedean_int_cast_le_one2 w hw m) (h4.trans h5)

private theorem abs_int_eq_prime_pow (hq : q.Prime) (hw : IsNonarchimedean w) (hwq : w q < 1)
    (n : ℤ) (hn : n ≠ 0) : ∃ k : ℕ, w (n : F) = w q ^ k := by
  obtain ⟨k, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hn) q
    hq.one_lt.ne'
  refine ⟨k, ?_⟩
  have habs : w (n : F) = w ((n.natAbs : ℤ) : F) := by
    rcases Int.natAbs_eq n with h | h
    · rw [← h]
    · conv_lhs => rw [h]
      simp
  have hm' : ¬ (q : ℤ) ∣ (m : ℤ) := by exact_mod_cast hm
  rw [habs, he]
  push_cast
  have h1 := abs_int_eq_one_of_not_dvd w hq hw hwq m hm'
  push_cast at h1
  rw [map_mul, map_pow, h1, mul_one]

private theorem abs_rat_eq_prime_zpow [CharZero F] (hq : q.Prime) (hw : IsNonarchimedean w)
    (hwq : w q < 1) (c : ℚ)
    (hc : c ≠ 0) : ∃ e : ℤ, w (c : F) = w q ^ e := by
  obtain ⟨k₁, h₁⟩ := abs_int_eq_prime_pow w hq hw hwq c.num (Rat.num_ne_zero.mpr hc)
  obtain ⟨k₂, h₂⟩ := abs_int_eq_prime_pow w hq hw hwq c.den (by exact_mod_cast c.den_nz)
  have hqNe13 : w (q : F) ≠ 0 := by
    simp [hq.ne_zero]
  refine ⟨(k₁ : ℤ) - k₂, ?_⟩
  have hc' : (c : F) = (c.num : F) / ((c.den : ℤ) : F) := by
    push_cast
    exact_mod_cast (Rat.num_div_den c).symm
  rw [hc', map_div₀, h₁, h₂, zpow_sub₀ hqNe13]
  simp

end LogAnalysis

private theorem inv_mem_and_val_inv2 {K F : Type} [Field K] [Field F] (z : ArithmeticCore.V.RationalPoint2 K F)
    (hz : ArithmeticCore.V.Main7.InvMemOfValNeZero z) {x : K} (hx : x ∈ z.A) (h : z.val x ≠ 0) :
    x⁻¹ ∈ z.A ∧ z.val x⁻¹ = (z.val x)⁻¹ := by
  have hi := hz x hx h
  have hx0 : x ≠ 0 := by rintro rfl; exact h (val_zero2 z)
  refine ⟨hi, ?_⟩
  have := mem_and_val_mul z hx hi
  rw [mul_inv_cancel₀ hx0, val_one2] at this
  exact (eq_inv_of_mul_eq_one_right this.symm)

private theorem ratCast_mem_and_val_eq {K F : Type} [Field K] [Field F] [CharZero F] (z : ArithmeticCore.V.RationalPoint2 K F)
    (hz : ArithmeticCore.V.Main7.InvMemOfValNeZero z) (c : ℚ) : (c : K) ∈ z.A ∧ z.val (c : K) = c := by
  have hd : ((c.den : ℤ) : K) ∈ z.A := intCast_mem z.A _
  have hValNe13 : z.val ((c.den : ℤ) : K) ≠ 0 := by
    rw [val_intCast2]; exact_mod_cast c.den_nz
  obtain ⟨hi, hiv⟩ := inv_mem_and_val_inv2 z hz hd hValNe13
  have hn : ((c.num : ℤ) : K) ∈ z.A := intCast_mem z.A _
  have e : (c : K) = ((c.num : ℤ) : K) * ((c.den : ℤ) : K)⁻¹ := by
    push_cast; rw [Rat.cast_def c, div_eq_mul_inv]
  rw [e]
  refine ⟨z.A.mul_mem hn hi, ?_⟩
  rw [mem_and_val_mul z hn hi, hiv, val_intCast2, val_intCast2]
  push_cast; rw [Rat.cast_def c, div_eq_mul_inv]

private theorem inv_mem_and_val_inv_of_det_ne_zero {K F : Type} [Field K] [Field F] (z : ArithmeticCore.V.RationalPoint2 K F)
    (hz : ArithmeticCore.V.Main7.InvMemOfValNeZero z) {μ : Type} [Fintype μ] [DecidableEq μ] (M : Matrix μ μ K)
    (hM : ∀ i j, M i j ∈ z.A) (hDetNe37 : (M.map z.val).det ≠ 0) :
    (∀ i j, M⁻¹ i j ∈ z.A) ∧ M⁻¹.map z.val = (M.map z.val)⁻¹ := by
  set integralMat : Matrix μ μ z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩ with hEntriesMem4
  have hsub : integralMat.map z.A.subtype = M := by ext i j; rfl
  have hMapEq : integralMat.map z.φ = M.map z.val := by
    ext i j; exact (val_coe z ⟨M i j, hM i j⟩).symm
  have hDetMapNe : z.φ integralMat.det ≠ 0 := by
    rw [RingHom.map_det]; exact (show (integralMat.map z.φ).det ≠ 0 by rw [hMapEq]; exact hDetNe37)
  have hDetMem : (integralMat.det : K) ∈ z.A := integralMat.det.2
  have hValNe13 : z.val (integralMat.det : K) ≠ 0 := by rw [val_coe]; exact hDetMapNe
  obtain ⟨hi, -⟩ := inv_mem_and_val_inv2 z hz hDetMem hValNe13
  have hDetNeZero2 : (integralMat.det : K) ≠ 0 := by intro h; apply hValNe13; rw [h]; exact val_zero2 z
  have hunit : IsUnit integralMat.det := by
    refine IsUnit.of_mul_eq_one (b := ⟨(integralMat.det : K)⁻¹, hi⟩) ?_
    apply Subtype.ext
    simp [mul_inv_cancel₀ hDetNeZero2]
  have hmul : integralMat * integralMat⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
  have h1 : M * (integralMat⁻¹).map z.A.subtype = 1 := by
    rw [← hsub, ← Matrix.map_mul, hmul, Matrix.map_one _ (map_zero _) (map_one _)]
  have h2 : M.map z.val * (integralMat⁻¹).map z.φ = 1 := by
    rw [← hMapEq, ← Matrix.map_mul, hmul, Matrix.map_one _ (map_zero _) (map_one _)]
  have e1 : M⁻¹ = (integralMat⁻¹).map z.A.subtype := Matrix.inv_eq_right_inv h1
  have e2 : (M.map z.val)⁻¹ = (integralMat⁻¹).map z.φ := Matrix.inv_eq_right_inv h2
  refine ⟨fun i j => by rw [e1]; exact (integralMat⁻¹ i j).2, ?_⟩
  rw [e1, e2]
  ext i j
  simp [val_coe]

theorem large_prime_log_correction_of_lifts : PrimeCorrectionFromValuationLifts := by
  intro hCMul hEquivExt hWeight _ hDual hPBound F _ _ 𝒢 a a' X L r N ι γ β _ _ _ ξ y I v u τ hLevelSet f _ hfU _ hPreserved
  obtain ⟨hb2, -, hStageBound, hMemPreimage, hbasis, hγ, hy, hXiEval, -, hJac, -, -⟩ := hLevelSet
  unfold Germ.LargePrimeLogCorrection
  intro w C hCProp hCBound q hq hqa hw hwq ρ hρ hfe
  have hSLeA : 𝒢.s ≤ a' := hStageBound.1
  have hALeL : a' ≤ L := hStageBound.2.1
  have hX : 2 ≤ X := hStageBound.2.2.1
  set baseVal := elimSizeBound r a with hsb
  have hLeSquare : baseVal ≤ baseVal ^ 2 := Nat.le_self_pow (by norm_num) baseVal
  have hALeAPrime : a ≤ a' := (le_towerBound r a).trans (hLeSquare.trans hb2)
  have hbq : baseVal < q := by omega
  have hrs : r + card β = 𝒢.s := by simpa using hbasis.2
  have hz := 𝒢.isLocal
  have hVSimplex : ∀ i j, 𝒢.weightedSimplex X L (v i (𝒢.T j)) := fun i j => hbasis.1.2 (Sum.inl i) j
  have hUSimplex : ∀ i j, 𝒢.weightedSimplex X L (u i (𝒢.T j)) := fun i j => hbasis.1.2 (Sum.inr i) j
  have hCutMono : endpointCutWeight a' 1 ≤ endpointCutWeight a' 2 := endpointCutWeight_mono_right a' (by norm_num)
  have hCutDouble : 2 * endpointCutWeight a' 2 ≤ endpointCutWeight a' 3 := two_mul_endpointCutWeight_le_succ a' 2
  have hWeightThreeLeSix : endpointCutWeight a' 3 ≤ endpointCutWeight a' 6 := endpointCutWeight_mono_right a' (by norm_num)
  have c0 : endpointCutWeight a' 0 = 1 := by simp [endpointCutWeight]
  have hWeightOnePos : 0 < endpointCutWeight a' 1 := endpointCutWeight_pos a' 1
  have hRealizableTwo2 : 𝒢.Admissible4 a' X L 2 := locally_realizable_shift_level 𝒢 hStageBound le_rfl (by omega)
  have hRealizableTwo : 𝒢.Admissible4 a' X (L + endpointCutWeight a' 1) 2 := locally_realizable_shift_level 𝒢 hStageBound (by omega) (by omega)
  have hRealizableZero : 𝒢.Admissible4 a' X (L + endpointCutWeight a' 1) 0 := locally_realizable_shift_level 𝒢 hStageBound (by omega) (by rw [c0]; omega)
  have hRealizableThree : 𝒢.Admissible4 a' X L 3 := locally_realizable_shift_level 𝒢 hStageBound le_rfl (by omega)
  have hXiMem : ∀ l, ξ l ∈ 𝒢.z.A := fun l => (hMemPreimage.2 l).1.1
  have hXiValNe : ∀ l, 𝒢.z.val (ξ l) ≠ 0 := fun l => (hMemPreimage.2 l).2
  have hfA : ∀ l, f l ∈ 𝒢.z.A := fun l => (hfU.2 l).1.1
  have hfv : ∀ l, 𝒢.z.val (f l) ≠ 0 := fun l => (hfU.2 l).2
  have hVXiMem : ∀ i l, v i (ξ l) ∈ 𝒢.z.A := fun i l =>
    ((hWeight F 𝒢 a' X L).2.2.2.2.2.1 (ξ l) (v i) hRealizableTwo2 (hMemPreimage.2 l).1 (hVSimplex i)).1
  have hUXiMem : ∀ i l, u i (ξ l) ∈ 𝒢.z.A := fun i l =>
    ((hWeight F 𝒢 a' X L).2.2.2.2.2.1 (ξ l) (u i) hRealizableTwo2 (hMemPreimage.2 l).1 (hUSimplex i)).1
  have hUFMem : ∀ i l, u i (f l) ∈ 𝒢.z.A := fun i l =>
    ((hWeight F 𝒢 a' X (L + endpointCutWeight a' 1)).2.2.2.2.2.1 (f l) (u i) hRealizableTwo (hfU.2 l).1
      (fun j => 𝒢.weightedSimplex_mono2 (by omega) le_rfl (by omega) (hUSimplex i j))).1
  have hRatMem : ∀ c : ℚ, (c : 𝒢.K) ∈ 𝒢.z.A := fun c => (ratCast_mem_and_val_eq 𝒢.z hz c).1
  have hValRat : ∀ c : ℚ, 𝒢.z.val (c : 𝒢.K) = c := fun c => (ratCast_mem_and_val_eq 𝒢.z hz c).2
  have hXiInv : ∀ l, (ξ l)⁻¹ ∈ 𝒢.z.A ∧ 𝒢.z.val (ξ l)⁻¹ = (𝒢.z.val (ξ l))⁻¹ := fun l =>
    inv_mem_and_val_inv2 𝒢.z hz (hXiMem l) (hXiValNe l)
  have hfi : ∀ l, (f l)⁻¹ ∈ 𝒢.z.A ∧ 𝒢.z.val (f l)⁻¹ = (𝒢.z.val (f l))⁻¹ := fun l =>
    inv_mem_and_val_inv2 𝒢.z hz (hfA l) (hfv l)
  have hQMem : ((q : ℕ) : 𝒢.K) ∈ 𝒢.z.A := natCast_mem 𝒢.z.A q
  have hqNe13 : (q : F) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hWQRhoLe : w (((q * ρ : ℚ)) : F) ≤ 1 := by push_cast; exact hρ
  obtain ⟨O, 𝒲, exists_representation2, hO⟩ := hPBound 𝒢.K F 𝒢.z baseVal q (q * ρ) w hz hq hbq hw hwq hWQRhoLe
  set ι' := algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) with hι'
  set d : Derivation ℚ 𝒢.K 𝒢.K := ∑ b, ((C b : ℚ) : 𝒢.K) • u b with hd
  have hDExpand : ∀ g, d g = ∑ b, ((C b : ℚ) : 𝒢.K) * u b g := fun g => by simp [hd]
  obtain ⟨D₀, hD0Spec⟩ := hCMul 𝒢.K d
  choose v' hv' using fun i => hCMul 𝒢.K (v i)
  have hSimplexElim : ∀ k, 𝒢.weightedSimplex X L (Sum.elim y (ξ ∘ I) k) := by
    rintro (k | k)
    · exact (hy k).1
    · exact (hMemPreimage.2 (I k)).1
  have hValRational : ∀ k, ∃ c : ℚ, 𝒢.z.val (Sum.elim y (ξ ∘ I) k) = c := by
    rintro (k | k)
    · exact (hy k).2
    · exact hXiEval k
  choose intVals hConstMulLe using hValRational
  have hcard : card (γ ⊕ Fin r) ≤ 2 ^ a' := by
    rw [Fintype.card_sum, Fintype.card_fin]
    have := two_mul_le_two_pow a'
    omega
  have hPolyBound2 : ∀ P : MvPolynomial (γ ⊕ Fin r) ℤ, Bounded2 baseVal P →
      ArithmeticCore.UniformSelection.PolyNorms.Small2 X (size L) P := by
    intro P hP
    have hLeSize : baseVal ≤ size L := (hLeSquare.trans hb2).trans (hALeL.trans (le_size L))
    refine ⟨hP.1.trans hLeSize, ?_⟩
    calc ArithmeticCore.UniformSelection.PolyNorms.coeffNatAbsSum5 P ≤ 2 ^ baseVal := hP.2
      _ ≤ X ^ baseVal := Nat.pow_le_pow_left (by omega) _
      _ ≤ X ^ size L := Nat.pow_le_pow_right (by omega) hLeSize
  have hPolyBound : ∀ P : MvPolynomial (γ ⊕ Fin r) ℤ, Bounded2 baseVal P →
      ι' (MvPolynomial.aeval (Sum.elim y (ξ ∘ I)) P) = 0 ∨
        ι' (MvPolynomial.aeval (Sum.elim y (ξ ∘ I)) P) ∈ 𝒲.H := by
    intro P hP
    have hreg := (hWeight F 𝒢 a' X L).2.2.2.1 (γ ⊕ Fin r) (Sum.elim y (ξ ∘ I)) P hSLeA hALeL hX hcard
      hSimplexElim (hPolyBound2 P hP)
    by_cases h0 : MvPolynomial.aeval (Sum.elim y (ξ ∘ I)) P = 0
    · left; rw [h0, map_zero]
    right
    have hRegApplied := ((hWeight F 𝒢 a' X (L + endpointCutWeight a' 1)).2.2.2.2.1 _ hRealizableZero hreg).1 h0
    have hValAeval : 𝒢.z.val (MvPolynomial.aeval (Sum.elim y (ξ ∘ I)) P) =
        ((MvPolynomial.aeval intVals P : ℚ) : F) := by
      rw [(aeval_mem_and_val_aeval12 𝒢.z _ (fun k => (hSimplexElim k).1) P).2]
      have : 𝒢.z.val ∘ Sum.elim y (ξ ∘ I) = (algebraMap ℚ F).toIntAlgHom ∘ intVals := by
        ext k; simp [hConstMulLe k]
      rw [this]
      exact (MvPolynomial.comp_aeval_apply intVals (algebraMap ℚ F).toIntAlgHom P).symm
    have hc0 : MvPolynomial.aeval intVals P ≠ 0 := by
      intro h; apply hRegApplied; rw [hValAeval, h, Rat.cast_zero]
    obtain ⟨e, he⟩ := abs_rat_eq_prime_zpow w hq hw hwq _ hc0
    exact ((hO _ hreg.1).2.2 e (by rw [hValAeval]; exact he)).1
  have hWQNonneg : 0 ≤ w q := by positivity
  have hApprox : ∀ l, 𝒲.ControlledApprox ((q : AlgebraicClosure 𝒢.K) • D₀) (ι' (f l)) := by
    intro l
    right
    obtain ⟨e, he, hae⟩ := hfe l
    obtain ⟨hH, hch⟩ := (hO (f l) (hfA l)).2.2 e he
    refine ⟨hH, ?_⟩
    have hDFMem : d (f l) ∈ 𝒢.z.A ∧
        𝒢.z.val (d (f l)) = ∑ b, (C b : F) * 𝒢.z.val (u b (f l)) := by
      rw [hDExpand]
      have := sum_mem_and_val_sum5 𝒢.z Finset.univ (fun b => ((C b : ℚ) : 𝒢.K) * u b (f l))
        (fun b _ => 𝒢.z.A.mul_mem (hRatMem _) (hUFMem b l))
      refine ⟨this.1, this.2.trans ?_⟩
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mem_and_val_mul 𝒢.z (hRatMem _) (hUFMem b l), hValRat]
    have hm1 : d (f l) * (f l)⁻¹ ∈ 𝒢.z.A := 𝒢.z.A.mul_mem hDFMem.1 (hfi l).1
    have hDiffMem : d (f l) * (f l)⁻¹ - ((ρ * e : ℚ) : 𝒢.K) ∈ 𝒢.z.A := 𝒢.z.A.sub_mem hm1 (hRatMem _)
    have hgA : (q : 𝒢.K) * (d (f l) * (f l)⁻¹ - ((ρ * e : ℚ) : 𝒢.K)) ∈ 𝒢.z.A :=
      𝒢.z.A.mul_mem hQMem hDiffMem
    have hValScaled : 𝒢.z.val ((q : 𝒢.K) * (d (f l) * (f l)⁻¹ - ((ρ * e : ℚ) : 𝒢.K))) =
        q * (hCProp l - ρ * e) := by
      rw [mem_and_val_mul 𝒢.z hQMem hDiffMem, val_natCast2, val_sub12 𝒢.z hm1 (hRatMem _), mem_and_val_mul 𝒢.z hDFMem.1 (hfi l).1,
        hDFMem.2, (hfi l).2, hValRat]
      simp only [hCProp, Matrix.vecMul, dotProduct, Germ.derivationEvalMatrix, Matrix.of_apply, Function.comp_apply]
      push_cast
      ring
    have hlt : O.valuation (ι' ((q : 𝒢.K) * (d (f l) * (f l)⁻¹ - ((ρ * e : ℚ) : 𝒢.K)))) < 1 := by
      rw [← (hO _ hgA).2.1, hValScaled, map_mul]
      calc w q * w (hCProp l - ρ * e) ≤ w q * 1 := by gcongr
        _ < 1 := by simpa using hwq
    have hIotaNe : ι' (f l) ≠ 0 := by
      rw [map_ne_zero]
      intro h; apply hfv l; rw [h, val_zero2]
    convert hlt using 2
    rw [hch, Derivation.smul_apply, hD0Spec]
    simp only [map_mul, map_sub, map_inv₀, map_natCast, map_ratCast, smul_eq_mul]
    push_cast
    field_simp
    rfl
  obtain ⟨c, hc⟩ := hPreserved v' hv' O 𝒲 ((q : AlgebraicClosure 𝒢.K) • D₀) hPolyBound hApprox
  have hBasisLeft : 𝒢.GridBoundary X L v := ⟨hbasis.1.1.comp Sum.inl Sum.inl_injective, fun i j => hVSimplex i j⟩
  have hRLeA : r ≤ a' := by omega
  have hUt : 𝒢.NonexceptionalSUnitValuationBound a' X L (ξ ∘ I) := ⟨by simpa using hRLeA, fun k => hMemPreimage.2 (I k)⟩
  obtain ⟨P₀, hP₀⟩ := hDual F 𝒢 a' X L (Fin r) (ξ ∘ I) v hRealizableThree hUt hBasisLeft hJac
  have hP0Aux := hP₀.2.2.1
  have hRowsIndependent2 : LinearIndependent F (𝒢.derivationEvalMatrix v ξ).row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : g ᵥ* ratioMinorMatrix (𝒢.z.val ∘ (ξ ∘ I)) (𝒢.derivationEvalMatrix v (ξ ∘ I)) id = 0 := by
      ext k
      have := congrFun hg (I k)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row,
        Germ.derivationEvalMatrix, Matrix.of_apply] at this
      simp only [Matrix.vecMul, dotProduct, ratioMinorMatrix, Matrix.of_apply, Germ.derivationEvalMatrix,
        Function.comp_apply,
        id, Pi.zero_apply]
      simp_rw [mul_div_assoc']
      rw [← Finset.sum_div, this, zero_div]
    exact fun i => congrFun (Matrix.eq_zero_of_vecMul_eq_zero hP0Aux h0) i
  obtain ⟨J, hMinorDetNeZero, hMinorSpec2⟩ := hEquivExt F ι (Fin r) w (fun l => 𝒢.z.val (ξ l)) (𝒢.derivationEvalMatrix v ξ) hXiValNe hRowsIndependent2
  set scaledMat : Matrix (Fin r) ι 𝒢.K := Matrix.of fun i l => v i (ξ l) * (ξ l)⁻¹ with hWAux
  have hEntriesMem : ∀ i l, scaledMat i l ∈ 𝒢.z.A := fun i l => 𝒢.z.A.mul_mem (hVXiMem i l) (hXiInv l).1
  have hEntriesVal : ∀ i l, 𝒢.z.val (scaledMat i l) = 𝒢.derivationEvalMatrix v ξ i l / 𝒢.z.val (ξ l) := by
    intro i l
    simp only [hWAux, Matrix.of_apply]
    rw [mem_and_val_mul 𝒢.z (hVXiMem i l) (hXiInv l).1, (hXiInv l).2, div_eq_mul_inv]
    rfl
  set M : Matrix (Fin r) (Fin r) 𝒢.K := scaledMat.submatrix id J with hM
  have hEntriesMem4 : ∀ i k, M i k ∈ 𝒢.z.A := fun i k => hEntriesMem i (J k)
  have hMapLogDet : M.map 𝒢.z.val = ratioMinorMatrix (fun l => 𝒢.z.val (ξ l)) (𝒢.derivationEvalMatrix v ξ) J := by
    ext i k
    simp only [hM, Matrix.map_apply, Matrix.submatrix_apply, id, ratioMinorMatrix, Matrix.of_apply]
    exact hEntriesVal i (J k)
  have hMappedDetNeZero : (M.map 𝒢.z.val).det ≠ 0 := hMapLogDet ▸ hMinorDetNeZero
  obtain ⟨hInvMem8, hValInv3⟩ := inv_mem_and_val_inv_of_det_ne_zero 𝒢.z hz M hEntriesMem4 hMappedDetNeZero
  have hDetNeZero : M.det ≠ 0 := by
    intro h
    have := (det_mem_and_val_det4 𝒢.z M hEntriesMem4).2
    rw [h, val_zero2] at this
    exact hMappedDetNeZero this.symm
  have hDetUnit : IsUnit M.det := isUnit_iff_ne_zero.mpr hDetNeZero
  have hDXiMem : ∀ l, d (ξ l) ∈ 𝒢.z.A ∧
      𝒢.z.val (d (ξ l)) = ∑ b, (C b : F) * 𝒢.z.val (u b (ξ l)) := by
    intro l
    rw [hDExpand]
    have := sum_mem_and_val_sum5 𝒢.z Finset.univ (fun b => ((C b : ℚ) : 𝒢.K) * u b (ξ l))
      (fun b _ => 𝒢.z.A.mul_mem (hRatMem _) (hUXiMem b l))
    refine ⟨this.1, this.2.trans ?_⟩
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mem_and_val_mul 𝒢.z (hRatMem _) (hUXiMem b l), hValRat]
  have hDXiInvMem : ∀ l, d (ξ l) * (ξ l)⁻¹ ∈ 𝒢.z.A := fun l => 𝒢.z.A.mul_mem (hDXiMem l).1 (hXiInv l).1
  choose approx7 hqSpec2 using fun l => exists_representation2 (ι' (ξ l))
  set g : Fin r → 𝒢.K := fun k => ((approx7 (J k) : ℚ) : 𝒢.K) - q * (d (ξ (J k)) * (ξ (J k))⁻¹) with hg
  set c₀ : Fin r → 𝒢.K := g ᵥ* M⁻¹ with hc₀
  set G : ι → 𝒢.K := fun l => q * (d (ξ l) * (ξ l)⁻¹) + ∑ i, c₀ i * scaledMat i l with hG
  set coeffMat : Matrix (Fin r) ι 𝒢.K := M⁻¹ * scaledMat with hWeightBound
  have hgA : ∀ k, g k ∈ 𝒢.z.A := fun k => 𝒢.z.A.sub_mem (hRatMem _) (𝒢.z.A.mul_mem hQMem (hDXiInvMem _))
  have hCoeffsMem : ∀ i, c₀ i ∈ 𝒢.z.A := fun i => by
    simp only [hc₀, Matrix.vecMul, dotProduct]
    exact 𝒢.z.A.sum_mem fun k _ => 𝒢.z.A.mul_mem (hgA k) (hInvMem8 k i)
  have hGMem : ∀ l, G l ∈ 𝒢.z.A := fun l => 𝒢.z.A.add_mem (𝒢.z.A.mul_mem hQMem (hDXiInvMem l))
    (𝒢.z.A.sum_mem fun i _ => 𝒢.z.A.mul_mem (hCoeffsMem i) (hEntriesMem i l))
  have hNormMem : ∀ k l, coeffMat k l ∈ 𝒢.z.A := fun k l => by
    rw [hWeightBound, Matrix.mul_apply]
    exact 𝒢.z.A.sum_mem fun i _ => 𝒢.z.A.mul_mem (hInvMem8 k i) (hEntriesMem i l)
  have hNormVal : ∀ k l, 𝒢.z.val (coeffMat k l) =
      ((ratioMinorMatrix (fun l => 𝒢.z.val (ξ l)) (𝒢.derivationEvalMatrix v ξ) J)⁻¹ * 𝒢.derivationEvalMatrix v ξ) k l / 𝒢.z.val (ξ l) := by
    intro k l
    have hs := sum_mem_and_val_sum5 𝒢.z Finset.univ (fun i => M⁻¹ k i * scaledMat i l)
      (fun i _ => 𝒢.z.A.mul_mem (hInvMem8 k i) (hEntriesMem i l))
    rw [hWeightBound, Matrix.mul_apply, hs.2, Matrix.mul_apply, Finset.sum_div, ← hMapLogDet, ← hValInv3]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mem_and_val_mul 𝒢.z (hInvMem8 k i) (hEntriesMem i l), hEntriesVal, Matrix.map_apply, mul_div_assoc]
  have hNO : ∀ k l, ι' (coeffMat k l) ∈ O := fun k l =>
    ((hO _ (hNormMem k l)).1).mp (by rw [hNormVal]; exact hMinorSpec2 k l)
  have hMatFactor : scaledMat = M * coeffMat := by
    rw [hWeightBound, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hDetUnit, Matrix.one_mul]
  have hVecMulEq : c₀ ᵥ* M = g := by
    rw [hc₀, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hDetUnit, Matrix.vecMul_one]
  have hGJ : ∀ k, G (J k) = ((approx7 (J k) : ℚ) : 𝒢.K) := by
    intro k
    have h1 : ∑ i, c₀ i * scaledMat i (J k) = (c₀ ᵥ* M) k := rfl
    simp only [hG]
    rw [h1, hVecMulEq, hg]
    ring
  set C' : Fin r → F := fun i => 𝒢.z.val (c₀ i) / q with hC'
  have hValG : ∀ l, 𝒢.z.val (G l) = q * hCBound C' l := by
    intro l
    have hs := sum_mem_and_val_sum5 𝒢.z Finset.univ (fun i => c₀ i * scaledMat i l)
      (fun i _ => 𝒢.z.A.mul_mem (hCoeffsMem i) (hEntriesMem i l))
    have e1 : 𝒢.z.val (G l) = q * (𝒢.z.val (d (ξ l)) * (𝒢.z.val (ξ l))⁻¹) +
        ∑ i, 𝒢.z.val (c₀ i) * (𝒢.derivationEvalMatrix v ξ i l / 𝒢.z.val (ξ l)) := by
      simp only [hG]
      rw [mem_and_val_add 𝒢.z (𝒢.z.A.mul_mem hQMem (hDXiInvMem l)) hs.1, mem_and_val_mul 𝒢.z hQMem (hDXiInvMem l), val_natCast2,
        mem_and_val_mul 𝒢.z (hDXiMem l).1 (hXiInv l).1, (hXiInv l).2, hs.2]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [mem_and_val_mul 𝒢.z (hCoeffsMem i) (hEntriesMem i l), hEntriesVal]
    rw [e1, (hDXiMem l).2]
    simp only [hCBound, hC', Matrix.vecMul, dotProduct, Pi.add_apply, Germ.derivationEvalMatrix, Matrix.of_apply,
      Function.comp_apply]
    simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, mul_add, add_mul]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  have hMapXiNeZero : ∀ l, ι' (ξ l) ≠ 0 := fun l => by
    rw [map_ne_zero]
    intro h; apply hXiValNe l; rw [h, val_zero2]
  set E : Derivation ℚ (AlgebraicClosure 𝒢.K) (AlgebraicClosure 𝒢.K) :=
    (q : AlgebraicClosure 𝒢.K) • D₀ + ∑ i, c i • v' i with hE
  have hXiSpec : ∀ l, ι' (ξ l) ∈ 𝒲.H ∧
      O.valuation (E (ι' (ξ l)) / ι' (ξ l) - 𝒲.ch (ι' (ξ l))) < 1 := fun l =>
    (hc l).resolve_left (hMapXiNeZero l)
  set η : ι → AlgebraicClosure 𝒢.K := fun l => E (ι' (ξ l)) / ι' (ξ l) - 𝒲.ch (ι' (ξ l)) with hη
  have hEDiv : ∀ l, E (ι' (ξ l)) / ι' (ξ l) =
      q * ι' (d (ξ l) * (ξ l)⁻¹) + ∑ i, c i * ι' (scaledMat i l) := by
    intro l
    have h1 : E (ι' (ξ l)) = q * ι' (d (ξ l)) + ∑ i, c i * ι' (v i (ξ l)) := by
      simp only [hE, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
      simp [hι', hD0Spec, hv']
    rw [h1, add_div, Finset.sum_div]
    simp only [hWAux, Matrix.of_apply, map_mul, map_inv₀]
    congr 1
    · field_simp
    · refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
  have hIotaG : ∀ l, ι' (G l) = q * ι' (d (ξ l) * (ξ l)⁻¹) + ∑ i, ι' (c₀ i) * ι' (scaledMat i l) := by
    intro l
    simp only [hG, map_add, map_mul, map_sum, map_natCast]
  set Δ : Fin r → AlgebraicClosure 𝒢.K := fun i => c i - ι' (c₀ i) with hΔ
  have hdiff : ∀ l, E (ι' (ξ l)) / ι' (ξ l) - ι' (G l) = ∑ i, Δ i * ι' (scaledMat i l) := by
    intro l
    rw [hEDiv, hIotaG]
    simp only [hΔ, sub_mul, Finset.sum_sub_distrib]
    ring
  have hDeltaSum : ∀ k, ∑ i, Δ i * ι' (M i k) = η (J k) := by
    intro k
    have h1 : ∀ i, M i k = scaledMat i (J k) := fun i => rfl
    simp only [h1]
    rw [← hdiff (J k), hGJ k, map_ratCast, ← hqSpec2 (J k)]
  have hsplit : ∀ l, ∑ i, Δ i * ι' (scaledMat i l) = ∑ k, η (J k) * ι' (coeffMat k l) := by
    intro l
    have h1 : ∀ i, scaledMat i l = ∑ k, M i k * coeffMat k l := fun i => by
      rw [hMatFactor, Matrix.mul_apply]
    simp only [h1, map_sum, map_mul, ← hDeltaSum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hIotaGch : ∀ l, ι' (G l) = 𝒲.ch (ι' (ξ l)) + (η l - ∑ k, η (J k) * ι' (coeffMat k l)) := by
    intro l
    rw [← hsplit, ← hdiff]
    simp only [hη]
    ring
  have hErrValLt : ∀ l, O.valuation (η l - ∑ k, η (J k) * ι' (coeffMat k l)) < 1 := by
    intro l
    have h1 : ∀ k, O.valuation (η (J k) * ι' (coeffMat k l)) < 1 := fun k => by
      rw [map_mul]
      calc O.valuation (η (J k)) * O.valuation (ι' (coeffMat k l)) ≤ O.valuation (η (J k)) * 1 := by
            gcongr
            exact O.valuation_le_one ⟨_, hNO k l⟩
        _ < 1 := by rw [mul_one]; exact (hXiSpec (J k)).2
    have h2 := Valuation.map_sum_lt O.valuation one_ne_zero (s := Finset.univ) (fun k _ => h1 k)
    calc O.valuation (η l - ∑ k, η (J k) * ι' (coeffMat k l))
        ≤ max (O.valuation (η l)) (O.valuation (∑ k, η (J k) * ι' (coeffMat k l))) :=
          Valuation.map_sub _ _ _
      _ < 1 := max_lt (hXiSpec l).2 h2
  refine ⟨C', fun l => ⟨?_, ?_⟩⟩
  · rw [← hValG l, (hO _ (hGMem l)).1, hIotaGch l]
    exact O.add_mem _ _ (𝒲.integral _ (hXiSpec l).1) (O.mem_of_valuation_le_one _ (hErrValLt l).le)
  · intro e he
    have hch := ((hO (ξ l) (hXiMem l)).2.2 e he).2
    have hA2 : G l - (((q * ρ * e : ℚ)) : 𝒢.K) ∈ 𝒢.z.A := 𝒢.z.A.sub_mem (hGMem l) (hRatMem _)
    have hValGDiff : 𝒢.z.val (G l - (((q * ρ * e : ℚ)) : 𝒢.K)) = q * (hCBound C' l - ρ * e) := by
      rw [val_sub12 𝒢.z (hGMem l) (hRatMem _), hValG, hValRat]
      push_cast
      ring
    rw [← hValGDiff, (hO _ hA2).2.1, map_sub, map_ratCast, ← hch, hIotaGch l]
    simpa using hErrValLt l

end ArithmeticCore.V.AtlasAssembly
