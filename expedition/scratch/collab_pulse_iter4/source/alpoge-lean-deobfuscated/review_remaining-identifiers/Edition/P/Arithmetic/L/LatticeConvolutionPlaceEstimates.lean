/- Reading edition
Combines logarithmic house estimates, finite and infinite place calculations, and
auxiliary arithmetic hypotheses to establish the lattice convolution statement.
-/

module
public import P.Arithmetic.L.LatticeConvolutionArithmeticReduction

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.Constants2.LatticeConvolution
open ArithmeticCore.V ArithmeticCore.V.QuotientClosure NumberField Module StatementData
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)

namespace LatticeConvolutionFromComponents

variable {F : Type} [Field F] [NumberField F]

theorem logHouse_mul_le2 (additionLawsExistIff : HouseBoundsStatement) (x y : 𝓞 F) : logHouse (x * y) ≤ logHouse x + logHouse y := ((additionLawsExistIff F).2 x y).1

theorem logHouse_add_le_max_add_one (additionLawsExistIff : HouseBoundsStatement) (x y : 𝓞 F) : logHouse (x + y) ≤ max (logHouse x) (logHouse y) + 1 := ((additionLawsExistIff F).2 x y).2.1

theorem logHouse_nonneg2 (additionLawsExistIff : HouseBoundsStatement) (x : 𝓞 F) : 0 ≤ logHouse x := ((additionLawsExistIff F).2 x x).2.2.2.1

theorem logHouse_le_logHouse_mul_add (additionLawsExistIff : HouseBoundsStatement) (x y : 𝓞 F) (hy : y ≠ 0) :
    logHouse x ≤ logHouse (x * y) + ((finrank ℚ F : ℝ) - 1) * logHouse y := ((additionLawsExistIff F).2 x y).2.2.2.2.1 hy

theorem integerLogHeight_norm_eq_sum_log (additionLawsExistIff : HouseBoundsStatement) (x : 𝓞 F) (hx : x ≠ 0) :
    integerLogHeight (Algebra.norm ℤ x) = ∑ v : InfinitePlace F, v.mult * Real.log (v (x : F)) :=
  ((additionLawsExistIff F).2 x x).2.2.2.2.2.2.2.1 hx

theorem logHouse_le_iff_forall_le_exp (additionLawsExistIff : HouseBoundsStatement) (x : 𝓞 F) (L : ℝ) (hL : 0 ≤ L) :
    logHouse x ≤ L ↔ ∀ v : InfinitePlace F, v (x : F) ≤ Real.exp L := ((additionLawsExistIff F).2 x x).2.2.2.2.2.2.2.2.1 L hL

theorem logHouse_zero3 (additionLawsExistIff : HouseBoundsStatement) : logHouse (0 : 𝓞 F) = 0 := by
  have h := ((additionLawsExistIff F).2 0 0).2.2.2.2.2.2.2.2.2 0
  simpa [integerLogHeight] using h

theorem logHouse_one (additionLawsExistIff : HouseBoundsStatement) : logHouse (1 : 𝓞 F) = 0 := by
  have h := ((additionLawsExistIff F).2 0 0).2.2.2.2.2.2.2.2.2 1
  simpa [integerLogHeight] using h

theorem logHouse_pow_le4 (additionLawsExistIff : HouseBoundsStatement) (x : 𝓞 F) (n : ℕ) : logHouse (x ^ n) ≤ n * logHouse x := by
  induction n with
  | zero => simp [logHouse_one additionLawsExistIff]
  | succ n ih =>
    rw [pow_succ]
    have := logHouse_mul_le2 additionLawsExistIff (x ^ n) x
    push_cast
    linarith

theorem log_house_sum_le_add_card2 (additionLawsExistIff : HouseBoundsStatement) {ι : Type} (s : Finset ι) (x : ι → 𝓞 F) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ i ∈ s, logHouse (x i) ≤ B) : logHouse (∑ i ∈ s, x i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logHouse_zero3 additionLawsExistIff, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := logHouse_add_le_max_add_one additionLawsExistIff (x a) (∑ i ∈ s, x i)
    have h2 := h a (Finset.mem_insert_self a s)
    have h3 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h4 : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
    have h5 : max (logHouse (x a)) (logHouse (∑ i ∈ s, x i)) ≤ B + s.card := max_le (by linarith) h3
    push_cast
    linarith

theorem log_house_le_of_mul_height (additionLawsExistIff : HouseBoundsStatement) (hHeightFrameNorm : HeightAndFrameNormProperties) (n y : 𝓞 F) (x : F) (B : ℝ) (hB : 0 ≤ B)
    (hx : ht x ≤ B) (hy : (y : F) = n * x) : logHouse y ≤ logHouse n + finrank ℚ F * B := by
  have hL : 0 ≤ logHouse n + finrank ℚ F * B := add_nonneg (logHouse_nonneg2 additionLawsExistIff n) (by positivity)
  refine (logHouse_le_iff_forall_le_exp additionLawsExistIff y _ hL).2 fun v => ?_
  have hn := (logHouse_le_iff_forall_le_exp additionLawsExistIff n (logHouse n) (logHouse_nonneg2 additionLawsExistIff n)).1 le_rfl v
  have hxv : v x ≤ Real.exp (finrank ℚ F * B) := by
    by_cases hx0 : x = 0
    · simp [hx0, Real.exp_nonneg]
    · have hpos : 0 < v x := InfinitePlace.pos_iff.2 hx0
      have habs := (hHeightFrameNorm F).2 x hx0 v
      have hLogLe : Real.log (v x) ≤ finrank ℚ F * B :=
        (le_abs_self _).trans (habs.trans (mul_le_mul_of_nonneg_left hx (by positivity)))
      exact (Real.log_le_iff_le_exp hpos).1 hLogLe
  rw [hy, map_mul, Real.exp_add]
  exact mul_le_mul hn hxv (apply_nonneg v x) (Real.exp_nonneg _)

theorem finitePlace_le_one_of_integer (w : FinitePlace F) (x : 𝓞 F) : w (x : F) ≤ 1 := by
  have h := FinitePlace.norm_le_one F w.maximalIdeal x
  rwa [FinitePlace.norm_embedding_eq] at h

theorem finite_place_log_nonpos (w : FinitePlace F) (x : 𝓞 F) : Real.log (w (x : F)) ≤ 0 :=
  Real.log_nonpos (apply_nonneg w _) (finitePlace_le_one_of_integer w x)

theorem exists_finset_finitePlace_eq_one2 {ι : Type} [Fintype ι] (x : ι → F) (hx : ∀ i, x i ≠ 0) :
    ∃ S : Finset (FinitePlace F), ∀ w, w ∉ S → ∀ i, w (x i) = 1 := by
  classical
  refine ⟨Finset.univ.biUnion fun i => (FinitePlace.hasFiniteMulSupport (hx i)).toFinset, fun w hw i => ?_⟩
  by_contra h
  exact hw (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (Set.Finite.mem_toFinset _).2 h⟩)

theorem finsum_eq_sum_of_zero_off {S : Finset (FinitePlace F)} (g : FinitePlace F → ℝ) (hg : ∀ w, w ∉ S → g w = 0) :
    ∑ᶠ w, g w = ∑ w ∈ S, g w :=
  finsum_eq_sum_of_support_subset g fun w hw => by
    by_contra h
    exact hw (hg w h)


theorem selected_finite_place_log_sum_lower {ζ φ : Type} [Fintype φ] (S : Finset (FinitePlace F)) (n : φ → 𝓞 F) (z : φ → ζ → F)
    (b : FinitePlace F → φ) (K : ℝ) (hb : ∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1)
    (hK : ∀ f, -∑ᶠ (w : FinitePlace F) (_ : ∀ i, w (z f i) ≤ 1), Real.log (w (n f : F)) ≤ K * onePlusLogAbsDiscriminant F)
    (hS : ∀ w, w ∉ S → ∀ f, w (n f : F) = 1) :
    -(Fintype.card φ * (K * onePlusLogAbsDiscriminant F)) ≤ ∑ w ∈ S, Real.log (w (n (b w) : F)) := by
  classical
  have hf : ∀ f, ∑ᶠ (w : FinitePlace F) (_ : ∀ i, w (z f i) ≤ 1), Real.log (w (n f : F)) =
      ∑ w ∈ S, if ∀ i, w (z f i) ≤ 1 then Real.log (w (n f : F)) else 0 := fun f => by
    calc _ = ∑ᶠ w : FinitePlace F, if ∀ i, w (z f i) ≤ 1 then Real.log (w (n f : F)) else 0 :=
          finsum_congr fun w => finsum_eq_if
      _ = _ := finsum_eq_sum_of_zero_off _ fun w hw => by simp [hS w hw f]
  have hLogSumLe : ∀ w : FinitePlace F,
      ∑ f, (if ∀ i, w (z f i) ≤ 1 then Real.log (w (n f : F)) else 0) ≤ Real.log (w (n (b w) : F)) := by
    intro w
    calc _ ≤ ∑ f, if f = b w then Real.log (w (n f : F)) else 0 := Finset.sum_le_sum fun f _ => by
          by_cases hfb : f = b w
          · subst hfb
            simp [hb w]
          · simp only [hfb, ↓reduceIte]
            split_ifs
            · exact finite_place_log_nonpos w _
            · exact le_rfl
      _ = _ := by simp
  have h1 : ∑ f, ∑ w ∈ S, (if ∀ i, w (z f i) ≤ 1 then Real.log (w (n f : F)) else 0) ≤
      ∑ w ∈ S, Real.log (w (n (b w) : F)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun w _ => hLogSumLe w
  have h2 : ∑ _f : φ, -(K * onePlusLogAbsDiscriminant F) ≤
      ∑ f, ∑ w ∈ S, (if ∀ i, w (z f i) ≤ 1 then Real.log (w (n f : F)) else 0) :=
    Finset.sum_le_sum fun f _ => by
      rw [← hf f]
      linarith [hK f]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  linarith

theorem finite_place_log_pow_mul_inv (w : FinitePlace F) (n N β : F) (A : ℕ) (hn : n ≠ 0) (hN : N ≠ 0) (hβ : β ≠ 0) :
    Real.log (w (n ^ A * (N * β⁻¹))) = A * Real.log (w n) + Real.log (w N) - Real.log (w β) := by
  have h1 : 0 < w n := FinitePlace.pos_iff.2 hn
  have h2 : 0 < w N := FinitePlace.pos_iff.2 hN
  have h3 : 0 < w β := FinitePlace.pos_iff.2 hβ
  simp only [map_mul, map_pow, map_inv₀]
  rw [Real.log_mul (pow_pos h1 A).ne' (mul_pos h2 (inv_pos.2 h3)).ne', Real.log_mul h2.ne' (inv_pos.2 h3).ne',
    Real.log_pow, Real.log_inv]
  ring

omit [NumberField F] in
theorem infinite_place_log_mul (v : InfinitePlace F) (N Θ : F) (hN : N ≠ 0) (hΘ : Θ ≠ 0) :
    Real.log (v (N * Θ)) = Real.log (v N) + Real.log (v Θ) := by
  rw [map_mul, Real.log_mul (InfinitePlace.pos_iff.2 hN).ne' (InfinitePlace.pos_iff.2 hΘ).ne']


end LatticeConvolutionFromComponents

open LatticeConvolutionFromComponents in
theorem assemble_lattice_convolution : LatticeConvolutionFromComponents := by
  intro additionLawsExistIff common hHeightFrameNorm product absNorm coprime quotient reduce infinite ζ φ _ _ d A C
  classical
  obtain ⟨K₁, hK₁⟩ := coprime d ζ
  obtain ⟨C₀, hC₀, hCLe⟩ : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ C ≤ C₀ := ⟨max C 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨K₁', hKOneNonneg, hKOneLe⟩ : ∃ K : ℝ, 0 ≤ K ∧ K₁ ≤ K := ⟨max K₁ 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨nondegBound, hInfinite⟩ := infinite ζ φ d A (K₁' * (C₀ + 1) + d * C₀ + C₀ + 1)
  obtain ⟨prodCoeff, hQuotient⟩ := quotient d φ
  obtain ⟨dimBound, hReduce⟩ := reduce d φ
  obtain ⟨heightCoeff, hHeightNonneg, hCoeffLe7⟩ : ∃ K : ℝ, 0 ≤ K ∧ prodCoeff ≤ K := ⟨max prodCoeff 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨upperCoeff, hUpperNonneg, hLeK2⟩ : ∃ K : ℝ, 0 ≤ K ∧ dimBound ≤ K := ⟨max dimBound 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨c, hcCard⟩ : ∃ c : ℝ, c = Fintype.card φ := ⟨_, rfl⟩
  have hc : 0 ≤ c := hcCard ▸ Nat.cast_nonneg _
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hJetNonneg : (0 : ℝ) ≤ nondegBound := Nat.cast_nonneg _
  have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  obtain ⟨powerBound, hPowerBoundEq⟩ : ∃ B : ℝ, B = 2 * d * c * C₀ := ⟨_, rfl⟩
  have hPowerNonneg : 0 ≤ powerBound := by rw [hPowerBoundEq]; positivity
  obtain ⟨X₀, hXZeroEq⟩ : ∃ X : ℝ, X = nondegBound + A * nondegBound + powerBound + c := ⟨_, rfl⟩
  have hXZeroNonneg : 0 ≤ X₀ := by rw [hXZeroEq]; positivity
  have hAK : 0 ≤ (A : ℝ) * K₁' * (C₀ + 1) := by positivity
  have hScaledProductNonneg2 : 0 ≤ (d : ℝ) * heightCoeff * (X₀ + 1) := by positivity
  obtain ⟨Y, hYEq⟩ : ∃ Y : ℝ, Y = X₀ + 1 + A * K₁' * (C₀ + 1) + powerBound + heightCoeff + d * heightCoeff * (X₀ + 1) := ⟨_, rfl⟩
  have hY : X₀ + 1 ≤ Y := by linarith
  have hYNonneg : 0 ≤ Y := by linarith
  have hProductNonneg11 : 0 ≤ heightCoeff * (X₀ + 1) := by positivity
  have hKYNonneg : 0 ≤ upperCoeff * Y := by positivity
  have hAcKNonneg : 0 ≤ (A : ℝ) * c * K₁' := by positivity
  obtain ⟨boundN, hNEq2⟩ : ∃ N : ℝ, N = nondegBound + heightCoeff * (X₀ + 1) + upperCoeff * Y + heightCoeff + A * c * K₁' := ⟨_, rfl⟩
  refine ⟨⌈boundN⌉₊, ?_⟩
  have hLeCeil4 : boundN ≤ (⌈boundN⌉₊ : ℝ) := Nat.le_ceil _
  intro F _ _ hd J z β a b hJBound hz hβ hb ha
  have hlDGe : 1 ≤ onePlusLogAbsDiscriminant F := (additionLawsExistIff F).1
  have hJNonneg : 0 ≤ J := by linarith
  have hd' : (finrank ℚ F : ℝ) = d := by exact_mod_cast hd
  have hdGeOne : (1 : ℝ) ≤ d := by
    rw [← hd']
    exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  have hCJLe : C * J ≤ C₀ * J := mul_le_mul_of_nonneg_right hCLe hJNonneg
  have hCJNonneg : 0 ≤ C₀ * J := by positivity
  have hzC₀ : ∀ f i, ht (z f i) ≤ C₀ * J := fun f i => (hz f i).trans hCJLe
  have hH : onePlusLogAbsDiscriminant F ≤ (C₀ + 1) * J := by linarith
  choose n₀ hn₀ using fun f => hK₁ F hd (z f) ((C₀ + 1) * J) hH fun i => by linarith [hzC₀ f i]
  choose w₀ hw₀ using fun f i => (hn₀ f).2.1 i
  have hLogNZeroBound : ∀ f, logHouse (n₀ f) ≤ K₁' * ((C₀ + 1) * J) := fun f =>
    (hn₀ f).2.2.1.trans (mul_le_mul_of_nonneg_right hKOneLe (by positivity))
  obtain ⟨T, hTEq⟩ : ∃ T : ℝ, T = K₁' * ((C₀ + 1) * J) + d * (C₀ * J) := ⟨_, rfl⟩
  have hdCNonneg : 0 ≤ (d : ℝ) * (C₀ * J) := by positivity
  have hKC : 0 ≤ K₁' * ((C₀ + 1) * J) := by positivity
  have hTNonneg : 0 ≤ T := by linarith
  have hLogNZeroLeT : ∀ f, logHouse (n₀ f) ≤ T := fun f => by linarith [hLogNZeroBound f]
  have hwLe : ∀ f i, logHouse (w₀ f i) ≤ T := fun f i => by
    have h := log_house_le_of_mul_height additionLawsExistIff hHeightFrameNorm (n₀ f) (w₀ f i) (z f i) (C₀ * J) hCJNonneg (hzC₀ f i) (hw₀ f i)
    rw [hd'] at h
    linarith [hLogNZeroBound f]
  have hCZeroJLe : C₀ * J ≤ (K₁' * (C₀ + 1) + d * C₀ + C₀ + 1) * J := by
    have : (K₁' * (C₀ + 1) + d * C₀ + C₀ + 1) * J = K₁' * ((C₀ + 1) * J) + d * (C₀ * J) + C₀ * J + J := by ring
    linarith
  have hTLe : T ≤ (K₁' * (C₀ + 1) + d * C₀ + C₀ + 1) * J := by
    have : (K₁' * (C₀ + 1) + d * C₀ + C₀ + 1) * J = K₁' * ((C₀ + 1) * J) + d * (C₀ * J) + C₀ * J + J := by ring
    linarith
  obtain ⟨n₁, w₁, y, ν, ν', hn₁, hy, hTν, hNuBound, hNuPrime, hΘ, hinf⟩ := hInfinite F hd J T z β a hJBound
    (fun f i => (hzC₀ f i).trans hCZeroJLe) (fun f => ⟨(hβ f).1, ((hβ f).2.trans hCJLe).trans hCZeroJLe⟩) ha hTNonneg hTLe
  obtain ⟨commonDen, scaledInv, hDenPos4, -, hDenSpec⟩ := common F φ fun f => (β f)⁻¹
  have hSumInvHeight : ∑ f, ht (β f)⁻¹ ≤ c * (C₀ * J) := by
    have h := Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) =>
      ((hHeightFrameNorm F).1 (β f)).trans_le ((hβ f).2.trans hCJLe)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hcCard] at h
    exact h
  have hNumeratorBound : ∀ f, logHouse (scaledInv f) ≤ powerBound * J := fun f => by
    have h := (hDenSpec f).2
    rw [hd'] at h
    have h2 : 2 * (d : ℝ) * ∑ f, ht (β f)⁻¹ ≤ 2 * d * (c * (C₀ * J)) :=
      mul_le_mul_of_nonneg_left hSumInvHeight (by positivity)
    have h3 : powerBound * J = 2 * d * (c * (C₀ * J)) := by rw [hPowerBoundEq]; ring
    linarith
  have hDenCastNe : (commonDen : F) ≠ 0 := Nat.cast_ne_zero.2 hDenPos4.ne'
  obtain ⟨Θ, hThetaEq⟩ : ∃ Θ : F, Θ = ∑ f, (y f : F) * n₁ f ^ A / β f := ⟨_, rfl⟩
  rw [← hThetaEq] at hΘ hinf
  obtain ⟨L₀, hLZeroEq2⟩ : ∃ L₀ : 𝓞 F, L₀ = ∑ f, y f * n₁ f ^ A * scaledInv f := ⟨_, rfl⟩
  obtain ⟨L, hLEq⟩ : ∃ L : φ → 𝓞 F, L = fun f => n₀ f ^ A * scaledInv f := ⟨_, rfl⟩
  have hLZeroEq : (L₀ : F) = commonDen * Θ := by
    rw [hLZeroEq2, hThetaEq, Finset.mul_sum]
    simp only [map_sum, map_mul, map_pow, ← RingOfIntegers.coe_eq_algebraMap]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [(hDenSpec f).1]
    ring
  have hLApply : ∀ f, (L f : F) = (n₀ f : F) ^ A * (commonDen * (β f)⁻¹) := fun f => by
    rw [hLEq]
    simp only [map_mul, map_pow, (hDenSpec f).1]
  have hLZeroNe : L₀ ≠ 0 := by
    intro h
    apply mul_ne_zero hDenCastNe hΘ
    rw [← hLZeroEq, h]
    simp
  have hNZeroCastNe : ∀ f, (n₀ f : F) ≠ 0 := fun f h => (hn₀ f).1 (by exact_mod_cast h)
  have hL : ∀ f, L f ≠ 0 := fun f h => by
    have h' := hLApply f
    have h0 : ((0 : 𝓞 F) : F) = 0 := by simp
    rw [h, h0] at h'
    exact mul_ne_zero (pow_ne_zero _ (hNZeroCastNe f)) (mul_ne_zero hDenCastNe (inv_ne_zero (hβ f).1)) h'.symm
  have hLogLZeroBound : logHouse L₀ ≤ X₀ * J := by
    have hB : 0 ≤ (nondegBound + A * nondegBound + powerBound) * J := by positivity
    have h := log_house_sum_le_add_card2 additionLawsExistIff Finset.univ (fun f => y f * n₁ f ^ A * scaledInv f) _ hB fun f _ => by
      have h1 := logHouse_mul_le2 additionLawsExistIff (y f * n₁ f ^ A) (scaledInv f)
      have h2 := logHouse_mul_le2 additionLawsExistIff (y f) (n₁ f ^ A)
      have h3 := logHouse_pow_le4 additionLawsExistIff (n₁ f) A
      have h4 : (A : ℝ) * logHouse (n₁ f) ≤ A * (nondegBound * J) := mul_le_mul_of_nonneg_left (((hn₁ f).2.1).trans hNuBound) hA
      have h5 := (hy f).trans hNuPrime
      have hHeight26 := hNumeratorBound f
      have h7 : (nondegBound + A * nondegBound + powerBound) * J = nondegBound * J + A * (nondegBound * J) + powerBound * J := by ring
      linarith
    rw [Finset.card_univ, ← hcCard] at h
    have hXZeroJ : X₀ * J = (nondegBound + A * nondegBound + powerBound) * J + c * J := by rw [hXZeroEq]; ring
    have hcLe : c ≤ c * J := le_mul_of_one_le_right hc (hlDGe.trans hJBound)
    rw [hLZeroEq2]
    linarith
  have hLogLLe : ∀ f, logHouse (L f) ≤ A * (K₁' * ((C₀ + 1) * J)) + powerBound * J := fun f => by
    have h1 := logHouse_mul_le2 additionLawsExistIff (n₀ f ^ A) (scaledInv f)
    have h2 := logHouse_pow_le4 additionLawsExistIff (n₀ f) A
    have h3 : (A : ℝ) * logHouse (n₀ f) ≤ A * (K₁' * ((C₀ + 1) * J)) := mul_le_mul_of_nonneg_left (hLogNZeroBound f) hA
    have h4 := hNumeratorBound f
    rw [hLEq]
    linarith
  have hXZeroJNonneg : 0 ≤ X₀ * J := by positivity
  have hlDLe : onePlusLogAbsDiscriminant F ≤ (X₀ + 1) * J := by linarith
  obtain ⟨U, M, x, hU, hM, hJointNondeg, hDetProd, hxI, hMatrixAux, hnorm⟩ :=
    hQuotient F hd L₀ L ((X₀ + 1) * J) hLZeroNe hlDLe (by linarith)
  have hUBound : logHouse U ≤ heightCoeff * ((X₀ + 1) * J) := hJointNondeg.trans (mul_le_mul_of_nonneg_right hCoeffLe7 (by positivity))
  have hLogMBound : logHouse M ≤ heightCoeff * onePlusLogAbsDiscriminant F := hDetProd.trans (mul_le_mul_of_nonneg_right hCoeffLe7 (by linarith))
  have hYJEq : (d * heightCoeff * (X₀ + 1) + heightCoeff + X₀ + 1 + A * K₁' * (C₀ + 1) + powerBound) * J = Y * J := by rw [hYEq]; ring
  have hp1 : 0 ≤ d * heightCoeff * ((X₀ + 1) * J) := by positivity
  have hp2 : 0 ≤ heightCoeff * J := by positivity
  have hp3 : 0 ≤ A * K₁' * ((C₀ + 1) * J) := by positivity
  have hPowJNonneg : 0 ≤ powerBound * J := by positivity
  have hxB : logHouse x ≤ Y * J := by
    have h1 := logHouse_le_logHouse_mul_add additionLawsExistIff x U hU
    rw [mul_comm x U, ← hMatrixAux, hd'] at h1
    have h2 := logHouse_mul_le2 additionLawsExistIff M L₀
    have h3 : ((d : ℝ) - 1) * logHouse U ≤ d * (heightCoeff * ((X₀ + 1) * J)) := by
      have h5 := logHouse_nonneg2 additionLawsExistIff U
      have hHeight26 : ((d : ℝ) - 1) * logHouse U ≤ (d - 1) * (heightCoeff * ((X₀ + 1) * J)) :=
        mul_le_mul_of_nonneg_left hUBound (by linarith)
      have h7 : 0 ≤ heightCoeff * ((X₀ + 1) * J) := by positivity
      linarith
    have h4 : heightCoeff * onePlusLogAbsDiscriminant F ≤ heightCoeff * J := mul_le_mul_of_nonneg_left hJBound hHeightNonneg
    linarith
  obtain ⟨g, μ, hxg, hg, hμ⟩ := hReduce F hd L₀ L x (Y * J) hLZeroNe (by linarith) (by linarith)
    (fun f => (hLogLLe f).trans (by linarith)) hxB hxI
  have hMThetaEq : (M : F) * Θ = U * (∑ f, (g f : F) * n₀ f ^ A / β f + μ * Θ) := by
    have h := congrArg (fun t : 𝓞 F => (t : F)) hMatrixAux
    simp only [hxg, map_add, map_sum, map_mul, ← RingOfIntegers.coe_eq_algebraMap] at h
    rw [hLZeroEq] at h
    simp only [hLApply] at h
    have hs : ∑ f, (g f : F) * ((n₀ f : F) ^ A * (commonDen * (β f)⁻¹)) = commonDen * ∑ f, (g f : F) * n₀ f ^ A / β f := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ => by ring
    rw [hs] at h
    apply mul_left_cancel₀ hDenCastNe
    linear_combination h
  obtain ⟨S₁, hS₁⟩ := exists_finset_finitePlace_eq_one2 (fun f => (n₀ f : F)) hNZeroCastNe
  obtain ⟨S₂, hS₂⟩ := exists_finset_finitePlace_eq_one2 β fun f => (hβ f).1
  obtain ⟨S₃, hSThree⟩ := exists_finset_finitePlace_eq_one2 (fun _ : Unit => (commonDen : F)) fun _ => hDenCastNe
  obtain ⟨S, hS⟩ : ∃ S : Finset (FinitePlace F), ∀ w, w ∉ S →
      (∀ f, w (n₀ f : F) = 1) ∧ (∀ f, w (β f) = 1) ∧ w (commonDen : F) = 1 := by
    refine ⟨S₁ ∪ S₂ ∪ S₃, fun w hw => ?_⟩
    simp only [Finset.mem_union, not_or] at hw
    exact ⟨hS₁ w hw.1.1, hS₂ w hw.1.2, hSThree w hw.2 ()⟩
  have hLogSumEq : ∑ᶠ w : FinitePlace F, Real.log (w (L (b w) : F)) = A * ∑ w ∈ S, Real.log (w (n₀ (b w) : F)) +
      ∑ w ∈ S, Real.log (w (commonDen : F)) - ∑ w ∈ S, Real.log (w (β (b w))) := by
    rw [finsum_eq_sum_of_zero_off (S := S) _ fun w hw => by
      rw [hLApply, finite_place_log_pow_mul_inv w _ _ _ A (hNZeroCastNe _) hDenCastNe (hβ _).1, (hS w hw).1, (hS w hw).2.1, (hS w hw).2.2]
      simp]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => by rw [hLApply, finite_place_log_pow_mul_inv w _ _ _ A (hNZeroCastNe _) hDenCastNe (hβ _).1]
  have hProduct := product F (commonDen : F) hDenCastNe
  rw [finsum_eq_sum_of_zero_off (S := S) _ fun w hw => by rw [(hS w hw).2.2, Real.log_one]] at hProduct
  have habs := absNorm F φ (Ideal.span (insert L₀ (Set.range L))) L
    (fun f => ⟨Ideal.subset_span (Set.mem_insert_of_mem _ ⟨f, rfl⟩), hL f⟩) b
  have hFn := selected_finite_place_log_sum_lower S n₀ z b K₁ hb (fun f => (hn₀ f).2.2.2) fun w hw => (hS w hw).1
  rw [← hcCard] at hFn
  have hP : integerLogHeight (Algebra.norm ℤ L₀) =
      ∑ v : InfinitePlace F, v.mult * Real.log (v (commonDen : F)) + ∑ v : InfinitePlace F, v.mult * Real.log (v Θ) := by
    rw [integerLogHeight_norm_eq_sum_log additionLawsExistIff L₀ hLZeroNe, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [hLZeroEq, infinite_place_log_mul v _ _ hDenCastNe hΘ]; ring
  have hQR : ∑ v : InfinitePlace F, v.mult * (Real.log (v Θ) + Real.log (v (β (a v)))) =
      ∑ v : InfinitePlace F, v.mult * Real.log (v Θ) + ∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hDefEq : negativeLocalLogSum β a b =
      -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) + ∑ w ∈ S, Real.log (w (β (b w)))) := by
    rw [negativeLocalLogSum, finsum_eq_sum_of_zero_off (S := S) _ fun w hw => by rw [(hS w hw).2.1, Real.log_one]]
  have hlDNonneg : 0 ≤ onePlusLogAbsDiscriminant F := by linarith
  have hAF : -(A * (c * (K₁' * onePlusLogAbsDiscriminant F))) ≤ A * ∑ w ∈ S, Real.log (w (n₀ (b w) : F)) := by
    have h1 : c * (K₁ * onePlusLogAbsDiscriminant F) ≤ c * (K₁' * onePlusLogAbsDiscriminant F) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKOneLe hlDNonneg) hc
    have h2 := mul_le_mul_of_nonneg_left
      (show -(c * (K₁' * onePlusLogAbsDiscriminant F)) ≤ ∑ w ∈ S, Real.log (w (n₀ (b w) : F)) by linarith) hA
    linarith
  have hCoeffMulLe2 : prodCoeff * onePlusLogAbsDiscriminant F ≤ heightCoeff * onePlusLogAbsDiscriminant F := mul_le_mul_of_nonneg_right hCoeffLe7 hlDNonneg
  have hCoeffLe : ((nondegBound : ℝ) + heightCoeff + A * c * K₁') * onePlusLogAbsDiscriminant F ≤ ⌈boundN⌉₊ * onePlusLogAbsDiscriminant F :=
    mul_le_mul_of_nonneg_right (by linarith) hlDNonneg
  have hCeilMul : ∀ t : ℝ, t ≤ boundN → t * J ≤ ⌈boundN⌉₊ * J := fun t ht => mul_le_mul_of_nonneg_right (ht.trans hLeCeil4) hJNonneg
  have hYJNonneg : 0 ≤ Y * J := by positivity
  have hgLog : ∀ f, logHouse (g f) ≤ ⌈boundN⌉₊ * J := fun f => by
    have h2 : dimBound * (Y * J) ≤ upperCoeff * (Y * J) := mul_le_mul_of_nonneg_right hLeK2 hYJNonneg
    have h3 := hCeilMul (upperCoeff * Y) (by linarith)
    linarith [hg f]
  have hMuLog : logHouse μ ≤ ⌈boundN⌉₊ * J := by
    have h2 : dimBound * (Y * J) ≤ upperCoeff * (Y * J) := mul_le_mul_of_nonneg_right hLeK2 hYJNonneg
    have h3 := hCeilMul (upperCoeff * Y) (by linarith)
    linarith
  have hULog : logHouse U ≤ ⌈boundN⌉₊ * J := by
    have h3 := hCeilMul (heightCoeff * (X₀ + 1)) (by linarith)
    linarith
  have hMN : logHouse M ≤ ⌈boundN⌉₊ * onePlusLogAbsDiscriminant F := hLogMBound.trans (mul_le_mul_of_nonneg_right (by linarith) hlDNonneg)
  refine ⟨fun f s => cond s (n₁ f) (n₀ f), fun f s i => cond s (w₁ f i) (w₀ f i), y, g, U, M, μ, ν, ν', ?_,
    fun f => ⟨hy f, hgLog f⟩, hNuBound.trans (hCeilMul nondegBound (by linarith)), hNuPrime.trans (hCeilMul nondegBound (by linarith)), hU, hULog, hM, hMN,
    hMuLog, ?_, ?_, ?_⟩
  · intro f s
    cases s
    · exact ⟨(hn₀ f).1, (hLogNZeroLeT f).trans hTν, fun i => ⟨hw₀ f i, (hwLe f i).trans hTν⟩⟩
    · exact hn₁ f
  · simp only [Bool.cond_true]
    rw [← hThetaEq]
    exact hΘ
  · simp only [Bool.cond_true, Bool.cond_false]
    rw [← hThetaEq]
    exact hMThetaEq
  · linarith

end ArithmeticCore.ExtendedVars.Constants2.LatticeConvolution
