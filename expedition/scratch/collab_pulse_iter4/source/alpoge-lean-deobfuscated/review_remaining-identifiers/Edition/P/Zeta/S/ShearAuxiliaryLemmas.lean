/- Reading edition
Collects union bounds, ZMod casting facts, embedding injectivity, balanced shear maps,
shift increment identities, interpolation entropy bounds and arithmetic estimates used to
assemble the sheared cell approximation.
-/

module
public import P.Zeta.F.FiberElementPrimeApprox
public import P.Zeta.W.WraparoundCountingBounds
public import P.ZeroEstimates.F.FlatSubconeBoxSumCalculus
public import P.ZeroEstimates.S.SparseConeSumsAndModularIndependence
public import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties
public import P.ZeroEstimates.M.ModularDecompositionAndConeMass

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.ShearAuxiliary

open ZeroEstimates ZeroEstimates.Cone AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta ZetaTheory.IsAdmissibleZeta.ShearedCellApprox.ShearCarry

section Estimates14

theorem measure_mono5 {A B : SampleDomain → Prop} (h : ∀ o, A o → B o) : prob A ≤ prob B := by
  unfold prob
  exact measureReal_mono (fun o ho => h o ho)

theorem measure_or_le_add3 (A B : SampleDomain → Prop) : prob (fun o => A o ∨ B o) ≤ prob A + prob B := by
  unfold prob
  have : {o | A o ∨ B o} = {o | A o} ∪ {o | B o} := by ext; simp
  rw [this]
  exact measureReal_union_le _ _

theorem prob_exists_le_sum2 {ι : Type} (s : Finset ι) (A : ι → SampleDomain → Prop) :
    prob (fun o => ∃ i ∈ s, A i o) ≤ ∑ i ∈ s, prob (A i) := by
  unfold prob
  have : {o | ∃ i ∈ s, A i o} = ⋃ i ∈ s, {o | A i o} := by ext; simp
  rw [this]
  exact measureReal_biUnion_finset_le _ _

end Estimates14

section Construction3

variable {Pl Rest σ : Type} (e : PairDecomposition Pl Rest σ)

theorem zmod_val_cast_of_nonneg_lt {n : ℕ} [NeZero n] (s : ℤ) (h0 : 0 ≤ s) (h1 : s < n) (q : ℕ) :
    ((((s : ZMod n)).val : ℕ) : ZMod q) = ((s : ℤ) : ZMod q) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have hk : k < n := by exact_mod_cast h1
  rw [Int.cast_natCast, ZMod.val_natCast_of_lt hk, Int.cast_natCast]

theorem shear_up_val_cast_of_not_wraps {N : σ → ℕ} [∀ α, NeZero (N α)] (v : ℤ) (z : Box N) (π : Pl)
    (h : shearWraps e v z π = false) (q : ℕ) :
    ((((e.shearMatrix v z (e.up π)).val : ℕ) : ZMod q)) =
      (((((z (e.up π)).val : ℤ) + v * (z (e.lo π)).val : ℤ)) : ZMod q) := by
  rw [PairDecomposition.shear_matrix_up]
  have hw : 0 ≤ ((z (e.up π)).val : ℤ) + v * ((z (e.lo π)).val : ℤ) ∧
      ((z (e.up π)).val : ℤ) + v * ((z (e.lo π)).val : ℤ) < (N (e.up π) : ℤ) := by
    simp only [shearWraps, decide_eq_false_iff_not, not_or, not_lt, not_le] at h
    exact h
  have hcast : z (e.up π) + (((v * ((z (e.lo π)).val : ℤ) : ℤ)) : ZMod (N (e.up π))) =
      (((((z (e.up π)).val : ℤ) + v * (z (e.lo π)).val : ℤ)) : ZMod (N (e.up π))) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [hcast, zmod_val_cast_of_nonneg_lt _ hw.1 hw.2]

theorem up_injective : Function.Injective e.up := by
  intro a b h
  have := e.injective h
  simp only [Sum.inl.injEq, Prod.mk.injEq] at this
  exact this.1

theorem up_ne_lo (π π' : Pl) : e.up π ≠ e.lo π' := by
  intro h
  have := e.injective h
  simp only [Sum.inl.injEq, Prod.mk.injEq] at this
  exact absurd this.2 (by decide)

theorem shear_combination_isBalanced [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (m : ℕ) [NeZero m]
    (s : ZMod m) : isBalancedMap (fun E : σ → ZMod m => fun π => E (e.up π) + s * E (e.lo π)) := by
  classical
  let f : (σ → ZMod m) →+ (Pl → ZMod m) :=
    { toFun := fun E π => E (e.up π) + s * E (e.lo π)
      map_zero' := by funext π; simp
      map_add' := by intro E E'; funext π; simp only [Pi.add_apply]; ring }
  have hsurj : Function.Surjective f := by
    intro t
    refine ⟨fun α => if h : ∃ π, e.up π = α then t h.choose else 0, ?_⟩
    funext π
    have hex : ∃ π', e.up π' = e.up π := ⟨π, rfl⟩
    have hch : hex.choose = π := up_injective e hex.choose_spec
    have hlo : ¬ ∃ π', e.up π' = e.lo π := fun ⟨π', h⟩ => up_ne_lo e π' π h
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [dif_pos hex, dif_neg hlo, mul_zero, add_zero, hch]
  exact uniform_fibers_surjective_add_hom f hsurj

end Construction3


section Bounds5

variable {Pl Rest σ : Type} [Fintype Pl] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)

open Classical in
theorem prob_sheared_upper_ne_le {Q : σ → ℕ} [∀ α, NeZero (Q α)] (B : SampleDomain → Box Q) (hB : Uniform2 B) (v : ℤ) {width5 : ℝ}
    (hWidthPos2 : 0 < width5) (hEval13 : scaleGap e Q (|v| * width5) 1) {m : ℕ} [NeZero m] (E : σ → SampleDomain → ZMod m) {τ : ℝ}
    (hE : Bounds5 τ E (fun α => lift2 fun o => B o α)) :
    prob (fun o => (fun π => ((((shearedUpper e v B o π)).val : ℕ) : ZMod m)) ≠
             fun π => E (e.up π) o + (v : ZMod m) * E (e.lo π) o) ≤ Fintype.card Pl * (1 / width5 + 2 * τ) := by
  have hsub : ∀ o, (fun π => ((((shearedUpper e v B o π)).val : ℕ) : ZMod m)) ≠
      (fun π => E (e.up π) o + (v : ZMod m) * E (e.lo π) o) →
      ∃ π ∈ Finset.univ, (shearWraps e v (B o) π = true ∨
        (E (e.up π) o ≠ project2 m (lift2 fun o => B o (e.up π)) o ∨ E (e.lo π) o ≠ project2 m (lift2 fun o => B o (e.lo π)) o)) := by
    intro o hO
    by_contra imported_bound_spec
    push_neg at imported_bound_spec
    apply hO
    funext π
    obtain ⟨hw, hu, hl⟩ := imported_bound_spec π (Finset.mem_univ _)
    have hw' : shearWraps e v (B o) π = false := by simpa using hw
    show ((((e.shearMatrix v (B o) (e.up π))).val : ℕ) : ZMod m) = _
    rw [shear_up_val_cast_of_not_wraps e v (B o) π hw' m, hu, hl]
    simp only [project2, lift2]
    push_cast
    ring
  have hπ : ∀ π : Pl, prob (fun o => shearWraps e v (B o) π = true ∨
      (E (e.up π) o ≠ project2 m (lift2 fun o => B o (e.up π)) o ∨ E (e.lo π) o ≠ project2 m (lift2 fun o => B o (e.lo π)) o)) ≤
        1 / width5 + 2 * τ := by
    intro π
    have h1 := prob_shear_wraps_le_inv e v hB hWidthPos2 hEval13 π
    have h2 := hE.2 (e.up π)
    have h3 := hE.2 (e.lo π)
    have h4 := measure_or_le_add3 (fun o => E (e.up π) o ≠ project2 m (lift2 fun o => B o (e.up π)) o)
      (fun o => E (e.lo π) o ≠ project2 m (lift2 fun o => B o (e.lo π)) o)
    have h5 := measure_or_le_add3 (fun o => shearWraps e v (B o) π = true)
      (fun o => E (e.up π) o ≠ project2 m (lift2 fun o => B o (e.up π)) o ∨ E (e.lo π) o ≠ project2 m (lift2 fun o => B o (e.lo π)) o)
    linarith
  calc _ ≤ _ := measure_mono5 hsub
    _ ≤ _ := prob_exists_le_sum2 _ _
    _ ≤ ∑ place3 : Pl, (1 / width5 + 2 * τ) := Finset.sum_le_sum fun π _ => hπ π
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Bounds5

section Target

theorem shift_increment_paired_cone_eq (w : ZeroEstimates.Setup2) (P : Nat.Primes) (hPrimeGeSeven : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime] (n : ℕ)
    (E₁ E₂ : SampleDomain → ZMod ((P : ℕ) ^ n)) (h₂ : Uniform2 E₂) (s : ZMod (P : ℕ))
    (hL : Uniform2 fun o => E₁ o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E₂ o) :
    (w.core P).shiftIncrement (pairedCone (w.sys P hPrimeGeSeven) n (prefixProfile n fun _ => 1) 0 E₁ E₂ ((s : OnePoint (ZMod (P : ℕ))))) =
      partitionValue (w.A.res P) fun o => E₁ o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E₂ o := by
  have hEvalAtS : pairedCone (w.sys P hPrimeGeSeven) n (prefixProfile n fun _ => 1) 0 E₁ E₂ ((s : OnePoint (ZMod (P : ℕ)))) =
      layeredDigitSum (w.sys P hPrimeGeSeven) n (prefixProfile n 1) (fun o => E₁ o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E₂ o) ⊞₂
        layeredDigitSum (w.sys P hPrimeGeSeven) n 0 E₂ := rfl
  rw [hEvalAtS, layered_digit_sum_zero (w.sys P hPrimeGeSeven) h₂, box_zero, layered_digit_sum_unit_step (w.sys P hPrimeGeSeven) w.uniform_zilber_pink_of_reduction le_rfl hL]
  have hComposeLinearEq : (reduce2 (P : ℕ) n ∘ fun o => E₁ o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E₂ o) =
      fun o => E₁ o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E₂ o := funext fun o => reduce_self _
  rw [hComposeLinearEq, (w.core P).pushforward_partitionElement hL.1]

theorem shift_increment_box_sum_eq (w : ZeroEstimates.Setup2) (P : Nat.Primes) (hPrimeGeSeven : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime] (n : ℕ)
    {Pl Rest σ : Type} [Fintype Pl] [DecidableEq Pl] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
    (E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)) (hE : Uniform2 fun o α => E α o) (s : ZMod (P : ℕ)) {Γ : Type} (R : SampleDomain → Γ)
    (hR : Loc R) :
    (w.core P).shiftIncrement (coneSum Finset.univ (fun π => pairedCone (w.sys P hPrimeGeSeven) n (prefixProfile n fun _ => 1) 0 (E (e.up π))
        (E (e.lo π)) ((s : OnePoint (ZMod (P : ℕ))))) ⊞₂ partitionValue (w.core P).W' R) =
      partitionValue (w.A.res P) (fun o π => E (e.up π) o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E (e.lo π) o) ⊞₂
        partitionValue (w.A.res P) R := by
  classical
  have hΛ : Uniform2 (fun o π => E (e.up π) o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E (e.lo π) o) :=
    hE.comp (shear_combination_isBalanced e _ _)
  have hNondegLinear : ∀ π, Uniform2 (fun o => E (e.up π) o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E (e.lo π) o) :=
    fun π => nondegenerate_coord12 (E := fun π o => E (e.up π) o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E (e.lo π) o) hΛ π
  rw [(w.core P).pushforward_add, (w.core P).pushforward_partitionElement hR, ZeroEstimates.Core.shift_finsetBoxSum]
  congr 1
  have hCoreEvalEq : (fun π => (w.core P).shiftIncrement (pairedCone (w.sys P hPrimeGeSeven) n (prefixProfile n fun _ => 1) 0 (E (e.up π))
      (E (e.lo π)) ((s : OnePoint (ZMod (P : ℕ)))))) =
      fun π => partitionValue (w.A.res P) (fun o => E (e.up π) o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E (e.lo π) o) :=
    funext fun π => shift_increment_paired_cone_eq w P hPrimeGeSeven n _ _ (nondegenerate_coord12 hE (e.lo π)) s (hNondegLinear π)
  rw [hCoreEvalEq]
  have h1 := ZeroEstimates.mix_rows_one_eq_partition_element (w.A.res P) (mutually_indep_of_nondegenerate5 hΛ) (fun π => (hNondegLinear π).1)
  simpa [ZeroEstimates.mixRows] using h1

end Target


section Construction5

variable {Pl Rest σ : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : PairDecomposition Pl Rest σ)

theorem exists_box_with_upper_values {q : σ → ℕ} [∀ α, NeZero (q α)] (t : ∀ π, ZMod (q (e.up π))) : ∃ b : Box q, ∀ π, b (e.up π) = t π := by
  classical
  refine ⟨fun α => if h : ∃ π, e.up π = α then ((t h.choose).val : ZMod (q α)) else 0, fun π => ?_⟩
  have hex : ∃ π', e.up π' = e.up π := ⟨π, rfl⟩
  have key : ∀ π' : Pl, π' = π → ((t π').val : ZMod (q (e.up π))) = t π := by
    rintro π' rfl
    exact ZMod.natCast_zmod_val _
  simp only
  rw [dif_pos hex]
  exact key _ (up_injective e hex.choose_spec)

theorem upper_projection_isBalanced {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] :
    isBalancedMap (fun p : Box Q × Box N => ((fun π => p.1 (e.up π) : ∀ π, ZMod (Q (e.up π))),
      (fun π => p.2 (e.up π) : ∀ π, ZMod (N (e.up π))))) := by
  classical
  let f : Box Q × Box N →+ (∀ π, ZMod (Q (e.up π))) × (∀ π, ZMod (N (e.up π))) :=
    { toFun := fun p => (fun π => p.1 (e.up π), fun π => p.2 (e.up π))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hsurj : Function.Surjective f := by
    rintro ⟨t₁, t₂⟩
    obtain ⟨b₁, h₁⟩ := exists_box_with_upper_values e t₁
    obtain ⟨b₂, h₂⟩ := exists_box_with_upper_values e t₂
    refine ⟨(b₁, b₂), ?_⟩
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    exact Prod.ext (funext h₁) (funext h₂)
  exact uniform_fibers_surjective_add_hom f hsurj

end Construction5

section Num

theorem entropy_error_le_of_le_inv_pow {T : ℝ} (hT : 100 ≤ T) {c c₁ : ℕ} (hc : 8 * c₁ + 64 ≤ c) {τ₀ : ℝ} (h0 : 0 ≤ τ₀)
    (hτ : τ₀ ≤ 3 * T * (T ^ c)⁻¹) : τ₀ ≤ 1 / 2 ∧ entropyScale τ₀ (T ^ 2) ≤ 2 * (T ^ (c₁ + 4))⁻¹ := by
  have hOneLeT5 : (1 : ℝ) ≤ T := by linarith
  have hTPos4 : (0 : ℝ) < T := by linarith
  have hTPowLe : T ^ (4 * c₁ + 18) ≤ T ^ c := pow_le_pow_right₀ hOneLeT5 (by omega)
  have hsplit : T ^ (4 * c₁ + 18) = T * T * T ^ (4 * c₁ + 16) := by ring
  have hA : 0 < T ^ (4 * c₁ + 16) := by positivity
  have hb : 3 * T * (T ^ c)⁻¹ ≤ (T ^ (4 * c₁ + 16))⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hA]
    have h3 : 3 * T * T ^ (4 * c₁ + 16) ≤ T * T * T ^ (4 * c₁ + 16) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hA.le
    linarith
  have hA1 : (1 : ℝ) ≤ T ^ (4 * c₁ + 16) := one_le_pow₀ hOneLeT5
  refine ⟨?_, ?_⟩
  · have : (T ^ (4 * c₁ + 16))⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) (le_trans (by nlinarith) (le_self_pow₀ hOneLeT5 (by omega)))
    linarith
  · have he : (0 : ℝ) < (T ^ (c₁ + 2))⁻¹ := by positivity
    have he1 : (T ^ (c₁ + 2))⁻¹ ≤ 1 / T ^ 2 := by
      rw [one_div]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT5 (by omega))
    have hHundredLeTSq : (100 : ℝ) ≤ T ^ 2 := by nlinarith
    have heq : ((T ^ (c₁ + 2))⁻¹ / T ^ 2) ^ 4 = (T ^ (4 * c₁ + 16))⁻¹ := by
      rw [div_pow, inv_pow, ← pow_mul, ← pow_mul, div_eq_mul_inv, ← mul_inv, ← pow_add]
      congr 2
      ring
    have h := errorBound_le_two_e_div_T hHundredLeTSq he he1 h0 (by     rw [heq]; linarith)
    have heq2 : 2 * (T ^ (c₁ + 2))⁻¹ / T ^ 2 = 2 * (T ^ (c₁ + 4))⁻¹ := by
      rw [mul_div_assoc, div_eq_mul_inv, ← mul_inv, ← pow_add]
    rw [heq2] at h
    exact h

end Num


section Final

theorem dist_add_right_le2 {K : Type} [Field K] (W : EquivariantModel K) (x x' y : W.M.F) {b : ℝ}
    (h : dist x x' ≤ b) : dist (x ⊞₂ y) (x' ⊞₂ y) ≤ b := by
  have h1 := dist_box_eq_of_compatible x y x' y
  rw [dist_self, add_zero] at h1
  exact h1.trans h

theorem four_le_log_bound {T Θ q n : ℝ} (hT : 100 ≤ T) {c : ℕ} (hc : 64 ≤ c) (hn : 1 ≤ n) (hq : n * T ^ c ≤ q)
    (hΘ : Real.log q ≤ Θ) : 4 ≤ Θ := by
  have hTPos4 : 0 < T := by linarith
  have hTPowPos : 0 < T ^ c := pow_pos hTPos4 c
  have hq' : T ^ c ≤ q := le_trans (le_mul_of_one_le_left hTPowPos.le hn) hq
  have hLogTPowLeLogQ : Real.log (T ^ c) ≤ Real.log q := Real.log_le_log hTPowPos hq'
  rw [Real.log_pow] at hLogTPowLeLogQ
  have hLogTwoLeLogT : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
  have hLogTwoLower := Real.log_two_gt_d9
  have hSixtyFourLe2 : (64 : ℝ) ≤ c := by exact_mod_cast hc
  have hLogTLower : (0.69 : ℝ) ≤ Real.log T := by linarith
  have : (64 : ℝ) * 0.69 ≤ (c : ℝ) * Real.log T := mul_le_mul hSixtyFourLe2 hLogTLower (by norm_num) (by linarith)
  linarith

theorem mul_four_mul_le_of_eq_zero_or_four_le {s Θ x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (h : s = 0 ∨ 4 ≤ Θ) : s * (4 * x) ≤ s * Θ * x := by
  rcases h with h | h
  · simp [h]
  · have := mul_le_mul_of_nonneg_left h (mul_nonneg hs hx)
    nlinarith

theorem weighted_error_le_add_inv_pow {T s x Θ f₁ f₂ : ℝ} {c₁ : ℕ} (hT : 100 ≤ T) (hs0 : 0 ≤ s) (hs : s ≤ T)
    (hA : s * (4 * x) ≤ s * Θ * x) (hf₁ : f₁ ≤ 2 * (T ^ (c₁ + 4))⁻¹) (hf₂ : f₂ ≤ 2 * (T ^ (c₁ + 4))⁻¹) :
    s * (4 * x + 4 / T ^ (c₁ + 2)) + (4 * f₁ + 2 * f₂) ≤ s * Θ * x + (T ^ c₁)⁻¹ := by
  have hTPos4 : 0 < T := by linarith
  have hOneLeT5 : (1 : ℝ) ≤ T := by linarith
  have hSMulLeTMul : s * (4 / T ^ (c₁ + 2)) ≤ T * (4 / T ^ (c₁ + 2)) :=
    mul_le_mul_of_nonneg_right hs (by positivity)
  have hu : 0 < (T ^ c₁)⁻¹ := by positivity
  have e2 : T * (4 / T ^ (c₁ + 2)) = 4 * ((T ^ c₁)⁻¹ * T⁻¹) := by
    rw [pow_add]; field_simp
  have hInvTPowSplit : (T ^ (c₁ + 4))⁻¹ = (T ^ c₁)⁻¹ * (T ^ 4)⁻¹ := by rw [pow_add, mul_inv]
  have hTi : T⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hT
  have hInvTPowLe2 : (T ^ 4)⁻¹ ≤ 1 / 100 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (le_trans hT (le_self_pow₀ hOneLeT5 (by norm_num)))
  have hMulInvTLe : (T ^ c₁)⁻¹ * T⁻¹ ≤ (T ^ c₁)⁻¹ * (1 / 100) := mul_le_mul_of_nonneg_left hTi hu.le
  have hMulInvTFourthLe : (T ^ c₁)⁻¹ * (T ^ 4)⁻¹ ≤ (T ^ c₁)⁻¹ * (1 / 100) := mul_le_mul_of_nonneg_left hInvTPowLe2 hu.le
  have hSMulAdd : s * (4 * x + 4 / T ^ (c₁ + 2)) = s * (4 * x) + s * (4 / T ^ (c₁ + 2)) := mul_add _ _ _
  rw [hInvTPowSplit] at hf₁ hf₂
  linarith

end Final

end ZetaTheory.IsAdmissibleZeta.ShearAuxiliary
