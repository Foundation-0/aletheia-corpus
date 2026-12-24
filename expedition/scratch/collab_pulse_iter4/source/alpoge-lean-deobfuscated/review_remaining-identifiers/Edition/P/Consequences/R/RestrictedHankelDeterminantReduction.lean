/- Reading edition
Combines determinant congruences, weighted matrix bounds and formal exponential series
estimates to establish the restricted Hankel growth reduction under the supplied
hypotheses.
-/

module
public import P.Consequences.C.CurveDifferentialsAndTaylorDeterminants

@[expose] public section

noncomputable section

namespace ArithmeticResults.Curves2

open Finset

namespace RestrictedHankelGrowthReduction

section SelectionBounds

variable {R M : Type} [CommRing R] [Algebra ℚ R] (S : WeightedFiltration R M)

theorem mem_of_weight_eq_of_le {a : R} {α α' : M → ℤ} {ρ ρ' : ℝ} (h : a ∈ S.V α ρ) (hα : α = α') (hρ : ρ ≤ ρ') :
    a ∈ S.V α' ρ' :=
  hα ▸ S.mono α ρ ρ' hρ h

theorem pow_mem_zero_weight {a : R} (h : a ∈ S.V 0 0) (m : ℕ) : a ^ m ∈ S.V 0 0 := by
  induction m with
  | zero => simpa using S.one_mem
  | succ m ih => simpa [pow_succ] using S.mul_mem 0 0 0 0 _ _ ih h

end SelectionBounds

section Poly

variable {A M J : Type} [CommRing A] [Algebra ℚ A] {S : WeightedFiltration A M} {wt : J → M → ℤ}
  {S' : WeightedFiltration (MvPolynomial J A) M}

theorem constant_mem_of_mem (hS' : ∀ α ρ H, H ∈ S'.V α ρ ↔ S.Poly wt H α ρ) {x : A} {α : M → ℤ} {ρ : ℝ}
    (h : x ∈ S.V α ρ) : MvPolynomial.C x ∈ S'.V α ρ := by
  classical
  rw [hS']
  intro β
  rw [MvPolynomial.coeff_C]
  split_ifs with hβ
  · subst hβ
    simpa using h
  · exact zero_mem _

theorem variable_mem_neg_weight (hS' : ∀ α ρ H, H ∈ S'.V α ρ ↔ S.Poly wt H α ρ) (j : J) :
    MvPolynomial.X j ∈ S'.V (-wt j) 0 := by
  classical
  rw [hS']
  intro β
  rw [MvPolynomial.coeff_X]
  split_ifs with hβ
  · subst hβ
    simpa using S.one_mem
  · exact zero_mem _

end Poly

section Series

variable {A M : Type} [CommRing A] [Algebra ℚ A] {S : WeightedFiltration A M} {s : ℕ}
  {S' : WeightedFiltration (PowerSeries A) M}

theorem powerSeries_C_mem (hS' : ∀ α ρ f, f ∈ S'.V α ρ ↔ S.seriesBound s f α ρ) {x : A} {α : M → ℤ} {ρ : ℝ}
    (h : x ∈ S.V α ρ) : PowerSeries.C x ∈ S'.V α ρ := by
  rw [hS']
  intro m
  rw [PowerSeries.coeff_C]
  split_ifs with hm
  · subst hm
    simpa using h
  · exact zero_mem _

theorem exp_series_mem_zero_weight (hS' : ∀ α ρ f, f ∈ S'.V α ρ ↔ S.seriesBound s f α ρ) {a : A} (h : a ∈ S.V 0 0) :
    expSeries2 a ∈ S'.V 0 0 := by
  rw [hS']
  intro m
  rw [expSeries2, PowerSeries.coeff_mk]
  exact S.mono _ _ _ (by positivity) (Submodule.smul_mem _ _ (pow_mem_zero_weight S h m))

theorem constantCoeff_exp_series (a : A) : PowerSeries.constantCoeff (expSeries2 a) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, expSeries2, PowerSeries.coeff_mk]
  simp

end Series

section CenterCompat

variable {B ι J : Type} [CommRing B] [Fintype ι] [DecidableEq ι] [Fintype J]

theorem dvd_det_sub_det_of_entrywise (x : B) (Z Z' : Matrix ι ι B) (h : ∀ a b, x ∣ Z a b - Z' a b) : x ∣ Z.det - Z'.det := by
  have e : ∀ y z : B, x ∣ y - z ↔
      Ideal.Quotient.mk (Ideal.span {x}) y = Ideal.Quotient.mk (Ideal.span {x}) z := fun y z => by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  rw [e, RingHom.map_det, RingHom.map_det]
  congr 1
  ext a b
  exact (e _ _).1 (h a b)

theorem dvd_scaled_det_sub_scaled_det (x θ κ : B) (γ δ : J → ℕ → B) (W : J → ℕ → Matrix ι ι B) (n : ℕ)
    (h : ∀ l, ∀ j < n, x ∣ θ * γ l j - κ * δ l j) :
    x ∣ θ ^ Fintype.card ι * (κ • (1 : Matrix ι ι B) + ∑ l, ∑ j ∈ range n, γ l j • W l j).det -
      κ ^ Fintype.card ι * (θ • (1 : Matrix ι ι B) + ∑ l, ∑ j ∈ range n, δ l j • W l j).det := by
  rw [← Matrix.det_smul, ← Matrix.det_smul]
  apply dvd_det_sub_det_of_entrywise
  intro a b
  have hsum : ∑ l, ∑ j ∈ range n, (θ * γ l j - κ * δ l j) * W l j a b =
      θ * ∑ l, ∑ j ∈ range n, γ l j * W l j a b - κ * ∑ l, ∑ j ∈ range n, δ l j * W l j a b := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, sub_mul, mul_assoc]
  have hEntryMem6 : (θ • (κ • (1 : Matrix ι ι B) + ∑ l, ∑ j ∈ range n, γ l j • W l j)) a b -
      (κ • (θ • (1 : Matrix ι ι B) + ∑ l, ∑ j ∈ range n, δ l j • W l j)) a b =
      ∑ l, ∑ j ∈ range n, (θ * γ l j - κ * δ l j) * W l j a b := by
    rw [hsum]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, smul_eq_mul]
    ring
  rw [hEntryMem6]
  exact Finset.dvd_sum fun l _ => Finset.dvd_sum fun j hj =>
    dvd_mul_of_dvd_left (h l j (Finset.mem_range.1 hj)) _

theorem constant_coeff_det_eq_one (θ : PowerSeries B) (δ : J → ℕ → PowerSeries B)
    (W : J → ℕ → Matrix ι ι (PowerSeries B)) (n : ℕ) (hθ : PowerSeries.constantCoeff θ = 1)
    (hδ : ∀ l, ∀ j < n, PowerSeries.constantCoeff (δ l j) = 0) :
    PowerSeries.constantCoeff (θ • (1 : Matrix ι ι _) + ∑ l, ∑ j ∈ range n, δ l j • W l j).det = 1 := by
  have hConstCoeff : (PowerSeries.constantCoeff (R := B)).mapMatrix
      (θ • (1 : Matrix ι ι _) + ∑ l, ∑ j ∈ range n, δ l j • W l j) = 1 := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sum_apply, smul_eq_mul, map_add, map_mul, map_sum, hθ, one_mul]
    rw [Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun j hj => by
      rw [hδ l j (Finset.mem_range.1 hj), zero_mul], add_zero]
    rw [Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [RingHom.map_det, hConstCoeff, Matrix.det_one]

end CenterCompat

section Quotient

variable {B : Type} [CommRing B]

theorem dvd_cross_difference_of_congruences (x : B) {K Θ N₀ nPrime2 c E₀ ePrime2 T₀ tPrime2 f fPrime fPrimePrime targetNum targetDen : B} (hK : IsUnit K) (hN : IsUnit N₀)
    (h₁ : x ∣ nPrime2 * fPrime - ePrime2 * tPrime2) (h₂ : x ∣ N₀ * fPrimePrime - E₀ * T₀) (h₃ : x ∣ Θ * fPrime - K * targetNum)
    (h₄ : x ∣ Θ * fPrimePrime - K * targetDen) (h₅ : tPrime2 = f * T₀) (h₆ : nPrime2 = c * N₀) :
    x ∣ ePrime2 * targetDen * f - c * targetNum * E₀ := by
  set π := Ideal.Quotient.mk (Ideal.span {x})
  have e : ∀ y z : B, x ∣ y - z ↔ π y = π z := fun y z => by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  rw [e] at h₁ h₂ h₃ h₄ ⊢
  have hu : IsUnit (π K * π N₀) := (hK.map π).mul (hN.map π)
  apply_fun π at h₅ h₆
  simp only [map_mul] at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
  apply hu.mul_left_cancel
  linear_combination (-(π ePrime2 * π f * π N₀)) * h₄ + (π Θ * π ePrime2 * π f) * h₂ - (π Θ * π ePrime2 * π E₀) * h₅ -
    (π Θ * π E₀) * h₁ + (π E₀ * π nPrime2) * h₃ + (π E₀ * π K * π targetNum) * h₆

end Quotient

theorem det_smul_one_add_sum_mem (hTraceBound6 : FilteredDeterminantBound) {B M ι J : Type} [CommRing B] [Algebra ℚ B] [Fintype ι] [DecidableEq ι]
    [Fintype J] (S : WeightedFiltration B M) (θ : B) (δ : J → ℕ → B) (W : J → ℕ → Matrix ι ι B) (n : ℕ) (r : ℝ)
    (wt : J → ℕ → M → ℤ) (hθ : θ ∈ S.V 0 r) (hδ : ∀ l, ∀ j < n, δ l j ∈ S.V (-wt l j) r)
    (hW : ∀ l j a b, W l j a b ∈ S.V (wt l j) 3) :
    (θ • (1 : Matrix ι ι B) + ∑ l, ∑ j ∈ range n, δ l j • W l j).det ∈ S.V 0 (Fintype.card ι * (r + 3)) := by
  have hEntryMem6 : ∀ a b, (θ • (1 : Matrix ι ι B) + ∑ l, ∑ j ∈ range n, δ l j • W l j) a b ∈ S.V 0 (r + 3) := by
    intro a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    refine add_mem ?_ (sum_mem fun l _ => sum_mem fun j hj => ?_)
    · have h₁ : (1 : Matrix ι ι B) a b ∈ S.V 0 0 := by
        rw [Matrix.one_apply]
        split_ifs
        · exact S.one_mem
        · exact zero_mem _
      exact mem_of_weight_eq_of_le S (S.mul_mem _ _ _ _ _ _ hθ h₁) (by simp) (by norm_num)
    · exact mem_of_weight_eq_of_le S (S.mul_mem _ _ _ _ _ _ (hδ l j (mem_range.1 hj)) (hW l j a b)) (by simp) le_rfl
  have h := hTraceBound6 B M S ι _ 0 0 (fun _ => r + 3) 0 fun a b => mem_of_weight_eq_of_le S (hEntryMem6 a b) (by simp) (by simp)
  exact mem_of_weight_eq_of_le S h (by simp) (le_of_eq (by simp; ring))

end RestrictedHankelGrowthReduction

open RestrictedHankelGrowthReduction in
theorem restricted_hankel_growth_reduction : RestrictedHankelGrowthReduction := by
  classical
  intro exists_auxiliary_data2 hDerivLemma hTraceBound6 hHeight hPeriod hThetaDelta hHankelBound k K _ _ _ _ hK 𝓑 ι M _ _ _ P p
  obtain ⟨Γ, A, W, κ, γ, χ, hB, hData, hsize⟩ := exists_auxiliary_data2 k K hK 𝓑 ι M P p (Fintype.card 𝓑.Index2)
  obtain ⟨⟨T, hT, -⟩, -⟩ := hDerivLemma k K 𝓑 ι P
  have hmul : ∀ x y : P.L, restrictedTaylorSeries P p (x * y) = restrictedTaylorSeries P p x * restrictedTaylorSeries P p y := by
    have hMapEq : ∀ x, restrictedTaylorSeries P p x = PowerSeries.map (MvPolynomial.aeval fun a =>
        ∑ j, MvPolynomial.C (coordinateValue P (.inr (p j)) a) * MvPolynomial.X j).toRingHom (T x) := by
      intro x
      ext m
      simp [restrictedTaylorSeries, segmentPoint, PowerSeries.coeff_map, hT]
    intro x y
    rw [hMapEq, hMapEq, hMapEq, map_mul, map_mul]
  have ht : 𝓑.t ≠ 0 := fun h => 𝓑.transcendental (h ▸ isAlgebraic_zero)
  have hN₀ : shiftedParameterProduct P 0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => by
    rw [Nat.cast_zero, zero_sub, neg_ne_zero, map_ne_zero]
    exact ht
  have hκ : IsUnit κ := PowerSeries.isUnit_iff_constantCoeff.2 (by rw [hB.const]; exact isUnit_one)
  have hConstZero : ∀ l j, PowerSeries.constantCoeff (γ l j) = 0 := by
    intro l j
    obtain ⟨q, hq⟩ := hB.principal 1 l j
    have hT₀ : PowerSeries.constantCoeff
        (expMonomial (MvPolynomial.X l : MvPolynomial M P.L) (j + 1 + 0)) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, expMonomial, PowerSeries.coeff_monomial]
      simp
    have h := congrArg PowerSeries.constantCoeff hq
    rw [Finset.sum_range_one, map_sub, map_mul, hT₀, mul_zero, sub_zero, map_mul, map_pow,
      PowerSeries.constantCoeff_X, zero_pow one_ne_zero, zero_mul] at h
    exact h
  refine ⟨Γ ∪ (range (Fintype.card 𝓑.Index2 + 1)).image fun e => shiftedParameterProduct P e / shiftedParameterProduct P 0, fun η hη => ?_⟩
  set s : ℕ := ⌈8 / η⌉₊ + 1 with hs
  set c : ℝ := 1 + (𝓑.m + 1) * (Fintype.card M * 9 * s + 3) with hc
  refine ⟨⌈4 * c / η⌉₊, fun e he D hD S hS => ?_⟩
  have hSubspace : AdmissibleCurveFiltration P p Γ S :=
    ⟨fun g hg => hS.hGammaMem16 g (Finset.mem_union_left _ hg), hS.hDerivMem29, hS.diff⟩
  obtain ⟨hA, hW⟩ := hsize S hSubspace
  obtain ⟨S', hS'⟩ := hHeight P.L M S M fun i => Pi.single i 1
  obtain ⟨S'', hS''⟩ := hPeriod (MvPolynomial M P.L) M S' s
  have hX : ∀ i, MvPolynomial.X i ∈ S'.V (Pi.single i (-1)) 0 := fun i => by
    simpa [Pi.single_neg] using variable_mem_neg_weight hS' i
  obtain ⟨θ, δ, hθ₀, hθs, hδ⟩ := hThetaDelta (MvPolynomial M P.L) M S' MvPolynomial.X
    (fun l j i j' => MvPolynomial.C (A l j i j')) κ γ χ 3 s (2 * D) (Nat.succ_pos _) hB hX
    (fun l k i j => constant_mem_of_mem hS' (mem_of_weight_eq_of_le S (hA l k i j) rfl (by norm_num)))
  have hθ : θ ∈ S''.V 0 (Fintype.card M * 9 * s) :=
    (hS'' _ _ _).2 fun m => mem_of_weight_eq_of_le S' (hθs m) rfl (le_of_eq (by push_cast; ring))
  have hDeltaMem : ∀ l, ∀ j < 2 * D, δ l j ∈ S''.V (-Pi.single l ((j : ℤ) + 1)) (Fintype.card M * 9 * s) :=
    fun l j hj => (hS'' _ _ _).2 fun m =>
      mem_of_weight_eq_of_le S' ((hδ l j hj).1 m) (by rw [← Pi.single_neg]) (le_of_eq (by push_cast; ring))
  have hδ₀ : ∀ l, ∀ j < 2 * D, PowerSeries.constantCoeff (δ l j) = 0 := by
    intro l j hj
    obtain ⟨q, hq⟩ := (hδ l j hj).2
    have h := congrArg PowerSeries.constantCoeff hq
    rw [map_sub, map_mul, map_mul, hθ₀, hConstZero, hB.const, map_mul, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (by omega), zero_mul] at h
    linear_combination -h
  have hIterMem : ∀ e' ≤ Fintype.card 𝓑.Index2, (θ • (1 : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) _) +
      ∑ l, ∑ j ∈ range (2 * D), δ l j • (W e' l j).map fun a => PowerSeries.C (MvPolynomial.C a)).det ∈
      S''.V 0 ((𝓑.m + 1) * (Fintype.card M * 9 * s + 3)) := fun e' heLe =>
    mem_of_weight_eq_of_le S'' (det_smul_one_add_sum_mem hTraceBound6 S'' θ δ _ (2 * D) _ (fun l j => Pi.single l ((j : ℤ) + 1)) hθ hDeltaMem
      fun l j a b => by simpa using powerSeries_C_mem hS'' (constant_mem_of_mem hS' (hW e' heLe l j a b))) rfl
      (le_of_eq (by simp))
  have hEvalSumInv : ∀ e' : ℕ, expSeries2 (∑ i, MvPolynomial.C (((e' : P.L) - P.x (.inr (p i)) 𝓑.t)⁻¹) *
      MvPolynomial.X i) ∈ S''.V 0 0 := by
    intro e'
    refine exp_series_mem_zero_weight hS'' (sum_mem fun i _ => ?_)
    have hinv : ((e' : P.L) - P.x (.inr (p i)) 𝓑.t)⁻¹ ∈ S.V (Pi.single i 1) 0 := by
      have hmem : (e' : P.L) - P.x (.inr (p i)) 𝓑.t ∈ P.sub2 (insert (.inr (p i)) (Set.range Sum.inl)) :=
        sub_mem (natCast_mem _ e') (IntermediateField.subset_adjoin _ _
          (Set.mem_biUnion (Set.mem_insert _ _) ⟨𝓑.t, rfl⟩))
      have h := neg_mem (hS.hDerivMem29 i _ hmem)
      rw [map_sub, Derivation.map_natCast, P.pdOnVars] at h
      simp only [↓reduceIte, 𝓑.hTrans4, map_one] at h
      convert h using 1
      ring
    exact mem_of_weight_eq_of_le S' (S'.mul_mem _ _ _ _ _ _ (constant_mem_of_mem hS' hinv) (hX i))
      (by rw [← Pi.single_add, add_neg_cancel, Pi.single_zero]) (by norm_num)
  have hφ : shiftedParameterProduct P e / shiftedParameterProduct P 0 ∈ S.V 0 1 :=
    hS.hGammaMem16 _ (mem_union_right _ (mem_image_of_mem _ (mem_range.2 (Nat.lt_succ_of_le he))))
  have hP := S''.mul_mem _ _ _ _ _ _ (S''.mul_mem _ _ _ _ _ _ (powerSeries_C_mem hS'' (constant_mem_of_mem hS' hφ))
    (hIterMem e he)) (hEvalSumInv 0)
  have hQ := S''.mul_mem _ _ _ _ _ _ (hEvalSumInv e) (hIterMem 0 (Nat.zero_le _))
  have hConstIsUnit : IsUnit (PowerSeries.C (MvPolynomial.C (shiftedParameterProduct P 0)) : PowerSeries (MvPolynomial M P.L)) :=
    ((isUnit_iff_ne_zero.2 hN₀).map _).map _
  have key := dvd_cross_difference_of_congruences _ (hκ.pow _) hConstIsUnit (hData e (2 * D)) (hData 0 (2 * D))
    (dvd_scaled_det_sub_scaled_det _ θ κ γ δ _ (2 * D) fun l j hj => (hδ l j hj).2)
    (dvd_scaled_det_sub_scaled_det _ θ κ γ δ _ (2 * D) fun l j hj => (hδ l j hj).2)
    (by rw [← hmul, div_mul_cancel₀ _ hN₀])
    (by rw [← map_mul, ← map_mul, div_mul_cancel₀ _ hN₀])
  have H := hHankelBound (MvPolynomial M P.L) M S' s D c _ _ _
    (by rw [map_mul, constantCoeff_exp_series, constant_coeff_det_eq_one _ _ _ _ hθ₀ hδ₀, one_mul]) key
    ((hS'' _ _ _).1 (mem_of_weight_eq_of_le S'' hP (by simp) (le_of_eq (by simp [hc]))))
    ((hS'' _ _ _).1 (mem_of_weight_eq_of_le S'' hQ (by simp) (by simp [hc])))
  rw [← hS']
  have hH : segmentPoint (fun i => coordinateValue P (.inr (p i))) (taylorHankelDet P e D) =
      shiftedHankelDet (fun m => PowerSeries.coeff m (restrictedTaylorSeries P p (shiftedParameterProduct P e / shiftedParameterProduct P 0))) D := by
    rw [taylorHankelDet, shiftedHankelDet, shiftedHankelDet, segmentPoint, AlgHom.map_det]
    congr 1
    ext i j
    simp [restrictedTaylorSeries, segmentPoint]
  rw [hH]
  refine mem_of_weight_eq_of_le S' H rfl ?_
  have hEightDivLt : 8 / η < s := by
    rw [hs]
    push_cast
    linarith [Nat.le_ceil (8 / η)]
  have hEightLtEtaS : 8 < η * s := by rwa [div_lt_iff₀ hη, mul_comm] at hEightDivLt
  have hFourCLe : 4 * c ≤ η * D := by rw [← div_le_iff₀' hη]; exact Nat.ceil_le.1 hD
  have hSPos : (0 : ℝ) < s := by positivity
  have hDNonneg : (0 : ℝ) ≤ D := by positivity
  have h₁ : 2 * D * c ≤ η * D ^ 2 / 2 := by nlinarith [mul_le_mul_of_nonneg_left hFourCLe hDNonneg]
  have h₂ : 2 * D * (2 * D / s) ≤ η * D ^ 2 / 2 := by
    rw [show (2 : ℝ) * D * (2 * D / s) = 4 * D ^ 2 / s by ring, div_le_iff₀ hSPos]
    nlinarith [mul_le_mul_of_nonneg_right hEightLtEtaS.le (sq_nonneg (D : ℝ))]
  rw [mul_add]
  linarith

end ArithmeticResults.Curves2
