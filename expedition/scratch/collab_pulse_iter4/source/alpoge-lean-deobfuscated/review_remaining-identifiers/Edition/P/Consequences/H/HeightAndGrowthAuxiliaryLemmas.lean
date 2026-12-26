/- Reading edition
Collects basic facts about heights of number field elements, growth functions, residue
values at places, degree compatibility of the coordinates t and y, and numerical
inequalities that rule out a combined height estimate.
-/

module
public import P.Consequences.C.CurvesProofDependencyStatements
import P.Consequences.L.LocalEstimatesForRelativeHeightBounds
import P.Arithmetic.T.TraceMatrixAndBivariateDegreeBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData ArithmeticResults.RelativeHeightBounds

namespace LargeHeightPlaceCountAssembly

theorem height_nonneg12 {F : Type} [Field F] [NumberField F] (P : F[X][X]) : 0 ≤ height2 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)

theorem le_nat_mul_one_add {x : ℝ} (hx : 0 ≤ x) {c : ℕ} (hc : 1 ≤ c) : x ≤ c * (1 + x) := by
  have : (1 : ℝ) ≤ c := by exact_mod_cast hc
  nlinarith

theorem two_mul_add_one_le_growth2 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : 2 * b + 1 ≤ G b := by
  calc 2 * b + 1 ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem le_growth5 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b := by
  have := two_mul_add_one_le_growth2 hG b
  omega

theorem one_le_growth2 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : 1 ≤ G b := by
  have := two_mul_add_one_le_growth2 hG b
  omega

theorem degree_le_mono2 {k : Type} [Field k] {P : k[X][X]} {g g' : ℕ} (h : DegreeLe2 P g) (hg : g ≤ g') :
    DegreeLe2 P g' :=
  ⟨h.1.trans hg, fun i => (h.2 i).trans hg⟩

theorem ht_zero7 {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

theorem ht_one6 {F : Type} [Field F] [NumberField F] : ht (1 : F) = 0 := by
  simp [ht, Height.logHeight₁_one]

theorem ht_nonneg6 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

section Rep
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y : K}

theorem degree_compatible_mono {g g' : ℕ} {H H' : ℝ} {f : K} (h : DegreeCompatible F t y g H f) (hg : g ≤ g') (hH : H ≤ H') :
    DegreeCompatible F t y g' H' f := by
  obtain ⟨A, B, hB, hA, hDegLe99, hAHeight3, hBHeight, heq⟩ := h
  exact ⟨A, B, hB, degree_le_mono2 hA hg, hDegLe99.trans hg, fun i j => (hAHeight3 i j).trans hH, fun j => (hBHeight j).trans hH,
    heq⟩

theorem ht_coeff_X_pow_eq_zero (n j : ℕ) : ht ((X ^ n : F[X]).coeff j) = 0 := by
  rw [coeff_X_pow]
  split_ifs
  · exact ht_one6
  · exact ht_zero7

theorem degreeCompatible_param {g : ℕ} {H : ℝ} (hg : 1 ≤ g) (hH : 0 ≤ H) : DegreeCompatible F t y g H t := by
  refine ⟨C X, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_, by simp⟩
  · rw [coeff_C]
    split_ifs
    · simpa using hg
    · simp
  · rw [coeff_C]
    split_ifs
    · rw [← pow_one (X : F[X]), ht_coeff_X_pow_eq_zero]
      exact hH
    · rw [coeff_zero, ht_zero7]
      exact hH
  · rw [coeff_one]
    split_ifs
    · rw [ht_one6]
      exact hH
    · rw [ht_zero7]
      exact hH

theorem degreeCompatible_y {g : ℕ} {H : ℝ} (hg : 1 ≤ g) (hH : 0 ≤ H) : DegreeCompatible F t y g H y := by
  refine ⟨X, 1, one_ne_zero, ⟨by simpa using hg, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_, by simp⟩
  · rw [coeff_X]
    split_ifs <;> simp
  · rw [coeff_X]
    split_ifs
    · rw [← pow_zero (X : F[X]), ht_coeff_X_pow_eq_zero]
      exact hH
    · rw [coeff_zero, ht_zero7]
      exact hH
  · rw [coeff_one]
    split_ifs
    · rw [ht_one6]
      exact hH
    · rw [ht_zero7]
      exact hH

theorem degree_compatible_parameter_pow_mul {g : ℕ} {H : ℝ} {f : K} (hH : 0 ≤ H) (h : DegreeCompatible F t y g H f) (j : ℕ) :
    DegreeCompatible F t y (g + j) H (t ^ j * f) := by
  obtain ⟨A, B, hB, hA, hDegLe99, hAHeight3, hBHeight, heq⟩ := h
  refine ⟨C (X ^ j) * A, B, hB, ⟨(natDegree_C_mul_le _ _).trans (hA.1.trans (by omega)), fun i => ?_⟩,
    hDegLe99.trans (by omega), fun i k => ?_, hBHeight, ?_⟩
  · rw [coeff_C_mul]
    refine (natDegree_mul_le).trans ?_
    rw [natDegree_X_pow]
    have := hA.2 i
    omega
  · rw [coeff_C_mul, coeff_X_pow_mul']
    split_ifs
    · exact hAHeight3 i _
    · rw [ht_zero7]
      exact hH
  · rw [eval₂_mul, eval₂_C, ← heq]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, aeval_X]
    ring

end Rep

section Power
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem linearIndependent_over_bot {ι : Type} {f : ι → K} (hf : LinearIndependent k f) :
    LinearIndependent (⊥ : IntermediateField k K) f := by
  classical
  rw [linearIndependent_iff'] at hf ⊢
  intro s g hg i hi
  choose c hc using fun i => IntermediateField.mem_bot.1 (g i).2
  have hc0 : ∀ i ∈ s, c i = 0 := hf s c (by
    rw [← hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, hc]
    rfl)
  ext
  rw [← hc i, hc0 i hi, map_zero]
  rfl

theorem empty_sum_unit_eq (i j : Empty ⊕ Unit) : i = j := by
  rcases i with i | i <;> rcases j with j | j
  exacts [i.elim, i.elim, j.elim, rfl]

def singleCopyModel [CharZero K] (D : Derivation k K K) : IndependentCurveCopies D (Empty ⊕ Unit) where
  L := K
  x _ := AlgHom.id k K
  independent i n f hf := by
    have hUnionEmpty : (⋃ j ∈ ({i}ᶜ : Set (Empty ⊕ Unit)), Set.range (AlgHom.id k K)) = ∅ := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_compl_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact fun ⟨j, hj, _⟩ => hj (empty_sum_unit_eq j i)
    rw [hUnionEmpty, IntermediateField.adjoin_empty]
    exact linearIndependent_over_bot hf
  adjoin_eq := eq_top_iff.2 fun y _ => subset_adjoin _ _ (Set.mem_iUnion.2 ⟨.inr (), y, rfl⟩)
  pd _ := D
  pdOnVars i j f := by
    obtain rfl := empty_sum_unit_eq i j
    simp
end Power

theorem derivation_ne_zero_of_transcendental {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] (hK : IsCurveFunctionField F K)
    (D : Derivation F K K) {t : K} (hDt4 : D t = 1) {r : K} (hr : Transcendental F r) :
    D r ≠ 0 := by
  intro hAlg
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let Z : IntermediateField F K :=
    { carrier := {x | D x = 0}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [D.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [map_add, ha, hb, add_zero]
      algebraMap_mem' := fun c => by
        simp only [Set.mem_ofPred_eq]
        exact D.map_algebraMap c
      inv_mem' := fun a ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [D.leibniz_inv, ha, smul_zero] }
  have hAdjLe : F⟮r⟯ ≤ Z := IntermediateField.adjoin_simple_le_iff.2 hAlg
  have hDerivZero : ∀ e : F⟮r⟯, D (algebraMap F⟮r⟯ K e) = 0 := fun e => hAdjLe e.2
  let D' : Derivation F⟮r⟯ K K :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun e k => by
        simp only [RingHom.id_apply]
        rw [Algebra.smul_def, D.leibniz, hDerivZero e, smul_zero, add_zero, smul_eq_mul, Algebra.smul_def]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  have halg := PointHeightBoundReduction.algebraic_over_adjoin_of_transcendental hK hr
  have hsep : Algebra.IsSeparable F⟮r⟯ K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have h0 := D'.map_aeval (minpoly F⟮r⟯ t) t
  rw [minpoly.aeval, map_zero] at h0
  have h1 : D' t = 1 := hDt4
  rw [h1, smul_eq_mul, mul_one] at h0
  exact (Algebra.IsSeparable.isSeparable F⟮r⟯ t).aeval_derivative_ne_zero (minpoly.aeval _ _) h0.symm

theorem transcendental_ratio_of_linearIndependent {F K : Type} [Field F] [Field K] [Algebra F K] (hK : IsCurveFunctionField F K) {ι : Type}
    {s : ι → K} (hli : LinearIndependent F s) {a₀ a₁ : ι} (ha : a₀ ≠ a₁) :
    Transcendental F (s a₁ * (s a₀)⁻¹) := by
  classical
  intro halg
  obtain ⟨c, hc⟩ := hK.2 _ halg
  have hs₀ : s a₀ ≠ 0 := hli.ne_zero a₀
  have hrel : s a₁ = c • s a₀ := by
    rw [Algebra.smul_def, hc, mul_assoc, inv_mul_cancel₀ hs₀, mul_one]
  have := linearIndependent_iff'.1 hli {a₀, a₁} (fun i => if i = a₁ then 1 else if i = a₀ then -c else 0)
    (by
      rw [Finset.sum_pair ha]
      simp only [ha, Ne.symm ha, ite_false, ite_true]
      rw [hrel, neg_smul, one_smul]
      abel) a₁ (by simp)
  simp at this

theorem quotOfSize_of_eq_var {g : ℕ} {τ K : Type} [CommRing K] [Nontrivial K] {w : τ → K} {i : τ} {u : K} (hg : 1 ≤ g)
    (hu : w i = u) : QuotOfSize2 g w u := by
  classical
  refine ⟨MvPolynomial.X i, 1, ⟨?_, ?_⟩, ⟨?_, ?_⟩, by simp, by simp [hu]⟩
  · rw [MvPolynomial.totalDegree_X]
    exact hg
  · rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
    simpa using Nat.one_le_two_pow
  · simp
  · rw [show (1 : MvPolynomial τ ℤ) = MvPolynomial.C 1 from rfl, MvPolynomial.support_C]
    simpa using Nat.one_le_two_pow

theorem finitePlace_isNonarchimedean {F : Type} [Field F] [NumberField F] (w : FinitePlace F) :
    IsNonarchimedean (w.1 : AbsoluteValue F ℝ) := by
  intro a b
  have h : ∀ x : F, w.1 x = NumberField.HeightOneSpectrum.adicAbv F w.maximalIdeal x := fun x => by
    rw [← FinitePlace.coe_apply, ← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply, FinitePlace.norm_embedding,
      FinitePlace.mk_maximalIdeal]
  rw [h, h, h]
  exact NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv F _ a b

theorem abs_le_exp_sum_pos_log {F ι : Type} [Field F] (w : AbsoluteValue F ℝ) (S : Finset ι) (c : ι → F) {i : ι}
    (hi : i ∈ S) : w (c i) ≤ Real.exp (∑ j ∈ S, Real.posLog (w (c j))) := by
  have hx : w (c i) ≤ Real.exp (Real.posLog (w (c i))) := by
    rcases le_or_gt (w (c i)) 0 with h | h
    · exact h.trans (Real.exp_pos _).le
    · calc w (c i) = Real.exp (Real.log (w (c i))) := (Real.exp_log h).symm
        _ ≤ Real.exp (Real.posLog (w (c i))) := Real.exp_le_exp.2 (by
          simp only [Real.posLog_def, Pi.sup_apply, Pi.zero_apply]; exact le_max_right _ _)
  exact hx.trans (Real.exp_le_exp.2 (Finset.single_le_sum (f := fun j => Real.posLog (w (c j)))
    (fun _ _ => Real.posLog_nonneg) hi))

theorem ht_div_le_of_local_bounds {F : Type} [Field F] [NumberField F] {ι : Type} (Ξ : Finset ι) (u du : ι → F)
    {x₁ x₂ : F} (S : Finset F) (n : ℕ) (E : ℝ) (h₂ : x₂ ≠ 0) (hu : ∀ k ∈ Ξ, u k ≠ 0 ∧ du k ≠ 0)
    (hArchCover : ∀ (w : AbsoluteValue F ℝ) (ν : ℝ), 1 ≤ ν → (∀ c ∈ S, w c ≤ ν) → ∃ k ∈ Ξ,
      IsLocallyBounded w n x₁ (ν ^ n * w (du k / u k)) ∧ IsLocallyBounded w n x₂ (ν ^ n * w (du k / u k)))
    (hNonarchCover : ∀ w : AbsoluteValue F ℝ, IsNonarchimedean w → (∀ c ∈ S, w c ≤ 1) → ∃ k ∈ Ξ,
      w (u k) = 1 ∧ w x₁ ≤ w (du k) ∧ w x₂ ≤ w (du k))
    (hChoiceBound3 : ∀ (a : InfinitePlace F → ι) (b : FinitePlace F → ι), (∀ v, a v ∈ Ξ) → (∀ w, b w ∈ Ξ) →
      (∀ w : FinitePlace F, (∀ c ∈ S, w c = 1) → w (u (b w)) = 1) →
        normalizedPlaceLogSum (fun v => du (a v) / u (a v)) (fun w => du (b w) / u (b w)) ≤ E) :
    ht (x₁ / x₂) ≤ Real.log (n + 1) + n * ∑ c ∈ S, ht c + E := by
  classical
  set Λ : AbsoluteValue F ℝ → ℝ := fun w => ∑ c ∈ S, Real.posLog (w (id c)) with hΛ
  have hLambdaNonneg : ∀ w, 0 ≤ Λ w := fun w => Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
  have hν : ∀ w : AbsoluteValue F ℝ, 1 ≤ Real.exp (Λ w) := fun w => Real.one_le_exp (hLambdaNonneg w)
  have hAbsLeExp : ∀ w : AbsoluteValue F ℝ, ∀ c ∈ S, w c ≤ Real.exp (Λ w) := fun w c hc =>
    abs_le_exp_sum_pos_log w S id hc
  have hExpPow : ∀ w : AbsoluteValue F ℝ, Real.exp (Λ w) ^ n = Real.exp (n * Λ w) := fun w => by
    rw [← Real.exp_nat_mul]
  have hn1 : (n : ℝ) ≤ Real.exp (Real.log (n + 1)) := by
    rw [Real.exp_log (by positivity)]
    linarith
  have hr0 : ∀ k ∈ Ξ, ∀ w : AbsoluteValue F ℝ, 0 ≤ w (du k / u k) := fun _ _ w => w.nonneg _
  have hPlaceBound : ∀ v : InfinitePlace F, ∃ k ∈ Ξ, v x₁ ≤ Real.exp (Real.log (n + 1) + n * Λ v.1) * v (du k / u k) ∧
      v x₂ ≤ Real.exp (Real.log (n + 1) + n * Λ v.1) * v (du k / u k) := by
    intro v
    obtain ⟨k, hk, h1, h2⟩ := hArchCover v.1 _ (hν v.1) (hAbsLeExp v.1)
    have key : ∀ x, IsLocallyBounded v.1 n x (Real.exp (Λ v.1) ^ n * v.1 (du k / u k)) →
        v x ≤ Real.exp (Real.log (n + 1) + n * Λ v.1) * v (du k / u k) := fun x hx => by
      rw [Real.exp_add, mul_assoc]
      calc v.1 x ≤ n * (Real.exp (Λ v.1) ^ n * v.1 (du k / u k)) := hx.1
        _ ≤ Real.exp (Real.log (n + 1)) * (Real.exp (n * Λ v.1) * v.1 (du k / u k)) := by
          rw [hExpPow]
          exact mul_le_mul_of_nonneg_right hn1 (by positivity)
    exact ⟨k, hk, key _ h1, key _ h2⟩
  have hfin : ∀ w : FinitePlace F, ∃ k ∈ Ξ, ((∀ c ∈ S, w c = 1) → w (u k) = 1) ∧
      w x₁ ≤ Real.exp (n * Λ w.1) * w (du k / u k) ∧ w x₂ ≤ Real.exp (n * Λ w.1) * w (du k / u k) := by
    intro w
    by_cases hS1 : ∀ c ∈ S, w c = 1
    · obtain ⟨k, hk, hu1, h1, h2⟩ := hNonarchCover w.1 (finitePlace_isNonarchimedean w) fun c hc => (hS1 c hc).le
      have hq : w.1 (du k / u k) = w.1 (du k) := by rw [map_div₀, hu1, div_one]
      have he1 := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg n) (hLambdaNonneg w.1))
      refine ⟨k, hk, fun _ => hu1, ?_, ?_⟩
      · change w.1 x₁ ≤ _
        rw [show w (du k / u k) = w.1 (du k / u k) from rfl, hq]
        exact h1.trans (le_mul_of_one_le_left (w.1.nonneg _) he1)
      · change w.1 x₂ ≤ _
        rw [show w (du k / u k) = w.1 (du k / u k) from rfl, hq]
        exact h2.trans (le_mul_of_one_le_left (w.1.nonneg _) he1)
    · obtain ⟨k, hk, h1, h2⟩ := hArchCover w.1 _ (hν w.1) (hAbsLeExp w.1)
      refine ⟨k, hk, fun h => absurd h hS1, ?_, ?_⟩
      · rw [← hExpPow]
        exact h1.2 (finitePlace_isNonarchimedean w)
      · rw [← hExpPow]
        exact h2.2 (finitePlace_isNonarchimedean w)
  choose a ha hArchBound2 using hPlaceBound
  choose b hb hLocalCondition9 hRelNeTop4 using hfin
  have hQ : (0 : F) ∉ Ξ.image (fun k => du k / u k) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro k hk h0
    exact div_ne_zero (hu k hk).2 (hu k hk).1 h0
  have hSiegel := PointHeightBoundReduction.log_height_ratio_le h₂ S id (Ξ.image fun k => du k / u k) hQ
    (fun v => du (a v) / u (a v)) (fun w => du (b w) / u (b w))
    (fun w => Finset.mem_image_of_mem _ (hb w)) (L := Real.log (n + 1)) (B := n)
    (fun v => hArchBound2 v) (fun w => hRelNeTop4 w)
  have hBoundAB := hChoiceBound3 a b ha hb hLocalCondition9
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  simp only [normalizedPlaceLogSum] at hBoundAB
  rw [div_le_iff₀ hd] at hBoundAB
  have hsum : ∑ c ∈ S, ht c = (∑ c ∈ S, Height.logHeight₁ (id c)) / finrank ℚ F := by
    rw [Finset.sum_div]
    rfl
  rw [ht, hsum, div_le_iff₀ hd]
  have : (Real.log (n + 1) + n * ((∑ c ∈ S, Height.logHeight₁ (id c)) / finrank ℚ F) + E) * finrank ℚ F =
      finrank ℚ F * Real.log (n + 1) + n * ∑ c ∈ S, Height.logHeight₁ (id c) + E * finrank ℚ F := by
    field_simp
  rw [this]
  linarith

section Values
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {O : points2 F K}

omit [NumberField F] in
theorem mem_of_point_eval_ne_zero {f : K} (h : residueValue O f ≠ 0) : f ∈ O.1 := by
  by_contra hf
  exact h (by simp [residueValue, hf])

omit [NumberField F] in
theorem value_mul2 {φ : O.1 →+* F} (hφ : ∀ f : O.1, φ f = residueValue O f) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    residueValue O (f * g) = residueValue O f * residueValue O g := by
  rw [← hφ ⟨f * g, mul_mem hf hg⟩, ← hφ ⟨f, hf⟩, ← hφ ⟨g, hg⟩, ← map_mul]
  rfl

omit [NumberField F] in
theorem value_inv {φ : O.1 →+* F} (hφ : ∀ f : O.1, φ f = residueValue O f) {f : K} (hf : f ∈ O.1) (hf' : f⁻¹ ∈ O.1)
    (h0 : f ≠ 0) : residueValue O f⁻¹ = (residueValue O f)⁻¹ := by
  have h1 : residueValue O (f * f⁻¹) = 1 := by
    rw [mul_inv_cancel₀ h0, ← hφ ⟨1, one_mem _⟩]
    exact map_one φ
  rw [value_mul2 hφ hf hf'] at h1
  exact (eq_inv_of_mul_eq_one_right h1)

end Values

theorem combined_span_mono {c M X B P : ℝ} (hc : 0 ≤ c) (hcM : c ≤ M) (hXNonneg29 : 0 ≤ X) (hX : X ≤ B) (hB : M ≤ B)
    (hP : 1 + M ≤ P) : c * (1 + X) ≤ P * B := by
  have hB0 : 0 ≤ B := le_trans (hc.trans hcM) hB
  nlinarith

theorem false_of_height_estimates {M H e c₁ c₂ c₃ c₄ cFifth cSixth D sBound4 ρ τ hy h₁ h₂ L : ℝ} (hM : 0 ≤ M) (hH : 0 ≤ H) (he : 0 ≤ e)
    (hc₁ : 0 ≤ c₁ ∧ c₁ ≤ M) (hc₂ : 0 ≤ c₂ ∧ c₂ ≤ M) (hc₃ : 0 ≤ c₃ ∧ c₃ ≤ M) (hc₄ : 0 ≤ c₄ ∧ c₄ ≤ M)
    (hcFiveRange : 0 ≤ cFifth ∧ cFifth ≤ M) (hcSixRange : 0 ≤ cSixth ∧ cSixth ≤ M) (hD : 64 * (1 + M) ^ 8 ≤ D) (hL : 64 * (1 + M) ^ 8 ≤ L)
    (hsS : sBound4 ≤ c₂ * (c₂ * (1 + c₁ * (1 + H)))) (hS0 : 0 ≤ sBound4) (hRhoNonneg19 : 0 ≤ ρ) (hTauNonneg : 0 ≤ τ) (hy0 : 0 ≤ hy)
    (hρ : ρ ≤ Real.log (c₂ + 1) + c₂ * sBound4 +
      (cSixth * (1 + c₃ * (1 + c₂ * (1 + c₁ * (1 + H))) + (τ + hy)) / D + e))
    (hτ : τ ≤ cFifth * (1 + c₄ * (1 + c₃ * (1 + c₂ * (1 + c₁ * (1 + H)))) + ρ))
    (hhy : hy ≤ cFifth * (1 + c₄ * (1 + c₃ * (1 + c₂ * (1 + c₁ * (1 + H)))) + τ))
    (hh₁ : h₁ ≤ cFifth * (1 + c₄ * (1 + c₃ * (1 + c₂ * (1 + c₁ * (1 + H)))) + τ))
    (hh₂ : h₂ ≤ cFifth * (1 + c₄ * (1 + c₃ * (1 + c₂ * (1 + c₁ * (1 + H)))) + τ))
    (hSumGt : L * (1 + H + e) < h₁ + h₂) : False := by
  obtain ⟨P, hP⟩ : ∃ P, P = 1 + M := ⟨_, rfl⟩
  rw [← hP] at hD hL
  have hP1 : 1 ≤ P := by linarith
  have hMLeP : M ≤ P := by linarith
  have hOneAddMLe : 1 + M ≤ P := hP.ge
  obtain ⟨A, hA⟩ : ∃ A, A = P ^ 4 * (1 + H) := ⟨_, rfl⟩
  obtain ⟨X₁, hX₁⟩ : ∃ X, X = c₁ * (1 + H) := ⟨_, rfl⟩
  rw [← hX₁] at hsS hρ hτ hhy hh₁ hh₂
  obtain ⟨X₂, hX₂⟩ : ∃ X, X = c₂ * (1 + X₁) := ⟨_, rfl⟩
  rw [← hX₂] at hsS hρ hτ hhy hh₁ hh₂
  obtain ⟨X₃, hX₃⟩ : ∃ X, X = c₃ * (1 + X₂) := ⟨_, rfl⟩
  rw [← hX₃] at hρ hτ hhy hh₁ hh₂
  obtain ⟨X₄, hX4Def⟩ : ∃ X, X = c₄ * (1 + X₃) := ⟨_, rfl⟩
  rw [← hX4Def] at hτ hhy hh₁ hh₂
  have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
  have hDLower6 : 1 ≤ P ^ 3 := one_le_pow₀ hP1
  have hX1Nonneg : 0 ≤ X₁ := hX₁ ▸ mul_nonneg hc₁.1 (by linarith)
  have hXTwoNonneg : 0 ≤ X₂ := hX₂ ▸ mul_nonneg hc₂.1 (by linarith)
  have hXThreeNonneg : 0 ≤ X₃ := hX₃ ▸ mul_nonneg hc₃.1 (by linarith)
  have hle : ∀ y : ℝ, 0 ≤ y → y ≤ P * y := fun y hy => le_mul_of_one_le_left hy hP1
  have hXOneBound2 : X₁ ≤ P * (1 + H) := by
    rw [hX₁]
    exact mul_le_mul_of_nonneg_right (hc₁.2.trans hMLeP) (by linarith)
  have hMLeSingle : M ≤ P * (1 + H) := hMLeP.trans (le_mul_of_one_le_right (by linarith) (by linarith))
  have hXTwoBound : X₂ ≤ P * (P * (1 + H)) := hX₂ ▸ combined_span_mono hc₂.1 hc₂.2 hX1Nonneg hXOneBound2 hMLeSingle hOneAddMLe
  have hMLeDouble : M ≤ P * (P * (1 + H)) := hMLeSingle.trans (hle _ (by positivity))
  have hXThreeBound2 : X₃ ≤ P * (P * (P * (1 + H))) := hX₃ ▸ combined_span_mono hc₃.1 hc₃.2 hXTwoNonneg hXTwoBound hMLeDouble hOneAddMLe
  have hMLeTriple : M ≤ P * (P * (P * (1 + H))) := hMLeDouble.trans (hle _ (by positivity))
  have hXFourBound : X₄ ≤ P * (P * (P * (P * (1 + H)))) := hX4Def ▸ combined_span_mono hc₄.1 hc₄.2 hXThreeNonneg hXThreeBound2 hMLeTriple hOneAddMLe
  have hPowA : P * (P * (P * (P * (1 + H)))) = A := by rw [hA]; ring
  have hA1 : 1 + H ≤ A := hA ▸ le_mul_of_one_le_left (by linarith) (one_le_pow₀ hP1)
  have hXThreeLeA : X₃ ≤ A := hXThreeBound2.trans (hPowA ▸ hle _ (by positivity))
  have hXTwoLeA : X₂ ≤ A := hXTwoBound.trans ((hle _ (by positivity)).trans (hPowA ▸ hle _ (by positivity)))
  have hXFourLeA : X₄ ≤ A := hXFourBound.trans hPowA.le
  have hMLeA : M ≤ A := hMLeTriple.trans (hPowA ▸ hle _ (by positivity))
  have hLogLeM : Real.log (c₂ + 1) ≤ M := by
    have := Real.log_le_sub_one_of_pos (show 0 < c₂ + 1 by linarith)
    linarith [hc₂.2]
  have hScaledWidthBound : c₂ * sBound4 ≤ M * (M * A) := by
    have h1 : sBound4 ≤ M * A := hsS.trans (mul_le_mul hc₂.2 hXTwoLeA hXTwoNonneg hM)
    exact mul_le_mul hc₂.2 h1 hS0 hM
  have hANonneg : 0 ≤ A := le_trans (by linarith) hA1
  have hP0 : 0 ≤ P := by linarith
  have hXFourNonneg : 0 ≤ X₄ := hX4Def ▸ mul_nonneg hc₄.1 (by linarith)
  obtain ⟨E', hEDef⟩ : ∃ E', E' = cSixth * (1 + X₃ + (τ + hy)) / D := ⟨_, rfl⟩
  rw [← hEDef] at hρ
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hHyBound : hy ≤ M * (1 + A + τ) :=
    hhy.trans (mul_le_mul hcFiveRange.2 (by linarith) (by linarith) hM)
  have hnum : cSixth * (1 + X₃ + (τ + hy)) ≤ M * (P * (1 + A + τ)) := by
    refine mul_le_mul hcSixRange.2 ?_ (by linarith) hM
    have h1 : P * (1 + A + τ) = (1 + A + τ) + M * (1 + A + τ) := by rw [hP]; ring
    linarith
  have hDLower6 : 4 * (M * (M * P)) ≤ D := by
    have h1 : M * (M * P) ≤ P ^ 8 := by
      have : M * (M * P) ≤ P * (P * P) := mul_le_mul hMLeP (mul_le_mul_of_nonneg_right hMLeP hP0) (by positivity) hP0
      refine this.trans ?_
      calc P * (P * P) = P ^ 3 := by ring
        _ ≤ P ^ 8 := pow_le_pow_right₀ hP1 (by norm_num)
    linarith
  have hMELe : M * E' ≤ (1 + A + τ) / 4 := by
    rw [hEDef, ← mul_div_assoc, div_le_iff₀ hD0]
    have h1 : M * (cSixth * (1 + X₃ + (τ + hy))) ≤ M * (M * (P * (1 + A + τ))) := mul_le_mul_of_nonneg_left hnum hM
    have h2 : M * (M * (P * (1 + A + τ))) = (M * (M * P)) * (1 + A + τ) := by ring
    have h3 : (M * (M * P)) * (1 + A + τ) ≤ D / 4 * (1 + A + τ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h4 : D / 4 * (1 + A + τ) = (1 + A + τ) / 4 * D := by ring
    linarith
  have hENonneg : 0 ≤ E' := hEDef ▸ div_nonneg (mul_nonneg hcSixRange.1 (by linarith)) hD0.le
  have hRhoLe : ρ ≤ M + M * (M * A) + E' + e := by linarith
  have hτ' : τ ≤ M * (1 + A) + M * (M + M * (M * A) + e) + (1 + A + τ) / 4 := by
    have h1 : τ ≤ M * (1 + A + ρ) := hτ.trans (mul_le_mul hcFiveRange.2 (by linarith) (by linarith) hM)
    have h2 : M * ρ ≤ M * (M + M * (M * A) + e) + M * E' := by
      have := mul_le_mul_of_nonneg_left hRhoLe hM
      have h5 : M * (M + M * (M * A) + E' + e) = M * (M + M * (M * A) + e) + M * E' := by ring
      linarith
    have h3 : M * (1 + A + ρ) = M * (1 + A) + M * ρ := by ring
    linarith
  have hsum : h₁ + h₂ ≤ 2 * (M * (1 + A + τ)) := by
    have h1 : cFifth * (1 + X₄ + τ) ≤ M * (1 + A + τ) := mul_le_mul hcFiveRange.2 (by linarith) (by linarith) hM
    linarith
  have hTwoMLe : 2 * (M * (1 + A + τ)) ≤ L * (1 + H + e) := by
    have hTauLe : τ ≤ 4 / 3 * (M * (1 + A) + M * (M + M * (M * A) + e)) + (1 + A) / 3 := by linarith
    have hMTauLe : M * τ ≤ M * (4 / 3 * (M * (1 + A) + M * (M + M * (M * A) + e)) + (1 + A) / 3) :=
      mul_le_mul_of_nonneg_left hTauLe hM
    have hMTauEq : M * (4 / 3 * (M * (1 + A) + M * (M + M * (M * A) + e)) + (1 + A) / 3) =
        4 / 3 * (M * (M * (1 + A))) + 4 / 3 * (M * (M * M)) + 4 / 3 * (M * (M * (M * (M * A)))) +
          4 / 3 * (M * (M * e)) + M * (1 + A) / 3 := by ring
    have hSplit : 2 * (M * (1 + A + τ)) = 2 * (M * (1 + A)) + 2 * (M * τ) := by ring
    have hMLeP2A : M * (1 + A) ≤ P * (2 * A) := mul_le_mul hMLeP (by linarith) (by linarith) hP0
    have hMMLe : M * (M * (1 + A)) ≤ P * (P * (2 * A)) := mul_le_mul hMLeP hMLeP2A (by positivity) hP0
    have hMCubeLe : M * (M * M) ≤ P * (P * A) := mul_le_mul hMLeP (mul_le_mul hMLeP hMLeA hM hP0) (by positivity) hP0
    have hM4Le : M * (M * (M * (M * A))) ≤ P * (P * (P * (P * A))) :=
      mul_le_mul hMLeP (mul_le_mul hMLeP (mul_le_mul hMLeP (mul_le_mul_of_nonneg_right hMLeP hANonneg) (by positivity) hP0)
        (by positivity) hP0) (by positivity) hP0
    have hMMeLe : M * (M * e) ≤ P * (P * e) := mul_le_mul hMLeP (mul_le_mul_of_nonneg_right hMLeP he) (by positivity) hP0
    have hP2ALe : P * (2 * A) ≤ 2 * (P ^ 4 * A) := by
      have : P * A ≤ P ^ 4 * A := mul_le_mul_of_nonneg_right (by
        calc P = P ^ 1 := (pow_one P).symm
          _ ≤ P ^ 4 := pow_le_pow_right₀ hP1 (by norm_num)) hANonneg
      linarith
    have hPPALe : P * (P * A) ≤ P ^ 4 * A := by
      have : P * (P * A) = P ^ 2 * A := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP1 (by norm_num)) hANonneg
    have hq3 : P * (P * (2 * A)) = 2 * (P * (P * A)) := by ring
    have hq4 : P * (P * (P * (P * A))) = P ^ 4 * A := by ring
    have hPPeLe : P * (P * e) ≤ P ^ 8 * e := by
      have : P * (P * e) = P ^ 2 * e := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP1 (by norm_num)) he
    have hP8Eq : P ^ 8 * (1 + H) = P ^ 4 * A := by rw [hA]; ring
    have hLMulLe : 64 * P ^ 8 * (1 + H + e) ≤ L * (1 + H + e) := mul_le_mul_of_nonneg_right hL (by linarith)
    have hExpandEq : 64 * P ^ 8 * (1 + H + e) = 64 * (P ^ 8 * (1 + H)) + 64 * (P ^ 8 * e) := by ring
    have hP4ANonneg : 0 ≤ P ^ 4 * A := by positivity
    have hP8eNonneg : 0 ≤ P ^ 8 * e := by positivity
    linarith
  linarith

section GrowthFunctions
variable {G : ℕ → ℕ}

theorem iterate_le_iterate_succ2 (hG : Good G) (n b : ℕ) : G^[n] b ≤ G^[n + 1] b := by
  rw [Function.iterate_succ_apply']
  exact le_growth5 hG _

theorem iterate_mono6 (hG : Good G) {m n : ℕ} (b : ℕ) (hmn : m ≤ n) : G^[m] b ≤ G^[n] b := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (iterate_le_iterate_succ2 hG n b)

theorem twenty_seven_le_growth (hG : Good G) {b : ℕ} (hb : 1 ≤ b) : 27 ≤ G b := by
  have h1 : 3 ^ 3 ≤ (b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : (b + 2) ^ 3 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have := hG.2 b
  norm_num at h1
  omega

theorem scaled_eighth_pow_le_self_pow (M : ℕ) (hM : 9 ≤ M) : 64 * (1 + M) ^ 8 ≤ (M + 2) ^ (M + 2) := by
  have h1 : 64 ≤ (M + 2) ^ 3 := by
    have : 4 ^ 3 ≤ (M + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at this
    exact this
  have h2 : (1 + M) ^ 8 ≤ (M + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
  calc 64 * (1 + M) ^ 8 ≤ (M + 2) ^ 3 * (M + 2) ^ 8 := Nat.mul_le_mul h1 h2
    _ = (M + 2) ^ 11 := by ring
    _ ≤ (M + 2) ^ (M + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem twelve_cube_le_self_pow (x : ℕ) (hx : 3 ≤ x) : 12 * x ^ 3 ≤ (x + 2) ^ (x + 2) := by
  have h1 : 12 ≤ (x + 2) ^ 2 := by nlinarith
  have h2 : x ^ 3 ≤ (x + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  calc 12 * x ^ 3 ≤ (x + 2) ^ 2 * (x + 2) ^ 3 := Nat.mul_le_mul h1 h2
    _ = (x + 2) ^ 5 := by ring
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)

end GrowthFunctions

theorem basis_table_det_ne_zero {k K : Type} [Field k] [Field K] [Algebra k K] (𝓑 : IntegralBasisData k K) :
    (Matrix.of fun l l' => 𝓑.table l l' 0).det ≠ 0 := by
  intro h
  apply ArithmeticCore.HankelDeterminantsAndCurves.BivariateAnnihilatorDegreeBound.traceDet_ne_zero 𝓑
  have he : ArithmeticCore.HankelDeterminantsAndCurves.BivariateAnnihilatorDegreeBound.traceMatrix2 𝓑 =
      ((𝓑.m + 1 : ℕ) : k[X]) • Matrix.of fun l l' => 𝓑.table l l' 0 := by
    ext l l'
    simp [ArithmeticCore.HankelDeterminantsAndCurves.BivariateAnnihilatorDegreeBound.traceMatrix2]
  rw [ArithmeticCore.HankelDeterminantsAndCurves.BivariateAnnihilatorDegreeBound.traceDet, he, Matrix.det_smul, h, mul_zero]

end LargeHeightPlaceCountAssembly

end ArithmeticResults.Curves2
