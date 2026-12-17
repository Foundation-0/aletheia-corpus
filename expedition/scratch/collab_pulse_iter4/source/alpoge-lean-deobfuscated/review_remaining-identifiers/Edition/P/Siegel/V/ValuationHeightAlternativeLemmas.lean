/- Reading edition
Defines valuation-theoretic prime conditions for coordinate tuples and proves supporting
lemmas on compositum embeddings, odd primes, unit valuations, heights of roots of unity
and heights of quotients.
-/

import P.Siegel.J.JacobianTransferValuationLemmas
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace.AnalyticRigidity
open Matrix Complex NumberField
open Siegel2.ThetaAndLieBounds (ComplexSubfield Support2 HasIntegralHeightBound)
variable {g M : ℕ}

def hSizeBound8 (k : ComplexSubfield) (u : LayeredIndex g M → k) (T : Finset (LayeredIndex g M)) (φ : k →+* ℂ) (c₁ : LayeredIndex g M) (p : ℕ) : Prop :=
  IsCharacteristicCover T ∧ (u c₁ : ℂ) ≠ φ (u c₁) ∧ p.Prime ∧ ¬ p ∣ M ∧ ∃ (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ),
    O.valuation (p : ℂ) < 1 ∧ IsInertiaOnAlgebraic O σ ∧ (∀ a : k, σ a = φ a) ∧ (∀ c ∈ T, O.valuation (u c : ℂ) = 1) ∧
    (∀ c, (u c : ℂ) ∈ O) ∧ ∀ c, O.valuation ((u c : ℂ) - φ (u c)) ≤ O.valuation ((u c₁ : ℂ) - φ (u c₁))
def hVolumeBound (k : ComplexSubfield) (u : LayeredIndex g M → k) (a : LayeredIndex g M → ℕ) (c₁ : LayeredIndex g M) (p : ℕ) : Prop :=
  u c₁ ≠ 0 ∧ 0 < a c₁ ∧ (∃ b : AuxVar2 g, ∀ c, SchemeClass b c → u c = 0 ∨ 0 < a c) ∧ p.Prime ∧ ¬ p ∣ M ∧
    ∃ (w : ValuationSubring k) (π : k), w.valuation (p : k) < 1 ∧ π ≠ 0 ∧ w.valuation π < 1 ∧
      (∀ y, w.valuation y < 1 → w.valuation y ≤ w.valuation π) ∧
      ∀ c, u c ≠ 0 → w.valuation (u c) = w.valuation π ^ a c

theorem exists_compositum_two_embeddings (k : ComplexSubfield) [NumberField k] (φ : k →+* ℂ) : ∃ (k' : ComplexSubfield) (_ : NumberField k') (ι ι' : k →+* k'),
    Module.finrank ℚ k' ≤ Module.finrank ℚ k ^ 2 ∧ (∀ a, (ι a : ℂ) = a) ∧ ∀ a, (ι' a : ℂ) = φ a := by
  let e : k ≃ₐ[ℚ] φ.toRatAlgHom.fieldRange := φ.toRatAlgHom.equivFieldRange
  have : FiniteDimensional ℚ φ.toRatAlgHom.fieldRange := e.toLinearEquiv.finiteDimensional
  refine ⟨k ⊔ φ.toRatAlgHom.fieldRange, NumberField.of_module_finite ℚ _,
    (IntermediateField.inclusion le_sup_left).toRingHom,
    φ.codRestrict _ fun a => (le_sup_right : _ ≤ k ⊔ φ.toRatAlgHom.fieldRange) ⟨a, rfl⟩, ?_, fun _ => rfl, fun _ => rfl⟩
  rw [sq]
  exact (IntermediateField.finrank_sup_le _ _).trans (by rw [← e.toLinearEquiv.finrank_eq])

theorem ne_two_of_not_dvd_level (lv : logT g M) {p : ℕ} (h : ¬ p ∣ M) : p ≠ 2 := by
  rintro rfl
  exact h (Dvd.dvd.trans (by norm_num) lv.1)

theorem valuation_level_mul_prime_eq_one {O : ValuationSubring ℂ} {p l : ℕ} (pp : p.Prime) (lp : l.Prime) (h : ¬ p ∣ M) (hl : l ≠ p)
    (vp : O.valuation (p : ℂ) < 1) : O.valuation (M * l : ℂ) = 1 := by
  have := valuation_natCast_eq_one6 O vp pp (n := M * l) fun h' => ((Nat.Prime.dvd_mul pp).1 h').elim h
    fun h'' => hl ((Nat.prime_dvd_prime_iff_eq pp lp).1 h'').symm
  rwa [Nat.cast_mul] at this

theorem logHeight_root_of_unity_eq_zero {k : Type} [Field k] [NumberField k] {x : k} {n : ℕ} (n0 : n ≠ 0) (h : x ^ n = 1) :
    Height.logHeight₁ x = 0 := by
  have := Height.logHeight₁_pow x n
  rw [h, Height.logHeight₁_one] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (Nat.cast_ne_zero.2 n0)

theorem logHeight_div_le_add {k : Type} [Field k] [NumberField k] (x y : k) :
    Height.logHeight₁ (x / y) ≤ Height.logHeight₁ x + Height.logHeight₁ y := by
  rw [div_eq_mul_inv, ← Height.logHeight₁_inv y]
  exact Height.logHeight₁_mul_le _ _

theorem exists_approx_closure (hC : SchemeClassFromZeroBound) (hH : boundedFieldExtensionStatement) (h1 : InertiaRelationAtAlgebraicPoint) (hIndexJ : CartanConjugacy) (hTenPowLe3 : ThetaGaloisTransportAndAlgebraicity) (lv : logT g M) : ∃ c : ℕ, ∀ (τ : CoordinateFamily g) (k : ComplexSubfield)
    [NumberField k] (c₀ : LayeredIndex g M) (u : LayeredIndex g M → k) (𝔥 : Lie g) (N P : ℕ) (v : TensorMatrix g ℤ) (T : Finset (LayeredIndex g M))
    (φ : k →+* ℂ) (c₁ : LayeredIndex g M) (𝒬 : Finset ℕ) (H : ℝ), Support2 M k τ → thetaConstantAtLevel M τ c₀ ≠ 0 →
    (∀ c, (u c : ℂ) = valueRatio M c₀ τ c) → IsSubalgebraAdmissible 𝔥 τ → IsCellProjection 𝔥 N v → 2 ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
    0 ≤ H → (∀ c, Height.logHeight₁ (u c) ≤ H) → 𝒬.Nonempty → (∀ p ∈ 𝒬, hSizeBound8 k u T φ c₁ p) →
    Small2 τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ H / P + P ^ c := by
  obtain ⟨m, I, hI⟩ := stepIndex g M
  obtain ⟨c, hw⟩ := small_or_prime_log_sum_bound hC hH g M m lv
  refine ⟨c, fun τ k _ c₀ u 𝔥 N P v T φ c₁ 𝒬 H hBounds2 n0 hu hUniform12 hpr BinaryPolynomial2 hk hN H0 hh ⟨p₁, hp₁⟩ hQ => ?_⟩
  have M0 := pos_of_bound lv
  obtain ⟨hOneLeZ2, hM0Spec⟩ := root_of_unity_pow M0
  have hDenomNeZero : 8 * M ^ 2 ≠ 0 := by positivity
  obtain ⟨hT, hpowNeZero, hTSpec, hNotDvd, O₁, σ₁, hSigmaSpec, in₁, hφ₁, un₁, -⟩ := hQ p₁ hp₁
  have hPrimeDvd := galois_fixes_unit_roots in₁ (valuation_natCast_eq_one6 O₁ hSigmaSpec hTSpec fun h => ((Nat.Prime.dvd_mul hTSpec).1 h).elim
    (fun h => hNotDvd (h.trans (Dvd.dvd.trans (by norm_num) lv.1))) fun h => hNotDvd (hTSpec.dvd_of_dvd_pow h)) hOneLeZ2
  obtain ⟨τ', -, -, -, hτ', s, s0, hs⟩ := (hTenPowLe3 g M M0 lv.2.2.1).1 σ₁ (by rw [← hM0Spec, map_pow, hPrimeDvd]) τ hBounds2.1
  have hs' : ∀ c, thetaConstantAtLevel M τ' c = s * σ₁ (thetaConstantAtLevel M τ c) := fun c => congrFun hs c
  have hu' : ∀ c, φ (u c) = valueRatio M c₀ τ' c := fun c => by
    rw [← hφ₁, hu, valueRatio, valueRatio, hs', hs', map_div₀, mul_div_mul_left _ _ s0]
  obtain ⟨k', _, ι, ι', hk', hι, hι'⟩ := exists_compositum_two_embeddings k φ
  obtain ⟨y, yz, hYSpec8, hYBound, hYSpec2, hYProp6, hYzEq, hyBound4, -, hYApprox⟩ := hI k' (ι (u c₁) - ι' (u c₁)) (ι ⟨_, hBounds2.2.2.1⟩)
    (∏ c ∈ T, ι (u c))⁻¹ (∏ c ∈ T, ι' (u c))⁻¹ (fun c => ι (u c)) (fun c => ι' (u c))
    (fun c => (ι (u c) - ι' (u c)) / (ι (u c₁) - ι' (u c₁))) fun _ => 0
  have u0 : ∀ c ∈ T, u c ≠ 0 := fun c hc e => by simpa [e] using un₁ c hc
  have z0 : ι (u c₁) - ι' (u c₁) ≠ 0 := sub_ne_zero.2 fun e => hpowNeZero (by rw [← hι, ← hι', e])
  have hat : FieldInequalityAt I c₀ τ τ' fun i => y i :=
    ⟨hBounds2.1, hτ', n0, by rw [hs']; exact mul_ne_zero s0 ((map_ne_zero σ₁).2 n0), by simp only [hYSpec8, hι],
      fun c => ⟨by simp only [hYProp6, hι, hu], by simp only [hYzEq, hι', hu']⟩⟩
  have his : Is I P y (.inl (T, c₁)) := by
    refine ⟨hT, ?_, ?_, ?_, fun c => ?_⟩
    · simp only [hYBound, hYProp6]
      exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun c hc => (map_ne_zero ι).2 (u0 c hc))
    · simp only [hYSpec2, hYzEq]
      exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun c hc => (map_ne_zero ι').2 (u0 c hc))
    · rw [yz, hYProp6, hYzEq]
    · rw [yz, hYProp6, hYzEq, hyBound4, mul_div_cancel₀ _ z0]
  have alg : ∀ x : k', IsAlgebraic ℚ (x : ℂ) := fun x =>
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algebraMap (A := ℂ)
  choose! v' hv' using fun l => h1 g M m lv I c₀ (T, c₁) τ τ' _ P 𝔥 N v l hat (isTagged_map_mono (algebraMap k' ℂ) his le_rfl)
    (fun i => alg _) hUniform12 hpr
  have hFinrankLePSq : (Module.finrank ℚ k' : ℝ) ≤ P ^ 2 := by exact_mod_cast hk'.trans (Nat.pow_le_pow_left hk 2)
  have hj : ∀ (j : k →+* k') c, Height.logHeight₁ (j (u c)) ≤ P ^ 2 * H := fun j c => by
    have a := (hH k k' _ ![u c, 1]).1 j
    have e : j ∘ ![u c, 1] = ![j (u c), 1] := by funext i; fin_cases i <;> simp
    rw [e, ← Height.logHeight₁_eq_logHeight, ← Height.logHeight₁_eq_logHeight] at a
    exact a.trans (mul_le_mul hFinrankLePSq (hh c) (Height.zero_le_logHeight₁ _) (by positivity))
  have hd : ∀ c, Height.logHeight₁ (ι (u c) - ι' (u c)) ≤ P ^ 2 + 2 * (P ^ 2 * H) := fun c => by
    have a := Height.logHeight₁_sub_le (ι (u c)) (ι' (u c))
    rw [totalWeight_eq_finrank] at a
    have hLogTwoLeOne : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have b := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k')) hLogTwoLeOne
    linarith [hj ι c, hj ι' c]
  have hp : ∀ j : k →+* k', Height.logHeight₁ (∏ c ∈ T, j (u c))⁻¹ ≤ 4 ^ g * (P ^ 2 * H) := fun j => by
    rw [Height.logHeight₁_inv]
    have := (Height.logHeight₁_prod_le T fun c => j (u c)).trans (Finset.sum_le_card_nsmul _ _ _ fun c _ => hj j c)
    rwa [hT.1, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at this
  have cartanForm_map_one : (0 : ℝ) ≤ P ^ 2 * H := by positivity
  have complement_mul_add : (0 : ℝ) ≤ 4 ^ g * (P ^ 2 * H) := by positivity
  have theta_structure_properties : (0 : ℝ) ≤ P ^ 2 := by positivity
  have hPowEqOne3 : ι ⟨_, hBounds2.2.2.1⟩ ^ (8 * M ^ 2) = 1 := by rw [← map_pow, ← map_one ι]; congr 1; exact Subtype.ext hOneLeZ2
  refine hw I c₀ _ τ τ' k' y 𝔥 N P v v' 𝒬 H H0 hat his (by rwa [yz]) hUniform12 hpr BinaryPolynomial2
    (hk'.trans (Nat.pow_le_pow_left hk 2)) hN (hYApprox (fun x => Height.logHeight₁ x ≤ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · linarith [hd c₁]
  · rw [logHeight_root_of_unity_eq_zero hDenomNeZero hPowEqOne3]; linarith
  · linarith [hp ι]
  · linarith [hp ι']
  · intro c; linarith [hj ι c]
  · intro c; linarith [hj ι' c]
  · intro c; linarith [hd c, hd c₁, logHeight_div_le_add (ι (u c) - ι' (u c)) (ι (u c₁) - ι' (u c₁))]
  · intro _; rw [Height.logHeight₁_zero]; linarith
  intro p hp
  obtain ⟨-, -, pp, pM, O, σ, vp, phi, hφ, un, mem, hMax2⟩ := hQ p hp
  have lt : ∀ c, O.valuation ((u c : ℂ) - φ (u c)) < 1 := fun c => by
    rw [Valuation.map_sub_swap, ← hφ]
    exact phi _ (hι _ ▸ alg (ι (u c))) (mem c)
  have hSubPhiMem : ∀ c, (u c : ℂ) - φ (u c) ∈ O := fun c => (O.valuation_le_one_iff _).1 (lt c).le
  have hValPhiEqOne : ∀ c ∈ T, O.valuation (φ (u c)) = 1 := fun c hc => by
    rw [← sub_sub_cancel (u c : ℂ) (φ (u c)), Valuation.map_sub_eq_of_lt_left _ (by rw [un c hc]; exact lt c), un c hc]
  have hYMem : ∀ i, (y i : ℂ) ∈ O := by
    refine hYApprox (fun x => (x : ℂ) ∈ O) ?_ ?_ ?_ ?_ (fun c => ?_) (fun c => ?_) (fun c => ?_) fun _ => zero_mem O
    · simpa [hι, hι'] using hSubPhiMem c₁
    · rw [hι]; exact (O.valuation_le_one_iff _).1 (val_eval2_eq_zero O hDenomNeZero hOneLeZ2).le
    · rw [← O.valuation_le_one_iff]; simp [hι, Finset.prod_eq_one un]
    · rw [← O.valuation_le_one_iff]; simp [hι', Finset.prod_eq_one hValPhiEqOne]
    · rw [hι]; exact mem c
    · rw [hι']; simpa using sub_mem (mem c) (hSubPhiMem c)
    · rw [← O.valuation_le_one_iff]
      simpa [hι, hι'] using div_le_one_of_le₀ (hMax2 c) zero_le
  refine ⟨pp, ne_two_of_not_dvd_level lv pM, O.comap (algebraMap k' ℂ), (valuation_comap_lt_one_iff _ O _).2 (by simpa using vp), hYMem,
    (valuation_comap_lt_one_iff _ O _).2 (by simpa [yz, hι, hι'] using lt c₁), fun O' e l lp Pl _ hl => ?_⟩
  obtain ⟨σ', hSigmaLift, hσ'⟩ := hIndexJ k' O O' σ e.symm phi
  have hValPLtOne : O'.valuation (p : ℂ) < 1 := by
    have := (valuation_comap_lt_one_iff (algebraMap k' ℂ) O (p : k')).2 (by simpa using vp)
    rw [← e, valuation_comap_lt_one_iff] at this
    simpa using this
  refine hv' l lp (lp.odd_of_ne_two (by omega)) O' σ' (valuation_level_mul_prime_eq_one pp lp pM hl hValPLtOne) (fun i => ?_) hSigmaLift fun c => ?_
  · have : y i ∈ O.comap (algebraMap k' ℂ) := hYMem i
    rwa [← e] at this
  · have a : σ (y (I.u c)) = y (I.u' c) := by rw [hYProp6, hYzEq, hι, hι', hφ]
    exact (hσ' _ (y (I.u c)).2 (a ▸ (y (I.u' c)).2)).trans a

theorem height_sum_bound (hC : SchemeClassFromZeroBound) (hH : boundedFieldExtensionStatement) (h2 : RamifiedDigitRelation) (lv : logT g M) : ∃ c : ℕ, ∀ (τ : CoordinateFamily g) (k : ComplexSubfield)
    [NumberField k] (c₀ : LayeredIndex g M) (u : LayeredIndex g M → k) (𝔥 : Lie g) (N P : ℕ) (v : TensorMatrix g ℤ) (a : LayeredIndex g M → ℕ)
    (c₁ : LayeredIndex g M) (𝒬 : Finset ℕ) (H : ℝ), Support2 M k τ → thetaConstantAtLevel M τ c₀ ≠ 0 →
    (∀ c, (u c : ℂ) = valueRatio M c₀ τ c) → IsSubalgebraAdmissible 𝔥 τ → IsCellProjection 𝔥 N v → 2 ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
    0 ≤ H → (∀ c, Height.logHeight₁ (u c) ≤ H) → (∃ T, IsCharacteristicCover T ∧ ∀ c ∈ T, u c ≠ 0) → (∀ c, a c ≤ P) → 𝒬.Nonempty →
    (∀ p ∈ 𝒬, hVolumeBound k u a c₁ p) → Small2 τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ H / P + P ^ c := by
  classical
  obtain ⟨m, I, hI⟩ := stepIndex g M
  obtain ⟨c, hw⟩ := small_or_prime_log_sum_bound hC hH g M m lv
  refine ⟨c, fun τ k _ c₀ u 𝔥 N P v a c₁ 𝒬 H hBounds2 n0 hu hUniform12 hpr BinaryPolynomial2 hk hN H0 hh ⟨T, hT, ten_pow_eight_le_T⟩ ha ⟨p₁, hp₁⟩ hQ => ?_⟩
  have M0 := pos_of_bound lv
  obtain ⟨hOneLeZ2, -⟩ := root_of_unity_pow M0
  have hDenomNeZero : 8 * M ^ 2 ≠ 0 := by positivity
  obtain ⟨z0, a0, ⟨b, hb⟩, -⟩ := hQ p₁ hp₁
  obtain ⟨y, yz, hYSpec8, -, -, hYProp6, hYzEq, hyBound4, hYSpec, hYApprox⟩ := hI k (u c₁) ⟨_, hBounds2.2.2.1⟩ 0 0 u u
    (fun c => u c ^ a c₁ / u c₁ ^ a c) fun c => (u c ^ a c₁ / u c₁ ^ a c)⁻¹
  have hat : FieldInequalityAt I c₀ τ τ fun i => y i :=
    ⟨hBounds2.1, hBounds2.1, n0, n0, by simp only [hYSpec8], fun c => ⟨by simp only [hYProp6, hu], by simp only [hYzEq, hu]⟩⟩
  have his : Is I P y (.inr (Finset.univ.filter fun c => u c = 0, a, c₁)) := by
    refine ⟨by simpa using z0, a0, ha, by rw [yz, hYProp6], fun c => by rw [hYProp6, hYzEq], fun c hc => by simpa [hYProp6] using hc,
      fun c hc => ⟨?_, ?_⟩, ⟨T, hT, Finset.disjoint_left.2 fun c hc => by simpa using ten_pow_eight_le_T c hc⟩, b,
      fun c hc => by simpa using hb c hc⟩
    · rw [hYProp6, yz, hyBound4, mul_div_cancel₀ _ (pow_ne_zero _ z0)]
    · rw [hyBound4, hYSpec]
      exact mul_inv_cancel₀ (div_ne_zero (pow_ne_zero _ (by simpa using hc)) (pow_ne_zero _ z0))
  have hOneLeP : (1 : ℝ) ≤ P := Nat.one_le_cast.2 (by omega)
  have q0 : (P : ℝ) * H ≤ P ^ 2 * H := mul_le_mul_of_nonneg_right (by nlinarith) H0
  have cartanForm_map_one : H ≤ P * H := le_mul_of_one_le_left H0 hOneLeP
  have complement_mul_add : (0 : ℝ) ≤ 4 ^ g * (P ^ 2 * H) := by positivity
  have theta_structure_properties : (0 : ℝ) ≤ P ^ 2 := by positivity
  have hp : ∀ c c', Height.logHeight₁ (u c ^ a c') ≤ P * H := fun c c' => by
    rw [Height.logHeight₁_pow]
    exact mul_le_mul (Nat.cast_le.2 (ha c')) (hh c) (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hPowEqOne3 : (⟨_, hBounds2.2.2.1⟩ : k) ^ (8 * M ^ 2) = 1 := Subtype.ext hOneLeZ2
  refine hw I c₀ _ τ τ k y 𝔥 N P v (fun _ => 0) 𝒬 H H0 hat his (by rwa [yz]) hUniform12 hpr BinaryPolynomial2
    (hk.trans (Nat.le_self_pow two_ne_zero P)) hN (hYApprox (fun x => Height.logHeight₁ x ≤ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · linarith [hh c₁]
  · rw [logHeight_root_of_unity_eq_zero hDenomNeZero hPowEqOne3]; linarith
  · rw [Height.logHeight₁_zero]; linarith
  · rw [Height.logHeight₁_zero]; linarith
  · intro c; linarith [hh c]
  · intro c; linarith [hh c]
  · intro c; linarith [hp c c₁, hp c₁ c, logHeight_div_le_add (u c ^ a c₁) (u c₁ ^ a c)]
  · intro c; rw [Height.logHeight₁_inv]; linarith [hp c c₁, hp c₁ c, logHeight_div_le_add (u c ^ a c₁) (u c₁ ^ a c)]
  intro p hp
  obtain ⟨-, -, -, pp, pM, w, π, vp, hValuationSpec, hValPiLtOne, hMax2, ord⟩ := hQ p hp
  have mem : ∀ c, u c ∈ w := fun c => by
    rcases eq_or_ne (u c) 0 with e | e
    · rw [e]; exact zero_mem w
    · rw [← w.valuation_le_one_iff, ord c e]; exact pow_le_one' hValPiLtOne.le _
  have un : ∀ c, u c ^ a c₁ / u c₁ ^ a c = 0 ∨ w.valuation (u c ^ a c₁ / u c₁ ^ a c) = 1 := fun c => by
    rcases eq_or_ne (u c) 0 with e | e
    · left; rw [e, zero_pow a0.ne', zero_div]
    · right
      rw [map_div₀, map_pow, map_pow, ord c e, ord c₁ z0, ← pow_mul, ← pow_mul, mul_comm]
      exact div_self (pow_ne_zero _ ((map_ne_zero _).2 hValuationSpec))
  refine ⟨pp, ne_two_of_not_dvd_level lv pM, w, vp, hYApprox (· ∈ w) (mem c₁) ((w.valuation_le_one_iff _).1 (val_eval2_eq_zero w hDenomNeZero hPowEqOne3).le)
    (zero_mem w) (zero_mem w) mem mem (fun c => ?_) fun c => ?_,
    by rw [yz, ord c₁ z0]; exact pow_lt_one' hValPiLtOne a0.ne', fun O e l lp Pl aux hl => ?_⟩
  · rcases un c with e | e
    · rw [e]; exact zero_mem w
    · exact (w.valuation_le_one_iff _).1 e.le
  · rcases un c with e | e
    · rw [e, _root_.inv_zero]; exact zero_mem w
    · rw [← w.valuation_le_one_iff, map_inv₀, e, inv_one]
  subst e
  have e1 := ord c₁ z0
  rw [← map_pow] at e1
  refine h2 g M lv c₀ τ k 𝔥 N v l (a c₁) O _ π hBounds2 n0 hUniform12 hpr lp aux
    (valuation_level_mul_prime_eq_one pp lp pM hl (by simpa using (valuation_comap_lt_one_iff _ O _).1 vp)) π.2 (fun e => hValuationSpec (Subtype.ext e))
    ((valuation_comap_lt_one_iff _ O _).1 hValPiLtOne) (fun x hx h => (comap_valuation_le_iff14 _ O ⟨x, hx⟩ π).1 (hMax2 _ ((valuation_comap_lt_one_iff _ O _).2 h))) ?_
    fun h => absurd (Nat.le_of_dvd a0 h) (not_le.2 (lt_of_le_of_lt (ha c₁) Pl))
  rw [yz, ← map_pow]
  exact le_antisymm ((comap_valuation_le_iff14 _ O _ _).1 e1.le) ((comap_valuation_le_iff14 _ O _ _).1 e1.ge)
end Siegel2.uniformHeightOrSubspace.AnalyticRigidity
