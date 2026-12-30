import ZilberPink.Siegel.HeightBound.Classes.ClassLemmas
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound.OneClassEstimate
open Matrix Complex NumberField
open SiegelZilberPink.MumfordTateComplexityBound (Fld ThetaPointInField House)
variable {g M : ℕ}

def R1 (k : Fld) (u : LevelCharacteristic g M → k) (T : Finset (LevelCharacteristic g M)) (φ : k →+* ℂ) (c₁ : LevelCharacteristic g M) (p : ℕ) : Prop :=
  Qtr T ∧ (u c₁ : ℂ) ≠ φ (u c₁) ∧ p.Prime ∧ ¬ p ∣ M ∧ ∃ (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ),
    O.valuation (p : ℂ) < 1 ∧ Ine O σ ∧ (∀ a : k, σ a = φ a) ∧ (∀ c ∈ T, O.valuation (u c : ℂ) = 1) ∧
    (∀ c, (u c : ℂ) ∈ O) ∧ ∀ c, O.valuation ((u c : ℂ) - φ (u c)) ≤ O.valuation ((u c₁ : ℂ) - φ (u c₁))
def R2 (k : Fld) (u : LevelCharacteristic g M → k) (a : LevelCharacteristic g M → ℕ) (c₁ : LevelCharacteristic g M) (p : ℕ) : Prop :=
  u c₁ ≠ 0 ∧ 0 < a c₁ ∧ (∃ b : SymplecticIntVec g, ∀ c, Cls b c → u c = 0 ∨ 0 < a c) ∧ p.Prime ∧ ¬ p ∣ M ∧
    ∃ (w : ValuationSubring k) (π : k), w.valuation (p : k) < 1 ∧ π ≠ 0 ∧ w.valuation π < 1 ∧
      (∀ y, w.valuation y < 1 → w.valuation y ≤ w.valuation π) ∧
      ∀ c, u c ≠ 0 → w.valuation (u c) = w.valuation π ^ a c

theorem big_field (k : Fld) [NumberField k] (φ : k →+* ℂ) : ∃ (k' : Fld) (_ : NumberField k') (ι ι' : k →+* k'),
    Module.finrank ℚ k' ≤ Module.finrank ℚ k ^ 2 ∧ (∀ a, (ι a : ℂ) = a) ∧ ∀ a, (ι' a : ℂ) = φ a := by
  let e : k ≃ₐ[ℚ] φ.toRatAlgHom.fieldRange := φ.toRatAlgHom.equivFieldRange
  have : FiniteDimensional ℚ φ.toRatAlgHom.fieldRange := e.toLinearEquiv.finiteDimensional
  refine ⟨k ⊔ φ.toRatAlgHom.fieldRange, NumberField.of_module_finite ℚ _,
    (IntermediateField.inclusion le_sup_left).toRingHom,
    φ.codRestrict _ fun a => (le_sup_right : _ ≤ k ⊔ φ.toRatAlgHom.fieldRange) ⟨a, rfl⟩, ?_, fun _ => rfl, fun _ => rfl⟩
  rw [sq]
  exact (IntermediateField.finrank_sup_le _ _).trans (by rw [← e.toLinearEquiv.finrank_eq])

theorem not_two (lv : IsGoodLevelWithMarking g M) {p : ℕ} (h : ¬ p ∣ M) : p ≠ 2 := by
  rintro rfl
  exact h (Dvd.dvd.trans (by norm_num) lv.1)

theorem valuation_level_mul_prime_eq_one {O : ValuationSubring ℂ} {p l : ℕ} (pp : p.Prime) (lp : l.Prime) (h : ¬ p ∣ M) (hl : l ≠ p)
    (vp : O.valuation (p : ℂ) < 1) : O.valuation (M * l : ℂ) = 1 := by
  have := val_cop O vp pp (n := M * l) fun h' => ((Nat.Prime.dvd_mul pp).1 h').elim h
    fun h'' => hl ((Nat.prime_dvd_prime_iff_eq pp lp).1 h'').symm
  rwa [Nat.cast_mul] at this

theorem ht_root {k : Type} [Field k] [NumberField k] {x : k} {n : ℕ} (n0 : n ≠ 0) (h : x ^ n = 1) :
    Height.logHeight₁ x = 0 := by
  have := Height.logHeight₁_pow x n
  rw [h, Height.logHeight₁_one] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (Nat.cast_ne_zero.2 n0)

theorem ht_div {k : Type} [Field k] [NumberField k] (x y : k) :
    Height.logHeight₁ (x / y) ≤ Height.logHeight₁ x + Height.logHeight₁ y := by
  rw [div_eq_mul_inv, ← Height.logHeight₁_inv y]
  exact Height.logHeight₁_mul_le _ _

theorem cl1 (hC : OneClassBound) (hH : HeightChangeOfField) (h1 : MarkingConjugateProjector) (hJ : ConjugateValuations) (hT0 : T0) (lv : IsGoodLevelWithMarking g M) : ∃ c : ℕ, ∀ (τ : Pt g) (k : Fld)
    [NumberField k] (c₀ : LevelCharacteristic g M) (u : LevelCharacteristic g M → k) (𝔥 : Lie g) (N P : ℕ) (v : MatrixTensorSquare₂ g ℤ) (T : Finset (LevelCharacteristic g M))
    (φ : k →+* ℂ) (c₁ : LevelCharacteristic g M) (𝒬 : Finset ℕ) (H : ℝ), ThetaPointInField M k τ → thetaNull₂ M τ c₀ ≠ 0 →
    (∀ c, (u c : ℂ) = ratio M c₀ τ c) → Adm' 𝔥 τ → IsProj 𝔥 N v → 2 ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
    0 ≤ H → (∀ c, Height.logHeight₁ (u c) ≤ H) → 𝒬.Nonempty → (∀ p ∈ 𝒬, R1 k u T φ c₁ p) →
    Small τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ H / P + P ^ c := by
  obtain ⟨m, I, hI⟩ := idx g M
  obtain ⟨c, hw⟩ := wrap hC hH g M m lv
  refine ⟨c, fun τ k _ c₀ u 𝔥 N P v T φ c₁ 𝒬 H hin n0 hu had hpr P2 hk hN H0 hh ⟨p₁, hp₁⟩ hQ => ?_⟩
  have M0 := level_pos₂ lv
  obtain ⟨z1, z4⟩ := zeta_pow M0
  have n8 : 8 * M ^ 2 ≠ 0 := by positivity
  obtain ⟨hT, hne, pp₁, pM₁, O₁, σ₁, vp₁, in₁, hφ₁, un₁, -⟩ := hQ p₁ hp₁
  have fζ := inertia_fixes_rootOfUnity in₁ (val_cop O₁ vp₁ pp₁ fun h => ((Nat.Prime.dvd_mul pp₁).1 h).elim
    (fun h => pM₁ (h.trans (Dvd.dvd.trans (by norm_num) lv.1))) fun h => pM₁ (pp₁.dvd_of_dvd_pow h)) z1
  obtain ⟨τ', -, -, -, hτ', s, s0, hs⟩ := (hT0 g M M0 lv.2.2.1).1 σ₁ (by rw [← z4, map_pow, fζ]) τ hin.1
  have hs' : ∀ c, thetaNull₂ M τ' c = s * σ₁ (thetaNull₂ M τ c) := fun c => congrFun hs c
  have hu' : ∀ c, φ (u c) = ratio M c₀ τ' c := fun c => by
    rw [← hφ₁, hu, ratio, ratio, hs', hs', map_div₀, mul_div_mul_left _ _ s0]
  obtain ⟨k', _, ι, ι', hk', hι, hι'⟩ := big_field k φ
  obtain ⟨y, yz, yζ, yχ, yχ', yu, yu', yρ, -, hall⟩ := hI k' (ι (u c₁) - ι' (u c₁)) (ι ⟨_, hin.2.2.1⟩)
    (∏ c ∈ T, ι (u c))⁻¹ (∏ c ∈ T, ι' (u c))⁻¹ (fun c => ι (u c)) (fun c => ι' (u c))
    (fun c => (ι (u c) - ι' (u c)) / (ι (u c₁) - ι' (u c₁))) fun _ => 0
  have u0 : ∀ c ∈ T, u c ≠ 0 := fun c hc e => by simpa [e] using un₁ c hc
  have z0 : ι (u c₁) - ι' (u c₁) ≠ 0 := sub_ne_zero.2 fun e => hne (by rw [← hι, ← hι', e])
  have hat : IsThetaPointOfPair I c₀ τ τ' fun i => y i :=
    ⟨hin.1, hτ', n0, by rw [hs']; exact mul_ne_zero s0 ((map_ne_zero σ₁).2 n0), by simp only [yζ, hι],
      fun c => ⟨by simp only [yu, hι, hu], by simp only [yu', hι', hu']⟩⟩
  have his : IsOfThetaNullType I P y (.inl (T, c₁)) := by
    refine ⟨hT, ?_, ?_, ?_, fun c => ?_⟩
    · simp only [yχ, yu]
      exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun c hc => (map_ne_zero ι).2 (u0 c hc))
    · simp only [yχ', yu']
      exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun c hc => (map_ne_zero ι').2 (u0 c hc))
    · rw [yz, yu, yu']
    · rw [yz, yu, yu', yρ, mul_div_cancel₀ _ z0]
  have alg : ∀ x : k', IsAlgebraic ℚ (x : ℂ) := fun x =>
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algebraMap (A := ℂ)
  choose! v' hv' using fun l => h1 g M m lv I c₀ (T, c₁) τ τ' _ P 𝔥 N v l hat (is_map (algebraMap k' ℂ) his le_rfl)
    (fun i => alg _) had hpr
  have dP : (Module.finrank ℚ k' : ℝ) ≤ P ^ 2 := by exact_mod_cast hk'.trans (Nat.pow_le_pow_left hk 2)
  have hj : ∀ (j : k →+* k') c, Height.logHeight₁ (j (u c)) ≤ P ^ 2 * H := fun j c => by
    have a := (hH k k' _ ![u c, 1]).1 j
    have e : j ∘ ![u c, 1] = ![j (u c), 1] := by funext i; fin_cases i <;> simp
    rw [e, ← Height.logHeight₁_eq_logHeight, ← Height.logHeight₁_eq_logHeight] at a
    exact a.trans (mul_le_mul dP (hh c) (Height.zero_le_logHeight₁ _) (by positivity))
  have hd : ∀ c, Height.logHeight₁ (ι (u c) - ι' (u c)) ≤ P ^ 2 + 2 * (P ^ 2 * H) := fun c => by
    have a := Height.logHeight₁_sub_le (ι (u c)) (ι' (u c))
    rw [totalWeight_eq_finrank] at a
    have l2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have b := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k')) l2
    linarith [hj ι c, hj ι' c]
  have hp : ∀ j : k →+* k', Height.logHeight₁ (∏ c ∈ T, j (u c))⁻¹ ≤ 4 ^ g * (P ^ 2 * H) := fun j => by
    rw [Height.logHeight₁_inv]
    have := (Height.logHeight₁_prod_le T fun c => j (u c)).trans (Finset.sum_le_card_nsmul _ _ _ fun c _ => hj j c)
    rwa [hT.1, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at this
  have q1 : (0 : ℝ) ≤ P ^ 2 * H := by positivity
  have q2 : (0 : ℝ) ≤ 4 ^ g * (P ^ 2 * H) := by positivity
  have q3 : (0 : ℝ) ≤ P ^ 2 := by positivity
  have ζ1 : ι ⟨_, hin.2.2.1⟩ ^ (8 * M ^ 2) = 1 := by rw [← map_pow, ← map_one ι]; congr 1; exact Subtype.ext z1
  refine hw I c₀ _ τ τ' k' y 𝔥 N P v v' 𝒬 H H0 hat his (by rwa [yz]) had hpr P2
    (hk'.trans (Nat.pow_le_pow_left hk 2)) hN (hall (fun x => Height.logHeight₁ x ≤ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · linarith [hd c₁]
  · rw [ht_root n8 ζ1]; linarith
  · linarith [hp ι]
  · linarith [hp ι']
  · intro c; linarith [hj ι c]
  · intro c; linarith [hj ι' c]
  · intro c; linarith [hd c, hd c₁, ht_div (ι (u c) - ι' (u c)) (ι (u c₁) - ι' (u c₁))]
  · intro _; rw [Height.logHeight₁_zero]; linarith
  intro p hp
  obtain ⟨-, -, pp, pM, O, σ, vp, ine, hφ, un, mem, mx⟩ := hQ p hp
  have lt : ∀ c, O.valuation ((u c : ℂ) - φ (u c)) < 1 := fun c => by
    rw [Valuation.map_sub_swap, ← hφ]
    exact ine _ (hι _ ▸ alg (ι (u c))) (mem c)
  have dm : ∀ c, (u c : ℂ) - φ (u c) ∈ O := fun c => (O.valuation_le_one_iff _).1 (lt c).le
  have un' : ∀ c ∈ T, O.valuation (φ (u c)) = 1 := fun c hc => by
    rw [← sub_sub_cancel (u c : ℂ) (φ (u c)), Valuation.map_sub_eq_of_lt_left _ (by rw [un c hc]; exact lt c), un c hc]
  have wy : ∀ i, (y i : ℂ) ∈ O := by
    refine hall (fun x => (x : ℂ) ∈ O) ?_ ?_ ?_ ?_ (fun c => ?_) (fun c => ?_) (fun c => ?_) fun _ => zero_mem O
    · simpa [hι, hι'] using dm c₁
    · rw [hι]; exact (O.valuation_le_one_iff _).1 (val_root O n8 z1).le
    · rw [← O.valuation_le_one_iff]; simp [hι, Finset.prod_eq_one un]
    · rw [← O.valuation_le_one_iff]; simp [hι', Finset.prod_eq_one un']
    · rw [hι]; exact mem c
    · rw [hι']; simpa using sub_mem (mem c) (dm c)
    · rw [← O.valuation_le_one_iff]
      simpa [hι, hι'] using div_le_one_of_le₀ (mx c) zero_le
  refine ⟨pp, not_two lv pM, O.comap (algebraMap k' ℂ), (comap_lt _ O _).2 (by simpa using vp), wy,
    (comap_lt _ O _).2 (by simpa [yz, hι, hι'] using lt c₁), fun O' e l lp Pl _ hl => ?_⟩
  obtain ⟨σ', ine', hσ'⟩ := hJ k' O O' σ e.symm ine
  have vp' : O'.valuation (p : ℂ) < 1 := by
    have := (comap_lt (algebraMap k' ℂ) O (p : k')).2 (by simpa using vp)
    rw [← e, comap_lt] at this
    simpa using this
  refine hv' l lp (lp.odd_of_ne_two (by omega)) O' σ' (valuation_level_mul_prime_eq_one pp lp pM hl vp') (fun i => ?_) ine' fun c => ?_
  · have : y i ∈ O.comap (algebraMap k' ℂ) := wy i
    rwa [← e] at this
  · have a : σ (y (I.u c)) = y (I.u' c) := by rw [yu, yu', hι, hι', hφ]
    exact (hσ' _ (y (I.u c)).2 (a ▸ (y (I.u' c)).2)).trans a

theorem cl2 (hC : OneClassBound) (hH : HeightChangeOfField) (h2 : TameInertiaMarking) (lv : IsGoodLevelWithMarking g M) : ∃ c : ℕ, ∀ (τ : Pt g) (k : Fld)
    [NumberField k] (c₀ : LevelCharacteristic g M) (u : LevelCharacteristic g M → k) (𝔥 : Lie g) (N P : ℕ) (v : MatrixTensorSquare₂ g ℤ) (a : LevelCharacteristic g M → ℕ)
    (c₁ : LevelCharacteristic g M) (𝒬 : Finset ℕ) (H : ℝ), ThetaPointInField M k τ → thetaNull₂ M τ c₀ ≠ 0 →
    (∀ c, (u c : ℂ) = ratio M c₀ τ c) → Adm' 𝔥 τ → IsProj 𝔥 N v → 2 ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
    0 ≤ H → (∀ c, Height.logHeight₁ (u c) ≤ H) → (∃ T, Qtr T ∧ ∀ c ∈ T, u c ≠ 0) → (∀ c, a c ≤ P) → 𝒬.Nonempty →
    (∀ p ∈ 𝒬, R2 k u a c₁ p) → Small τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ H / P + P ^ c := by
  classical
  obtain ⟨m, I, hI⟩ := idx g M
  obtain ⟨c, hw⟩ := wrap hC hH g M m lv
  refine ⟨c, fun τ k _ c₀ u 𝔥 N P v a c₁ 𝒬 H hin n0 hu had hpr P2 hk hN H0 hh ⟨T, hT, T0⟩ ha ⟨p₁, hp₁⟩ hQ => ?_⟩
  have M0 := level_pos₂ lv
  obtain ⟨z1, -⟩ := zeta_pow M0
  have n8 : 8 * M ^ 2 ≠ 0 := by positivity
  obtain ⟨z0, a0, ⟨b, hb⟩, -⟩ := hQ p₁ hp₁
  obtain ⟨y, yz, yζ, -, -, yu, yu', yρ, yρ', hall⟩ := hI k (u c₁) ⟨_, hin.2.2.1⟩ 0 0 u u
    (fun c => u c ^ a c₁ / u c₁ ^ a c) fun c => (u c ^ a c₁ / u c₁ ^ a c)⁻¹
  have hat : IsThetaPointOfPair I c₀ τ τ fun i => y i :=
    ⟨hin.1, hin.1, n0, n0, by simp only [yζ], fun c => ⟨by simp only [yu, hu], by simp only [yu', hu]⟩⟩
  have his : IsOfThetaNullType I P y (.inr (Finset.univ.filter fun c => u c = 0, a, c₁)) := by
    refine ⟨by simpa using z0, a0, ha, by rw [yz, yu], fun c => by rw [yu, yu'], fun c hc => by simpa [yu] using hc,
      fun c hc => ⟨?_, ?_⟩, ⟨T, hT, Finset.disjoint_left.2 fun c hc => by simpa using T0 c hc⟩, b,
      fun c hc => by simpa using hb c hc⟩
    · rw [yu, yz, yρ, mul_div_cancel₀ _ (pow_ne_zero _ z0)]
    · rw [yρ, yρ']
      exact mul_inv_cancel₀ (div_ne_zero (pow_ne_zero _ (by simpa using hc)) (pow_ne_zero _ z0))
  have P1 : (1 : ℝ) ≤ P := Nat.one_le_cast.2 (by omega)
  have q0 : (P : ℝ) * H ≤ P ^ 2 * H := mul_le_mul_of_nonneg_right (by nlinarith) H0
  have q1 : H ≤ P * H := le_mul_of_one_le_left H0 P1
  have q2 : (0 : ℝ) ≤ 4 ^ g * (P ^ 2 * H) := by positivity
  have q3 : (0 : ℝ) ≤ P ^ 2 := by positivity
  have hp : ∀ c c', Height.logHeight₁ (u c ^ a c') ≤ P * H := fun c c' => by
    rw [Height.logHeight₁_pow]
    exact mul_le_mul (Nat.cast_le.2 (ha c')) (hh c) (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have ζ1 : (⟨_, hin.2.2.1⟩ : k) ^ (8 * M ^ 2) = 1 := Subtype.ext z1
  refine hw I c₀ _ τ τ k y 𝔥 N P v (fun _ => 0) 𝒬 H H0 hat his (by rwa [yz]) had hpr P2
    (hk.trans (Nat.le_self_pow two_ne_zero P)) hN (hall (fun x => Height.logHeight₁ x ≤ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · linarith [hh c₁]
  · rw [ht_root n8 ζ1]; linarith
  · rw [Height.logHeight₁_zero]; linarith
  · rw [Height.logHeight₁_zero]; linarith
  · intro c; linarith [hh c]
  · intro c; linarith [hh c]
  · intro c; linarith [hp c c₁, hp c₁ c, ht_div (u c ^ a c₁) (u c₁ ^ a c)]
  · intro c; rw [Height.logHeight₁_inv]; linarith [hp c c₁, hp c₁ c, ht_div (u c ^ a c₁) (u c₁ ^ a c)]
  intro p hp
  obtain ⟨-, -, -, pp, pM, w, π, vp, π0, π1, mx, ord⟩ := hQ p hp
  have mem : ∀ c, u c ∈ w := fun c => by
    rcases eq_or_ne (u c) 0 with e | e
    · rw [e]; exact zero_mem w
    · rw [← w.valuation_le_one_iff, ord c e]; exact pow_le_one' π1.le _
  have un : ∀ c, u c ^ a c₁ / u c₁ ^ a c = 0 ∨ w.valuation (u c ^ a c₁ / u c₁ ^ a c) = 1 := fun c => by
    rcases eq_or_ne (u c) 0 with e | e
    · left; rw [e, zero_pow a0.ne', zero_div]
    · right
      rw [map_div₀, map_pow, map_pow, ord c e, ord c₁ z0, ← pow_mul, ← pow_mul, mul_comm]
      exact div_self (pow_ne_zero _ ((map_ne_zero _).2 π0))
  refine ⟨pp, not_two lv pM, w, vp, hall (· ∈ w) (mem c₁) ((w.valuation_le_one_iff _).1 (val_root w n8 ζ1).le)
    (zero_mem w) (zero_mem w) mem mem (fun c => ?_) fun c => ?_,
    by rw [yz, ord c₁ z0]; exact pow_lt_one' π1 a0.ne', fun O e l lp Pl Ml hl => ?_⟩
  · rcases un c with e | e
    · rw [e]; exact zero_mem w
    · exact (w.valuation_le_one_iff _).1 e.le
  · rcases un c with e | e
    · rw [e, _root_.inv_zero]; exact zero_mem w
    · rw [← w.valuation_le_one_iff, map_inv₀, e, inv_one]
  subst e
  have e1 := ord c₁ z0
  rw [← map_pow] at e1
  refine h2 g M lv c₀ τ k 𝔥 N v l (a c₁) O _ π hin n0 had hpr lp Ml
    (valuation_level_mul_prime_eq_one pp lp pM hl (by simpa using (comap_lt _ O _).1 vp)) π.2 (fun e => π0 (Subtype.ext e))
    ((comap_lt _ O _).1 π1) (fun x hx h => (comap_le _ O ⟨x, hx⟩ π).1 (mx _ ((comap_lt _ O _).2 h))) ?_
    fun h => absurd (Nat.le_of_dvd a0 h) (not_le.2 (lt_of_le_of_lt (ha c₁) Pl))
  rw [yz, ← map_pow]
  exact le_antisymm ((comap_le _ O _ _).1 e1.le) ((comap_le _ O _ _).1 e1.ge)
end SiegelZilberPink.SiegelHeightBound.OneClassEstimate
