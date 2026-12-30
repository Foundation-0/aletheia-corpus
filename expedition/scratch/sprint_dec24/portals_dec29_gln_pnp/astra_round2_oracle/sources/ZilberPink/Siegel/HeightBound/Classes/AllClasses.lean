import ZilberPink.Siegel.HeightBound.Classes.TwoKindsOfClasses
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound.OneClassEstimate
open Matrix Complex NumberField
open SiegelZilberPink.MumfordTateComplexityBound (Fld ThetaPointInField House)
variable {g M : ℕ}

def R3 (k : Fld) (x : k) (A p : ℕ) : Prop := x ≠ 0 ∧ p.Prime ∧ ∃ (w : ValuationSubring k) (π : k),
  w.valuation (p : k) < 1 ∧ w.valuation π < 1 ∧ w.valuation x ≤ w.valuation π ^ A

theorem classify (M0 : 0 < M) (k : Fld) [NumberField k] (c₀ : LevelCharacteristic g M) (y : LevelCharacteristic g M → k) (y1 : y c₀ = 1)
    (T₀ : Finset (LevelCharacteristic g M)) (hT₀ : Qtr T₀) (T0 : ∀ c ∈ T₀, y c ≠ 0) (A p : ℕ) (A0 : 0 < A) (pp : p.Prime)
    (pM : ¬ p ∣ M) (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ) (vp : O.valuation (p : ℂ) < 1) (ine : Ine O σ)
    (c₂ : LevelCharacteristic g M) (mv : σ (y c₂) ≠ y c₂) : ∃ c', y c' ≠ 0 ∧ ((∃ T φ c₁, R1 k (fun c => y c / y c') T φ c₁ p) ∨
      (∃ (a : LevelCharacteristic g M → Fin A) (c₁ : LevelCharacteristic g M), R2 k (fun c => y c / y c') (fun c => a c) c₁ p) ∨
      ∃ c, R3 k (y c / y c') A p) := by
  classical
  have : Nonempty (LevelCharacteristic g M) := ⟨c₀⟩
  obtain ⟨c', hc'⟩ := Finite.exists_max fun c => O.valuation (y c : ℂ)
  have y0 : y c' ≠ 0 := fun e => by simpa [e, y1] using hc' c₀
  refine ⟨c', y0, ?_⟩
  have yu : y c₂ = (y c₂ / y c') / (y c₀ / y c') := by rw [y1]; field_simp
  have mem : ∀ c, ((y c / y c' : k) : ℂ) ∈ O := fun c => by
    rw [← O.valuation_le_one_iff]
    simpa using div_le_one_of_le₀ (hc' c) zero_le
  have u0 : ∀ c ∈ T₀, y c / y c' ≠ 0 := fun c hc => div_ne_zero (T0 c hc) y0
  obtain ⟨u, hu⟩ : ∃ u : LevelCharacteristic g M → k, ∀ c, y c / y c' = u c := ⟨_, fun _ => rfl⟩
  simp only [hu] at yu mem u0 ⊢
  by_cases good : ∀ b : SymplecticIntVec g, ∃ c, Cls b c ∧ O.valuation (u c : ℂ) = 1
  · left
    obtain ⟨T, hT, un⟩ := exists_quarter_transversal M0 _ good
    obtain ⟨c₁, mx⟩ := Finite.exists_max fun c => O.valuation ((u c : ℂ) - σ (u c))
    refine ⟨T, (σ : ℂ →+* ℂ).comp (algebraMap k ℂ), c₁, hT, fun e => mv ?_, pp, pM, O, σ, vp, ine, fun _ => rfl, un,
      mem, mx⟩
    have e' : (u c₁ : ℂ) - σ (u c₁) = 0 := sub_eq_zero.2 e
    have fx : ∀ c, σ (u c) = u c := fun c => by
      have := mx c
      rw [e', map_zero, le_zero_iff, map_eq_zero, sub_eq_zero] at this
      exact this.symm
    rw [yu]
    simp [fx]
  right
  push Not at good
  obtain ⟨b, hb⟩ := good
  have wp := (comap_lt (algebraMap k ℂ) O (p : k)).2 (by simpa using vp)
  obtain ⟨π, π0, π1, mx, ord⟩ := unif _ (Nat.cast_ne_zero.2 pp.ne_zero) wp
  choose! a ha using fun c => ord (u c) (mem c)
  by_cases big : ∃ c, u c ≠ 0 ∧ A ≤ a c
  · obtain ⟨c, c0, hc⟩ := big
    exact .inr ⟨c, c0, pp, _, π, wp, π1, (ha c c0).le.trans (pow_le_pow_right_of_le_one' π1.le hc)⟩
  left
  push Not at big
  have pos : ∀ c, Cls b c → u c ≠ 0 → 0 < a c := fun c hc c0 => Nat.pos_of_ne_zero fun e => by
    have h := (comap_lt (algebraMap k ℂ) O (u c)).2
      (lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (mem c)) (hb c hc))
    rw [ha c c0, e, pow_zero] at h
    exact lt_irrefl _ h
  obtain ⟨c₁, h1, h2⟩ := hT₀.2 b
  have ea : ∀ c, u c ≠ 0 → ((if h : u c = 0 then ⟨0, A0⟩ else ⟨a c, big c h⟩ : Fin A) : ℕ) = a c := fun c h => by
    rw [dif_neg h]
  refine ⟨fun c => if h : u c = 0 then ⟨0, A0⟩ else ⟨a c, big c h⟩, c₁, u0 c₁ h1, ?_, ⟨b, fun c hc => ?_⟩, pp, pM, _, π,
    wp, π0, π1, mx, fun c c0 => ?_⟩
  · exact (pos c₁ h2 (u0 c₁ h1)).trans_eq (ea c₁ (u0 c₁ h1)).symm
  · exact or_iff_not_imp_left.2 fun c0 => (pos c hc c0).trans_eq (ea c c0).symm
  · exact (ha c c0).trans (congrArg _ (ea c c0).symm)

def gA (q P : ℕ) : ℕ := 3 * P * (q * q) + 1
def gN (q P : ℕ) : ℕ := q * (2 ^ q * (P * q)) + q * (gA q P ^ q * q)
def gP (q P : ℕ) : ℕ := 3 * P * gN q P + gA q P + P

theorem third {n P Q h : ℝ} (h0 : 0 ≤ h) (P0 : 0 < P) (Q0 : 0 < Q) (e : 3 * P * n ≤ Q) : n * (h / Q) ≤ h / P / 3 := by
  rw [← mul_div_assoc, div_div, div_le_div_iff₀ Q0 (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left e h0]

theorem rad_of : RadicalBoundOfParts := by
  intro hC h1 h2 hJ hB hH hT h5 _ g M lv
  classical
  obtain ⟨c1, cl1⟩ := cl1 hC hH h1 hJ hT lv
  obtain ⟨c2, cl2⟩ := cl2 hC hH h2 lv
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (LevelCharacteristic g M) = q := ⟨_, rfl⟩
  have pA : PowerBounded₂ (gA q) := (((PowerBounded₂.const 3).mul PowerBounded₂.id).mul (PowerBounded₂.const _)).add (PowerBounded₂.const 1)
  have pN : PowerBounded₂ (gN q) := ((PowerBounded₂.const q).mul ((PowerBounded₂.const _).mul (PowerBounded₂.id.mul (PowerBounded₂.const q)))).add
    ((PowerBounded₂.const q).mul ((pA.pow q).mul (PowerBounded₂.const q)))
  have pP : PowerBounded₂ (gP q) := ((((PowerBounded₂.const 3).mul PowerBounded₂.id).mul pN).add pA).add PowerBounded₂.id
  obtain ⟨c, hc⟩ := (pN.add (PowerBounded₂.const 1)).mul (pP.pow (c1 + c2))
  refine ⟨c, fun τ k _ c₀ y 𝔥 N A P 𝒬 hin n0 hy had hden P2 A0 AP hk hN hQ => or_iff_not_imp_left.2 fun ns => ?_⟩
  obtain ⟨v, hpr⟩ := ((h5 g 𝔥 τ (normalised_of_admissible had.1)).2.2.2.1 N).1 hden
  have hc' : ((gN q P : ℝ) + 1) * (gP q P : ℝ) ^ (c1 + c2) ≤ P ^ c := by exact_mod_cast hc P P2
  have PQ : P ≤ gP q P := Nat.le_add_left _ _
  have AQ : gA q P ≤ gP q P := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have Q1 : (1 : ℝ) ≤ gP q P := Nat.one_le_cast.2 (by omega)
  have A1 : 0 < gA q P := Nat.succ_pos _
  have h0 := Height.logHeight_nonneg y
  have W0 : (0 : ℝ) ≤ (gP q P : ℝ) ^ (c1 + c2) := by positivity
  have top : (gP q P : ℝ) ^ (c1 + c2) ≤ P ^ c := by
    have : (0 : ℝ) ≤ gN q P * (gP q P : ℝ) ^ (c1 + c2) := by positivity
    linarith
  have t1 : (gP q P : ℝ) ^ c1 ≤ (gP q P : ℝ) ^ (c1 + c2) := pow_le_pow_right₀ Q1 (Nat.le_add_right _ _)
  have t2 : (gP q P : ℝ) ^ c2 ≤ (gP q P : ℝ) ^ (c1 + c2) := pow_le_pow_right₀ Q1 (Nat.le_add_left _ _)
  have yn : ∀ c, y c ≠ 0 ↔ thetaNull₂ M τ c ≠ 0 := fun c => by
    rw [← (map_ne_zero (algebraMap k ℂ))]
    change (y c : ℂ) ≠ 0 ↔ _
    rw [hy, ratio, div_ne_zero_iff]
    exact and_iff_left n0
  have yr : ∀ c' c, ((y c / y c' : k) : ℂ) = ratio M c' τ c := fun c' c => by
    change (y c : ℂ) / (y c' : ℂ) = _
    rw [hy, hy, ratio, ratio, ratio, div_div_div_cancel_right₀ n0]
  obtain ⟨T₀, hT₀, T0⟩ : ∃ T₀, Qtr T₀ ∧ ∀ c ∈ T₀, y c ≠ 0 := by
    obtain ⟨-, ⟨𝒯, ⟨-, -, _, _, _, -, -, -, -, -, hb⟩, h𝒯⟩, -⟩ := lv
    obtain ⟨T, hT, hχ⟩ := hb.chi τ hin.1
    exact ⟨T, (h𝒯 T).1 hT, fun c hc => (yn c).2 (Finset.prod_ne_zero_iff.1 hχ c hc)⟩
  have hh := (hH k k _ y).2.1
  have key := cover (ι := (LevelCharacteristic g M × Finset (LevelCharacteristic g M) × (k →+* ℂ) × LevelCharacteristic g M) ⊕
      (LevelCharacteristic g M × (LevelCharacteristic g M → Fin (gA q P)) × LevelCharacteristic g M) ⊕ LevelCharacteristic g M × LevelCharacteristic g M)
    (Sum.elim (fun i p => y i.1 ≠ 0 ∧ R1 k (fun c => y c / y i.1) i.2.1 i.2.2.1 i.2.2.2 p)
      (Sum.elim (fun i p => y i.1 ≠ 0 ∧ R2 k (fun c => y c / y i.1) (fun c => i.2.1 c) i.2.2 p)
        fun i p => R3 k (y i.2 / y i.1) (gA q P) p))
    (Sum.elim (fun _ => Height.logHeight y / gP q P + (gP q P : ℝ) ^ (c1 + c2))
      (Sum.elim (fun _ => Height.logHeight y / gP q P + (gP q P : ℝ) ^ (c1 + c2))
        fun _ => Height.logHeight y / gA q P)) 𝒬 (fun p hp => by
      obtain ⟨pp, pM, O, σ, vp, ine, c₂, mv⟩ := hQ p hp
      obtain ⟨c', y0, ⟨T, φ, c₁, h⟩ | ⟨a, c₁, h⟩ | ⟨c, h⟩⟩ := classify (level_pos₂ lv) k c₀ y
        (Subtype.ext ((hy c₀).trans (div_self n0))) T₀ hT₀ T0 _ p A1 pp pM O σ vp ine c₂ mv
      exacts [⟨.inl (c', T, φ, c₁), y0, h⟩, ⟨.inr (.inl (c', a, c₁)), y0, h⟩, ⟨.inr (.inr (c', c)), h⟩]) (by
      intro i s hs
      rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
      · rcases i with i | i | i <;> simp only [Finset.sum_empty, Sum.elim_inl, Sum.elim_inr] <;> positivity
      rcases i with ⟨c', T, φ, c₁⟩ | ⟨c', a, c₁⟩ | ⟨c', c₁⟩
      · exact ((cl1 τ k c' _ 𝔥 N (gP q P) v T φ c₁ s _ hin ((yn c').1 (hs p hp).1) (yr c') had hpr (P2.trans PQ)
          (hk.trans PQ) (hN.trans (Nat.pow_le_pow_right two_pos PQ)) h0 (fun c => hh c c') ⟨p, hp⟩
          fun p hp => (hs p hp).2).resolve_left fun h => ns (small_mono h (t1.trans top))).trans (add_le_add_right t1 _)
      · exact ((cl2 τ k c' _ 𝔥 N (gP q P) v (fun c => a c) c₁ s _ hin ((yn c').1 (hs p hp).1) (yr c') had hpr
          (P2.trans PQ) (hk.trans PQ) (hN.trans (Nat.pow_le_pow_right two_pos PQ)) h0 (fun c => hh c c')
          ⟨T₀, hT₀, fun c hc => div_ne_zero (T0 c hc) (hs p hp).1⟩ (fun c => (a c).2.le.trans AQ) ⟨p, hp⟩
          fun p hp => (hs p hp).2).resolve_left fun h => ns (small_mono h (t2.trans top))).trans (add_le_add_right t2 _)
      · have := (hB k _ (gA q P) s (hs p hp).1 fun p hp => (hs p hp).2).trans (hh c₁ c')
        exact (le_div_iff₀' (Nat.cast_pos.2 A1)).2 this)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_finset, NumberField.Embeddings.card, hq, nsmul_eq_mul] at key
  rw [Fintype.card_fun, Fintype.card_fin, hq, ← add_assoc, ← add_mul, ← Nat.cast_add] at key
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have b1 : ((q * (2 ^ q * (Module.finrank ℚ k * q)) + q * (gA q P ^ q * q) : ℕ) : ℝ) ≤ gN q P :=
    Nat.cast_le.2 (by unfold gN; gcongr)
  have b2 := mul_le_mul_of_nonneg_right b1 (add_nonneg (div_nonneg h0 (zero_le_one.trans Q1)) W0)
  have b3 := third (n := gN q P) h0 P0 (zero_lt_one.trans_le Q1)
    (by exact_mod_cast (Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have b4 := third (n := (q * q : ℕ)) h0 P0 (Nat.cast_pos.2 A1) (by exact_mod_cast Nat.le_succ _)
  have b5 : Height.logHeight y / P ≤ Height.logHeight y / A :=
    div_le_div_of_nonneg_left h0 (Nat.cast_pos.2 A0) (Nat.cast_le.2 AP)
  have b6 := div_nonneg h0 P0.le
  linarith
end SiegelZilberPink.SiegelHeightBound.OneClassEstimate
