import ZilberPink.Siegel.ThetaNullArithmetic.NumberField.ComplexAutomorphisms
import ZilberPink.Siegel.HeightBound.ArithmeticStatements

set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.ThetaNullArithmetic
open Matrix SiegelZilberPink.SiegelHeightBound NumberField IsDedekindDomain WithZero
open SiegelZilberPink.MumfordTateComplexityBound (Fld ThetaPointInField)
variable {g : ℕ}

lemma aut_of (h : F.ComplexAutomorphismExtension₂) : Aut := fun L c => (h L c).1

lemma ex_add (a b : ℂ) : ex (a + b) = ex a * ex b := by rw [ex, ex, ex, mul_add, Complex.exp_add]
lemma ex_int (n : ℤ) (a : ℂ) : ex (n * a) = ex a ^ n := by
  rw [ex, ex, ← Complex.exp_int_mul]; congr 1; ring
lemma ex_prim {n : ℕ} (h : n ≠ 0) : IsPrimitiveRoot (ex (1 / n)) n := by
  have := Complex.isPrimitiveRoot_exp n h
  rw [ex]; convert this using 2; ring
lemma zC_eq_ex_zpow {l : ℕ} (h : l ≠ 0) (n : ℤ) : zC (2 * l) (32 * l * n) = ex (1 / l) ^ n := by
  rw [← ex_int, zC]; congr 1
  have : (l : ℂ) ≠ 0 := by exact_mod_cast h
  push_cast; field_simp; ring
lemma prim_complexRootsOfUnity {l : ℕ} (h : l ≠ 0) : Prim l (zC (2 * l)) := fun n e => by
  rw [zC_eq_ex_zpow h] at e
  exact ((ex_prim h).zpow_eq_one_iff_dvd n).1 e
lemma sys_and_nz_mul_uC (H : SiegelNullsSystem) {l : ℕ} (h : l ≠ 0) {τ : Pt g} (hτ : τ ∈ siegel g) {s : ℂ} (hs : s ≠ 0) :
    Sys (2 * l) (zC (2 * l)) (fun x => s * uC (2 * l) τ x) ∧ NullNonzeroInEachClass (2 * l) (fun x => s * uC (2 * l) τ x) := by
  have := H g (2 * l) (by omega) τ hτ
  rw [show ((2 * l : ℕ) : ℤ) = 2 * l by push_cast; rfl] at this
  exact ⟨sys_smul this.1 s, fun a => (this.2 a).imp fun m hm => mul_ne_zero hs hm⟩
lemma sys_and_nz_un (H : SiegelNullsSystem) {M l : ℕ} (h : l ≠ 0) {τ : Pt g} (hτ : τ ∈ siegel g) {c₀ : LevelCharacteristic g M} (hs : thetaNull₂ M τ c₀ ≠ 0) :
    Sys (2 * l) (zC (2 * l)) (un l c₀ τ) ∧ NullNonzeroInEachClass (2 * l) (un l c₀ τ) := by
  have e : un l c₀ τ = fun x => (thetaNull₂ M τ c₀)⁻¹ * uC (2 * l) τ x := by
    ext x; rw [un, div_eq_inv_mul]
  rw [e]; exact sys_and_nz_mul_uC H h hτ (inv_ne_zero hs)
lemma v_split {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) {a b : F}
    (ha : v a ≤ 1) (hb : v b ≤ 1) (h : v (a * b) = 1) : v a = 1 ∧ v b = 1 := by
  rw [map_mul] at h
  exact ⟨le_antisymm ha (h ▸ mul_le_of_le_one_right' hb), le_antisymm hb (h ▸ mul_le_of_le_one_left' ha)⟩
lemma cong_32 {l : ℕ} (hl : Odd l) {A B : Mat g ℤ} (hA : Cong 32 A 1) (hB : Cong 32 B 1) (h : Cong l A B) :
    Cong (32 * l) A B := fun i j => by
  obtain ⟨k, hk⟩ := hl
  have c2 : IsCoprime (l : ℤ) 2 := ⟨1, -k, by rw [hk]; push_cast; ring⟩
  have c32 : IsCoprime (l : ℤ) 32 := by simpa using c2.pow_right (n := 5)
  have := dvd_sub (hA i j) (hB i j)
  simp only [Matrix.sub_apply, sub_sub_sub_cancel_right] at this
  push_cast
  exact c32.symm.mul_dvd this (h i j)

theorem fre (H : SiegelNullsSystem) : FreenessAtLevelFourPrime := by
  intro g l hl ho τ hτ s κ O a b h2 hκ G ha hb _ _ e
  have s0 : s ≠ 0 := by
    rintro rfl
    obtain ⟨m, hm⟩ := (G 0).2
    simp at hm
  obtain ⟨S, N⟩ := sys_and_nz_mul_uC H hl.ne_zero hτ s0
  obtain ⟨v2, vl⟩ := v_split O.valuation (by simpa using v_nat O.valuation 2) (v_nat O.valuation l) h2
  have k : ∀ {A B : Mat g ℤ}, Cong 32 A 1 → Cong 32 B 1 →
      (∀ x, O.valuation (s * uC (2 * l) τ (A *ᵥ x) - κ * (s * uC (2 * l) τ (B *ᵥ x))) < 1) → Cong (32 * l) A B :=
    fun hA hB e => cong_32 ho hA hB (cong_of_valuation_sub_lt_one O.valuation l ho S N v2 vl (prim_complexRootsOfUnity hl.ne_zero) G hA hB hκ.le e)
  have n : ∀ (A : Mat g ℤ) x, s * uC (2 * l) τ (-A *ᵥ x) = s * uC (2 * l) τ (A *ᵥ x) := fun A x => by
    rw [neg_mulVec]; exact S.even _
  rcases ha with hA | hA <;> rcases hb with hB | hB
  · exact .inl (k hA hB e)
  · exact .inr (k hA (cong_neg hB) fun x => by rw [n]; exact e x)
  · exact .inr (cong_neg' (k (cong_neg hA) hB fun x => by rw [n]; exact e x))
  · exact .inl (by simpa using cong_neg' (k (cong_neg hA) (cong_neg hB) fun x => by rw [n, n]; exact e x))

lemma ex_char {L : Type} [Field L] [CharZero L] (O : ValuationSubring L) {a : L} (ha : IsAlgebraic ℚ a) (a0 : a ≠ 0)
    (h : O.valuation a < 1) : ∃ p : ℕ, p ≠ 0 ∧ O.valuation (p : L) < 1 := by
  obtain ⟨n, n0, hn⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ L).2 ha.inv).exists_integral_multiple
  refine ⟨n.natAbs, Int.natAbs_ne_zero.2 n0, ?_⟩
  have := (O.valuation_le_one_iff _).2 (int_mem O hn)
  have e : O.valuation ((n.natAbs : ℕ) : L) = O.valuation (n • a⁻¹) * O.valuation a := by
    rw [← map_mul, zsmul_eq_mul, inv_mul_cancel_right₀ a0, ← Int.cast_natCast]
    rcases Int.natAbs_eq n with e | e
    · rw [← e]
    · rw [← Valuation.map_neg, ← Int.cast_neg, ← e]
  rw [e]
  exact (mul_le_of_le_one_left' this).trans_lt h

theorem conjugation₂ (A : F.ComplexAutomorphismExtension₂) : ConjugateValuations := by
  intro k _ O O' σ h hσ
  by_cases c : ∃ p : ℕ, p ≠ 0 ∧ O.valuation (p : ℂ) < 1
  · obtain ⟨p, p0, hp⟩ := c
    obtain ⟨ρ, h1, h2⟩ := tr k (aut_of A) O O' p0 hp h
    refine ⟨(ρ.symm.trans σ).trans ρ, fun a ha hO => ?_, fun a ha hs => ?_⟩
    · have hb := alg_map ρ.symm.toRingHom ha
      have := hσ _ hb ((h2 _ hb).2 (by simpa using hO))
      have hc := (alg_map σ.toRingHom hb).sub hb
      rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at this ⊢
      have e : (ρ.symm.trans σ).trans ρ a - a = ρ (σ (ρ.symm a) - ρ.symm a) := by simp
      rw [e, ← map_inv₀, map_eq_zero]
      exact this.imp id fun n m => n ((h2 _ hc.inv).2 m)
    · have : ρ.symm a = a := ρ.symm_apply_eq.2 (h1 a ha).symm
      simp only [RingEquiv.trans_apply, this, h1 _ hs]
  · refine ⟨RingEquiv.refl ℂ, fun a _ _ => by simp, fun a ha _ => ?_⟩
    have al := fld_alg k ha
    have m : a ∈ O := by
      by_contra n
      have a0 : a ≠ 0 := by rintro rfl; exact n O.zero_mem
      exact c (ex_char O al.inv (inv_ne_zero a0) (O.inv_mem_nonunits_iff.2 (.inr n)))
    by_contra n
    exact c (ex_char O ((alg_map σ.toRingHom al).sub al) (sub_ne_zero.2 fun e => n e.symm) (hσ a al m))

lemma exists_valuationSubring_comap_eq₅ {K L : Type} [Field K] [Field L] (f : K →+* L) (w : ValuationSubring K) :
    ∃ O : ValuationSubring L, O.comap f = w := by
  obtain ⟨O, h, hl⟩ := IsLocalRing.exists_factor_valuationRing (f.comp w.subtype)
  refine ⟨O, le_antisymm (fun x hx => ?_) fun x hx => h ⟨x, hx⟩⟩
  by_contra n
  have x0 : x ≠ 0 := by rintro rfl; exact n w.zero_mem
  have i := (w.mem_or_inv_mem x).resolve_left n
  have : IsUnit (⟨x⁻¹, i⟩ : w) := hl.1 _ (IsUnit.of_mul_eq_one ⟨f x, hx⟩ (Subtype.ext (by
    change f x⁻¹ * f x = 1
    rw [← map_mul, inv_mul_cancel₀ x0, map_one])))
  rw [ValuationSubring.valuation_eq_one_iff] at this
  exact (w.inv_mem_nonunits_iff.2 (.inr n)).ne this

theorem ram (A : F.ComplexAutomorphismExtension₂) : RamifiedPrimeInertia := by
  intro k _ p hp hd
  have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have := (not_dvd_discr_iff_forall_liesOver k (𝓞 k) pp).not.1 (not_not.2 hd)
  push Not at this
  obtain ⟨P, hP, hl, hu⟩ := this
  let v : HeightOneSpectrum ℤ := ⟨Ideal.span {(p : ℤ)}, (Ideal.span_singleton_prime pp.ne_zero).2 pp,
    Ideal.span_singleton_eq_bot.not.2 pp.ne_zero⟩
  let u : HeightOneSpectrum (𝓞 k) := ⟨P, hP.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  have : u.asIdeal.LiesOver v.asIdeal := hl
  have := v.isPrime
  have e1 : v.asIdeal.ramificationIdx' u.asIdeal ≠ 1 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal u.asIdeal v.ne_bot]
    exact fun e => hu (Ideal.ramificationIdx_eq_one_iff.1 e)
  obtain ⟨O, hO⟩ := exists_valuationSubring_comap_eq₅ (algebraMap k ℂ) (u.valuation k).valuationSubring
  have E : (u.valuation k).IsEquiv (O.comap (algebraMap k ℂ)).valuation := hO ▸ Valuation.isEquiv_valuation_valuationSubring _
  have vp : O.valuation (p : ℂ) < 1 := by
    have : u.valuation k (algebraMap (𝓞 k) k p) < 1 := (u.valuation_lt_one_iff_mem _).2 (by
      have := hl.1.le (Ideal.mem_span_singleton_self (p : ℤ))
      simpa [Ideal.under] using this)
    rw [E.lt_one_iff_lt_one, comap_lt] at this
    simpa using this
  obtain ⟨π, hπ⟩ := u.valuation_exists_uniformizer k
  have : NumberField (⊥ : IntermediateField ℚ ℂ) := NumberField.of_module_finite ℚ _
  obtain ⟨σ, -, h2, h3⟩ := unr ⊥ (aut_of A) O hp.ne_zero vp (fld_alg k π.2) fun b hb e => by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hb
    have : u.valuation k (algebraMap ℚ k q) = u.valuation k π := E.eq_iff.2 ((comap_eq O _ _ _).2 e)
    rw [← HeightOneSpectrum.valuation_liesOver k v u q, hπ] at this
    have l := congrArg log this
    rw [log_pow, log_exp, nsmul_eq_mul] at l
    exact e1 (by exact_mod_cast Int.eq_one_of_dvd_one (Int.natCast_nonneg _) ⟨-_, by rw [mul_neg, l, neg_neg]⟩)
  exact ⟨O, σ, vp, h2, π, π.2, h3⟩

lemma lv4 {M l : ℕ} (hM : 4 ∣ M) (M0 : 0 < M) (l0 : l ≠ 0) (c : SymplecticIntVec g) : ∃ (c' : LevelCharacteristic g M) (c₁ n : SymplecticIntVec g),
    (l : ℤ) • c = (l : ℤ) • c₁ + (2 * (2 * l) : ℤ) • n ∧ ∀ τ : Pt g, uC (2 * l) τ ((l : ℤ) • c₁) = thetaNull₂ M τ c' := by
  obtain ⟨r, rfl⟩ := hM
  refine ⟨fun i => ⟨(c i % 4).toNat * r, ?_⟩, fun i => c i % 4, fun i => c i / 4, ?_, fun τ => ?_⟩
  · exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  · ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(l : ℤ)) * Int.emod_add_mul_ediv (c i) 4
  · rw [uC, thetaNull₂]; congr 1; ext i
    have h1 : (l : ℚ) ≠ 0 := by exact_mod_cast l0
    have h2 : (r : ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    have h3 : (((c i % 4).toNat : ℕ) : ℚ) = ((c i % 4 : ℤ) : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul, h3, Int.cast_mul, Int.cast_natCast, Nat.cast_ofNat]
    field_simp; ring
lemma un4 (H : SiegelNullsSystem) {M l : ℕ} (hM : 4 ∣ M) (M0 : 0 < M) (l0 : l ≠ 0) (c : SymplecticIntVec g) : ∃ (c' : LevelCharacteristic g M) (e : ℤ),
    ∀ τ ∈ siegel g, ∀ c₀, thetaNull₂ M τ c₀ ≠ 0 → un l c₀ τ ((l : ℤ) • c) = zC (2 * l) e * ratio M c₀ τ c' := by
  obtain ⟨c', c₁, n, e1, e2⟩ := lv4 hM M0 l0 c
  refine ⟨c', 4 * (2 * l) ^ 2 * sg n + 2 * (2 * l) * sp n ((l : ℤ) • c₁), fun τ hτ c₀ h0 => ?_⟩
  rw [e1, (sys_and_nz_un H l0 hτ h0).1.per, un, e2, ratio]
lemma isAlgebraic_un₂ (H : SiegelNullsSystem) {M l : ℕ} (hM : 4 ∣ M) (M0 : 0 < M) (l0 : l ≠ 0) {τ : Pt g} (hτ : τ ∈ siegel g) {c₀ : LevelCharacteristic g M}
    (h0 : thetaNull₂ M τ c₀ ≠ 0) (ha : ∀ c, IsAlgebraic ℚ (ratio M c₀ τ c)) (a : SymplecticIntVec g) : IsAlgebraic ℚ (un l c₀ τ a) := by
  have S := (sys_and_nz_un H l0 hτ h0).1
  have i := integral S (by omega) (algebraicClosure ℚ ℂ).toSubring (fun m => by
    obtain ⟨c', e, he⟩ := un4 H hM M0 l0 ((2 : ℤ) • m)
    have : (2 * l : ℤ) • m = (l : ℤ) • (2 : ℤ) • m := by module
    rw [this, he τ hτ c₀ h0]
    refine mem_algebraicClosure_iff.2 (IsAlgebraic.mul (IsAlgebraic.of_pow (n := 8 * (2 * l : ℤ).natAbs ^ 2) ?_ ?_) (ha c'))
    · have : 0 < (2 * l : ℤ).natAbs := by omega
      positivity
    · rw [zpow_one S]; exact isAlgebraic_one) a
  have i' : IsIntegral (algebraicClosure ℚ ℂ) (2 ^ g * un l c₀ τ a) := i
  have := i'.isAlgebraic.restrictScalars ℚ
  have t : IsAlgebraic ℚ ((2 : ℂ) ^ g)⁻¹ := ((isAlgebraic_nat 2).pow g).inv
  simpa using t.mul this

end SiegelZilberPink.ThetaNullArithmetic
