import Ising.PaperI.Arithmetic.Ramification.Definitions

/-!
# The infinite place: from the library's norm valuation to Mathlib's places (`lem:diff`)

The library describes the place at infinity of a subfield `F ≤ Ω` (finite over `𝔽 = 𝔽₂(x)`)
through the norm valuation `V(c) = -deg N_{F/𝔽}(c)` (`artTowerC3_V`): `V` ultrametric with
value group `ℤ` and `V(x) = -[F : 𝔽]` (`combR_Kx_infty` for `K_d`, `combI2_diff_infty_aux`
for `L_d`). This file converts it to the Dedekind-domain language of `CombRDDefs.lean`.

Main statement: `combRD_norm_bridge` — under these hypotheses the place above `∞` is unique
and totally ramified, and `ord_P = V` on `F^×`. (Its hypothesis `V(x) = -[F : 𝔽]` is automatic,
`artTowerC3_V_algebraMap`, and is not used by the proof.)

Complete glue: `combRD_norm_val` (`v_P(c) = exp(-V(c))`), and the first clause of `lem:diff`
at infinity: `combRD_Kx_infty` (`K_d/𝔽₂(x)`) and `combRD_Ly_infty` (`L_d/𝔽₂(y)`).

Proof of the bridge.
* `combRD_norm_int_nonneg`: `V ≥ 0` on `B_∞` (an integral equation over `O_∞`, on which
  `V(r) = -[F:𝔽] deg r ≥ 0`, is incompatible with `V(b) < 0` by the ultrametric inequality).
* `combRD_norm_P0`: `P₀ = {b ∈ B_∞ : V(b) > 0}` is a height-one prime (it contains `1/x`).
* `combRD_norm_val_eq` (generic): a normalised `ℤ`-valued valuation that is nonnegative on a
  Dedekind domain and positive exactly on a height-one prime `P` is `-log v_P`
  (`exists_primeCompl_mul_eq_of_integer`, then normalisation with a uniformiser). Applied to
  `(B_∞, P₀, V)` (`combRD_norm_P0_val`) and to `(O_∞, ∞, -deg)` (`combRD_norm_vinf_val`).
* `combRD_norm_ramificationIdx`: `v_∞(x)^e = v_{P₀}(x)` gives `e(P₀) = [F : 𝔽]`.
* `combRD_norm_unique`: `Σ e_Q f_Q = [F : 𝔽]` (`Ideal.sum_ramification_inertia_eq_finrank`)
  leaves no room for a second place.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)

open IsDedekindDomain

/-- **Comparison of discrete valuations.** Let `P` be a height-one prime of a Dedekind domain `R`
with fraction field `L`, and let `w : L → ℤ` be additive on `L^×`, nonnegative on `R ∖ {0}`,
positive exactly on `P ∖ {0}`, and equal to `1` at some `π`. Then `v_P(c) = exp(-w(c))` for
`c ≠ 0`: both are normalised discrete valuations with the same valuation ring
(`exists_primeCompl_mul_eq_of_integer`), hence `-log v_P = k·w`, and `k = 1` by evaluating at a
uniformiser of `P`. -/
theorem combRD_norm_val_eq {R L : Type*} [CommRing R] [IsDedekindDomain R] [Field L]
    [Algebra R L] [IsFractionRing R L] (P : HeightOneSpectrum R) (w : L → ℤ)
    (hmul : ∀ a b : L, a ≠ 0 → b ≠ 0 → w (a * b) = w a + w b)
    (hpos : ∀ r : R, r ≠ 0 → 0 ≤ w (algebraMap R L r))
    (hmem : ∀ r : R, r ≠ 0 → (r ∈ P.asIdeal ↔ 0 < w (algebraMap R L r)))
    {π : L} (hπ0 : π ≠ 0) (hπ : w π = 1) (c : L) (hc : c ≠ 0) :
    P.valuation L c = WithZero.exp (-w c) := by
  have hw1 : w 1 = 0 := by
    have := hmul 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at this
    omega
  have hwinv : ∀ a : L, a ≠ 0 → w a⁻¹ = -w a := by
    intro a ha
    have := hmul a a⁻¹ ha (inv_ne_zero ha)
    rw [mul_inv_cancel₀ ha, hw1] at this
    omega
  have hwpow : ∀ a : L, a ≠ 0 → ∀ j : ℕ, w (a ^ j) = j * w a := by
    intro a ha j
    induction j with
    | zero => simp [hw1]
    | succ j ih =>
      rw [pow_succ, hmul _ _ (pow_ne_zero j ha) ha, ih]
      push_cast
      ring
  have key : ∀ a : L, a ≠ 0 → P.valuation L a ≤ 1 → 0 ≤ w a ∧ (P.valuation L a < 1 → 0 < w a) := by
    intro a ha hva
    obtain ⟨n, d, hnd⟩ := P.exists_primeCompl_mul_eq_of_integer a hva
    have hdP : (d : R) ∉ P.asIdeal := d.2
    have hd0 : (d : R) ≠ 0 := fun h ↦ hdP (h ▸ P.asIdeal.zero_mem)
    have hd0' : algebraMap R L d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R L)).mpr hd0
    have hn0 : n ≠ 0 := by
      rintro rfl
      rw [map_zero] at hnd
      exact mul_ne_zero ha hd0' hnd
    have hwd : w (algebraMap R L d) = 0 := by
      have := hpos d hd0
      have := (hmem d hd0).not.mp hdP
      omega
    have hwa : w a = w (algebraMap R L n) := by
      rw [← hnd, hmul _ _ ha hd0', hwd, add_zero]
    refine ⟨hwa ▸ hpos n hn0, fun hlt ↦ ?_⟩
    rw [hwa, ← hmem n hn0, ← P.valuation_lt_one_iff_mem (K := L) n]
    change P.valuation L (algebraMap R L n) < 1
    rw [← hnd, map_mul, P.valuation_eq_one_iff_notMem.mpr hdP, mul_one]
    exact hlt
  have sign : ∀ a : L, a ≠ 0 →
      (P.valuation L a ≤ 1 ↔ 0 ≤ w a) ∧ (P.valuation L a < 1 ↔ 0 < w a) := by
    intro a ha
    have hinv : P.valuation L a⁻¹ = (P.valuation L a)⁻¹ := map_inv₀ _ a
    constructor
    · refine ⟨fun h ↦ (key a ha h).1, fun h ↦ ?_⟩
      by_contra hc
      push Not at hc
      have h1 : P.valuation L a⁻¹ < 1 := by rw [hinv]; exact inv_lt_one_of_one_lt₀ hc
      have := (key a⁻¹ (inv_ne_zero ha) h1.le).2 h1
      rw [hwinv a ha] at this
      omega
    · refine ⟨fun h ↦ (key a ha h.le).2 h, fun h ↦ ?_⟩
      by_contra hc
      push Not at hc
      have h1 : P.valuation L a⁻¹ ≤ 1 := by rw [hinv]; exact inv_le_one_of_one_le₀ hc
      have := (key a⁻¹ (inv_ne_zero ha) h1).1
      rw [hwinv a ha] at this
      omega
  set U : L → ℤ := fun a ↦ -WithZero.log (P.valuation L a) with hU
  have hv0 : ∀ a : L, a ≠ 0 → P.valuation L a ≠ 0 := fun a ha ↦ (Valuation.ne_zero_iff _).mpr ha
  have hvU : ∀ a : L, a ≠ 0 → P.valuation L a = WithZero.exp (-U a) := by
    intro a ha
    simp only [hU, neg_neg]
    exact (WithZero.exp_log (hv0 a ha)).symm
  have hUsign : ∀ a : L, a ≠ 0 → (0 ≤ U a ↔ 0 ≤ w a) ∧ (0 < U a ↔ 0 < w a) := by
    intro a ha
    rw [← (sign a ha).1, ← (sign a ha).2, hvU a ha, ← WithZero.exp_zero, WithZero.exp_le_exp,
      WithZero.exp_lt_exp]
    omega
  have hUmul : ∀ a b : L, a ≠ 0 → b ≠ 0 → U (a * b) = U a + U b := by
    intro a b ha hb
    simp only [hU, map_mul, WithZero.log_mul (hv0 a ha) (hv0 b hb)]
    ring
  have hUinv : ∀ a : L, a ≠ 0 → U a⁻¹ = -U a := by
    intro a ha
    simp only [hU, map_inv₀, WithZero.log_inv]
  have hUpow : ∀ a : L, a ≠ 0 → ∀ j : ℕ, U (a ^ j) = j * U a := by
    intro a ha j
    simp only [hU, map_pow, WithZero.log_pow]
    ring
  have hzero : ∀ a : L, a ≠ 0 → w a = 0 → U a = 0 := by
    intro a ha hwa
    have h1 := (hUsign a ha).1
    have h2 := (hUsign a ha).2
    omega
  have hprop : ∀ a : L, a ≠ 0 → U a = U π * w a := by
    intro a ha
    obtain ⟨j, hj | hj⟩ := Int.eq_nat_or_neg (w a)
    · have hd : a * π⁻¹ ^ j ≠ 0 := mul_ne_zero ha (pow_ne_zero j (inv_ne_zero hπ0))
      have h1 : w (a * π⁻¹ ^ j) = 0 := by
        rw [hmul _ _ ha (pow_ne_zero j (inv_ne_zero hπ0)), hwpow _ (inv_ne_zero hπ0),
          hwinv _ hπ0, hπ, hj]
        ring
      have h2 := hzero _ hd h1
      rw [hUmul _ _ ha (pow_ne_zero j (inv_ne_zero hπ0)), hUpow _ (inv_ne_zero hπ0),
        hUinv _ hπ0] at h2
      rw [hj]
      linarith
    · have hd : a * π ^ j ≠ 0 := mul_ne_zero ha (pow_ne_zero j hπ0)
      have h1 : w (a * π ^ j) = 0 := by
        rw [hmul _ _ ha (pow_ne_zero j hπ0), hwpow _ hπ0, hπ, hj]
        ring
      have h2 := hzero _ hd h1
      rw [hUmul _ _ ha (pow_ne_zero j hπ0), hUpow _ hπ0] at h2
      rw [hj]
      linarith
  obtain ⟨ϖ, hϖ⟩ := P.valuation_exists_uniformizer L
  have hϖ0 : ϖ ≠ 0 := by
    intro h
    rw [h, map_zero] at hϖ
    exact WithZero.exp_ne_zero hϖ.symm
  have hUϖ : U ϖ = 1 := by
    simp only [hU, hϖ, WithZero.log_exp]
    norm_num
  have hk0 : 0 ≤ U π := (hUsign π hπ0).1.mpr (by omega)
  have hk : U π = 1 := by
    have := hprop ϖ hϖ0
    rw [hUϖ] at this
    exact Int.eq_one_of_mul_eq_one_right hk0 this.symm
  rw [hvU c hc, hprop c hc, hk, one_mul]


/-- Elements of `B_∞ = combRD_Binf F` have nonnegative norm valuation: if `V(b) < 0`, the
integral equation `b^m + Σ_{i<m} a_i b^i = 0` over `O_∞` (where `V(a_i) ≥ 0`) contradicts the
ultrametric inequality, since every lower term has value `≥ (m-1) V(b) > m V(b) = V(b^m)`. -/
theorem combRD_norm_int_nonneg (F : IntermediateField 𝔽 Ω) [FiniteDimensional 𝔽 ↥F]
    [Algebra.IsSeparable 𝔽 ↥F] (hU : artTowerC3_Ultra F) (b : ↥(combRD_Binf ↥F)) :
    0 ≤ artTowerC3_V F ((b : ↥F) : Ω) := by
  obtain ⟨p, hpm, hp⟩ := b.2
  by_contra hneg
  push Not at hneg
  set y : Ω := ((b : ↥F) : Ω) with hy_def
  have hy : y ∈ F := (b : ↥F).2
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, artTowerC3_V_zero] at hneg
    exact lt_irrefl _ hneg
  set m := p.natDegree with hm_def
  have hm : m ≠ 0 := by
    intro h0
    rw [Polynomial.eq_one_of_monic_natDegree_zero hpm h0, Polynomial.eval₂_one] at hp
    exact one_ne_zero hp
  have hcoe : ∀ c : ↥combRD_Oinf,
      ((algebraMap ↥combRD_Oinf ↥F c : ↥F) : Ω) = algebraMap 𝔽 Ω (c : 𝔽) := fun _ ↦ rfl
  have heq : y ^ m + ∑ i ∈ Finset.range m, algebraMap 𝔽 Ω (p.coeff i : 𝔽) * y ^ i = 0 := by
    have h := congrArg (fun z : ↥F ↦ (z : Ω)) hp
    rw [hpm.as_sum] at h
    simpa [Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, hcoe, hy_def] using h
  have hS := artTowerC3_eq_of_add_eq_zero heq
  have hGe : artTowerC3_Ge F (∑ i ∈ Finset.range m, algebraMap 𝔽 Ω (p.coeff i : 𝔽) * y ^ i)
      ((m - 1 : ℤ) * artTowerC3_V F y) := by
    apply artTowerC3_Ge_sum hU
    · intro i _
      exact mul_mem (IntermediateField.algebraMap_mem F _) (pow_mem hy i)
    · intro i hi
      have hi' : i < m := Finset.mem_range.mp hi
      have hc : artTowerC3_Ge F (algebraMap 𝔽 Ω (p.coeff i : 𝔽)) 0 := by
        right
        rw [artTowerC3_V_algebraMap]
        rcases (combRD_mem_Oinf (p.coeff i : 𝔽)).mp (p.coeff i).2 with h | h
        · rw [h, RatFunc.intDegree_zero]
          simp
        · exact mul_nonneg (Int.natCast_nonneg _) (by omega)
      have hpw : artTowerC3_Ge F (y ^ i) (i * artTowerC3_V F y) :=
        Or.inr (le_of_eq (artTowerC3_V_pow hy hy0 i).symm)
      refine artTowerC3_Ge_mono
        (artTowerC3_Ge_mul (IntermediateField.algebraMap_mem F _) (pow_mem hy i) hc hpw) ?_
      have : (i : ℤ) ≤ m - 1 := by omega
      nlinarith
  rw [hS] at hGe
  rcases hGe with h | h
  · exact pow_ne_zero _ hy0 h
  · rw [artTowerC3_V_pow hy hy0] at h
    nlinarith

/-- `x⁻¹ ∈ O_∞` and `deg x⁻¹ = -1`. -/
theorem combRD_norm_Xinv : (RatFunc.X : 𝔽)⁻¹ ∈ combRD_Oinf ∧
    ((RatFunc.X : 𝔽)⁻¹).intDegree = -1 := by
  have hX : (RatFunc.X : 𝔽) ≠ 0 := RatFunc.X_ne_zero
  have h := RatFunc.intDegree_mul hX (inv_ne_zero hX)
  rw [mul_inv_cancel₀ hX, RatFunc.intDegree_one, RatFunc.intDegree_X] at h
  have h' : ((RatFunc.X : 𝔽)⁻¹).intDegree = -1 := by omega
  exact ⟨(combRD_mem_Oinf _).mpr (Or.inr (by omega)), h'⟩

/-- The place `P₀ = {b ∈ B_∞ : V(b) > 0}` of `F` above `∞` (a height-one prime). -/
theorem combRD_norm_P0 (F : IntermediateField 𝔽 Ω) [FiniteDimensional 𝔽 ↥F]
    [Algebra.IsSeparable 𝔽 ↥F] (hU : artTowerC3_Ultra F) :
    ∃ P : HeightOneSpectrum ↥(combRD_Binf ↥F), ∀ b : ↥(combRD_Binf ↥F),
      b ∈ P.asIdeal ↔ artTowerC3_Ge F ((b : ↥F) : Ω) 1 := by
  let I : Ideal ↥(combRD_Binf ↥F) :=
    { carrier := {b | artTowerC3_Ge F ((b : ↥F) : Ω) 1}
      add_mem' := fun {a b} ha hb ↦ artTowerC3_Ge_add hU (a : ↥F).2 (b : ↥F).2 ha hb
      zero_mem' := Or.inl rfl
      smul_mem' := fun c {b} hb ↦ by
        have h := artTowerC3_Ge_mul (c : ↥F).2 (b : ↥F).2
          (Or.inr (combRD_norm_int_nonneg F hU c)) hb
        rw [zero_add] at h
        exact h }
  have hmemI : ∀ b, b ∈ I ↔ artTowerC3_Ge F ((b : ↥F) : Ω) 1 := fun _ ↦ Iff.rfl
  have hI1 : (1 : ↥(combRD_Binf ↥F)) ∉ I := by
    rw [hmemI]
    rintro (h | h)
    · exact one_ne_zero h
    · have h1 : (((1 : ↥(combRD_Binf ↥F)) : ↥F) : Ω) = 1 := rfl
      rw [h1, artTowerC3_V_one] at h
      omega
  have hprime : I.IsPrime := by
    refine ⟨(Ideal.ne_top_iff_one I).mpr hI1, fun {a b} hab ↦ ?_⟩
    by_contra hc
    push Not at hc
    obtain ⟨ha, hb⟩ := hc
    rw [hmemI] at ha hb hab
    have ha0 : ((a : ↥F) : Ω) ≠ 0 := fun h ↦ ha (Or.inl h)
    have hb0 : ((b : ↥F) : Ω) ≠ 0 := fun h ↦ hb (Or.inl h)
    have haV : artTowerC3_V F ((a : ↥F) : Ω) < 1 := by
      by_contra h
      exact ha (Or.inr (by omega))
    have hbV : artTowerC3_V F ((b : ↥F) : Ω) < 1 := by
      by_contra h
      exact hb (Or.inr (by omega))
    have ha' := combRD_norm_int_nonneg F hU a
    have hb' := combRD_norm_int_nonneg F hU b
    have hab' : (((a * b : ↥(combRD_Binf ↥F)) : ↥F) : Ω) = ((a : ↥F) : Ω) * ((b : ↥F) : Ω) :=
      rfl
    rw [hab'] at hab
    rcases hab with h | h
    · exact mul_ne_zero ha0 hb0 h
    · rw [artTowerC3_V_mul (a : ↥F).2 (b : ↥F).2 ha0 hb0] at h
      omega
  have hbot : I ≠ ⊥ := by
    obtain ⟨hmem, hdeg⟩ := combRD_norm_Xinv
    set t : ↥(combRD_Binf ↥F) := algebraMap ↥combRD_Oinf _ ⟨_, hmem⟩ with ht
    have ht' : ((t : ↥F) : Ω) = algebraMap 𝔽 Ω (RatFunc.X : 𝔽)⁻¹ := rfl
    have hn : 0 < Module.finrank 𝔽 ↥F := Module.finrank_pos
    have htV : artTowerC3_V F ((t : ↥F) : Ω) = Module.finrank 𝔽 ↥F := by
      rw [ht', artTowerC3_V_algebraMap, hdeg]
      ring
    intro hI
    have htI : t ∈ I := (hmemI t).mpr (Or.inr (by rw [htV]; omega))
    rw [hI, Ideal.mem_bot] at htI
    have : ((t : ↥F) : Ω) = 0 := by rw [htI]; rfl
    rw [this, artTowerC3_V_zero] at htV
    omega
  exact ⟨⟨I, hprime, hbot⟩, hmemI⟩

/-- The infinite place of `𝔽₂(x)` as a height-one prime of `O_∞`. -/
def combRD_norm_vinf : HeightOneSpectrum ↥combRD_Oinf :=
  ⟨IsLocalRing.maximalIdeal ↥combRD_Oinf, inferInstance,
    IsDiscreteValuationRing.not_a_field ↥combRD_Oinf⟩

/-- Every place of `F` above `∞` lies over the maximal ideal of `O_∞`. -/
theorem combRD_norm_liesOver (F : IntermediateField 𝔽 Ω) [FiniteDimensional 𝔽 ↥F]
    [Algebra.IsSeparable 𝔽 ↥F] (Q : HeightOneSpectrum ↥(combRD_Binf ↥F)) :
    Q.asIdeal.LiesOver combRD_norm_vinf.asIdeal := by
  have hne : Q.asIdeal.under ↥combRD_Oinf ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot Q.ne_bot
  have hmax : (Q.asIdeal.under ↥combRD_Oinf).IsMaximal :=
    Ideal.IsPrime.isMaximal inferInstance hne
  exact ⟨(IsLocalRing.eq_maximalIdeal hmax).symm⟩

/-- The valuation of `O_∞` at its maximal ideal is `exp(deg r)`. -/
theorem combRD_norm_vinf_val (r : 𝔽) (hr : r ≠ 0) :
    combRD_norm_vinf.valuation 𝔽 r = WithZero.exp r.intDegree := by
  obtain ⟨hXm, hXd⟩ := combRD_norm_Xinv
  have hX0 : (RatFunc.X : 𝔽)⁻¹ ≠ 0 := inv_ne_zero RatFunc.X_ne_zero
  have h := combRD_norm_val_eq combRD_norm_vinf (fun r : 𝔽 ↦ -r.intDegree) ?_ ?_ ?_ hX0
    (by simp [hXd]) r hr
  · rw [h, neg_neg]
  · intro a b ha hb
    simp only [RatFunc.intDegree_mul ha hb]
    ring
  · intro s _
    rcases (combRD_mem_Oinf (s : 𝔽)).mp s.2 with h | h
    · simp [show ((algebraMap ↥combRD_Oinf 𝔽 s) : 𝔽) = (s : 𝔽) from rfl, h]
    · simp only [show ((algebraMap ↥combRD_Oinf 𝔽 s) : 𝔽) = (s : 𝔽) from rfl]
      omega
  · intro s hs
    have hs' : (s : 𝔽) ≠ 0 := fun h ↦ hs (Subtype.ext h)
    have hdeg := (combRD_mem_Oinf (s : 𝔽)).mp s.2
    simp only [show ((algebraMap ↥combRD_Oinf 𝔽 s) : 𝔽) = (s : 𝔽) from rfl]
    change s ∈ IsLocalRing.maximalIdeal ↥combRD_Oinf ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro hnu
      by_contra hle
      apply hnu
      have hd : (s : 𝔽).intDegree = 0 := by
        rcases hdeg with h | h
        · exact absurd h hs'
        · omega
      have hinv : (s : 𝔽)⁻¹ ∈ combRD_Oinf := by
        refine (combRD_mem_Oinf _).mpr (Or.inr ?_)
        have := RatFunc.intDegree_mul hs' (inv_ne_zero hs')
        rw [mul_inv_cancel₀ hs', RatFunc.intDegree_one] at this
        omega
      exact IsUnit.of_mul_eq_one (⟨_, hinv⟩ : ↥combRD_Oinf) (Subtype.ext (mul_inv_cancel₀ hs'))
    · intro hpos hu
      obtain ⟨u, hu⟩ := hu
      have h1 : (s : 𝔽) * ((u⁻¹ : (↥combRD_Oinf)ˣ) : ↥combRD_Oinf) = 1 := by
        rw [← hu]
        exact congrArg Subtype.val u.mul_inv
      have hu0 : (((u⁻¹ : (↥combRD_Oinf)ˣ) : ↥combRD_Oinf) : 𝔽) ≠ 0 := by
        intro h
        rw [h, mul_zero] at h1
        exact zero_ne_one h1
      have h2 := RatFunc.intDegree_mul hs' hu0
      rw [h1, RatFunc.intDegree_one] at h2
      rcases (combRD_mem_Oinf _).mp (((u⁻¹ : (↥combRD_Oinf)ˣ) : ↥combRD_Oinf)).2 with h | h
      · exact hu0 h
      · omega

section Bridge

variable (F : IntermediateField 𝔽 Ω) [FiniteDimensional 𝔽 ↥F] [Algebra.IsSeparable 𝔽 ↥F]

/-- The normalised valuation of `P₀ = {V > 0}` is the norm valuation: `v_{P₀}(c) = exp(-V(c))`
for `c ≠ 0` (`combRD_norm_val_eq` with `w = V`, which takes the value `1`). -/
theorem combRD_norm_P0_val (hU : artTowerC3_Ultra F)
    (hval : ∀ k : ℤ, ∃ c ∈ F, c ≠ 0 ∧ artTowerC3_V F c = k)
    (P₀ : HeightOneSpectrum ↥(combRD_Binf ↥F))
    (hP₀ : ∀ b : ↥(combRD_Binf ↥F), b ∈ P₀.asIdeal ↔ artTowerC3_Ge F ((b : ↥F) : Ω) 1)
    (c : ↥F) (hc : c ≠ 0) :
    P₀.valuation ↥F c = WithZero.exp (-artTowerC3_V F c) := by
  have hcoe0 : ∀ c : ↥F, c ≠ 0 → (c : Ω) ≠ 0 := fun c hc h ↦ hc (Subtype.ext h)
  obtain ⟨π, hπF, hπ0, hπ⟩ := hval 1
  refine combRD_norm_val_eq P₀ (fun c : ↥F ↦ artTowerC3_V F c) ?_ ?_ ?_
    (π := ⟨π, hπF⟩) (fun h ↦ hπ0 (congrArg Subtype.val h)) hπ c hc
  · intro a b ha hb
    exact artTowerC3_V_mul a.2 b.2 (hcoe0 a ha) (hcoe0 b hb)
  · intro r _
    exact combRD_norm_int_nonneg F hU r
  · intro r hr
    have hr0 : ((r : ↥F) : Ω) ≠ 0 := fun h ↦ hr (Subtype.ext (Subtype.ext h))
    rw [hP₀ r]
    change (_ ∨ _) ↔ _
    constructor
    · rintro (h | h)
      · exact absurd h hr0
      · change 0 < artTowerC3_V F ((r : ↥F) : Ω)
        omega
    · intro h
      exact Or.inr (by change 0 < artTowerC3_V F ((r : ↥F) : Ω) at h; omega)

omit [FiniteDimensional 𝔽 ↥F] [Algebra.IsSeparable 𝔽 ↥F] in
/-- `F` is a torsion-free `O_∞`-module. -/
theorem combRD_norm_torsionFree : Module.IsTorsionFree ↥combRD_Oinf ↥F :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr (by
    rw [IsScalarTower.algebraMap_eq ↥combRD_Oinf 𝔽 ↥F]
    exact (algebraMap 𝔽 ↥F).injective.comp (IsFractionRing.injective ↥combRD_Oinf 𝔽))

set_option synthInstance.maxHeartbeats 100000 in
/-- If `v_{P₀} = exp(-V)` on `F^×`, then `e(P₀ | ∞) = [F : 𝔽₂(x)]`: compare the valuations of
`x` (`HeightOneSpectrum.valuation_liesOver`, `v_∞(x) = exp(1)`, `V(x) = -[F : 𝔽₂(x)]`). -/
theorem combRD_norm_ramificationIdx (P₀ : HeightOneSpectrum ↥(combRD_Binf ↥F))
    (hval₀ : ∀ c : ↥F, c ≠ 0 → P₀.valuation ↥F c = WithZero.exp (-artTowerC3_V F c)) :
    P₀.asIdeal.ramificationIdx ↥combRD_Oinf = Module.finrank 𝔽 ↥F := by
  have := combRD_norm_torsionFree F
  have : Module.IsTorsionFree ↥combRD_Oinf ↥(combRD_Binf ↥F) := Subalgebra.instIsTorsionFree _
  have : IsScalarTower ↥combRD_Oinf ↥(combRD_Binf ↥F) ↥F := Subalgebra.isScalarTower_mid _
  have := combRD_norm_liesOver F P₀
  have h := HeightOneSpectrum.valuation_liesOver (K := 𝔽) ↥F combRD_norm_vinf P₀ RatFunc.X
  have hX : algebraMap 𝔽 ↥F RatFunc.X ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap 𝔽 ↥F).injective).mpr RatFunc.X_ne_zero
  rw [combRD_norm_vinf_val _ RatFunc.X_ne_zero, hval₀ _ hX, RatFunc.intDegree_X,
    ← WithZero.exp_nsmul, WithZero.exp_inj] at h
  have hV : artTowerC3_V F ((algebraMap 𝔽 ↥F RatFunc.X : ↥F) : Ω) =
      -(Module.finrank 𝔽 ↥F : ℤ) := by
    rw [show ((algebraMap 𝔽 ↥F RatFunc.X : ↥F) : Ω) = algebraMap 𝔽 Ω RatFunc.X from rfl,
      artTowerC3_V_algebraMap, RatFunc.intDegree_X]
    ring
  rw [hV, neg_neg, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 400000 in
/-- A place of `F` above `∞` with `e = [F : 𝔽₂(x)]` is the only one: the fundamental identity
`Σ e_Q f_Q = [F : 𝔽₂(x)]` (`Ideal.sum_ramification_inertia_eq_finrank`, with
`rank_{O_∞} B_∞ = [F : 𝔽₂(x)]`) leaves no room for a second place (`e, f ≥ 1`). -/
theorem combRD_norm_unique (P₀ : HeightOneSpectrum ↥(combRD_Binf ↥F))
    (he : P₀.asIdeal.ramificationIdx ↥combRD_Oinf = Module.finrank 𝔽 ↥F)
    (Q : HeightOneSpectrum ↥(combRD_Binf ↥F)) : Q = P₀ := by
  classical
  by_contra hne
  have := combRD_norm_torsionFree F
  have : Module.IsTorsionFree ↥combRD_Oinf ↥(combRD_Binf ↥F) := Subalgebra.instIsTorsionFree _
  have : IsScalarTower ↥combRD_Oinf ↥(combRD_Binf ↥F) ↥F := Subalgebra.isScalarTower_mid _
  have : Module.Flat ↥combRD_Oinf ↥(combRD_Binf ↥F) := inferInstance
  have hinj : Function.Injective (algebraMap ↥combRD_Oinf ↥(combRD_Binf ↥F)) := by
    intro a b h
    have h' := congrArg (fun z : ↥(combRD_Binf ↥F) ↦ ((z : ↥F) : Ω)) h
    exact (IsFractionRing.injective ↥combRD_Oinf 𝔽) ((algebraMap 𝔽 Ω).injective h')
  have : FaithfulSMul ↥combRD_Oinf ↥(combRD_Binf ↥F) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : combRD_norm_vinf.asIdeal.IsMaximal := IsLocalRing.maximalIdeal.isMaximal _
  let : Fintype (combRD_norm_vinf.asIdeal.primesOver ↥(combRD_Binf ↥F)) :=
    (IsDedekindDomain.primesOver_finite combRD_norm_vinf.asIdeal ↥(combRD_Binf ↥F)).fintype
  have h0 := combRD_norm_liesOver F P₀
  have h1 := combRD_norm_liesOver F Q
  have hsum := Ideal.sum_ramification_inertia_eq_finrank combRD_norm_vinf.asIdeal
    ↥(combRD_Binf ↥F)
  rw [IsIntegralClosure.rank ↥combRD_Oinf 𝔽 ↥F ↥(combRD_Binf ↥F)] at hsum
  let q₀ : combRD_norm_vinf.asIdeal.primesOver ↥(combRD_Binf ↥F) :=
    ⟨P₀.asIdeal, P₀.isPrime, h0⟩
  let q₁ : combRD_norm_vinf.asIdeal.primesOver ↥(combRD_Binf ↥F) :=
    ⟨Q.asIdeal, Q.isPrime, h1⟩
  have hq : q₀ ≠ q₁ := fun h ↦ hne (HeightOneSpectrum.ext (congrArg Subtype.val h).symm)
  have h2 := Finset.sum_le_sum_of_subset (f := fun q :
      combRD_norm_vinf.asIdeal.primesOver ↥(combRD_Binf ↥F) ↦
        q.val.ramificationIdx ↥combRD_Oinf * q.val.inertiaDeg ↥combRD_Oinf)
      (Finset.subset_univ {q₀, q₁})
  rw [Finset.sum_pair hq] at h2
  have hle := h2.trans_eq hsum
  have hf₀ : 0 < P₀.asIdeal.inertiaDeg ↥combRD_Oinf := Ideal.inertiaDeg_pos _ _
  have hf₁ : 0 < Q.asIdeal.inertiaDeg ↥combRD_Oinf := Ideal.inertiaDeg_pos _ _
  have he₁ : 0 < Q.asIdeal.ramificationIdx ↥combRD_Oinf :=
    Ideal.ramificationIdx_pos_of_isDedekindDomain' Q.asIdeal combRD_norm_vinf.ne_bot
  change P₀.asIdeal.ramificationIdx ↥combRD_Oinf * P₀.asIdeal.inertiaDeg ↥combRD_Oinf +
    Q.asIdeal.ramificationIdx ↥combRD_Oinf * Q.asIdeal.inertiaDeg ↥combRD_Oinf ≤ _ at hle
  rw [he] at hle
  nlinarith

end Bridge

/-- **Bridge** from the library's norm valuation at infinity to Mathlib's places. -/
theorem combRD_norm_bridge (F : IntermediateField 𝔽 Ω) [FiniteDimensional 𝔽 ↥F]
    [Algebra.IsSeparable 𝔽 ↥F] (hU : artTowerC3_Ultra F)
    (hval : ∀ k : ℤ, ∃ c ∈ F, c ≠ 0 ∧ artTowerC3_V F c = k)
    (_hx : artTowerC3_V F (algebraMap 𝔽 Ω RatFunc.X) = -(Module.finrank 𝔽 ↥F : ℤ)) :
    combRD_InftyUniqTotal ↥F ∧ ∀ (P : HeightOneSpectrum ↥(combRD_Binf ↥F)) (c : ↥F), c ≠ 0 →
      combRD_ord ↥F P c = artTowerC3_V F c := by
  obtain ⟨P₀, hP₀⟩ := combRD_norm_P0 F hU
  have hval₀ := combRD_norm_P0_val F hU hval P₀ hP₀
  have he := combRD_norm_ramificationIdx F P₀ hval₀
  have huniq := combRD_norm_unique F P₀ he
  refine ⟨⟨P₀, huniq, he⟩, fun P c hc ↦ ?_⟩
  rw [huniq P]
  unfold combRD_ord
  rw [hval₀ c hc, WithZero.log_exp, neg_neg]

/-- Multiplicative form of the bridge: `v_P(c) = exp(-V(c))` for `c ≠ 0`. -/
theorem combRD_norm_val (F : IntermediateField 𝔽 Ω) [FiniteDimensional 𝔽 ↥F]
    [Algebra.IsSeparable 𝔽 ↥F] (hU : artTowerC3_Ultra F)
    (hval : ∀ k : ℤ, ∃ c ∈ F, c ≠ 0 ∧ artTowerC3_V F c = k)
    (hx : artTowerC3_V F (algebraMap 𝔽 Ω RatFunc.X) = -(Module.finrank 𝔽 ↥F : ℤ))
    (P : HeightOneSpectrum ↥(combRD_Binf ↥F)) (c : ↥F) (hc : c ≠ 0) :
    P.valuation ↥F c = WithZero.exp (-artTowerC3_V F c) := by
  have h := (combRD_norm_bridge F hU hval hx).2 P c hc
  unfold combRD_ord at h
  rw [← h, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hc)]

/-- **`lem:diff`, infinite place of `K_d/𝔽₂(x)`** (l.1911, l.3095-3098): the infinite
place is uniquely and totally ramified (`e_∞ = d`, `f_∞ = 1`). -/
theorem combRD_Kx_infty (n : ℕ) : combRD_InftyUniqTotal ↥(thetaTowerField combI2_q0 n) := by
  obtain ⟨hU, hval, -, hx⟩ := combR_Kx_infty n
  refine (combRD_norm_bridge _ hU hval ?_).1
  rw [hx, combR_Kx_finrank]
  push_cast
  ring

/-- **`lem:diff`, infinite place of `L_d/𝔽₂(y)`** (l.1911, l.1921-1926): the infinite
place is uniquely and totally ramified (`I_∞ = C_d`, `e_∞ = d`, `f_∞ = 1`). -/
theorem combRD_Ly_infty (n : ℕ) : combRD_InftyUniqTotal ↥(artTower_Ly n) := by
  obtain ⟨hU, hval, -, hx⟩ := combI2_diff_infty_aux n
  refine (combRD_norm_bridge _ hU hval ?_).1
  rw [hx, (artIndep_S_basis n).1]
  push_cast
  ring

end

end Ising3D
