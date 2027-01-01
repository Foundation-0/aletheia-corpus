import Ising.Shared.Anisotropic.NormalForms.NormalSq

/-!
# Vacuum transitions of a resonant normal form

Let `W` be a matrix on the states of `Ω` without constant term whose coefficients respect the
boundary multigrading, only have resonant entries (`k(S') ≡ k(S) mod r`) and have connected edge
support (`combAN_GRC`). Then a transition of `W` from the empty state to a non-empty state has
degree at least `2r - 1` (`combAN_two_mul_le_degree_add_one`): it flips at least `2r` sites,
which a connected bond set joins only with at least `2r - 1` bonds. Consequently, for
`E = exp W` (truncated): `E` has only resonant entries, its constant term is the identity, its
transitions from the empty state to a non-empty resonant state vanish below degree `2r - 1`, and
in degree `2r - 1` they are those of `W` (`combAN_expTrunc_*`).

`combAN_row_residue` is the coefficient argument of Lemma `aniso:ends`: if `N` is block-diagonal
for the classes `k mod r`, `N = diag(q^{k}) + O(c)`, the transitions of `N` from the empty state
vanish below degree `2r - 1`, and `N v ≡ λ v` on the multilinear coefficients of degree
`≤ 2r - 1` (`λ = 1 + O(c)`, `v_∅ = 1 + O(c)`), then the components of `v` at the non-empty
resonant states vanish below degree `2r - 1`, and for `|X| = 2r`, `|B| = 2r - 1`:
`(1 - q^r) [c^B] v_X = [c^B] N(X, ∅)`.
-/

open Finset
open scoped Matrix

namespace Ising3D

variable {Ω : Finset Site}

/-! ### Resonance -/

/-- Two states are resonant: `k(S) ≡ k(T) mod r`, `k = |·|/2`. -/
def combAN_Res (r : ℕ) (S T : combA_State Ω) : Prop :=
  (r : ℤ) ∣ (((S : Finset Site).card / 2 : ℕ) : ℤ) - (((T : Finset Site).card / 2 : ℕ) : ℤ)

/-- Resonance is reflexive. -/
theorem combAN_res_refl (r : ℕ) (S : combA_State Ω) : combAN_Res r S S := by
  simp [combAN_Res]

/-- Resonance is symmetric. -/
theorem combAN_res_symm {r : ℕ} {S T : combA_State Ω} (h : combAN_Res r S T) :
    combAN_Res r T S := by
  have := dvd_neg.mpr h
  rwa [neg_sub] at this

/-- Resonance is transitive. -/
theorem combAN_res_trans {r : ℕ} {S T U : combA_State Ω} (h₁ : combAN_Res r S T)
    (h₂ : combAN_Res r T U) : combAN_Res r S U := by
  have := dvd_add h₁ h₂
  rwa [sub_add_sub_cancel] at this

/-- A state different from the empty state is a non-empty set. -/
theorem combAN_ne_empty_of_ne_vac {S : combA_State Ω} (h : S ≠ combA_vac Ω) :
    (S : Finset Site) ≠ ∅ := fun h' ↦ h (Subtype.ext h')

/-- A non-empty state resonant with the empty state has at least `2r` sites. -/
theorem combAN_two_mul_le_card {r : ℕ} {S : combA_State Ω} (hS : S ≠ combA_vac Ω)
    (hr : combAN_Res r S (combA_vac Ω)) : 2 * r ≤ (S : Finset Site).card := by
  have hne := combAN_ne_empty_of_ne_vac hS
  obtain ⟨t, ht⟩ := (mem_evenStates.mp S.2).2
  have hpos : (S : Finset Site).card ≠ 0 := fun h ↦ hne (Finset.card_eq_zero.mp h)
  simp only [combAN_Res, combA_vac, Finset.card_empty, Nat.zero_div, Nat.cast_zero,
    sub_zero] at hr
  have hr' : r ∣ (S : Finset Site).card / 2 := Int.natCast_dvd_natCast.mp hr
  have := Nat.le_of_dvd (by omega) hr'
  omega

/-- `1 - q^{k(S)} ≠ 0` for a non-empty state `S`. -/
theorem combAN_one_sub_ne_zero {S : combA_State Ω} (hS : S ≠ combA_vac Ω) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ ((S : Finset Site).card / 2)) ≠ 0 :=
  one_sub_X_pow_half_card_ne_zero S.2 (combAN_ne_empty_of_ne_vac hS)

/-! ### Graded, resonant, connected matrices -/

/-- The properties of the exponent of a normal form used for the vacuum transitions: no constant
term, boundary multigrading, resonant entries only, connected edge support. -/
structure combAN_GRC (r : ℕ) (W : combA_Mat Ω) : Prop where
  /-- No constant term. -/
  noConst : ∀ S' S, MvPowerSeries.constantCoeff (W S' S) = 0
  /-- Boundary multigrading. -/
  grading : ∀ S' S (ν : Bond →₀ ℕ), MvPowerSeries.coeff ν (W S' S) ≠ 0 →
    (S' : Finset Site) = symmDiff (S : Finset Site) (combA_bdry ν)
  /-- Only resonant entries. -/
  resonant : ∀ S' S (ν : Bond →₀ ℕ), MvPowerSeries.coeff ν (W S' S) ≠ 0 → combAN_Res r S' S
  /-- Connected edge support. -/
  connected : ∀ S' S (ν : Bond →₀ ℕ), MvPowerSeries.coeff ν (W S' S) ≠ 0 →
    bondConnects ν.support (sitesOf ν.support)

/-- The exponent of a resonant normal form is graded, resonant and connected. -/
theorem combAN_grc_of_isResonantNormal {ζ : ℂ} {r : ℕ} {W : combA_Mat Ω}
    (h : combA_IsResonantNormal ζ r W) : combAN_GRC r W :=
  ⟨h.noConst, h.grading, h.resonant, h.connected⟩

/-- The transpose of a graded, resonant, connected matrix is graded, resonant and connected. -/
theorem combAN_grc_transpose {r : ℕ} {W : combA_Mat Ω} (h : combAN_GRC r W) :
    combAN_GRC r Wᵀ := by
  refine ⟨fun S' S ↦ h.noConst S S', fun S' S ν hν ↦ ?_, fun S' S ν hν ↦
    combAN_res_symm (h.resonant S S' ν hν), fun S' S ν hν ↦ h.connected S S' ν hν⟩
  rw [h.grading S S' ν hν, symmDiff_symmDiff_cancel_right]

/-- A non-resonant entry of a resonant matrix vanishes. -/
theorem combAN_grc_eq_zero {r : ℕ} {W : combA_Mat Ω} (h : combAN_GRC r W) {S' S : combA_State Ω}
    (hn : ¬ combAN_Res r S' S) : W S' S = 0 := by
  ext ν
  rw [map_zero]
  by_contra hν
  exact hn (h.resonant S' S ν hν)

/-- The number of bonds of the support of `ν` is at most the degree of `ν`. -/
theorem combAN_card_support_le_degree (ν : Bond →₀ ℕ) : ν.support.card ≤ ν.degree := by
  rw [Finsupp.degree_apply, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun i hi ↦ Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)

/-- The boundary of `ν` lies among the sites of the support of `ν`. -/
theorem combAN_bdry_subset_sitesOf (ν : Bond →₀ ℕ) : combA_bdry ν ⊆ sitesOf ν.support := by
  intro x hx
  have h1 := oddSites_subset_sitesOf _ hx
  simp only [sitesOf, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at h1 ⊢
  rcases h1 with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
  · exact Or.inl ⟨b, hb.1, rfl⟩
  · exact Or.inr ⟨b, hb.1, rfl⟩

/-- A coefficient with connected support and boundary `D` has degree at least `|D| - 1`. -/
theorem combAN_card_bdry_le {ν : Bond →₀ ℕ} (hc : bondConnects ν.support (sitesOf ν.support)) :
    (combA_bdry ν).card ≤ ν.degree + 1 :=
  (Finset.card_le_card (combAN_bdry_subset_sitesOf ν)).trans
    ((card_le_of_bondConnects hc).trans (Nat.add_le_add_right (combAN_card_support_le_degree ν) 1))

/-- A transition of `W` from the empty state to a non-empty state has degree at least
`2r - 1`. -/
theorem combAN_two_mul_le_degree_add_one {r : ℕ} {W : combA_Mat Ω} (h : combAN_GRC r W)
    {T : combA_State Ω} (hT : T ≠ combA_vac Ω) {μ : Bond →₀ ℕ}
    (hμ : MvPowerSeries.coeff μ (W T (combA_vac Ω)) ≠ 0) : 2 * r ≤ μ.degree + 1 := by
  have hg := h.grading _ _ μ hμ
  have hres := h.resonant _ _ μ hμ
  have hc := combAN_card_bdry_le (h.connected _ _ μ hμ)
  have h2 := combAN_two_mul_le_card hT hres
  have hvac : ((combA_vac Ω : combA_State Ω) : Finset Site) = ∅ := rfl
  have hsd : symmDiff (∅ : Finset Site) (combA_bdry μ) = combA_bdry μ := by simp
  rw [hvac, hsd] at hg
  rw [hg] at h2
  omega

/-! ### Powers -/

/-- Non-resonant entries of the powers of a resonant matrix vanish. -/
theorem combAN_pow_eq_zero {r : ℕ} {W : combA_Mat Ω} (h : combAN_GRC r W) (k : ℕ)
    {T T' : combA_State Ω} (hn : ¬ combAN_Res r T T') : (W ^ k) T T' = 0 := by
  induction k generalizing T' with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    have hne : T ≠ T' := fun he ↦ hn (he ▸ combAN_res_refl r T)
    simp [hne]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun T'' _ ↦ ?_
    by_cases hr : combAN_Res r T'' T'
    · rw [ih fun h' ↦ hn (combAN_res_trans h' hr), zero_mul]
    · rw [combAN_grc_eq_zero h hr, mul_zero]

/-- The coefficients of degree `< k` of the `k`-th power of a matrix without constant term
vanish. -/
theorem combAN_coeff_pow_eq_zero_of_degree_lt {W : combA_Mat Ω}
    (h0 : ∀ S' S, MvPowerSeries.constantCoeff (W S' S) = 0) (k : ℕ) (T T' : combA_State Ω)
    {μ : Bond →₀ ℕ} (hμ : μ.degree < k) : MvPowerSeries.coeff μ ((W ^ k) T T') = 0 := by
  classical
  induction k generalizing μ T' with
  | zero => omega
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, map_sum]
    refine Finset.sum_eq_zero fun T'' _ ↦ ?_
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases h2 : p.2 = 0
    · rw [h2, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h0, mul_zero]
    · have hd : p.1.degree + p.2.degree = μ.degree := by rw [← map_add, hp]
      have h3 : p.2.degree ≠ 0 := fun h' ↦ h2 ((Finsupp.degree_eq_zero_iff _).mp h')
      rw [ih T'' (by omega), zero_mul]

/-- Transitions of `W^k` from the empty state to a non-empty resonant state vanish in degrees
`μ` with `|μ| + 2 < 2r + k` (and for `k = 0`). -/
theorem combAN_coeff_pow_vac {r : ℕ} {W : combA_Mat Ω} (h : combAN_GRC r W) (k : ℕ)
    {T : combA_State Ω} (hT : T ≠ combA_vac Ω) {μ : Bond →₀ ℕ}
    (hμ : k = 0 ∨ μ.degree + 2 < 2 * r + k) :
    MvPowerSeries.coeff μ ((W ^ k) T (combA_vac Ω)) = 0 := by
  classical
  induction k generalizing μ with
  | zero =>
    rw [pow_zero, Matrix.one_apply_ne hT, map_zero]
  | succ k ih =>
    have hμ' : μ.degree + 2 < 2 * r + (k + 1) := by omega
    rw [pow_succ, Matrix.mul_apply, map_sum]
    refine Finset.sum_eq_zero fun T' _ ↦ ?_
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hd : p.1.degree + p.2.degree = μ.degree := by rw [← map_add, hp]
    by_cases hc : MvPowerSeries.coeff p.2 (W T' (combA_vac Ω)) = 0
    · rw [hc, mul_zero]
    · have h2 : p.2 ≠ 0 := by
        rintro h2
        rw [h2, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h.noConst] at hc
        exact hc rfl
      have h3 : p.2.degree ≠ 0 := fun h' ↦ h2 ((Finsupp.degree_eq_zero_iff _).mp h')
      by_cases hT' : T' = combA_vac Ω
      · subst hT'
        rw [ih (Or.inr (by omega)), zero_mul]
      · have h4 := combAN_two_mul_le_degree_add_one h hT' hc
        rw [combAN_coeff_pow_eq_zero_of_degree_lt h.noConst k T T' (by omega), zero_mul]

/-! ### The truncated exponential -/

/-- The entries of the truncated exponential. -/
theorem combAN_expTrunc_apply (W : combA_Mat Ω) (d : ℕ) (T T' : combA_State Ω) :
    combA_expTrunc W d T T' = ∑ k ∈ Finset.range (d + 1),
      MvPowerSeries.C ((k.factorial : RatFunc ℚ)⁻¹) * (W ^ k) T T' := by
  simp only [combA_expTrunc, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- The truncated exponential of a resonant matrix has only resonant entries. -/
theorem combAN_expTrunc_eq_zero {r : ℕ} {W : combA_Mat Ω} (h : combAN_GRC r W) (d : ℕ)
    {T T' : combA_State Ω} (hn : ¬ combAN_Res r T T') : combA_expTrunc W d T T' = 0 := by
  rw [combAN_expTrunc_apply]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [combAN_pow_eq_zero h k hn, mul_zero]

/-- The constant term of the truncated exponential of a matrix without constant term is the
identity. -/
theorem combAN_constantCoeff_expTrunc {W : combA_Mat Ω}
    (h0 : ∀ S' S, MvPowerSeries.constantCoeff (W S' S) = 0) (d : ℕ) (T T' : combA_State Ω) :
    MvPowerSeries.constantCoeff (combA_expTrunc W d T T') = if T = T' then 1 else 0 := by
  rw [combAN_expTrunc_apply, map_sum, Finset.sum_eq_single 0]
  · simp [Matrix.one_apply]
  · intro k _ hk
    have h1 : MvPowerSeries.constantCoeff ((W ^ k) T T') = 0 := by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact combAN_coeff_pow_eq_zero_of_degree_lt h0 k T T' (by rw [map_zero]; omega)
    rw [map_mul, h1, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos d)) h

/-- Transitions of `exp W` from the empty state to a non-empty state vanish below degree
`2r - 1`. -/
theorem combAN_coeff_expTrunc_vac_lt {r : ℕ} {W : combA_Mat Ω} (h : combAN_GRC r W) (d : ℕ)
    {T : combA_State Ω} (hT : T ≠ combA_vac Ω) {μ : Bond →₀ ℕ} (hμ : μ.degree < 2 * r - 1) :
    MvPowerSeries.coeff μ (combA_expTrunc W d T (combA_vac Ω)) = 0 := by
  rw [combAN_expTrunc_apply, map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [MvPowerSeries.coeff_C_mul, combAN_coeff_pow_vac h k hT (by omega), mul_zero]

/-- In degree `2r - 1`, the transitions of `exp W` from the empty state to a non-empty state are
those of `W`. -/
theorem combAN_coeff_expTrunc_vac_eq {r : ℕ} {W : combA_Mat Ω} (h : combAN_GRC r W) {d : ℕ}
    (hd : 1 ≤ d) {T : combA_State Ω} (hT : T ≠ combA_vac Ω) {μ : Bond →₀ ℕ}
    (hμ : μ.degree + 1 = 2 * r) :
    MvPowerSeries.coeff μ (combA_expTrunc W d T (combA_vac Ω)) =
      MvPowerSeries.coeff μ (W T (combA_vac Ω)) := by
  rw [combAN_expTrunc_apply, map_sum, Finset.sum_eq_single 1]
  · simp
  · intro k _ hk
    rw [MvPowerSeries.coeff_C_mul, combAN_coeff_pow_vac h k hT (by omega), mul_zero]
  · intro h1
    exact absurd (Finset.mem_range.mpr (by omega)) h1

/-- The truncated exponential commutes with transposition. -/
theorem combAN_expTrunc_transpose (W : combA_Mat Ω) (d : ℕ) :
    combA_expTrunc Wᵀ d = (combA_expTrunc W d)ᵀ := by
  simp only [combA_expTrunc, Matrix.transpose_sum, Matrix.transpose_smul, Matrix.transpose_pow]

/-! ### The row argument -/

/-- The multilinear coefficients of `N v`. -/
theorem combAN_coeff_mulVec (N : combA_Mat Ω) (v : combA_State Ω → BondSeries)
    (T : combA_State Ω) (B : Finset Bond) :
    MvPowerSeries.coeff (bondExp B) ((N *ᵥ v) T) = ∑ T' : combA_State Ω, ∑ B' ∈ B.powerset,
      MvPowerSeries.coeff (bondExp B') (N T T') *
        MvPowerSeries.coeff (bondExp (B \ B')) (v T') := by
  simp only [Matrix.mulVec, dotProduct, map_sum, combAN_coeff_bondExp_mul]

/-- The coefficient at `c^∅` is the constant coefficient. -/
theorem combAN_coeff_bondExp_empty (f : BondSeries) :
    MvPowerSeries.coeff (bondExp ∅) f = MvPowerSeries.constantCoeff f := by
  rw [bondExp_empty, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- **The row argument of Lemma `aniso:ends`.** Let `N` be block-diagonal for the classes
`k mod r` with constant term `diag(q^{k})`, whose transitions from the empty state vanish below
degree `2r - 1`, and let `N v ≡ λ v` on the multilinear coefficients of degree `≤ 2r - 1`, with
`λ` and `v_∅` of constant term `1`. Then for `|X| = 2r` and `|B| = 2r - 1`:
`(1 - q^r) [c^B] v_X = [c^B] N(X, ∅)`. -/
theorem combAN_row_residue {r : ℕ} (hr : 1 ≤ r) {N : combA_Mat Ω}
    {v : combA_State Ω → BondSeries} {lam : BondSeries}
    (hres : ∀ T T', ¬ combAN_Res r T T' → N T T' = 0)
    (hdeg : ∀ T, T ≠ combA_vac Ω → ∀ μ : Bond →₀ ℕ, μ.degree < 2 * r - 1 →
      MvPowerSeries.coeff μ (N T (combA_vac Ω)) = 0)
    (hconst : ∀ T T', MvPowerSeries.constantCoeff (N T T') =
      if T = T' then (RatFunc.X : RatFunc ℚ) ^ ((T : Finset Site).card / 2) else 0)
    (hlam : MvPowerSeries.constantCoeff lam = 1)
    (hv : MvPowerSeries.constantCoeff (v (combA_vac Ω)) = 1)
    (heq : ∀ T (B : Finset Bond), B.card ≤ 2 * r - 1 →
      MvPowerSeries.coeff (bondExp B) ((N *ᵥ v) T) = MvPowerSeries.coeff (bondExp B) (lam * v T))
    {X : combA_State Ω} (hX : (X : Finset Site).card = 2 * r) {B : Finset Bond}
    (hB : B.card = 2 * r - 1) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ r) * MvPowerSeries.coeff (bondExp B) (v X) =
      MvPowerSeries.coeff (bondExp B) (N X (combA_vac Ω)) := by
  classical
  have hsub : ∀ {B B' : Finset Bond}, B' ∈ B.powerset → B' ≠ ∅ → B \ B' ⊂ B :=
    fun hB' hne ↦ Finset.sdiff_ssubset (Finset.mem_powerset.mp hB')
      (Finset.ne_empty_iff_nonempty.mp hne)
  -- the components at the non-empty resonant states vanish below degree `2r - 1`
  have hzero : ∀ B : Finset Bond, B.card < 2 * r - 1 → ∀ T, T ≠ combA_vac Ω →
      combAN_Res r T (combA_vac Ω) → MvPowerSeries.coeff (bondExp B) (v T) = 0 := by
    intro B
    induction B using Finset.strongInduction with
    | H B ih =>
      intro hB T hT hTr
      have e := heq T B (by omega)
      rw [combAN_coeff_mulVec, combAN_coeff_bondExp_mul] at e
      have hL : ∑ T' : combA_State Ω, ∑ B' ∈ B.powerset,
          MvPowerSeries.coeff (bondExp B') (N T T') *
            MvPowerSeries.coeff (bondExp (B \ B')) (v T') =
          (RatFunc.X : RatFunc ℚ) ^ ((T : Finset Site).card / 2) *
            MvPowerSeries.coeff (bondExp B) (v T) := by
        rw [Finset.sum_eq_single T]
        · rw [Finset.sum_eq_single ∅]
          · rw [combAN_coeff_bondExp_empty, hconst, ite_eq_left rfl, Finset.sdiff_empty]
          · intro B' hB' hne
            have hs := hsub hB' hne
            rw [ih (B \ B') hs ((Finset.card_le_card hs.subset).trans_lt hB) T hT hTr, mul_zero]
          · intro h
            exact absurd (Finset.empty_mem_powerset B) h
        · intro T' _ hT'
          refine Finset.sum_eq_zero fun B' hB' ↦ ?_
          by_cases hB'0 : B' = ∅
          · subst hB'0
            rw [combAN_coeff_bondExp_empty, hconst, ite_eq_right (Ne.symm hT'), zero_mul]
          · by_cases hres' : combAN_Res r T T'
            · by_cases hT'v : T' = combA_vac Ω
              · subst hT'v
                have hc := Finset.card_le_card (Finset.mem_powerset.mp hB')
                rw [hdeg T hT _ (by rw [degree_bondExp]; omega), zero_mul]
              · have hs := hsub hB' hB'0
                rw [ih (B \ B') hs ((Finset.card_le_card hs.subset).trans_lt hB) T' hT'v
                  (combAN_res_trans (combAN_res_symm hres') hTr), mul_zero]
            · rw [hres T T' hres', map_zero, zero_mul]
        · intro h
          exact absurd (Finset.mem_univ T) h
      have hR : ∑ B' ∈ B.powerset, MvPowerSeries.coeff (bondExp B') lam *
          MvPowerSeries.coeff (bondExp (B \ B')) (v T) =
          MvPowerSeries.coeff (bondExp B) (v T) := by
        rw [Finset.sum_eq_single ∅]
        · rw [combAN_coeff_bondExp_empty, hlam, one_mul, Finset.sdiff_empty]
        · intro B' hB' hne
          have hs := hsub hB' hne
          rw [ih (B \ B') hs ((Finset.card_le_card hs.subset).trans_lt hB) T hT hTr, mul_zero]
        · intro h
          exact absurd (Finset.empty_mem_powerset B) h
      rw [hL, hR] at e
      have h1 : (1 - (RatFunc.X : RatFunc ℚ) ^ ((T : Finset Site).card / 2)) *
          MvPowerSeries.coeff (bondExp B) (v T) = 0 := by
        linear_combination -e
      exact (mul_eq_zero.mp h1).resolve_left (combAN_one_sub_ne_zero hT)
  -- the row of `X`
  have hXv : X ≠ combA_vac Ω := fun h ↦ by
    have := congrArg (fun S : combA_State Ω ↦ (S : Finset Site).card) h
    simp only [combA_vac, Finset.card_empty] at this
    omega
  have hkX : (X : Finset Site).card / 2 = r := by omega
  have hXr : combAN_Res r X (combA_vac Ω) := by
    simp [combAN_Res, combA_vac, hkX]
  have e := heq X B (le_of_eq hB)
  rw [combAN_coeff_mulVec, combAN_coeff_bondExp_mul] at e
  have hL : ∑ T' : combA_State Ω, ∑ B' ∈ B.powerset,
      MvPowerSeries.coeff (bondExp B') (N X T') *
        MvPowerSeries.coeff (bondExp (B \ B')) (v T') =
      (RatFunc.X : RatFunc ℚ) ^ r * MvPowerSeries.coeff (bondExp B) (v X) +
        MvPowerSeries.coeff (bondExp B) (N X (combA_vac Ω)) := by
    rw [Finset.sum_eq_add_of_mem X (combA_vac Ω) (Finset.mem_univ _) (Finset.mem_univ _) hXv]
    · congr 1
      · rw [Finset.sum_eq_single ∅]
        · rw [combAN_coeff_bondExp_empty, hconst, ite_eq_left rfl, Finset.sdiff_empty, hkX]
        · intro B' hB' hne
          have hs := hsub hB' hne
          rw [hzero (B \ B') (by have := Finset.card_lt_card hs; omega) X hXv hXr, mul_zero]
        · intro h
          exact absurd (Finset.empty_mem_powerset B) h
      · rw [Finset.sum_eq_single B]
        · rw [Finset.sdiff_self, combAN_coeff_bondExp_empty, hv, mul_one]
        · intro B' hB' hne
          have hss : B' ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hB', hne⟩
          have := Finset.card_lt_card hss
          rw [hdeg X hXv _ (by rw [degree_bondExp]; omega), zero_mul]
        · intro h
          exact absurd (Finset.mem_powerset_self B) h
    · intro T' _ hT'
      refine Finset.sum_eq_zero fun B' hB' ↦ ?_
      by_cases hB'0 : B' = ∅
      · subst hB'0
        rw [combAN_coeff_bondExp_empty, hconst, ite_eq_right (Ne.symm hT'.1), zero_mul]
      · by_cases hres' : combAN_Res r X T'
        · have hs := hsub hB' hB'0
          rw [hzero (B \ B') (by have := Finset.card_lt_card hs; omega) T' hT'.2
            (combAN_res_trans (combAN_res_symm hres') hXr), mul_zero]
        · rw [hres X T' hres', map_zero, zero_mul]
  have hR : ∑ B' ∈ B.powerset, MvPowerSeries.coeff (bondExp B') lam *
      MvPowerSeries.coeff (bondExp (B \ B')) (v X) = MvPowerSeries.coeff (bondExp B) (v X) := by
    rw [Finset.sum_eq_single ∅]
    · rw [combAN_coeff_bondExp_empty, hlam, one_mul, Finset.sdiff_empty]
    · intro B' hB' hne
      have hs := hsub hB' hne
      rw [hzero (B \ B') (by have := Finset.card_lt_card hs; omega) X hXv hXr, mul_zero]
    · intro h
      exact absurd (Finset.empty_mem_powerset B) h
  rw [hL, hR] at e
  linear_combination -e

end Ising3D
