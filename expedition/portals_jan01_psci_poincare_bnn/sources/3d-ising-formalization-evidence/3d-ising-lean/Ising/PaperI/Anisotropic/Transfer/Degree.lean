import Ising.Shared.Anisotropic.NormalForms.Normal
import Ising.Shared.Anisotropic.NormalForms.Sine

/-!
# Degree bounds for resonant transitions of the normal form (audit entries DE1, DE2, DE3)

The three paragraphs after Lemma `aniso:normal` of
`manuscript/ising_obstructions_combined.tex` (l.620-644), for an exponent `W'` that is graded,
resonant and connected (`combAN_GRC`; every resonant normal form has these properties,
`combAN_grc_of_isResonantNormal`).

* `combQA_generator_degree` (DE1, l.622-626): a generator transition with `Δk = r h ≠ 0` flips
  at least `2r|h|` sites and has degree at least `2r|h| - 1 ≥ m|h|`, `m = 2r - 1`.
* `combQA_pow_degree`, `combQA_expTrunc_degree` (DE2, l.628-630): along any path of generator
  transitions from a state `T'` to a state `T` with `k(T) - k(T') = r t` the total degree is at
  least `m|t|`; in particular from or to the empty state.
  `combQA_endpoint_degree` (DE2, l.630-632): a non-empty resonant endpoint needs degree `≥ m`,
  an endpoint with `k ≥ 2r` needs degree `≥ 2m`.
* `combQA_support_chain`, `combQA_minimal_generator` (DE3, l.634-644): for an endpoint `X` of
  `2r` sites, `|ν| ≥ |supp ν| ≥ |V(supp ν)| - 1 ≥ 2r - 1`; in degree `m` the monomial is
  squarefree and its support is a spanning tree `F` of `G[X]` with `∂F = X`
  (`IsOddSpanTree`), all of whose vertices have degree `1` or `3` when the grid is planar.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

variable {Ω : Finset Site}

/-! ### DE1: one generator transition -/

/-- If `S' = S Δ B` then the cardinalities of `S'` and `S` differ by at most `|B|`. -/
theorem combQA_card_symmDiff_bounds {S S' B : Finset Site} (h : S' = symmDiff S B) :
    S'.card ≤ S.card + B.card ∧ S.card ≤ S'.card + B.card := by
  have h1 : S'.card ≤ S.card + B.card := by
    rw [h]
    exact (Finset.card_le_card symmDiff_subset_union).trans (Finset.card_union_le _ _)
  have h2 : S = symmDiff S' B := by rw [h, symmDiff_symmDiff_cancel_right]
  refine ⟨h1, ?_⟩
  rw [h2]
  exact (Finset.card_le_card symmDiff_subset_union).trans (Finset.card_union_le _ _)

/-- **DE1** (l.622-626). A resonant generator transition from `S` to `S'` with
`k(S') - k(S) = r h`, `h ≠ 0`, flips at least `2r|h|` sites (the flipped sites are those of
`∂ν`) and therefore has degree at least `2r|h| - 1`; moreover `2r|h| - 1 ≥ m|h|`,
`m = 2r - 1`. -/
theorem combQA_generator_degree {r : ℕ} {W : combA_Mat Ω} (h : combAN_GRC r W)
    {S' S : combA_State Ω} {ν : Bond →₀ ℕ} (hν : MvPowerSeries.coeff ν (W S' S) ≠ 0) {t : ℤ}
    (ht : (((S' : Finset Site).card / 2 : ℕ) : ℤ) - (((S : Finset Site).card / 2 : ℕ) : ℤ) =
      r * t) (ht0 : t ≠ 0) :
    2 * r * t.natAbs ≤ (combA_bdry ν).card ∧ 2 * r * t.natAbs ≤ ν.degree + 1 ∧
      (2 * r - 1) * t.natAbs ≤ 2 * r * t.natAbs - 1 := by
  have hg := h.grading _ _ ν hν
  have hc := combAN_card_bdry_le (h.connected _ _ ν hν)
  obtain ⟨hb1, hb2⟩ := combQA_card_symmDiff_bounds hg
  obtain ⟨a, ha⟩ := (mem_evenStates.mp S.2).2
  obtain ⟨a', ha'⟩ := (mem_evenStates.mp S'.2).2
  have hk : ((S : Finset Site).card / 2 : ℕ) = a := by omega
  have hk' : ((S' : Finset Site).card / 2 : ℕ) = a' := by omega
  rw [hk, hk'] at ht
  have hpos : 1 ≤ t.natAbs := Int.natAbs_pos.mpr ht0
  have habs : ((r * t.natAbs : ℕ) : ℤ) = |(a' : ℤ) - a| := by
    rw [ht, abs_mul, Nat.cast_mul, Int.natCast_natAbs, abs_of_nonneg (Int.natCast_nonneg r)]
  have hmain : 2 * (r * t.natAbs) ≤ (combA_bdry ν).card := by
    have h4 : 2 * ((r * t.natAbs : ℕ) : ℤ) ≤ ((combA_bdry ν).card : ℤ) := by
      rw [habs]
      rcases abs_cases ((a' : ℤ) - a) with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he] <;> omega
    exact_mod_cast h4
  have e1 : 2 * r * t.natAbs = 2 * (r * t.natAbs) := by ring
  have e2 : (2 * r - 1) * t.natAbs = 2 * (r * t.natAbs) - t.natAbs := by
    rw [Nat.sub_mul, one_mul, e1]
  rw [e1, e2]
  refine ⟨hmain, by omega, by omega⟩

/-- **DE1**, the form used along paths: a generator transition with `k(S') - k(S) = r t` has
degree at least `m|t|`, `m = 2r - 1` (also for `t = 0`). -/
theorem combQA_generator_degree_le {r : ℕ} {W : combA_Mat Ω} (h : combAN_GRC r W)
    {S' S : combA_State Ω} {ν : Bond →₀ ℕ} (hν : MvPowerSeries.coeff ν (W S' S) ≠ 0) {t : ℤ}
    (ht : (((S' : Finset Site).card / 2 : ℕ) : ℤ) - (((S : Finset Site).card / 2 : ℕ) : ℤ) =
      r * t) : (2 * r - 1) * t.natAbs ≤ ν.degree := by
  by_cases ht0 : t = 0
  · simp [ht0]
  · obtain ⟨-, h2, h3⟩ := combQA_generator_degree h hν ht ht0
    omega

/-! ### DE2: paths -/

/-- **DE2** (l.628-630), powers. If the coefficient of `c^μ` in the entry of `W^n` from `T'` to
`T` does not vanish (some path of `n` generator transitions from `T'` to `T` of total
multidegree `μ` exists) and `k(T) - k(T') = r t`, then `|μ| ≥ m|t|`, `m = 2r - 1`. -/
theorem combQA_pow_degree {r : ℕ} {W : combA_Mat Ω} (h : combAN_GRC r W) (n : ℕ) :
    ∀ {T T' : combA_State Ω} {μ : Bond →₀ ℕ},
      MvPowerSeries.coeff μ ((W ^ n) T T') ≠ 0 → ∀ {t : ℤ},
      (((T : Finset Site).card / 2 : ℕ) : ℤ) - (((T' : Finset Site).card / 2 : ℕ) : ℤ) = r * t →
      (2 * r - 1) * t.natAbs ≤ μ.degree := by
  classical
  induction n with
  | zero =>
    intro T T' μ hμ t ht
    rw [pow_zero, Matrix.one_apply] at hμ
    have hTT : T = T' := by
      by_contra hne
      simp [hne] at hμ
    rw [hTT, sub_self] at ht
    rcases Nat.eq_zero_or_pos r with hr | hr
    · simp [hr]
    · have : t = 0 := by
        have hr' : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
        exact (mul_eq_zero.mp ht.symm).resolve_left hr'
      simp [this]
  | succ n ih =>
    intro T T' μ hμ t ht
    rw [pow_succ, Matrix.mul_apply, map_sum] at hμ
    obtain ⟨U, -, hU⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
    rw [MvPowerSeries.coeff_mul] at hU
    obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hU
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hd : p.1.degree + p.2.degree = μ.degree := by rw [← map_add, hp]
    have h1 : MvPowerSeries.coeff p.1 ((W ^ n) T U) ≠ 0 := left_ne_zero_of_mul hpne
    have h2 : MvPowerSeries.coeff p.2 (W U T') ≠ 0 := right_ne_zero_of_mul hpne
    obtain ⟨s, hs⟩ := h.resonant _ _ p.2 h2
    have hs' : (((T : Finset Site).card / 2 : ℕ) : ℤ) -
        (((U : Finset Site).card / 2 : ℕ) : ℤ) = r * (t - s) := by
      rw [mul_sub, ← ht, ← hs]
      ring
    have b1 := ih h1 hs'
    have b2 := combQA_generator_degree_le h h2 hs
    have habs : t.natAbs ≤ (t - s).natAbs + s.natAbs := by
      have := Int.natAbs_add_le (t - s) s
      rwa [sub_add_cancel] at this
    calc (2 * r - 1) * t.natAbs ≤ (2 * r - 1) * ((t - s).natAbs + s.natAbs) :=
          Nat.mul_le_mul_left _ habs
      _ = (2 * r - 1) * (t - s).natAbs + (2 * r - 1) * s.natAbs := by ring
      _ ≤ p.1.degree + p.2.degree := Nat.add_le_add b1 b2
      _ = μ.degree := hd

/-- **DE2** (l.628-630), the exponential. If the coefficient of `c^μ` in the entry of `exp W'`
(truncated at any degree `d`) from `T'` to `T` does not vanish and `k(T) - k(T') = r t`, then
`|μ| ≥ m|t|`. With `T' = ∅` this is the path from the empty state to a state with `k = t r`,
with `T = ∅` the reverse path. -/
theorem combQA_expTrunc_degree {r : ℕ} {W : combA_Mat Ω} (h : combAN_GRC r W) (d : ℕ)
    {T T' : combA_State Ω} {μ : Bond →₀ ℕ}
    (hμ : MvPowerSeries.coeff μ (combA_expTrunc W d T T') ≠ 0) {t : ℤ}
    (ht : (((T : Finset Site).card / 2 : ℕ) : ℤ) - (((T' : Finset Site).card / 2 : ℕ) : ℤ) =
      r * t) : (2 * r - 1) * t.natAbs ≤ μ.degree := by
  rw [combAN_expTrunc_apply, map_sum] at hμ
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
  rw [MvPowerSeries.coeff_C_mul] at hk
  exact combQA_pow_degree h k (right_ne_zero_of_mul hk) ht

/-- **DE2** (l.628-632), the vacuum ends. For a state `T` with `|T| = 2 t r` (that is
`k(T) = t r`), the entries of `exp W'` from the empty state to `T` and from `T` to the empty
state vanish in all degrees below `t m`; in particular a non-empty resonant endpoint needs degree
at least `m`, and an endpoint with `k ≥ 2r` needs degree at least `2m`. -/
theorem combQA_endpoint_degree {r : ℕ} {W : combA_Mat Ω} (h : combAN_GRC r W)
    (d : ℕ) {T : combA_State Ω} {t : ℕ} (hT : (T : Finset Site).card = 2 * (t * r))
    {μ : Bond →₀ ℕ} (hμ : μ.degree < t * (2 * r - 1)) :
    MvPowerSeries.coeff μ (combA_expTrunc W d T (combA_vac Ω)) = 0 ∧
      MvPowerSeries.coeff μ (combA_expTrunc W d (combA_vac Ω) T) = 0 := by
  have hvac : ((combA_vac Ω : combA_State Ω) : Finset Site).card / 2 = 0 := by
    simp [combA_vac]
  have hk : (T : Finset Site).card / 2 = t * r := by omega
  constructor
  · by_contra hne
    have := combQA_expTrunc_degree h d hne (t := (t : ℤ)) (by
      rw [hk, hvac]
      push_cast
      ring)
    rw [Int.natAbs_natCast, mul_comm] at this
    omega
  · by_contra hne
    have := combQA_expTrunc_degree h d hne (t := -(t : ℤ)) (by
      rw [hk, hvac]
      push_cast
      ring)
    rw [Int.natAbs_neg, Int.natAbs_natCast, mul_comm] at this
    omega

/-- **DE2** (l.630-632): reaching a non-empty endpoint resonant with the empty state requires
degree at least `m = 2r - 1`, and an endpoint with `k(T) ≥ 2r` requires degree at least `2m`,
in both directions. -/
theorem combQA_endpoint_degree_two {r : ℕ} (hr : 1 ≤ r) {W : combA_Mat Ω} (h : combAN_GRC r W)
    (d : ℕ) {T : combA_State Ω} (hT : T ≠ combA_vac Ω) (hres : combAN_Res r T (combA_vac Ω))
    {μ : Bond →₀ ℕ} :
    (μ.degree < 2 * r - 1 →
      MvPowerSeries.coeff μ (combA_expTrunc W d T (combA_vac Ω)) = 0 ∧
        MvPowerSeries.coeff μ (combA_expTrunc W d (combA_vac Ω) T) = 0) ∧
    (2 * r ≤ (T : Finset Site).card / 2 → μ.degree < 2 * (2 * r - 1) →
      MvPowerSeries.coeff μ (combA_expTrunc W d T (combA_vac Ω)) = 0 ∧
        MvPowerSeries.coeff μ (combA_expTrunc W d (combA_vac Ω) T) = 0) := by
  obtain ⟨a, ha⟩ := (mem_evenStates.mp T.2).2
  have h2 := combAN_two_mul_le_card hT hres
  simp only [combAN_Res, combA_vac, Finset.card_empty, Nat.zero_div, Nat.cast_zero,
    sub_zero] at hres
  obtain ⟨t, ht⟩ := Int.natCast_dvd_natCast.mp hres
  have hcard : (T : Finset Site).card = 2 * (t * r) := by
    have : (T : Finset Site).card / 2 = a := by omega
    rw [this] at ht
    rw [ha, ht]
    ring
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · rw [h0, zero_mul, mul_zero] at hcard
      omega
    · exact h0
  refine ⟨fun hμ ↦ combQA_endpoint_degree h d hcard ?_, fun hk hμ ↦
    combQA_endpoint_degree h d hcard ?_⟩
  · calc μ.degree < 2 * r - 1 := hμ
      _ = 1 * (2 * r - 1) := (one_mul _).symm
      _ ≤ t * (2 * r - 1) := Nat.mul_le_mul_right _ ht1
  · have ht2 : 2 ≤ t := by
      by_contra hlt
      have ht' : t = 1 := by omega
      rw [ht', one_mul] at hcard
      omega
    calc μ.degree < 2 * (2 * r - 1) := hμ
      _ ≤ t * (2 * r - 1) := Nat.mul_le_mul_right _ ht2

/-! ### DE3: the minimal monomials -/

/-- **DE3** (l.636-640). For a generator transition between the empty state and a set `X` of
`2r` sites, connected support and the boundary multigrading give
`|ν| ≥ |supp ν| ≥ |V(supp ν)| - 1 ≥ 2r - 1 = m`. -/
theorem combQA_support_chain {r : ℕ} {W : combA_Mat Ω} (h : combAN_GRC r W)
    {X : combA_State Ω} (hX : (X : Finset Site).card = 2 * r) {ν : Bond →₀ ℕ}
    (hne : MvPowerSeries.coeff ν (W X (combA_vac Ω)) ≠ 0 ∨
      MvPowerSeries.coeff ν (W (combA_vac Ω) X) ≠ 0) :
    ν.support.card ≤ ν.degree ∧ (sitesOf ν.support).card ≤ ν.support.card + 1 ∧
      2 * r ≤ (sitesOf ν.support).card ∧ combA_bdry ν = X := by
  have hvac : ((combA_vac Ω : combA_State Ω) : Finset Site) = ∅ := rfl
  have hbd : combA_bdry ν = X ∧ bondConnects ν.support (sitesOf ν.support) := by
    rcases hne with hne | hne
    · have hg := h.grading _ _ ν hne
      have hsd : symmDiff (∅ : Finset Site) (combA_bdry ν) = combA_bdry ν := by simp
      rw [hvac, hsd] at hg
      exact ⟨hg.symm, h.connected _ _ ν hne⟩
    · have hg := h.grading _ _ ν hne
      rw [hvac] at hg
      exact ⟨(symmDiff_eq_bot.mp hg.symm).symm, h.connected _ _ ν hne⟩
  refine ⟨combAN_card_support_le_degree ν, card_le_of_bondConnects hbd.2, ?_, hbd.1⟩
  rw [← hX, ← hbd.1]
  exact Finset.card_le_card (combAN_bdry_subset_sitesOf ν)

/-- **DE3** (l.634-644), the equality case. In degree `m = 2r - 1`, a monomial `c^ν` occurring
in the generator transition between the empty state and a set `X` of `2r` sites is squarefree,
and its support `F` is a spanning tree of `G[X]` with `∂F = X` (an all-odd spanning tree of `X`,
`IsOddSpanTree`): `F` connects `X`, has `2r - 1` bonds, all between sites of `X`, its vertex set
is `X` and every vertex has odd degree. -/
theorem combQA_minimal_generator {r : ℕ} {W : combA_Mat Ω} (h : combAN_GRC r W)
    {X : combA_State Ω} (hX : (X : Finset Site).card = 2 * r) {ν : Bond →₀ ℕ}
    (hν : ν.degree = 2 * r - 1)
    (hne : MvPowerSeries.coeff ν (W X (combA_vac Ω)) ≠ 0 ∨
      MvPowerSeries.coeff ν (W (combA_vac Ω) X) ≠ 0) :
    ν = bondExp ν.support ∧ IsOddSpanTree ν.support X ∧ ν.support ⊆ bonds X ∧
      sitesOf ν.support = X ∧ ∀ v ∈ (X : Finset Site), Odd (bondDegree ν.support v) := by
  classical
  obtain ⟨h1, h2, h3, hbd⟩ := combQA_support_chain h hX hne
  have hsq : ν = bondExp ν.support := by
    by_contra hsq
    obtain ⟨z1, z2⟩ := combAN_coeff_eq_zero_of_not_sq h hX hν hsq
    rcases hne with hne | hne
    · exact hne z1
    · exact hne z2
  have hconn : bondConnects ν.support (sitesOf ν.support) := by
    rcases hne with hne | hne
    · exact h.connected _ _ ν hne
    · exact h.connected _ _ ν hne
  have hodd : oddSites ν.support = X := by
    have hfil : (ν.support.filter fun b ↦ Odd (ν b)) = ν.support := by
      refine Finset.filter_true_of_mem fun b hb ↦ ?_
      rw [hsq, bondExp_apply]
      simp only [hb, ↓reduceIte]
      exact odd_one
    rw [← hbd, combA_bdry, hfil]
  have hr : 1 ≤ r := by
    by_contra hr0
    have hr' : r = 0 := by omega
    rw [hr', mul_zero] at h3
    rw [hr'] at hν
    have hν0 : ν = 0 := (Finsupp.degree_eq_zero_iff ν).mp (by omega)
    have hX0 : X = combA_vac Ω := by
      apply Subtype.ext
      rw [hr', mul_zero] at hX
      exact Finset.card_eq_zero.mp hX
    rw [hν0, hX0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h.noConst] at hne
    simp at hne
  have hcard : ν.support.card + 1 = (X : Finset Site).card := by
    have : ν.support.card = ν.degree := by
      have hd := degree_bondExp ν.support
      rw [← hsq] at hd
      exact hd.symm
    rw [this, hν, hX]
    omega
  have htree : IsOddSpanTree ν.support X :=
    ⟨bondConnects_subset (hodd ▸ oddSites_subset_sitesOf _) hconn, hcard, hodd⟩
  refine ⟨hsq, htree, subset_bonds_of_isOddSpanTree htree, sitesOf_eq_of_isOddSpanTree htree,
    fun v hv ↦ ?_⟩
  exact (mem_oddSites _ v).1 (hodd ▸ hv)

/-- **DE3** (l.642-644): on a planar transverse grid (sites with `x 0 = 0`) every vertex of the
minimal tree has degree `1` or `3` (an all-odd tree). -/
theorem combQA_minimal_generator_planar {r : ℕ} {W : combA_Mat Ω} (h : combAN_GRC r W)
    (hplane : ∀ x ∈ Ω, x 0 = 0) {X : combA_State Ω} (hX : (X : Finset Site).card = 2 * r)
    {ν : Bond →₀ ℕ} (hν : ν.degree = 2 * r - 1)
    (hne : MvPowerSeries.coeff ν (W X (combA_vac Ω)) ≠ 0 ∨
      MvPowerSeries.coeff ν (W (combA_vac Ω) X) ≠ 0) :
    ∀ v ∈ (X : Finset Site), bondDegree ν.support v = 1 ∨ bondDegree ν.support v = 3 := by
  obtain ⟨-, htree, -, -, -⟩ := combQA_minimal_generator h hX hν hne
  have hXΩ : (X : Finset Site) ⊆ Ω := (mem_evenStates.mp X.2).1
  exact combA_deg_of_plane (fun x hx ↦ hplane x (hXΩ hx)) htree

/-- **DE3** (l.634): at degree `m = 2r - 1` only a single generator can appear: the
coefficients of degree `m` of the entry of `exp W'` from the empty state to a non-empty state
are those of `W'` itself. -/
theorem combQA_single_generator {r : ℕ} {W : combA_Mat Ω} (h : combAN_GRC r W) {d : ℕ}
    (hd : 1 ≤ d) {T : combA_State Ω} (hT : T ≠ combA_vac Ω) {μ : Bond →₀ ℕ}
    (hμ : μ.degree + 1 = 2 * r) :
    MvPowerSeries.coeff μ (combA_expTrunc W d T (combA_vac Ω)) =
        MvPowerSeries.coeff μ (W T (combA_vac Ω)) ∧
      MvPowerSeries.coeff μ (combA_expTrunc W d (combA_vac Ω) T) =
        MvPowerSeries.coeff μ (W (combA_vac Ω) T) := by
  refine ⟨combAN_coeff_expTrunc_vac_eq h hd hT hμ, ?_⟩
  have ht := combAN_coeff_expTrunc_vac_eq (combAN_grc_transpose h) hd hT hμ
  rw [combAN_expTrunc_transpose] at ht
  exact ht

end Ising3D
