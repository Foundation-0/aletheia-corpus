import Ising.Shared.Anisotropic.NormalForms.NormalDefs
import Ising.Shared.Strips.Bonds.BondFactor
import Ising.Shared.Strips.Bonds.BondForest
import Ising.Shared.Lattice.Currents.SourceRecursion

/-!
# Multilinear coefficients of the transfer matrix in the variables `c_b`

The multilinear (squarefree) coefficients of `exp W₀`, `W₀ = Σ_b c_b X_b`, are those of the
kernel `Π(S', S) = τ_𝔅(S Δ S')` of the strip with one variable per bond (`bondSource`), since
`exp(c_b X_b) = 1 + c_b X_b + O(c_b²)`. With the eigenpair `(λ, ξ)` of that strip this gives an
eigenvector of `D Π` (namely `D ξ`) and a left eigenvector (namely `ξ`).

* `combAN_coeff_bondExp_mul`: the coefficient of a multilinear monomial `c^B` in a product is
  `Σ_{B' ⊆ B} [c^{B'}] f · [c^{B \ B'}] g`.
* `combAN_sqIdeal d`: the ideal of the series whose multilinear coefficients of degree `≤ d`
  vanish; `combAN_sqMk d` is the quotient map. Agreement of all coefficients of degree `≤ d`
  (`combA_EqModDeg`) implies equality in the quotient.
* `combAN_coeff_W0_pow`: `[c^B] (W₀^k)(S', S) = k!` if `B ⊆ 𝔅`, `|B| = k` and `∂B = S Δ S'`,
  and `0` otherwise; hence `combAN_map_expTrunc_W0`: `exp W₀ ≡ Π` in the quotient.
* `combAN_DPi_mulVec`, `combAN_DPi_transpose_mulVec`: `(D Π)(D ξ) = λ D ξ` and
  `(D Π)ᵀ ξ = λ ξ`.
-/

open Finset
open scoped Matrix

namespace Ising3D

/-! ### Multilinear coefficients of products -/

/-- A pair of the antidiagonal of the multilinear exponent `c^B` is `(c^{B'}, c^{B \ B'})` with
`B' ⊆ B` the support of its first component. -/
theorem combAN_antidiagonal_bondExp {B : Finset Bond} {p : (Bond →₀ ℕ) × (Bond →₀ ℕ)}
    (hp : p ∈ antidiagonal (bondExp B)) :
    p.1.support ⊆ B ∧ p.1 = bondExp p.1.support ∧ p.2 = bondExp (B \ p.1.support) := by
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have hle : ∀ b, p.1 b ≤ bondExp B b := fun b ↦ by
    rw [← hp, Finsupp.add_apply]
    exact Nat.le_add_right _ _
  have hsub : p.1.support ⊆ B := fun b hb ↦ by
    by_contra hbF
    have h1 := hle b
    rw [bondExp_apply] at h1
    simp only [hbF, ↓reduceIte, nonpos_iff_eq_zero] at h1
    exact Finsupp.mem_support_iff.mp hb h1
  have h1 : p.1 = bondExp p.1.support := by
    ext b
    have h2 := hle b
    rw [bondExp_apply] at h2 ⊢
    by_cases hb : b ∈ p.1.support
    · have h3 := Finsupp.mem_support_iff.mp hb
      simp only [hb, hsub hb, ↓reduceIte] at h2 ⊢
      omega
    · simp only [hb, ↓reduceIte]
      exact Finsupp.notMem_support_iff.mp hb
  have h2 : p.2 = bondExp (B \ p.1.support) := by
    have h3 := bondExp_add_bondExp_sdiff hsub
    rw [← h1, ← hp] at h3
    exact (add_left_cancel h3).symm
  exact ⟨hsub, h1, h2⟩

/-- The coefficient of a multilinear monomial `c^B` in a product:
`[c^B] (f g) = Σ_{B' ⊆ B} [c^{B'}] f · [c^{B \ B'}] g`. -/
theorem combAN_coeff_bondExp_mul (f g : BondSeries) (B : Finset Bond) :
    MvPowerSeries.coeff (bondExp B) (f * g) =
      ∑ B' ∈ B.powerset,
        MvPowerSeries.coeff (bondExp B') f * MvPowerSeries.coeff (bondExp (B \ B')) g := by
  classical
  rw [MvPowerSeries.coeff_mul]
  symm
  refine Finset.sum_nbij' (fun B' ↦ (bondExp B', bondExp (B \ B'))) (fun p ↦ p.1.support)
    ?_ ?_ ?_ ?_ ?_
  · intro B' hB'
    have hB'' : B' ⊆ B := Finset.mem_powerset.mp hB'
    simp only [Finset.HasAntidiagonal.mem_antidiagonal]
    exact bondExp_add_bondExp_sdiff hB''
  · intro p hp
    exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr (combAN_antidiagonal_bondExp hp).1)
  · intro B' _
    exact support_bondExp B'
  · intro p hp
    obtain ⟨_, h1, h2⟩ := combAN_antidiagonal_bondExp (Finset.mem_coe.mp hp)
    exact Prod.ext h1.symm h2.symm
  · intro B' _
    rfl

/-- The coefficient of `c^B` in `f · c_b` is that of `c^{B ∖ b}` in `f` if `b ∈ B`, and `0`
otherwise. -/
theorem combAN_coeff_bondExp_mul_X (f : BondSeries) (B : Finset Bond) (b : Bond) :
    MvPowerSeries.coeff (bondExp B) (f * MvPowerSeries.X b) =
      if b ∈ B then MvPowerSeries.coeff (bondExp (B.erase b)) f else 0 := by
  classical
  rw [combAN_coeff_bondExp_mul]
  have hX : ∀ B' ∈ B.powerset, MvPowerSeries.coeff (bondExp (B \ B'))
      (MvPowerSeries.X b : BondSeries) = if B' = B.erase b ∧ b ∈ B then 1 else 0 := by
    intro B' hB'
    have hB'' := Finset.mem_powerset.mp hB'
    rw [MvPowerSeries.coeff_X]
    have hsingle : Finsupp.single b 1 = bondExp {b} := by simp [bondExp]
    refine if_congr ?_ rfl rfl
    rw [hsingle, bondExp_injective.eq_iff]
    constructor
    · intro h
      have hb : b ∈ B := by
        have : b ∈ B \ B' := by rw [h]; exact Finset.mem_singleton_self b
        exact (Finset.mem_sdiff.mp this).1
      refine ⟨?_, hb⟩
      ext x
      constructor
      · intro hx
        rw [Finset.mem_erase]
        refine ⟨fun hxb ↦ ?_, hB'' hx⟩
        have : b ∈ B \ B' := by rw [h]; exact Finset.mem_singleton_self b
        exact (Finset.mem_sdiff.mp this).2 (hxb ▸ hx)
      · intro hx
        rw [Finset.mem_erase] at hx
        by_contra hxB'
        have : x ∈ B \ B' := Finset.mem_sdiff.mpr ⟨hx.2, hxB'⟩
        rw [h, Finset.mem_singleton] at this
        exact hx.1 this
    · rintro ⟨rfl, hb⟩
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hx'⟩
        by_contra hxb
        exact hx' ⟨hxb, hx⟩
      · rintro rfl
        exact ⟨hb, fun h ↦ h.1 rfl⟩
  rw [Finset.sum_congr rfl fun B' hB' ↦ by rw [hX B' hB']]
  by_cases hb : b ∈ B
  · rw [Finset.sum_eq_single (B.erase b)]
    · simp [hb]
    · intro B' _ hne
      simp [hne]
    · intro h
      exact absurd (Finset.mem_powerset.mpr (Finset.erase_subset b B)) h
  · simp [hb]

/-! ### The ideal of the multilinear coefficients of bounded degree -/

/-- The ideal of the series all of whose multilinear coefficients `[c^B]` with `|B| ≤ d`
vanish. -/
def combAN_sqIdeal (d : ℕ) : Ideal BondSeries where
  carrier := {f | ∀ B : Finset Bond, B.card ≤ d → MvPowerSeries.coeff (bondExp B) f = 0}
  add_mem' := by
    intro f g hf hg B hB
    rw [map_add, hf B hB, hg B hB, add_zero]
  zero_mem' := by
    intro B _
    rw [map_zero]
  smul_mem' := by
    intro c f hf B hB
    rw [smul_eq_mul, combAN_coeff_bondExp_mul]
    refine Finset.sum_eq_zero fun B' _ ↦ ?_
    rw [hf _ ((Finset.card_le_card Finset.sdiff_subset).trans hB), mul_zero]

/-- The quotient map by `combAN_sqIdeal d`. -/
noncomputable abbrev combAN_sqMk (d : ℕ) : BondSeries →+* BondSeries ⧸ combAN_sqIdeal d :=
  Ideal.Quotient.mk (combAN_sqIdeal d)

/-- Two series have the same image in the quotient iff their multilinear coefficients of degree
`≤ d` agree. -/
theorem combAN_sqMk_eq_iff {d : ℕ} {f g : BondSeries} :
    combAN_sqMk d f = combAN_sqMk d g ↔
      ∀ B : Finset Bond, B.card ≤ d →
        MvPowerSeries.coeff (bondExp B) f = MvPowerSeries.coeff (bondExp B) g := by
  rw [Ideal.Quotient.eq]
  constructor
  · intro h B hB
    have := h B hB
    rwa [map_sub, sub_eq_zero] at this
  · intro h B hB
    show MvPowerSeries.coeff (bondExp B) (f - g) = 0
    rw [map_sub, sub_eq_zero]
    exact h B hB

/-- Agreement modulo degree `> d` implies equality of the images in the quotient. -/
theorem combAN_map_eq_of_eqModDeg {Ω : Finset Site} {d : ℕ} {M N : combA_Mat Ω}
    (h : combA_EqModDeg d M N) : M.map (combAN_sqMk d) = N.map (combAN_sqMk d) := by
  ext S' S
  simp only [Matrix.map_apply]
  refine combAN_sqMk_eq_iff.mpr fun B hB ↦ h S' S _ ?_
  rw [degree_bondExp]
  exact hB

/-! ### The powers of `W₀` -/

/-- Flipping the two ends of a bond of `Ω` maps even states of `Ω` to even states of `Ω`. -/
theorem combAN_symmDiff_mem_evenStates {Ω : Finset Site} {b : Bond} (hb : b ∈ bonds Ω)
    {S : Finset Site} (hS : S ∈ evenStates Ω) :
    symmDiff S {b.1, b.1 + unitVec b.2} ∈ evenStates Ω := by
  have hb' : b.1 ∈ Ω ∧ b.1 + unitVec b.2 ∈ Ω := by
    simp only [bonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hb
    exact hb
  obtain ⟨hSΩ, hSe⟩ := mem_evenStates.mp hS
  refine mem_evenStates.mpr ⟨?_, ?_⟩
  · intro x hx
    rcases Finset.mem_symmDiff.mp hx with ⟨hx, _⟩ | ⟨hx, _⟩
    · exact hSΩ hx
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hb'.1
      · rw [Finset.mem_singleton.mp hx]
        exact hb'.2
  · have hP : ({b.1, b.1 + unitVec b.2} : Finset Site).card = 2 :=
      Finset.card_pair (bond_fst_ne_snd b)
    have h := card_symmDiff_add_two_mul_card_inter S {b.1, b.1 + unitVec b.2}
    rw [hP] at h
    obtain ⟨t, ht⟩ := hSe
    exact ⟨t + 1 - (S ∩ {b.1, b.1 + unitVec b.2}).card, by omega⟩

/-- The entries of `W₀`. -/
theorem combAN_W0_apply (Ω : Finset Site) (𝔅 : Finset Bond) (T S : combA_State Ω) :
    combA_W0 Ω 𝔅 T S = ∑ b ∈ 𝔅, MvPowerSeries.X b *
      if (T : Finset Site) = symmDiff (S : Finset Site) {b.1, b.1 + unitVec b.2} then 1 else 0 := by
  simp only [combA_W0, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, combA_flip]

/-- Multiplication on the right by `W₀`: `(N W₀)(S', S) = Σ_b N(S', S Δ ∂b) c_b`. -/
theorem combAN_mul_W0_apply {Ω : Finset Site} {𝔅 : Finset Bond} (h𝔅 : 𝔅 ⊆ bonds Ω)
    (N : combA_Mat Ω) (S' S : combA_State Ω) :
    (N * combA_W0 Ω 𝔅) S' S = ∑ b ∈ 𝔅.attach,
      N S' ⟨symmDiff (S : Finset Site) {b.1.1, b.1.1 + unitVec b.1.2},
        combAN_symmDiff_mem_evenStates (h𝔅 b.2) S.2⟩ * MvPowerSeries.X b.1 := by
  rw [Matrix.mul_apply]
  simp only [combAN_W0_apply, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_attach 𝔅]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_eq_single ⟨symmDiff (S : Finset Site) {b.1.1, b.1.1 + unitVec b.1.2},
    combAN_symmDiff_mem_evenStates (h𝔅 b.2) S.2⟩]
  · simp
  · intro T _ hT
    have : (T : Finset Site) ≠ symmDiff (S : Finset Site) {b.1.1, b.1.1 + unitVec b.1.2} :=
      fun h ↦ hT (Subtype.ext h)
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The multilinear coefficients of the powers of `W₀`: `[c^B] (W₀^k)(S', S) = k!` if `B ⊆ 𝔅`,
`|B| = k` and `∂B = S Δ S'`, and `0` otherwise. -/
theorem combAN_coeff_W0_pow {Ω : Finset Site} {𝔅 : Finset Bond} (h𝔅 : 𝔅 ⊆ bonds Ω) (k : ℕ)
    (S' S : combA_State Ω) (B : Finset Bond) :
    MvPowerSeries.coeff (bondExp B) ((combA_W0 Ω 𝔅 ^ k) S' S) =
      if B ⊆ 𝔅 ∧ B.card = k ∧ oddSites B = symmDiff (S : Finset Site) S' then
        (k.factorial : RatFunc ℚ) else 0 := by
  classical
  induction k generalizing S B with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases hS : S' = S
    · subst hS
      simp only [↓reduceIte, MvPowerSeries.coeff_one, symmDiff_self, Finset.bot_eq_empty,
        Nat.factorial_zero, Nat.cast_one]
      by_cases hB : B = ∅
      · subst hB
        simp [bondExp_empty, oddSites_empty]
      · have h1 : bondExp B ≠ 0 := fun h ↦ hB (bondExp_injective (h.trans bondExp_empty.symm))
        have h2 : B.card ≠ 0 := fun h ↦ hB (Finset.card_eq_zero.mp h)
        simp [h1, h2]
    · have hS' : (S : Finset Site) ≠ S' := fun h ↦ hS (Subtype.ext h.symm)
      have hsd : symmDiff (S : Finset Site) S' ≠ ∅ := fun h ↦ hS' (symmDiff_eq_bot.mp h)
      simp only [hS, ↓reduceIte, map_zero]
      symm
      rw [ite_eq_right_iff]
      rintro ⟨_, h0, hodd⟩
      rw [Finset.card_eq_zero.mp h0, oddSites_empty] at hodd
      exact absurd hodd.symm hsd
  | succ k ih =>
    rw [pow_succ, combAN_mul_W0_apply h𝔅, map_sum]
    simp only [combAN_coeff_bondExp_mul_X, ih]
    -- each term with `b ∈ B` contributes `k!` exactly when the condition on `B` holds
    have key : ∀ b ∈ 𝔅, b ∈ B →
        ((B.erase b ⊆ 𝔅 ∧ (B.erase b).card = k ∧
          oddSites (B.erase b) = symmDiff (symmDiff (S : Finset Site) {b.1, b.1 + unitVec b.2})
            (S' : Finset Site)) ↔
        (B ⊆ 𝔅 ∧ B.card = k + 1 ∧ oddSites B = symmDiff (S : Finset Site) S')) := by
      intro b hb𝔅 hbB
      have hcard := Finset.card_erase_of_mem hbB
      have hpos := Finset.card_pos.mpr ⟨b, hbB⟩
      have hodd : oddSites B = symmDiff (oddSites (B.erase b)) {b.1, b.1 + unitVec b.2} := by
        conv_lhs => rw [← Finset.insert_erase hbB]
        exact oddSites_insert _ b (Finset.notMem_erase b B)
      rw [Finset.erase_subset_iff_of_mem hb𝔅, hcard, hodd]
      refine and_congr Iff.rfl (and_congr (by omega) ?_)
      rw [symmDiff_right_comm]
      constructor
      · intro h
        rw [h, symmDiff_symmDiff_cancel_right]
      · intro h
        rw [← h, symmDiff_symmDiff_cancel_right]
    rw [Finset.sum_congr rfl fun b _ ↦ (show (if b.1 ∈ B then
        (if B.erase b.1 ⊆ 𝔅 ∧ (B.erase b.1).card = k ∧ oddSites (B.erase b.1) =
          symmDiff (symmDiff (S : Finset Site) {b.1.1, b.1.1 + unitVec b.1.2}) (S' : Finset Site)
          then (k.factorial : RatFunc ℚ) else 0) else 0) =
        if b.1 ∈ B then (if B ⊆ 𝔅 ∧ B.card = k + 1 ∧ oddSites B = symmDiff (S : Finset Site) S'
          then (k.factorial : RatFunc ℚ) else 0) else 0 by
        by_cases hb : b.1 ∈ B
        · simp only [hb, ↓reduceIte]
          exact if_congr (key b.1 b.2 hb) rfl rfl
        · simp only [hb, ↓reduceIte])]
    by_cases hc : B ⊆ 𝔅 ∧ B.card = k + 1 ∧ oddSites B = symmDiff (S : Finset Site) S'
    · simp only [hc, and_self, ↓reduceIte]
      have hfilt : (𝔅.attach.filter fun b ↦ b.1 ∈ B).card = B.card := by
        rw [← Finset.card_map (Function.Embedding.subtype _)]
        congr 1
        ext b
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
          Function.Embedding.subtype_apply, Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hc.1 h, h⟩⟩
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hfilt, hc.2.1,
        Nat.factorial_succ]
      push_cast
      ring
    · simp only [hc, ↓reduceIte, ite_self, Finset.sum_const_zero]

/-! ### The truncated exponential of `W₀` and the strip kernel -/

/-- The kernel `Π(S', S) = τ_𝔅(S Δ S')` of the strip with one variable per bond, as a matrix on
the states of `Ω`. -/
noncomputable def combAN_Pi (Ω : Finset Site) (𝔅 : Finset Bond) : combA_Mat Ω := fun S' S ↦
  bondSource 𝔅 (symmDiff (S : Finset Site) S')

/-- The multilinear coefficients of degree `≤ d` of `exp W₀` (truncated at degree `d`) are those
of `Π`. -/
theorem combAN_coeff_expTrunc_W0 {Ω : Finset Site} {𝔅 : Finset Bond} (h𝔅 : 𝔅 ⊆ bonds Ω)
    (d : ℕ) (S' S : combA_State Ω) {B : Finset Bond} (hB : B.card ≤ d) :
    MvPowerSeries.coeff (bondExp B) (combA_expTrunc (combA_W0 Ω 𝔅) d S' S) =
      MvPowerSeries.coeff (bondExp B) (combAN_Pi Ω 𝔅 S' S) := by
  classical
  simp only [combA_expTrunc, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
    MvPowerSeries.coeff_C_mul, combAN_coeff_W0_pow h𝔅, combAN_Pi, coeff_bondSource]
  rw [Finset.sum_eq_single B.card]
  · have hiff : (∃ B' ∈ 𝔅.powerset, oddSites B' = symmDiff (S : Finset Site) S' ∧
        bondExp B' = bondExp B) ↔ (B ⊆ 𝔅 ∧ oddSites B = symmDiff (S : Finset Site) S') := by
      constructor
      · rintro ⟨B', hB', hodd, he⟩
        rw [bondExp_injective he] at hB' hodd
        exact ⟨Finset.mem_powerset.mp hB', hodd⟩
      · rintro ⟨h1, h2⟩
        exact ⟨B, Finset.mem_powerset.mpr h1, h2, rfl⟩
    have hf : (B.card.factorial : RatFunc ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    split_ifs with h1 h2 h2
    · field_simp
    · exact absurd (hiff.mpr ⟨h1.1, h1.2.2⟩) h2
    · exact absurd ⟨(hiff.mp h2).1, rfl, (hiff.mp h2).2⟩ h1
    · rw [mul_zero]
  · intro k _ hk
    have hc : ¬ (B ⊆ 𝔅 ∧ B.card = k ∧ oddSites B = symmDiff (S : Finset Site) S') :=
      fun h ↦ hk h.2.1.symm
    simp only [hc, ↓reduceIte, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hB)) h

/-- In the quotient by the multilinear coefficients of degree `≤ d`, `exp W₀ = Π`. -/
theorem combAN_map_expTrunc_W0 {Ω : Finset Site} {𝔅 : Finset Bond} (h𝔅 : 𝔅 ⊆ bonds Ω)
    (d : ℕ) : (combA_expTrunc (combA_W0 Ω 𝔅) d).map (combAN_sqMk d) =
      (combAN_Pi Ω 𝔅).map (combAN_sqMk d) := by
  ext S' S
  simp only [Matrix.map_apply]
  exact combAN_sqMk_eq_iff.mpr fun B hB ↦ combAN_coeff_expTrunc_W0 h𝔅 d S' S hB

/-! ### Eigenvectors of `D Π` -/

/-- The right eigenvector `ψ = D ξ` of `D Π`: `ψ_S = q^{k(S)} ξ_S`. -/
noncomputable def combAN_psi (Ω : Finset Site) (𝔅 : Finset Bond) : combA_State Ω → BondSeries :=
  fun S ↦ MvPowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ ((S : Finset Site).card / 2)) *
    bondXi Ω 𝔅 S

/-- The left eigenvector `ξ` of `D Π`. -/
noncomputable def combAN_phi (Ω : Finset Site) (𝔅 : Finset Bond) : combA_State Ω → BondSeries :=
  fun S ↦ bondXi Ω 𝔅 S

/-- `(D Π)(D ξ) = λ D ξ`. -/
theorem combAN_DPi_mulVec (Ω : Finset Site) (𝔅 : Finset Bond) :
    (combA_diagD Ω * combAN_Pi Ω 𝔅) *ᵥ combAN_psi Ω 𝔅 = bondLam Ω 𝔅 • combAN_psi Ω 𝔅 := by
  funext S'
  have h := (isBondEigenpair_bond Ω 𝔅).eigen S' S'.2
  rw [← Finset.sum_coe_sort (evenStates Ω)] at h
  simp only [Matrix.mulVec, dotProduct, combA_diagD, Matrix.diagonal_mul, combAN_Pi, combAN_psi,
    Pi.smul_apply, smul_eq_mul]
  calc ∑ S : combA_State Ω, MvPowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ ((S' : Finset Site).card
          / 2)) * bondSource 𝔅 (symmDiff (S : Finset Site) S') *
          (MvPowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ ((S : Finset Site).card / 2)) *
            bondXi Ω 𝔅 S)
      = MvPowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ ((S' : Finset Site).card / 2)) *
          ∑ S : combA_State Ω, bondKernel 𝔅 S' S * bondXi Ω 𝔅 S := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [bondKernel]
        ring
    _ = bondLam Ω 𝔅 * (MvPowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ ((S' : Finset Site).card
          / 2)) * bondXi Ω 𝔅 S') := by
        rw [← h]
        ring

/-- `(D Π)ᵀ ξ = λ ξ`. -/
theorem combAN_DPi_transpose_mulVec (Ω : Finset Site) (𝔅 : Finset Bond) :
    (combA_diagD Ω * combAN_Pi Ω 𝔅)ᵀ *ᵥ combAN_phi Ω 𝔅 = bondLam Ω 𝔅 • combAN_phi Ω 𝔅 := by
  funext S'
  have h := (isBondEigenpair_bond Ω 𝔅).eigen S' S'.2
  rw [← Finset.sum_coe_sort (evenStates Ω)] at h
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, combA_diagD, Matrix.diagonal_mul,
    combAN_Pi, combAN_phi, Pi.smul_apply, smul_eq_mul]
  rw [h]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [bondKernel, symmDiff_comm]
  ring

end Ising3D
