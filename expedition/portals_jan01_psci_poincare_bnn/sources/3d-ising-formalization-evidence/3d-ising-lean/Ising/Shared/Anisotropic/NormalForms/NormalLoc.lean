import Ising.Shared.Anisotropic.NormalForms.NormalOrd

/-!
# Local operators: boundary multigrading and identity on the remaining sites

A matrix `N` on the states of `Ω` is *local* for the bond set `𝔅` (`combAN_Loc 𝔅 N`) if every
non-zero coefficient `c^ν` of its entries has its support in `𝔅`, carries `S` to `S Δ ∂ν`
(boundary multigrading), and only depends on the restriction of the state to the sites of the
support of `ν` (the clauses `grading` and `localized` of `combA_IsResonantNormal`).

* `combAN_bdry_add`: `∂(ν₁ + ν₂) = ∂ν₁ Δ ∂ν₂`.
* Local matrices are closed under sums, products, powers, scalar constants and truncated
  exponentials (`combAN_loc_mul`, `combAN_loc_expTrunc`), and under rescaling the entries by a
  function of the charge `k(S) - k(S')` (`combAN_loc_scale`), which covers the conjugation by `D`,
  the projection to the resonant entries and the division by `q^{k(S) - k(S')} - 1`.
* `W₀` is local with connected support (`combAN_loc_W0`, `combAN_conn_W0`).
* The analogous closure properties of connected support (`combAN_Conn`) and of regularity at `ζ`
  (`combAN_Reg`).
-/

open Finset
open scoped Matrix

namespace Ising3D

variable {Ω : Finset Site}

/-! ### Boundaries -/

/-- The odd sites of a symmetric difference. -/
theorem combAN_oddSites_symmDiff (A B : Finset Bond) :
    oddSites (symmDiff A B) = symmDiff (oddSites A) (oddSites B) := by
  have h1 : oddSites A = symmDiff (oddSites (A \ B)) (oddSites (A ∩ B)) := by
    rw [← oddSites_union_of_disjoint (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  have h2 : oddSites B = symmDiff (oddSites (B \ A)) (oddSites (A ∩ B)) := by
    rw [Finset.inter_comm, ← oddSites_union_of_disjoint (Finset.disjoint_sdiff_inter B A),
      Finset.sdiff_union_inter]
  have h3 : oddSites (symmDiff A B) = symmDiff (oddSites (A \ B)) (oddSites (B \ A)) := by
    rw [← oddSites_union_of_disjoint disjoint_sdiff_sdiff, Finset.symmDiff_def]
  ext x
  rw [h1, h2, h3]
  simp only [Finset.mem_symmDiff]
  tauto

/-- Membership in the set of bonds of odd multiplicity. -/
theorem combAN_mem_oddPart (ν : Bond →₀ ℕ) (b : Bond) :
    b ∈ ν.support.filter (fun b ↦ Odd (ν b)) ↔ Odd (ν b) := by
  rw [Finset.mem_filter, Finsupp.mem_support_iff]
  exact ⟨And.right, fun h ↦ ⟨fun h0 ↦ by rw [h0] at h; exact Nat.not_odd_zero h, h⟩⟩

/-- The boundary is additive: `∂(ν₁ + ν₂) = ∂ν₁ Δ ∂ν₂`. -/
theorem combAN_bdry_add (ν₁ ν₂ : Bond →₀ ℕ) :
    combA_bdry (ν₁ + ν₂) = symmDiff (combA_bdry ν₁) (combA_bdry ν₂) := by
  rw [combA_bdry, combA_bdry, combA_bdry, ← combAN_oddSites_symmDiff]
  congr 1
  ext b
  rw [Finset.mem_symmDiff, combAN_mem_oddPart, combAN_mem_oddPart, combAN_mem_oddPart,
    Finsupp.add_apply, Nat.odd_add]
  constructor
  · intro h
    by_cases h1 : Odd (ν₁ b)
    · exact Or.inl ⟨h1, fun h2 ↦ (Nat.not_even_iff_odd.mpr h2) (h.mp h1)⟩
    · exact Or.inr ⟨by rw [← Nat.not_even_iff_odd, ← h]; exact h1, h1⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨fun _ ↦ Nat.not_odd_iff_even.mp h2, fun _ ↦ h1⟩
    · exact ⟨fun h ↦ absurd h h2, fun h ↦ absurd (Nat.not_even_iff_odd.mpr h1) (not_not.mpr h)⟩

/-- The boundary of `0` is empty. -/
theorem combAN_bdry_zero : combA_bdry 0 = ∅ := by
  simp [combA_bdry, oddSites_empty]

/-- The boundary of a single bond is the pair of its ends. -/
theorem combAN_bdry_single (b : Bond) :
    combA_bdry (Finsupp.single b 1) = {b.1, b.1 + unitVec b.2} := by
  have h : (Finsupp.single b 1).support.filter (fun b' ↦ Odd ((Finsupp.single b 1) b')) =
      insert b ∅ := by
    ext b'
    rw [combAN_mem_oddPart, Finsupp.single_apply]
    by_cases hb : b = b'
    · subst hb
      simp
    · simp [hb, Ne.symm hb]
  rw [combA_bdry, h, oddSites_insert _ _ (Finset.notMem_empty b), oddSites_empty]
  simp

/-- The boundary has an even number of sites. -/
theorem combAN_even_card_bdry (ν : Bond →₀ ℕ) : Even (combA_bdry ν).card :=
  even_card_oddSites _

/-- The sites of the support of `ν` lie in `Ω` when the support lies in `𝔅 ⊆ bonds Ω`. -/
theorem combAN_sitesOf_subset {𝔅 : Finset Bond} (h𝔅 : 𝔅 ⊆ bonds Ω) {J : Finset Bond}
    (hJ : J ⊆ 𝔅) : sitesOf J ⊆ Ω := by
  intro x hx
  obtain ⟨b, hb, hbx⟩ := (mem_sitesOf_iff J x).mp hx
  have hb' := h𝔅 (hJ hb)
  simp only [bonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hb'
  rcases hbx with rfl | rfl
  · exact hb'.1
  · exact hb'.2

/-- The shift `S Δ ∂ν` of a state by the boundary of an exponent supported in `𝔅`. -/
noncomputable def combAN_shift {𝔅 : Finset Bond} (h𝔅 : 𝔅 ⊆ bonds Ω) (S : combA_State Ω)
    {ν : Bond →₀ ℕ} (hν : ν.support ⊆ 𝔅) : combA_State Ω :=
  ⟨symmDiff (S : Finset Site) (combA_bdry ν), by
    have hD : combA_bdry ν ⊆ Ω :=
      (combAN_bdry_subset_sitesOf ν).trans (combAN_sitesOf_subset h𝔅 hν)
    obtain ⟨hSΩ, hSe⟩ := mem_evenStates.mp S.2
    refine mem_evenStates.mpr ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_symmDiff.mp hx with ⟨hx, _⟩ | ⟨hx, _⟩
      · exact hSΩ hx
      · exact hD hx
    · have h := card_symmDiff_add_two_mul_card_inter (S : Finset Site) (combA_bdry ν)
      obtain ⟨t, ht⟩ := hSe
      obtain ⟨u, hu⟩ := combAN_even_card_bdry ν
      exact ⟨t + u - ((S : Finset Site) ∩ combA_bdry ν).card, by omega⟩⟩

/-- The underlying set of the shifted state. -/
@[simp] theorem combAN_shift_coe {𝔅 : Finset Bond} (h𝔅 : 𝔅 ⊆ bonds Ω) (S : combA_State Ω)
    {ν : Bond →₀ ℕ} (hν : ν.support ⊆ 𝔅) :
    ((combAN_shift h𝔅 S hν : combA_State Ω) : Finset Site) =
      symmDiff (S : Finset Site) (combA_bdry ν) := rfl

/-- The charge of a transition `S → S Δ D` only depends on `S ∩ D`. -/
theorem combAN_charge_eq {S S' T T' : combA_State Ω} {D : Finset Site}
    (hS : (S' : Finset Site) = symmDiff (S : Finset Site) D)
    (hT : (T' : Finset Site) = symmDiff (T : Finset Site) D)
    (hST : (S : Finset Site) ∩ D = (T : Finset Site) ∩ D) :
    ((((S : Finset Site).card / 2 : ℕ) : ℤ) - (((S' : Finset Site).card / 2 : ℕ) : ℤ)) =
      ((((T : Finset Site).card / 2 : ℕ) : ℤ) - (((T' : Finset Site).card / 2 : ℕ) : ℤ)) := by
  have h1 := card_symmDiff_add_two_mul_card_inter (S : Finset Site) D
  have h2 := card_symmDiff_add_two_mul_card_inter (T : Finset Site) D
  rw [← hS] at h1
  rw [← hT, ← hST] at h2
  obtain ⟨a, ha⟩ := (mem_evenStates.mp S.2).2
  obtain ⟨b, hb⟩ := (mem_evenStates.mp S'.2).2
  obtain ⟨c, hc⟩ := (mem_evenStates.mp T.2).2
  obtain ⟨e, he⟩ := (mem_evenStates.mp T'.2).2
  rw [ha, hb, hc, he]
  omega

/-! ### Local matrices -/

/-- Locality for the bond set `𝔅`: the non-zero coefficients have their support in `𝔅`, respect
the boundary multigrading and only depend on the state on the sites of their support. -/
structure combAN_Loc (𝔅 : Finset Bond) (N : combA_Mat Ω) : Prop where
  /-- Support in `𝔅`. -/
  sup : ∀ S' S (ν : Bond →₀ ℕ), MvPowerSeries.coeff ν (N S' S) ≠ 0 → ν.support ⊆ 𝔅
  /-- Boundary multigrading. -/
  grading : ∀ S' S (ν : Bond →₀ ℕ), MvPowerSeries.coeff ν (N S' S) ≠ 0 →
    (S' : Finset Site) = symmDiff (S : Finset Site) (combA_bdry ν)
  /-- Identity on the remaining sites. -/
  localized : ∀ (ν : Bond →₀ ℕ) (S T S' T' : combA_State Ω),
    (S : Finset Site) ∩ sitesOf ν.support = (T : Finset Site) ∩ sitesOf ν.support →
    (S' : Finset Site) = symmDiff (S : Finset Site) (combA_bdry ν) →
    (T' : Finset Site) = symmDiff (T : Finset Site) (combA_bdry ν) →
    MvPowerSeries.coeff ν (N S' S) = MvPowerSeries.coeff ν (N T' T)

/-- Connected support of all non-zero coefficients. -/
def combAN_Conn (N : combA_Mat Ω) : Prop :=
  ∀ S' S (ν : Bond →₀ ℕ), MvPowerSeries.coeff ν (N S' S) ≠ 0 →
    bondConnects ν.support (sitesOf ν.support)

/-- Regularity at `ζ` of all coefficients. -/
def combAN_Reg (ζ : ℂ) (N : combA_Mat Ω) : Prop := ∀ S' S, seriesRegAt ζ (N S' S)

/-- A matrix whose non-zero coefficients are those of another matrix (entrywise) inherits
locality from it when the coefficients are rescaled by a function of the charge. -/
theorem combAN_loc_of_coeff {𝔅 : Finset Bond} {N N' : combA_Mat Ω} (hN : combAN_Loc 𝔅 N)
    (g : ℤ → RatFunc ℚ)
    (h : ∀ S' S ν, MvPowerSeries.coeff ν (N' S' S) =
      g ((((S : Finset Site).card / 2 : ℕ) : ℤ) - (((S' : Finset Site).card / 2 : ℕ) : ℤ)) *
        MvPowerSeries.coeff ν (N S' S)) : combAN_Loc 𝔅 N' := by
  refine ⟨fun S' S ν hν ↦ hN.sup S' S ν ?_, fun S' S ν hν ↦ hN.grading S' S ν ?_, ?_⟩
  · intro h0
    rw [h, h0, mul_zero] at hν
    exact hν rfl
  · intro h0
    rw [h, h0, mul_zero] at hν
    exact hν rfl
  · intro ν S T S' T' hST hS hT
    rw [h, h, hN.localized ν S T S' T' hST hS hT]
    congr 2
    refine combAN_charge_eq hS hT ?_
    have hsub := combAN_bdry_subset_sitesOf ν
    rw [← Finset.inter_eq_right.mpr hsub, ← Finset.inter_assoc, ← Finset.inter_assoc, hST]

/-- Connected support is inherited in the same situation. -/
theorem combAN_conn_of_coeff {N N' : combA_Mat Ω} (hN : combAN_Conn N)
    (h : ∀ S' S ν, MvPowerSeries.coeff ν (N S' S) = 0 → MvPowerSeries.coeff ν (N' S' S) = 0) :
    combAN_Conn N' :=
  fun S' S ν hν ↦ hN S' S ν fun h0 ↦ hν (h S' S ν h0)

/-- The zero matrix is local. -/
theorem combAN_loc_zero (𝔅 : Finset Bond) : combAN_Loc 𝔅 (0 : combA_Mat Ω) :=
  ⟨fun _ _ _ h ↦ absurd (by simp) h, fun _ _ _ h ↦ absurd (by simp) h, fun _ _ _ _ _ _ _ _ ↦
    by simp⟩

/-- The identity matrix is local. -/
theorem combAN_loc_one (𝔅 : Finset Bond) : combAN_Loc 𝔅 (1 : combA_Mat Ω) := by
  classical
  have hc : ∀ (S' S : combA_State Ω) (ν : Bond →₀ ℕ),
      MvPowerSeries.coeff ν ((1 : combA_Mat Ω) S' S) = if S' = S ∧ ν = 0 then 1 else 0 := by
    intro S' S ν
    rw [Matrix.one_apply]
    by_cases h : S' = S
    · simp [h, MvPowerSeries.coeff_one]
    · simp [h]
  refine ⟨fun S' S ν hν ↦ ?_, fun S' S ν hν ↦ ?_, fun ν S T S' T' _ hS hT ↦ ?_⟩
  · rw [hc] at hν
    by_cases h : S' = S ∧ ν = 0
    · rw [h.2, Finsupp.support_zero]
      exact Finset.empty_subset _
    · simp [h] at hν
  · rw [hc] at hν
    by_cases h : S' = S ∧ ν = 0
    · rw [h.1, h.2, combAN_bdry_zero]
      exact (symmDiff_bot _).symm
    · simp [h] at hν
  · rw [hc, hc]
    by_cases hν : ν = 0
    · rw [hν, combAN_bdry_zero] at hS hT
      have h1 : S' = S := Subtype.ext (hS.trans (symmDiff_bot _))
      have h2 : T' = T := Subtype.ext (hT.trans (symmDiff_bot _))
      simp [h1, h2, hν]
    · simp [hν]

/-- Sums of local matrices are local. -/
theorem combAN_loc_add {𝔅 : Finset Bond} {N₁ N₂ : combA_Mat Ω} (h₁ : combAN_Loc 𝔅 N₁)
    (h₂ : combAN_Loc 𝔅 N₂) : combAN_Loc 𝔅 (N₁ + N₂) := by
  refine ⟨fun S' S ν hν ↦ ?_, fun S' S ν hν ↦ ?_, fun ν S T S' T' hST hS hT ↦ ?_⟩
  · rw [Matrix.add_apply, map_add] at hν
    by_cases h : MvPowerSeries.coeff ν (N₁ S' S) = 0
    · rw [h, zero_add] at hν
      exact h₂.sup S' S ν hν
    · exact h₁.sup S' S ν h
  · rw [Matrix.add_apply, map_add] at hν
    by_cases h : MvPowerSeries.coeff ν (N₁ S' S) = 0
    · rw [h, zero_add] at hν
      exact h₂.grading S' S ν hν
    · exact h₁.grading S' S ν h
  · rw [Matrix.add_apply, Matrix.add_apply, map_add, map_add,
      h₁.localized ν S T S' T' hST hS hT, h₂.localized ν S T S' T' hST hS hT]

/-- Scalar multiples by constants of local matrices are local. -/
theorem combAN_loc_smul {𝔅 : Finset Bond} {N : combA_Mat Ω} (h : combAN_Loc 𝔅 N)
    (c : RatFunc ℚ) : combAN_Loc 𝔅 ((MvPowerSeries.C c : BondSeries) • N) :=
  combAN_loc_of_coeff h (fun _ ↦ c) fun S' S ν ↦ by
    rw [Matrix.smul_apply, smul_eq_mul, MvPowerSeries.coeff_C_mul]

/-- Negatives of local matrices are local. -/
theorem combAN_loc_neg {𝔅 : Finset Bond} {N : combA_Mat Ω} (h : combAN_Loc 𝔅 N) :
    combAN_Loc 𝔅 (-N) :=
  combAN_loc_of_coeff h (fun _ ↦ -1) fun S' S ν ↦ by
    rw [Matrix.neg_apply, map_neg, neg_one_mul]

/-- Differences of local matrices are local. -/
theorem combAN_loc_sub {𝔅 : Finset Bond} {N₁ N₂ : combA_Mat Ω} (h₁ : combAN_Loc 𝔅 N₁)
    (h₂ : combAN_Loc 𝔅 N₂) : combAN_Loc 𝔅 (N₁ - N₂) := by
  rw [sub_eq_add_neg]
  exact combAN_loc_add h₁ (combAN_loc_neg h₂)

/-- Finite sums of local matrices are local. -/
theorem combAN_loc_sum {𝔅 : Finset Bond} {ι : Type*} (s : Finset ι) {N : ι → combA_Mat Ω}
    (h : ∀ i ∈ s, combAN_Loc 𝔅 (N i)) : combAN_Loc 𝔅 (∑ i ∈ s, N i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact combAN_loc_zero 𝔅
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact combAN_loc_add (h i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- The coefficient of a product of matrices, as a sum over the intermediate states and the
antidiagonal. -/
theorem combAN_coeff_mul_apply (N₁ N₂ : combA_Mat Ω) (S' S : combA_State Ω)
    (ν : Bond →₀ ℕ) [DecidableEq Bond] : MvPowerSeries.coeff ν ((N₁ * N₂) S' S) =
      ∑ p ∈ antidiagonal ν, ∑ U : combA_State Ω,
        MvPowerSeries.coeff p.1 (N₁ S' U) * MvPowerSeries.coeff p.2 (N₂ U S) := by
  rw [Matrix.mul_apply, map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [MvPowerSeries.coeff_mul]

/-- For a local matrix, the sum over the intermediate states of a product collapses to the
shifted state. -/
theorem combAN_sum_shift {𝔅 : Finset Bond} (h𝔅 : 𝔅 ⊆ bonds Ω) {N : combA_Mat Ω}
    (hN : combAN_Loc 𝔅 N) (f : combA_State Ω → RatFunc ℚ) (S : combA_State Ω)
    {ν : Bond →₀ ℕ} (hν : ν.support ⊆ 𝔅) :
    ∑ U : combA_State Ω, f U * MvPowerSeries.coeff ν (N U S) =
      f (combAN_shift h𝔅 S hν) * MvPowerSeries.coeff ν (N (combAN_shift h𝔅 S hν) S) := by
  rw [Finset.sum_eq_single (combAN_shift h𝔅 S hν)]
  · intro U _ hU
    by_cases h0 : MvPowerSeries.coeff ν (N U S) = 0
    · rw [h0, mul_zero]
    · exact absurd (Subtype.ext (hN.grading U S ν h0)) hU
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Intersection distributes over symmetric difference. -/
theorem combAN_symmDiff_inter (A B C : Finset Site) :
    symmDiff A B ∩ C = symmDiff (A ∩ C) (B ∩ C) := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_symmDiff]
  tauto

/-- The sites of the support of a summand of an antidiagonal lie among those of the sum. -/
theorem combAN_sitesOf_support_le {ν μ : Bond →₀ ℕ} (h : μ ≤ ν) :
    sitesOf μ.support ⊆ sitesOf ν.support := by
  intro x hx
  obtain ⟨b, hb, hbx⟩ := (mem_sitesOf_iff _ x).mp hx
  exact (mem_sitesOf_iff _ x).mpr ⟨b, Finsupp.support_mono h hb, hbx⟩

/-- Products of local matrices are local. -/
theorem combAN_loc_mul {𝔅 : Finset Bond} (h𝔅 : 𝔅 ⊆ bonds Ω) {N₁ N₂ : combA_Mat Ω}
    (h₁ : combAN_Loc 𝔅 N₁) (h₂ : combAN_Loc 𝔅 N₂) : combAN_Loc 𝔅 (N₁ * N₂) := by
  classical
  -- a non-zero coefficient of the product has a non-zero term
  have hterm : ∀ S' S ν, MvPowerSeries.coeff ν ((N₁ * N₂) S' S) ≠ 0 →
      ∃ p ∈ antidiagonal ν, ∃ U : combA_State Ω,
        MvPowerSeries.coeff p.1 (N₁ S' U) ≠ 0 ∧ MvPowerSeries.coeff p.2 (N₂ U S) ≠ 0 := by
    intro S' S ν hν
    rw [combAN_coeff_mul_apply] at hν
    obtain ⟨p, hp, hp'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hν
    obtain ⟨U, _, hU⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp'
    exact ⟨p, hp, U, left_ne_zero_of_mul hU, right_ne_zero_of_mul hU⟩
  refine ⟨fun S' S ν hν ↦ ?_, fun S' S ν hν ↦ ?_, fun ν S T S' T' hST hS hT ↦ ?_⟩
  · obtain ⟨p, hp, U, h1, h2⟩ := hterm S' S ν hν
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [← hp]
    exact Finsupp.support_add.trans
      (Finset.union_subset (h₁.sup S' U p.1 h1) (h₂.sup U S p.2 h2))
  · obtain ⟨p, hp, U, h1, h2⟩ := hterm S' S ν hν
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [h₁.grading S' U p.1 h1, h₂.grading U S p.2 h2, ← hp, combAN_bdry_add,
      symmDiff_assoc, symmDiff_comm (combA_bdry p.2)]
  · rw [combAN_coeff_mul_apply, combAN_coeff_mul_apply]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hle1 : p.1 ≤ ν := hp ▸ le_self_add
    have hle2 : p.2 ≤ ν := hp ▸ le_add_self
    by_cases hsup : p.2.support ⊆ 𝔅
    · rw [combAN_sum_shift h𝔅 h₂ _ S hsup, combAN_sum_shift h𝔅 h₂ _ T hsup]
      have hA2 := combAN_sitesOf_support_le hle2
      have hA1 := combAN_sitesOf_support_le hle1
      have hS2 : (S : Finset Site) ∩ sitesOf p.2.support =
          (T : Finset Site) ∩ sitesOf p.2.support := by
        rw [← Finset.inter_eq_right.mpr hA2, ← Finset.inter_assoc, ← Finset.inter_assoc, hST]
      have hS1 : (S : Finset Site) ∩ sitesOf p.1.support =
          (T : Finset Site) ∩ sitesOf p.1.support := by
        rw [← Finset.inter_eq_right.mpr hA1, ← Finset.inter_assoc, ← Finset.inter_assoc, hST]
      have hbd : combA_bdry ν = symmDiff (combA_bdry p.2) (combA_bdry p.1) := by
        rw [← hp, combAN_bdry_add, symmDiff_comm]
      congr 1
      · refine h₁.localized p.1 _ _ S' T' ?_ ?_ ?_
        · rw [combAN_shift_coe, combAN_shift_coe, combAN_symmDiff_inter, combAN_symmDiff_inter,
            hS1]
        · rw [combAN_shift_coe, hS, hbd, symmDiff_assoc]
        · rw [combAN_shift_coe, hT, hbd, symmDiff_assoc]
      · exact h₂.localized p.2 S T _ _ hS2 rfl rfl
    · have hz : ∀ (U V : combA_State Ω), MvPowerSeries.coeff p.2 (N₂ U V) = 0 := by
        intro U V
        by_contra h0
        exact hsup (h₂.sup U V p.2 h0)
      simp [hz]

/-- Powers of local matrices are local. -/
theorem combAN_loc_pow {𝔅 : Finset Bond} (h𝔅 : 𝔅 ⊆ bonds Ω) {N : combA_Mat Ω}
    (h : combAN_Loc 𝔅 N) (k : ℕ) : combAN_Loc 𝔅 (N ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact combAN_loc_one 𝔅
  | succ k ih => rw [pow_succ]; exact combAN_loc_mul h𝔅 ih h

/-- Truncated exponentials of local matrices are local. -/
theorem combAN_loc_expTrunc {𝔅 : Finset Bond} (h𝔅 : 𝔅 ⊆ bonds Ω) {N : combA_Mat Ω}
    (h : combAN_Loc 𝔅 N) (d : ℕ) : combAN_Loc 𝔅 (combA_expTrunc N d) :=
  combAN_loc_sum _ fun k _ ↦ combAN_loc_smul (combAN_loc_pow h𝔅 h k) _

/-! ### Rescaling by a function of the charge -/

/-- The matrix with entries `g(k(S) - k(S')) N(S', S)`. -/
noncomputable def combAN_scale (g : ℤ → RatFunc ℚ) (N : combA_Mat Ω) : combA_Mat Ω :=
  fun S' S ↦ MvPowerSeries.C (g ((((S : Finset Site).card / 2 : ℕ) : ℤ) -
    (((S' : Finset Site).card / 2 : ℕ) : ℤ))) * N S' S

/-- The coefficients of a rescaled matrix. -/
theorem combAN_coeff_scale (g : ℤ → RatFunc ℚ) (N : combA_Mat Ω) (S' S : combA_State Ω)
    (ν : Bond →₀ ℕ) : MvPowerSeries.coeff ν (combAN_scale g N S' S) =
      g ((((S : Finset Site).card / 2 : ℕ) : ℤ) - (((S' : Finset Site).card / 2 : ℕ) : ℤ)) *
        MvPowerSeries.coeff ν (N S' S) := by
  rw [combAN_scale, MvPowerSeries.coeff_C_mul]

/-- Rescaling preserves locality. -/
theorem combAN_loc_scale {𝔅 : Finset Bond} {N : combA_Mat Ω} (h : combAN_Loc 𝔅 N)
    (g : ℤ → RatFunc ℚ) : combAN_Loc 𝔅 (combAN_scale g N) :=
  combAN_loc_of_coeff h g (combAN_coeff_scale g N)

/-- Rescaling preserves connected support. -/
theorem combAN_conn_scale {N : combA_Mat Ω} (h : combAN_Conn N) (g : ℤ → RatFunc ℚ) :
    combAN_Conn (combAN_scale g N) :=
  combAN_conn_of_coeff h fun S' S ν h0 ↦ by rw [combAN_coeff_scale, h0, mul_zero]

/-- Rescaling by regular functions preserves regularity. -/
theorem combAN_reg_scale {ζ : ℂ} {N : combA_Mat Ω} (h : combAN_Reg ζ N) {g : ℤ → RatFunc ℚ}
    (hg : ∀ δ, g δ ∈ regAt ζ) : combAN_Reg ζ (combAN_scale g N) :=
  fun S' S ν ↦ by rw [combAN_coeff_scale]; exact Subring.mul_mem _ (hg _) (h S' S ν)

/-! ### Connected support and regularity -/

/-- Sums of matrices with connected support have connected support. -/
theorem combAN_conn_add {N₁ N₂ : combA_Mat Ω} (h₁ : combAN_Conn N₁) (h₂ : combAN_Conn N₂) :
    combAN_Conn (N₁ + N₂) := by
  intro S' S ν hν
  rw [Matrix.add_apply, map_add] at hν
  by_cases h : MvPowerSeries.coeff ν (N₁ S' S) = 0
  · rw [h, zero_add] at hν
    exact h₂ S' S ν hν
  · exact h₁ S' S ν h

/-- Negatives of matrices with connected support have connected support. -/
theorem combAN_conn_neg {N : combA_Mat Ω} (h : combAN_Conn N) : combAN_Conn (-N) :=
  combAN_conn_of_coeff h fun S' S ν h0 ↦ by rw [Matrix.neg_apply, map_neg, h0, neg_zero]

/-- Sums of regular matrices are regular. -/
theorem combAN_reg_add {ζ : ℂ} {N₁ N₂ : combA_Mat Ω} (h₁ : combAN_Reg ζ N₁)
    (h₂ : combAN_Reg ζ N₂) : combAN_Reg ζ (N₁ + N₂) :=
  fun S' S ν ↦ by rw [Matrix.add_apply, map_add]; exact Subring.add_mem _ (h₁ S' S ν) (h₂ S' S ν)

/-- Negatives of regular matrices are regular. -/
theorem combAN_reg_neg {ζ : ℂ} {N : combA_Mat Ω} (h : combAN_Reg ζ N) : combAN_Reg ζ (-N) :=
  fun S' S ν ↦ by rw [Matrix.neg_apply, map_neg]; exact Subring.neg_mem _ (h S' S ν)

/-- Differences of regular matrices are regular. -/
theorem combAN_reg_sub {ζ : ℂ} {N₁ N₂ : combA_Mat Ω} (h₁ : combAN_Reg ζ N₁)
    (h₂ : combAN_Reg ζ N₂) : combAN_Reg ζ (N₁ - N₂) := by
  rw [sub_eq_add_neg]
  exact combAN_reg_add h₁ (combAN_reg_neg h₂)

/-- The identity matrix is regular. -/
theorem combAN_reg_one (ζ : ℂ) : combAN_Reg ζ (1 : combA_Mat Ω) := by
  intro S' S ν
  rw [Matrix.one_apply]
  split_ifs
  · rw [MvPowerSeries.coeff_one]
    split_ifs
    · exact Subring.one_mem _
    · exact Subring.zero_mem _
  · rw [map_zero]
    exact Subring.zero_mem _

/-- Products of regular matrices are regular. -/
theorem combAN_reg_mul {ζ : ℂ} {N₁ N₂ : combA_Mat Ω} (h₁ : combAN_Reg ζ N₁)
    (h₂ : combAN_Reg ζ N₂) : combAN_Reg ζ (N₁ * N₂) := by
  classical
  intro S' S ν
  rw [Matrix.mul_apply, map_sum]
  refine Subring.sum_mem _ fun U _ ↦ ?_
  rw [MvPowerSeries.coeff_mul]
  exact Subring.sum_mem _ fun p _ ↦ Subring.mul_mem _ (h₁ S' U p.1) (h₂ U S p.2)

/-- Powers of regular matrices are regular. -/
theorem combAN_reg_pow {ζ : ℂ} {N : combA_Mat Ω} (h : combAN_Reg ζ N) (k : ℕ) :
    combAN_Reg ζ (N ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact combAN_reg_one ζ
  | succ k ih => rw [pow_succ]; exact combAN_reg_mul ih h

/-- Truncated exponentials of regular matrices are regular. -/
theorem combAN_reg_expTrunc {ζ : ℂ} {N : combA_Mat Ω} (h : combAN_Reg ζ N) (d : ℕ) :
    combAN_Reg ζ (combA_expTrunc N d) := by
  intro S' S ν
  rw [combAN_expTrunc_apply, map_sum]
  refine Subring.sum_mem _ fun k _ ↦ ?_
  rw [MvPowerSeries.coeff_C_mul]
  refine Subring.mul_mem _ ?_ (combAN_reg_pow h k S' S ν)
  have : ((k.factorial : RatFunc ℚ))⁻¹ = algebraMap ℚ (RatFunc ℚ) ((k.factorial : ℚ)⁻¹) := by
    rw [map_inv₀, map_natCast]
  rw [this]
  exact algebraMap_rat_mem_regAt ζ _

/-! ### The exponent `W₀` -/

/-- The coefficients of `W₀`. -/
theorem combAN_coeff_W0 (Ω : Finset Site) (𝔅 : Finset Bond) (S' S : combA_State Ω)
    (ν : Bond →₀ ℕ) [DecidableEq Bond] : MvPowerSeries.coeff ν (combA_W0 Ω 𝔅 S' S) =
      ∑ b ∈ 𝔅, if ν = Finsupp.single b 1 ∧
        (S' : Finset Site) = symmDiff (S : Finset Site) {b.1, b.1 + unitVec b.2} then 1 else 0 := by
  rw [combAN_W0_apply, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mul_ite, mul_one, mul_zero]
  split_ifs with h1 h2 h2
  · rw [MvPowerSeries.coeff_X, ite_eq_left h2.1]
  · rw [MvPowerSeries.coeff_X, ite_eq_right (fun h ↦ h2 ⟨h, h1⟩)]
  · exact absurd h2.2 h1
  · rw [map_zero]

/-- `W₀` is local. -/
theorem combAN_loc_W0 (Ω : Finset Site) (𝔅 : Finset Bond) : combAN_Loc 𝔅 (combA_W0 Ω 𝔅) := by
  classical
  have hex : ∀ S' S ν, MvPowerSeries.coeff ν (combA_W0 Ω 𝔅 S' S) ≠ 0 →
      ∃ b ∈ 𝔅, ν = Finsupp.single b 1 ∧
        (S' : Finset Site) = symmDiff (S : Finset Site) {b.1, b.1 + unitVec b.2} := by
    intro S' S ν hν
    rw [combAN_coeff_W0] at hν
    obtain ⟨b, hb, hb'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hν
    by_cases h : ν = Finsupp.single b 1 ∧
        (S' : Finset Site) = symmDiff (S : Finset Site) {b.1, b.1 + unitVec b.2}
    · exact ⟨b, hb, h⟩
    · simp [h] at hb'
  refine ⟨fun S' S ν hν ↦ ?_, fun S' S ν hν ↦ ?_, fun ν S T S' T' _ hS hT ↦ ?_⟩
  · obtain ⟨b, hb, rfl, -⟩ := hex S' S ν hν
    rw [Finsupp.support_single _ one_ne_zero]
    exact Finset.singleton_subset_iff.mpr hb
  · obtain ⟨b, -, rfl, h⟩ := hex S' S ν hν
    rw [combAN_bdry_single]
    exact h
  · rw [combAN_coeff_W0, combAN_coeff_W0]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hν : ν = Finsupp.single b 1
    · subst hν
      rw [combAN_bdry_single] at hS hT
      simp [hS, hT]
    · simp [hν]

/-- `W₀` has connected support. -/
theorem combAN_conn_W0 (Ω : Finset Site) (𝔅 : Finset Bond) : combAN_Conn (combA_W0 Ω 𝔅) := by
  classical
  intro S' S ν hν
  rw [combAN_coeff_W0] at hν
  obtain ⟨b, _, hb'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hν
  by_cases h : ν = Finsupp.single b 1 ∧
      (S' : Finset Site) = symmDiff (S : Finset Site) {b.1, b.1 + unitVec b.2}
  swap
  · simp [h] at hb'
  rw [h.1, Finsupp.support_single _ one_ne_zero]
  intro x hx y hy
  have hxy : ∀ z ∈ sitesOf {b}, z = b.1 ∨ z = b.1 + unitVec b.2 := by
    intro z hz
    obtain ⟨b', hb', hz'⟩ := (mem_sitesOf_iff _ z).mp hz
    rw [Finset.mem_singleton.mp hb'] at hz'
    rcases hz' with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  have hadj := bondGraph_adj_of_mem (Finset.mem_singleton_self b)
  rcases hxy x hx with rfl | rfl <;> rcases hxy y hy with rfl | rfl
  · exact SimpleGraph.Reachable.refl _
  · exact hadj.reachable
  · exact hadj.reachable.symm
  · exact SimpleGraph.Reachable.refl _

/-- `W₀` is regular. -/
theorem combAN_reg_W0 (ζ : ℂ) (Ω : Finset Site) (𝔅 : Finset Bond) :
    combAN_Reg ζ (combA_W0 Ω 𝔅) := by
  classical
  intro S' S ν
  rw [combAN_coeff_W0]
  refine Subring.sum_mem _ fun b _ ↦ ?_
  split_ifs
  · exact Subring.one_mem _
  · exact Subring.zero_mem _

/-- `W₀` has no constant term. -/
theorem combAN_noConst_W0 (Ω : Finset Site) (𝔅 : Finset Bond) (S' S : combA_State Ω) :
    MvPowerSeries.constantCoeff (combA_W0 Ω 𝔅 S' S) = 0 := by
  classical
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, combAN_coeff_W0]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  rw [ite_eq_right]
  rintro ⟨h, -⟩
  exact Finsupp.single_ne_zero.mpr one_ne_zero h.symm

end Ising3D
