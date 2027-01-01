import Ising.Shared.Anisotropic.NormalForms.Cherry
import Ising.Shared.Anisotropic.NormalForms.TreeGraph
import Ising.Shared.Strips.Bonds.BondAmp

/-!
# The product formula for tree amplitudes (Lemma `aniso:tree-amplitude`)

Let `J` be an all-odd spanning tree of a set `S` of `2r` sites with all degrees `1` or `3`, and
`ζ` a primitive `r`-th root of unity. For a trivalent site `v` and a bond `b` at `v` let
`b_b(v)` be the number of sites of the component of `J ∖ {v}` through `b` (`combA_branch`) and
`t_b(v) = (b_b(v) + 1) / 2`. Then (`combA_treeAmp_product`)

`a_J(ζ) = ∏_{v trivalent} -2 (1 - ζ) / ∏_{b at v} (1 - ζ^{t_b(v)})`,

and every denominator is non-zero: `1 ≤ t_b(v) ≤ r - 1`, `Σ_b t_b(v) = r + 1`
(`combA_branch_t_bounds`).

The proof is by induction over cherries, in a multivariate form (`combA_chainSum_vertWeight`):
for vertex weights `ω` with `∏_{u ∈ S} ω_u = 1` and the weight `w F = ∏_{u ∈ ∂F} ω_u`, the chain
sum of the gains `w/(1 - w)` is `∏_v -2 (1 - ω_v²) / ∏_b (1 - Ω_b(v))`,
`Ω_b(v) = ω_v ∏_{u ∈ branch} ω_u`. Removing a cherry multiplies the chain sum by the cherry
factor (`combA_chainSum_cherry_resonant`), which is the local factor at the cherry vertex; the
other local factors are unchanged when the cherry is contracted to a leaf of weight
`ω_v ω_{ℓ₁} ω_{ℓ₂}` (`combA_cherry_branch_transfer`). The uniform case `ω_u = ζ^{1/2}` gives
the formula. (The manuscript proves it by summing a gap-product identity over local orders; the
induction over cherries replaces that argument.)
-/

open Finset

namespace Ising3D

/-! ### Products over symmetric differences -/

section SymmDiff

variable {K : Type*} [Field K]

/-- Toggling an element `a ∈ A` and an element `c ∉ A` of a finite set. -/
theorem combA_symmDiff_pair_of_mem {A : Finset Site} {a c : Site} (ha : a ∈ A) (hc : c ∉ A) :
    symmDiff A {a, c} = insert c (A.erase a) := by
  have hac : a ≠ c := fun h ↦ hc (h ▸ ha)
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
  by_cases hxa : x = a
  · subst hxa
    simp [ha, hac]
  · by_cases hxc : x = c
    · subst hxc
      simp [hc, hxa]
    · simp [hxa, hxc]

/-- Toggling two elements `a, c ∉ A`. -/
theorem combA_symmDiff_pair_of_notMem {A : Finset Site} {a c : Site} (ha : a ∉ A)
    (hc : c ∉ A) : symmDiff A {a, c} = insert a (insert c A) := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
  by_cases hxa : x = a
  · subst hxa
    simp [ha]
  · by_cases hxc : x = c
    · subst hxc
      simp [hc]
    · simp [hxa, hxc]

/-- Toggling `v` twice and the two new elements `ℓ₁, ℓ₂ ∉ A` once. -/
theorem combA_symmDiff_cherry {A : Finset Site} {v ℓ₁ ℓ₂ : Site} (h₁ : ℓ₁ ∉ A) (h₂ : ℓ₂ ∉ A)
    (hv₁ : v ≠ ℓ₁) (hv₂ : v ≠ ℓ₂) (h₁₂ : ℓ₁ ≠ ℓ₂) :
    symmDiff (symmDiff A {v, ℓ₂}) {v, ℓ₁} = insert ℓ₁ (insert ℓ₂ A) := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
  have k1 : x = ℓ₁ → x ∉ A := fun h ↦ h ▸ h₁
  have k2 : x = ℓ₂ → x ∉ A := fun h ↦ h ▸ h₂
  have k3 : x = v → x ≠ ℓ₁ := fun h h' ↦ hv₁ (h ▸ h')
  have k4 : x = v → x ≠ ℓ₂ := fun h h' ↦ hv₂ (h ▸ h')
  by_cases hA : x ∈ A <;> by_cases hxv : x = v <;> by_cases hx1 : x = ℓ₁ <;>
    by_cases hx2 : x = ℓ₂ <;> simp only [hA, hxv, hx1, hx2] <;> simp_all

end SymmDiff

/-! ### The multivariate weight -/

section VertWeight

variable {K : Type*} [Field K]

/-- The weight `w F = ∏_{u ∈ ∂F} ω_u` of a bond set for vertex weights `ω`. -/
def combA_vertWeight (ω : Site → K) (F : Finset Bond) : K := ∏ u ∈ oddSites F, ω u

/-- The trivalent sites of `J` in `S`. -/
def combA_trivalent (J : Finset Bond) (S : Finset Site) : Finset Site :=
  S.filter fun v ↦ bondDegree J v = 3

/-- The local factor `-2 (1 - ω_v²) / ∏_{b at v} (1 - ω_v ∏_{u ∈ branch(v, b)} ω_u)`. -/
noncomputable def combA_localFactor (ω : Site → K) (J : Finset Bond) (v : Site) : K :=
  -2 * (1 - ω v ^ 2) / ∏ b ∈ combA_incident J v, (1 - ω v * ∏ u ∈ combA_branch J v b, ω u)

variable {J : Finset Bond} {S : Finset Site} {v ℓ₁ ℓ₂ : Site} {e₁ e₂ e₃ : Bond}

/-- Adding the first leaf bond of a cherry to a subset of the reduced tree. -/
theorem combA_vertWeight_insert₁ (hc : combA_IsCherry J S v ℓ₁ ℓ₂ e₁ e₂ e₃) (ω : Site → K)
    (hω : ω v ≠ 0) {F : Finset Bond} (hF : F ⊆ (J.erase e₁).erase e₂) :
    combA_vertWeight ω (insert e₁ F) =
      combA_vertWeight ω F * if e₃ ∈ F then ω ℓ₁ / ω v else ω v * ω ℓ₁ := by
  obtain ⟨⟨-, he₁v⟩, -, -⟩ := (combA_cherry_mem_meets hc)
  obtain ⟨hv, hl₁, -⟩ := combA_cherry_oddSites hc hF
  have he₁F : e₁ ∉ F := fun h ↦ by
    have := hF h
    simp at this
  rw [combA_vertWeight, combA_vertWeight, oddSites_insert _ _ he₁F, combA_ends_eq he₁v,
    hc.far₁]
  split_ifs with h3
  · have hvA := hv.2 h3
    rw [combA_symmDiff_pair_of_mem hvA hl₁, Finset.prod_insert (fun h ↦ hl₁
      (Finset.mem_of_mem_erase h)), ← Finset.mul_prod_erase _ _ hvA]
    field_simp
  · have hvA : v ∉ oddSites F := fun h ↦ h3 (hv.1 h)
    rw [combA_symmDiff_pair_of_notMem hvA hl₁, Finset.prod_insert (by simp [hvA, hc.v_ne_ℓ₁]),
      Finset.prod_insert hl₁]
    ring

/-- Adding the second leaf bond of a cherry to a subset of the reduced tree. -/
theorem combA_vertWeight_insert₂ (hc : combA_IsCherry J S v ℓ₁ ℓ₂ e₁ e₂ e₃) (ω : Site → K)
    (hω : ω v ≠ 0) {F : Finset Bond} (hF : F ⊆ (J.erase e₁).erase e₂) :
    combA_vertWeight ω (insert e₂ F) =
      combA_vertWeight ω F * if e₃ ∈ F then ω ℓ₂ / ω v else ω v * ω ℓ₂ := by
  obtain ⟨-, ⟨-, he₂v⟩, -⟩ := (combA_cherry_mem_meets hc)
  obtain ⟨hv, -, hl₂⟩ := combA_cherry_oddSites hc hF
  have he₂F : e₂ ∉ F := fun h ↦ by
    have := hF h
    simp at this
  rw [combA_vertWeight, combA_vertWeight, oddSites_insert _ _ he₂F, combA_ends_eq he₂v,
    hc.far₂]
  split_ifs with h3
  · have hvA := hv.2 h3
    rw [combA_symmDiff_pair_of_mem hvA hl₂, Finset.prod_insert (fun h ↦ hl₂
      (Finset.mem_of_mem_erase h)), ← Finset.mul_prod_erase _ _ hvA]
    field_simp
  · have hvA : v ∉ oddSites F := fun h ↦ h3 (hv.1 h)
    rw [combA_symmDiff_pair_of_notMem hvA hl₂, Finset.prod_insert (by simp [hvA, hc.v_ne_ℓ₂]),
      Finset.prod_insert hl₂]
    ring

/-- Adding both leaf bonds of a cherry to a subset of the reduced tree. -/
theorem combA_vertWeight_insert₁₂ (hc : combA_IsCherry J S v ℓ₁ ℓ₂ e₁ e₂ e₃) (ω : Site → K)
    {F : Finset Bond} (hF : F ⊆ (J.erase e₁).erase e₂) :
    combA_vertWeight ω (insert e₁ (insert e₂ F)) = combA_vertWeight ω F * (ω ℓ₁ * ω ℓ₂) := by
  obtain ⟨⟨-, he₁v⟩, ⟨-, he₂v⟩, -⟩ := (combA_cherry_mem_meets hc)
  obtain ⟨-, hl₁, hl₂⟩ := combA_cherry_oddSites hc hF
  have he₂F : e₂ ∉ F := fun h ↦ by
    have := hF h
    simp at this
  have he₁F : e₁ ∉ insert e₂ F := by
    rw [Finset.mem_insert, not_or]
    exact ⟨hc.e₁_ne_e₂, fun h ↦ by have := hF h; simp at this⟩
  rw [combA_vertWeight, combA_vertWeight, oddSites_insert _ _ he₁F, oddSites_insert _ _ he₂F,
    combA_ends_eq he₁v, combA_ends_eq he₂v, hc.far₁, hc.far₂,
    combA_symmDiff_cherry hl₁ hl₂ hc.v_ne_ℓ₁ hc.v_ne_ℓ₂ hc.ℓ₁_ne_ℓ₂,
    Finset.prod_insert (by simp [hl₁, hc.ℓ₁_ne_ℓ₂]), Finset.prod_insert hl₂]
  ring

/-- The weight of a subset of the reduced tree for the contracted weights
`ω' = ω[v ↦ ω_v ω_{ℓ₁} ω_{ℓ₂}]`. -/
theorem combA_vertWeight_update (hc : combA_IsCherry J S v ℓ₁ ℓ₂ e₁ e₂ e₃) (ω : Site → K)
    {F : Finset Bond} (hF : F ⊆ (J.erase e₁).erase e₂) :
    combA_vertWeight (Function.update ω v (ω v * ω ℓ₁ * ω ℓ₂)) F =
      combA_vertWeight ω F * if e₃ ∈ F then ω ℓ₁ * ω ℓ₂ else 1 := by
  obtain ⟨hv, -, -⟩ := combA_cherry_oddSites hc hF
  rw [combA_vertWeight, combA_vertWeight]
  split_ifs with h3
  · have hvA := hv.2 h3
    rw [Finset.prod_update_of_mem hvA, ← Finset.mul_prod_erase _ _ hvA,
      Finset.sdiff_singleton_eq_erase]
    ring
  · have hvA : v ∉ oddSites F := fun h ↦ h3 (hv.1 h)
    rw [Finset.prod_update_of_notMem hvA, mul_one]

end VertWeight


/-! ### The multivariate product formula -/

section Product

variable {K : Type*} [Field K]

/-- The weight of the empty bond set is `1`. -/
theorem combA_vertWeight_empty (ω : Site → K) : combA_vertWeight ω ∅ = 1 := by
  simp [combA_vertWeight, oddSites_empty]

variable {J : Finset Bond} {S : Finset Site} {v ℓ₁ ℓ₂ : Site} {e₁ e₂ e₃ : Bond}

/-- The local factor at the cherry vertex is the cherry factor. -/
theorem combA_localFactor_cherry (hJ : IsOddSpanTree J S)
    (hc : combA_IsCherry J S v ℓ₁ ℓ₂ e₁ e₂ e₃) (ω : Site → K) (hprod : ∏ u ∈ S, ω u = 1)
    (hA : ω v * ω ℓ₁ ≠ 1) (hB : ω v * ω ℓ₂ ≠ 1) (hC : ω ℓ₁ * ω ℓ₂ ≠ 1) :
    combA_localFactor ω J v = combA_cherryFactor (ω v) (ω ℓ₁) (ω ℓ₂) := by
  obtain ⟨h1, h2, h3⟩ := combA_cherry_branch_self hJ hc
  set R := ∏ u ∈ ((S.erase v).erase ℓ₁).erase ℓ₂, ω u
  have hℓ₁S : ℓ₁ ∈ S.erase v := Finset.mem_erase.2 ⟨hc.v_ne_ℓ₁.symm, hc.mem_ℓ₁⟩
  have hℓ₂S : ℓ₂ ∈ (S.erase v).erase ℓ₁ :=
    Finset.mem_erase.2 ⟨hc.ℓ₁_ne_ℓ₂.symm, Finset.mem_erase.2 ⟨hc.v_ne_ℓ₂.symm, hc.mem_ℓ₂⟩⟩
  have hR : ω v * ω ℓ₁ * ω ℓ₂ * R = 1 := by
    rw [← hprod, ← Finset.mul_prod_erase _ _ hc.mem_v, ← Finset.mul_prod_erase _ _ hℓ₁S,
      ← Finset.mul_prod_erase _ _ hℓ₂S]
    ring
  have hpR : (1 - ω v * R) ≠ 0 := by
    intro h0
    apply hC
    linear_combination hR + ω ℓ₁ * ω ℓ₂ * h0
  have h1A : (1 - ω v * ω ℓ₁) ≠ 0 := sub_ne_zero.mpr (Ne.symm hA)
  have h1B : (1 - ω v * ω ℓ₂) ≠ 0 := sub_ne_zero.mpr (Ne.symm hB)
  have h1C : (1 - ω ℓ₁ * ω ℓ₂) ≠ 0 := sub_ne_zero.mpr (Ne.symm hC)
  rw [combA_localFactor, hc.incident_v,
    Finset.prod_insert (by simp [hc.e₁_ne_e₂, hc.e₁_ne_e₃]), Finset.prod_pair hc.e₂_ne_e₃,
    h1, h2, h3, Finset.prod_singleton, Finset.prod_singleton, combA_cherryFactor,
    div_eq_div_iff (mul_ne_zero h1A (mul_ne_zero h1B hpR))
      (mul_ne_zero (mul_ne_zero h1A h1B) h1C)]
  linear_combination (2 * (1 - ω v ^ 2) * (1 - ω v * ω ℓ₁) * (1 - ω v * ω ℓ₂)) * hR

/-- A bond set strictly between: the leaf bonds of a cherry added to a proper subset of the
reduced tree give a proper subset of `J`. -/
theorem combA_cherry_insert_ssubset (hc : combA_IsCherry J S v ℓ₁ ℓ₂ e₁ e₂ e₃)
    {C : Finset Bond} (hC : C ⊂ (J.erase e₁).erase e₂) : insert e₁ (insert e₂ C) ⊂ J := by
  obtain ⟨⟨he₁J, -⟩, ⟨he₂J, -⟩, -⟩ := (combA_cherry_mem_meets hc)
  obtain ⟨a, haJ', haC⟩ := Finset.exists_of_ssubset hC
  simp only [Finset.mem_erase] at haJ'
  refine Finset.ssubset_iff_subset_ne.2 ⟨?_, fun h ↦ ?_⟩
  · intro b hb
    simp only [Finset.mem_insert] at hb
    rcases hb with rfl | rfl | hb
    · exact he₁J
    · exact he₂J
    · have := hC.subset hb
      simp only [Finset.mem_erase] at this
      exact this.2.2
  · have : a ∈ insert e₁ (insert e₂ C) := h ▸ haJ'.2.2
    simp only [Finset.mem_insert] at this
    rcases this with h1 | h1 | h1
    · exact haJ'.2.1 h1
    · exact haJ'.1 h1
    · exact haC h1

/-- **Tree-amplitude product formula, multivariate form.** Let `J` be an all-odd spanning tree of
`S` with all degrees at most `3`, and `ω` non-zero vertex weights with `∏_{u ∈ S} ω_u = 1` such
that no non-empty proper subset `C ⊂ J` has weight `w C = ∏_{u ∈ ∂C} ω_u` equal to `1`. Then the
chain sum of the gains `w/(1 - w)` is `∏_{v trivalent} -2 (1 - ω_v²) / ∏_{b at v} (1 - Ω_b(v))`,
`Ω_b(v) = ω_v ∏_{u ∈ branch(v, b)} ω_u`. -/
theorem combA_chainSum_vertWeight : ∀ (n : ℕ) (J : Finset Bond) (S : Finset Site),
    S.card = n → IsOddSpanTree J S → (∀ v ∈ S, bondDegree J v ≤ 3) → ∀ ω : Site → K,
    (∀ u ∈ S, ω u ≠ 0) → ∏ u ∈ S, ω u = 1 →
    (∀ C, C ⊂ J → C ≠ ∅ → combA_vertWeight ω C ≠ 1) →
    chainSum (chainGain (combA_vertWeight ω)) J =
      ∏ v ∈ combA_trivalent J S, combA_localFactor ω J v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro J S hn hJ hdeg ω hω hprod hnd
  classical
  by_cases hS : S.card < 4
  · have hJc := hJ.2.1
    have heven : Even S.card := hJ.2.2 ▸ card_oddSites_even J
    have hS2 : S.card = 2 := by
      obtain ⟨k, hk⟩ := heven
      omega
    have hJ1 : J.card = 1 := by omega
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hJ1
    rw [chainSum_singleton]
    have hemp : combA_trivalent {b} S = ∅ := by
      rw [combA_trivalent, Finset.filter_eq_empty_iff]
      intro x _ h3
      have : bondDegree {b} x ≤ 1 := (Finset.card_filter_le _ _).trans (by simp)
      omega
    rw [hemp, Finset.prod_empty]
  push Not at hS
  obtain ⟨v, ℓ₁, ℓ₂, e₁, e₂, e₃, hc⟩ := combA_exists_cherry hJ hdeg hS
  obtain ⟨⟨he₁J, he₁v⟩, ⟨he₂J, he₂v⟩, ⟨he₃J, he₃v⟩⟩ := (combA_cherry_mem_meets hc)
  set J' := (J.erase e₁).erase e₂ with hJ'def
  set S' := (S.erase ℓ₁).erase ℓ₂ with hS'def
  set ω' := Function.update ω v (ω v * ω ℓ₁ * ω ℓ₂) with hω'def
  set w := combA_vertWeight ω
  have hJ' : IsOddSpanTree J' S' := combA_cherry_isOddSpanTree hJ hc
  have hJeq : insert e₁ (insert e₂ J') = J := by
    rw [Finset.insert_erase (Finset.mem_erase.2 ⟨hc.e₁_ne_e₂.symm, he₂J⟩),
      Finset.insert_erase he₁J]
  have he₃J' : e₃ ∈ J' :=
    Finset.mem_erase.2 ⟨hc.e₂_ne_e₃.symm, Finset.mem_erase.2 ⟨hc.e₁_ne_e₃.symm, he₃J⟩⟩
  have he₁J' : e₁ ∉ J' := fun h ↦ by simp [J'] at h
  have he₂J' : e₂ ∉ J' := fun h ↦ by simp [J'] at h
  have hωv : ω v ≠ 0 := hω v hc.mem_v
  have hvS' : v ∈ S' :=
    Finset.mem_erase.2 ⟨hc.v_ne_ℓ₂, Finset.mem_erase.2 ⟨hc.v_ne_ℓ₁, hc.mem_v⟩⟩
  have hℓ₂S : ℓ₂ ∈ S.erase ℓ₁ := Finset.mem_erase.2 ⟨hc.ℓ₁_ne_ℓ₂.symm, hc.mem_ℓ₂⟩
  have hprodS : ω ℓ₁ * ω ℓ₂ * ∏ u ∈ S', ω u = 1 := by
    rw [← hprod, ← Finset.mul_prod_erase _ _ hc.mem_ℓ₁, ← Finset.mul_prod_erase _ _ hℓ₂S]
    ring
  have hres : w J' * (ω ℓ₁ * ω ℓ₂) = 1 := by
    simp only [w, combA_vertWeight, hJ'.2.2]
    linear_combination hprodS
  -- the cherry identity
  have hcherry := combA_chainSum_cherry_resonant w (combA_vertWeight_empty ω) (T := J')
    (ω v) (ω ℓ₁) (ω ℓ₂) hωv he₃J' he₁J' he₂J' hc.e₁_ne_e₂
    (fun F hF ↦ combA_vertWeight_insert₁ hc ω hωv hF)
    (fun F hF ↦ combA_vertWeight_insert₂ hc ω hωv hF)
    (fun F hF ↦ combA_vertWeight_insert₁₂ hc ω hF) (by rw [hJeq]; exact hnd) hres
  rw [hJeq] at hcherry
  have hM : chainSum (chainGain fun F ↦ w F * if e₃ ∈ F then ω ℓ₁ * ω ℓ₂ else 1) J' =
      chainSum (chainGain (combA_vertWeight ω')) J' :=
    chainSum_congr fun F hF _ ↦ by
      simp only [chainGain, w, ω', combA_vertWeight_update hc ω hF.subset]
  -- the hypotheses for the reduced tree
  have hdeg' : ∀ x ∈ S', bondDegree J' x ≤ 3 := by
    intro x hx
    have hxS : x ∈ S := (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).2
    refine le_trans ?_ (hdeg x hxS)
    exact Finset.card_le_card (Finset.filter_subset_filter _
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
  have hω' : ∀ u ∈ S', ω' u ≠ 0 := by
    intro u hu
    have huS : u ∈ S := (Finset.mem_erase.1 (Finset.mem_erase.1 hu).2).2
    by_cases huv : u = v
    · subst huv
      simp only [ω', Function.update_self]
      exact mul_ne_zero (mul_ne_zero hωv (hω _ hc.mem_ℓ₁)) (hω _ hc.mem_ℓ₂)
    · simp only [ω', Function.update_of_ne huv]
      exact hω u huS
  have hprod' : ∏ u ∈ S', ω' u = 1 := by
    rw [Finset.prod_update_of_mem hvS', Finset.sdiff_singleton_eq_erase, ← hprodS,
      ← Finset.mul_prod_erase _ _ hvS']
    ring
  have hnd' : ∀ C, C ⊂ J' → C ≠ ∅ → combA_vertWeight ω' C ≠ 1 := by
    intro C hC hne
    rw [combA_vertWeight_update hc ω hC.subset]
    split_ifs with h3
    · rw [← combA_vertWeight_insert₁₂ hc ω hC.subset]
      exact hnd _ (combA_cherry_insert_ssubset hc hC) (Finset.insert_nonempty _ _).ne_empty
    · rw [mul_one]
      exact hnd C (hC.trans_subset ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
        hne
  have hS'card : S'.card < n := by
    rw [← hn, Finset.card_erase_of_mem hℓ₂S, Finset.card_erase_of_mem hc.mem_ℓ₁]
    omega
  have hIH := ih S'.card hS'card J' S' rfl hJ' hdeg' ω' hω' hprod' hnd'
  -- the local factor at the cherry vertex
  have hssJ : ∀ B : Finset Bond, B ⊆ J → e₃ ∉ B → B ⊂ J := fun B hB h3 ↦
    Finset.ssubset_iff_subset_ne.2 ⟨hB, fun h ↦ h3 (h ▸ he₃J)⟩
  have hA : ω v * ω ℓ₁ ≠ 1 := by
    have h := combA_vertWeight_insert₁ hc ω hωv (Finset.empty_subset J')
    simp only [Finset.notMem_empty, ↓reduceIte, combA_vertWeight_empty, one_mul] at h
    rw [← h]
    refine hnd _ (hssJ _ (by simp [he₁J]) (by simp [hc.e₁_ne_e₃.symm])) (by simp)
  have hB : ω v * ω ℓ₂ ≠ 1 := by
    have h := combA_vertWeight_insert₂ hc ω hωv (Finset.empty_subset J')
    simp only [Finset.notMem_empty, ↓reduceIte, combA_vertWeight_empty, one_mul] at h
    rw [← h]
    refine hnd _ (hssJ _ (by simp [he₂J]) (by simp [hc.e₂_ne_e₃.symm])) (by simp)
  have hC : ω ℓ₁ * ω ℓ₂ ≠ 1 := by
    have h := combA_vertWeight_insert₁₂ hc ω (Finset.empty_subset J')
    rw [combA_vertWeight_empty, one_mul] at h
    rw [← h]
    refine hnd _ (hssJ _ ?_ ?_) (by simp)
    · intro b hb
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hb
      rcases hb with rfl | rfl
      · exact he₁J
      · exact he₂J
    · simp [hc.e₁_ne_e₃.symm, hc.e₂_ne_e₃.symm]
  have hlf := combA_localFactor_cherry hJ hc ω hprod hA hB hC
  -- the trivalent sites
  have hleaf₁ : bondDegree J ℓ₁ ≤ 1 := by
    rw [← combA_card_incident]
    refine Finset.card_le_one.2 fun a ha b hb ↦ ?_
    rw [combA_mem_incident] at ha hb
    rw [hc.leaf₁ a ha.1 ha.2, hc.leaf₁ b hb.1 hb.2]
  have hleaf₂ : bondDegree J ℓ₂ ≤ 1 := by
    rw [← combA_card_incident]
    refine Finset.card_le_one.2 fun a ha b hb ↦ ?_
    rw [combA_mem_incident] at ha hb
    rw [hc.leaf₂ a ha.1 ha.2, hc.leaf₂ b hb.1 hb.2]
  have hv1 : bondDegree J' v = 1 := by
    rw [← combA_card_incident, combA_cherry_incident_v hc, Finset.card_singleton]
  have htriv : combA_trivalent J S = insert v (combA_trivalent J' S') := by
    ext x
    simp only [combA_trivalent, hS'def, Finset.mem_insert, Finset.mem_filter, Finset.mem_erase]
    by_cases hxv : x = v
    · subst hxv
      simp [hc.mem_v, (combA_cherry_bondDegree_v hc)]
    by_cases hx₁ : x = ℓ₁
    · subst hx₁
      have h3 : bondDegree J x ≠ 3 := by omega
      simp [h3, hxv]
    by_cases hx₂ : x = ℓ₂
    · subst hx₂
      have h3 : bondDegree J x ≠ 3 := by omega
      simp [h3, hxv]
    have hinc := combA_cherry_incident hc hxv hx₁ hx₂
    rw [← combA_card_incident, ← combA_card_incident, hJ'def, hinc]
    simp [hxv, hx₁, hx₂]
  have hvtriv : v ∉ combA_trivalent J' S' := by
    simp only [combA_trivalent, Finset.mem_filter, hv1]
    omega
  -- the other local factors are unchanged
  rw [hcherry, hM, hIH, ← hlf, htriv, Finset.prod_insert hvtriv]
  congr 1
  refine Finset.prod_congr rfl fun x hx ↦ ?_
  obtain ⟨hxS', -⟩ := Finset.mem_filter.1 hx
  have hxv : x ≠ v := fun h ↦ hvtriv (h ▸ hx)
  obtain ⟨hx₂, hx₁, -⟩ : x ≠ ℓ₂ ∧ x ≠ ℓ₁ ∧ x ∈ S := by
    simpa [S'] using hxS'
  have hinc := combA_cherry_incident hc hxv hx₁ hx₂
  rw [combA_localFactor, combA_localFactor, hinc]
  have hωx : ω' x = ω x := Function.update_of_ne hxv _ _
  rw [hωx]
  congr 1
  refine Finset.prod_congr rfl fun b hb ↦ ?_
  congr 2
  rw [combA_cherry_branch_transfer hJ hc hxv hx₁ hx₂ hb, ← hJ'def]
  have hsub : combA_branch J' x b ⊆ S' := by
    intro y hy
    rw [← sitesOf_eq_of_isOddSpanTree hJ']
    exact (Finset.mem_filter.1 hy).1
  have hl₁ : ℓ₁ ∉ combA_branch J' x b := fun h ↦ by
    have := hsub h
    simp [S'] at this
  have hl₂ : ℓ₂ ∉ combA_branch J' x b := fun h ↦ by
    have := hsub h
    simp [S'] at this
  split_ifs with hv
  · rw [Finset.prod_insert (by simp [hl₁, hc.ℓ₁_ne_ℓ₂]), Finset.prod_insert hl₂,
      Finset.prod_update_of_mem hv, Finset.sdiff_singleton_eq_erase,
      ← Finset.mul_prod_erase _ ω hv]
    ring
  · rw [Finset.prod_update_of_notMem hv]

end Product


/-! ### Branch sizes -/

section Branches

variable {J : Finset Bond} {S : Finset Site} {v ℓ₁ ℓ₂ : Site} {e₁ e₂ e₃ : Bond}

/-- The trivalent sites after removing a cherry: those of `J` other than the cherry vertex. -/
theorem combA_cherry_trivalent (hc : combA_IsCherry J S v ℓ₁ ℓ₂ e₁ e₂ e₃) :
    combA_trivalent J S =
        insert v (combA_trivalent ((J.erase e₁).erase e₂) ((S.erase ℓ₁).erase ℓ₂)) ∧
      v ∉ combA_trivalent ((J.erase e₁).erase e₂) ((S.erase ℓ₁).erase ℓ₂) := by
  have hleaf₁ : bondDegree J ℓ₁ ≤ 1 := by
    rw [← combA_card_incident]
    refine Finset.card_le_one.2 fun a ha b hb ↦ ?_
    rw [combA_mem_incident] at ha hb
    rw [hc.leaf₁ a ha.1 ha.2, hc.leaf₁ b hb.1 hb.2]
  have hleaf₂ : bondDegree J ℓ₂ ≤ 1 := by
    rw [← combA_card_incident]
    refine Finset.card_le_one.2 fun a ha b hb ↦ ?_
    rw [combA_mem_incident] at ha hb
    rw [hc.leaf₂ a ha.1 ha.2, hc.leaf₂ b hb.1 hb.2]
  have hv1 : bondDegree ((J.erase e₁).erase e₂) v = 1 := by
    rw [← combA_card_incident, combA_cherry_incident_v hc, Finset.card_singleton]
  refine ⟨?_, ?_⟩
  · ext x
    simp only [combA_trivalent, Finset.mem_insert, Finset.mem_filter, Finset.mem_erase]
    by_cases hxv : x = v
    · subst hxv
      simp [hc.mem_v, (combA_cherry_bondDegree_v hc)]
    by_cases hx₁ : x = ℓ₁
    · subst hx₁
      have h3 : bondDegree J x ≠ 3 := by omega
      simp [h3, hxv]
    by_cases hx₂ : x = ℓ₂
    · subst hx₂
      have h3 : bondDegree J x ≠ 3 := by omega
      simp [h3, hxv]
    have hinc := combA_cherry_incident hc hxv hx₁ hx₂
    rw [← combA_card_incident, ← combA_card_incident, hinc]
    simp [hxv, hx₁, hx₂]
  · simp only [combA_trivalent, Finset.mem_filter, hv1]
    omega

/-- The branches lie in `S`. -/
theorem combA_branch_subset (hJ : IsOddSpanTree J S) (x : Site) (b : Bond) :
    combA_branch J x b ⊆ S := by
  classical
  intro y hy
  rw [← sitesOf_eq_of_isOddSpanTree hJ]
  exact (Finset.mem_filter.1 hy).1

/-- **The branches at a trivalent site.** In an all-odd spanning tree of `S` with all degrees at
most `3`, the branches at a trivalent site `x` have an odd number of sites, do not contain `x`,
and every other site of `S` lies in exactly one of them. -/
theorem combA_branch_props : ∀ (n : ℕ) (J : Finset Bond) (S : Finset Site), S.card = n →
    IsOddSpanTree J S → (∀ v ∈ S, bondDegree J v ≤ 3) → ∀ x ∈ combA_trivalent J S,
    (∀ b ∈ combA_incident J x, Odd (combA_branch J x b).card ∧ x ∉ combA_branch J x b) ∧
      ∀ z ∈ S, z ≠ x → ∃! b, b ∈ combA_incident J x ∧ z ∈ combA_branch J x b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro J S hn hJ hdeg x hx
  classical
  by_cases hS : S.card < 4
  · exfalso
    have hJc := hJ.2.1
    have h3 := (Finset.mem_filter.1 hx).2
    have : bondDegree J x ≤ J.card := Finset.card_filter_le _ _
    have heven : Even S.card := hJ.2.2 ▸ card_oddSites_even J
    obtain ⟨k, hk⟩ := heven
    omega
  push Not at hS
  obtain ⟨v, ℓ₁, ℓ₂, e₁, e₂, e₃, hc⟩ := combA_exists_cherry hJ hdeg hS
  obtain ⟨⟨he₁J, he₁v⟩, ⟨he₂J, he₂v⟩, ⟨he₃J, he₃v⟩⟩ := (combA_cherry_mem_meets hc)
  have hJ' := combA_cherry_isOddSpanTree hJ hc
  obtain ⟨htriv, hvtriv⟩ := combA_cherry_trivalent hc
  have hdeg' : ∀ y ∈ (S.erase ℓ₁).erase ℓ₂, bondDegree ((J.erase e₁).erase e₂) y ≤ 3 := by
    intro y hy
    have hyS : y ∈ S := (Finset.mem_erase.1 (Finset.mem_erase.1 hy).2).2
    refine le_trans ?_ (hdeg y hyS)
    exact Finset.card_le_card (Finset.filter_subset_filter _
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
  have hℓ₂S : ℓ₂ ∈ S.erase ℓ₁ := Finset.mem_erase.2 ⟨hc.ℓ₁_ne_ℓ₂.symm, hc.mem_ℓ₂⟩
  have hS'card : ((S.erase ℓ₁).erase ℓ₂).card < n := by
    rw [← hn, Finset.card_erase_of_mem hℓ₂S, Finset.card_erase_of_mem hc.mem_ℓ₁]
    omega
  rw [htriv, Finset.mem_insert] at hx
  rcases hx with rfl | hx'
  · -- the cherry vertex
    obtain ⟨h1, h2, h3⟩ := combA_cherry_branch_self hJ hc
    have heven : Even S.card := hJ.2.2 ▸ card_oddSites_even J
    have hcard3 : (((S.erase x).erase ℓ₁).erase ℓ₂).card = S.card - 3 := by
      rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_erase_of_mem hc.mem_v]
      · omega
      · exact Finset.mem_erase.2 ⟨hc.v_ne_ℓ₁.symm, hc.mem_ℓ₁⟩
      · exact Finset.mem_erase.2 ⟨hc.ℓ₁_ne_ℓ₂.symm,
          Finset.mem_erase.2 ⟨hc.v_ne_ℓ₂.symm, hc.mem_ℓ₂⟩⟩
    refine ⟨fun b hb ↦ ?_, fun z hz hzx ↦ ?_⟩
    · rw [hc.incident_v] at hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl
      · rw [h1]
        exact ⟨by simp, by simp [hc.v_ne_ℓ₁]⟩
      · rw [h2]
        exact ⟨by simp, by simp [hc.v_ne_ℓ₂]⟩
      · rw [h3, hcard3]
        refine ⟨?_, by simp⟩
        obtain ⟨k, hk⟩ := heven
        exact ⟨k - 2, by omega⟩
    · rw [hc.incident_v]
      by_cases hz₁ : z = ℓ₁
      · subst hz₁
        refine ⟨e₁, ⟨by simp, by rw [h1]; simp⟩, ?_⟩
        rintro b ⟨hb, hzb⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl
        · rfl
        · rw [h2, Finset.mem_singleton] at hzb
          exact absurd hzb hc.ℓ₁_ne_ℓ₂
        · rw [h3] at hzb
          simp at hzb
      by_cases hz₂ : z = ℓ₂
      · subst hz₂
        refine ⟨e₂, ⟨by simp, by rw [h2]; simp⟩, ?_⟩
        rintro b ⟨hb, hzb⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl
        · rw [h1, Finset.mem_singleton] at hzb
          exact absurd hzb.symm hc.ℓ₁_ne_ℓ₂
        · rfl
        · rw [h3] at hzb
          simp at hzb
      refine ⟨e₃, ⟨by simp, by rw [h3]; simp [hz, hzx, hz₁, hz₂]⟩, ?_⟩
      rintro b ⟨hb, hzb⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl
      · rw [h1, Finset.mem_singleton] at hzb
        exact absurd hzb hz₁
      · rw [h2, Finset.mem_singleton] at hzb
        exact absurd hzb hz₂
      · rfl
  · -- another trivalent site
    have hxv : x ≠ v := fun h ↦ hvtriv (h ▸ hx')
    obtain ⟨hx₂, hx₁, hxS⟩ : x ≠ ℓ₂ ∧ x ≠ ℓ₁ ∧ x ∈ S := by
      simpa using (Finset.mem_filter.1 hx').1
    obtain ⟨IH1, IH2⟩ := ih _ hS'card _ _ rfl hJ' hdeg' x hx'
    have hinc := combA_cherry_incident hc hxv hx₁ hx₂
    have hsub := combA_branch_subset hJ' x
    have hl : ∀ b, ℓ₁ ∉ combA_branch ((J.erase e₁).erase e₂) x b ∧
        ℓ₂ ∉ combA_branch ((J.erase e₁).erase e₂) x b := fun b ↦
      ⟨fun h ↦ by have := hsub b h; simp at this, fun h ↦ by have := hsub b h; simp at this⟩
    have hvS' : v ∈ (S.erase ℓ₁).erase ℓ₂ :=
      Finset.mem_erase.2 ⟨hc.v_ne_ℓ₂, Finset.mem_erase.2 ⟨hc.v_ne_ℓ₁, hc.mem_v⟩⟩
    refine ⟨fun b hb ↦ ?_, fun z hz hzx ↦ ?_⟩
    · rw [← hinc] at hb
      obtain ⟨hodd, hxb⟩ := IH1 b hb
      rw [combA_cherry_branch_transfer hJ hc hxv hx₁ hx₂ (hinc ▸ hb)]
      split_ifs with hvb
      · rw [Finset.card_insert_of_notMem (by simp [(hl b).1, hc.ℓ₁_ne_ℓ₂]),
          Finset.card_insert_of_notMem (hl b).2]
        refine ⟨by obtain ⟨k, hk⟩ := hodd; exact ⟨k + 1, by omega⟩, ?_⟩
        simp [hxb, hx₁, hx₂]
      · exact ⟨hodd, hxb⟩
    · have key : ∀ b ∈ combA_incident J x, (z ∈ combA_branch J x b ↔
          (if z = ℓ₁ ∨ z = ℓ₂ then v else z) ∈ combA_branch ((J.erase e₁).erase e₂) x b) := by
        intro b hb
        rw [combA_cherry_branch_transfer hJ hc hxv hx₁ hx₂ hb]
        by_cases hzl : z = ℓ₁ ∨ z = ℓ₂
        · simp only [hzl, ↓reduceIte]
          split_ifs with hvb
          · simp only [hvb, iff_true, Finset.mem_insert]
            rcases hzl with h | h <;> simp [h]
          · simp only [hvb, iff_false]
            rcases hzl with h | h <;> rw [h] <;> simp [hl b]
        · simp only [hzl, ↓reduceIte]
          push Not at hzl
          split_ifs with hvb <;> simp [hzl.1, hzl.2]
      have hz' : (if z = ℓ₁ ∨ z = ℓ₂ then v else z) ∈ (S.erase ℓ₁).erase ℓ₂ ∧
          (if z = ℓ₁ ∨ z = ℓ₂ then v else z) ≠ x := by
        split_ifs with hzl
        · exact ⟨hvS', Ne.symm hxv⟩
        · push Not at hzl
          exact ⟨by simp [hzl.1, hzl.2, hz], hzx⟩
      obtain ⟨b, ⟨hb, hzb⟩, huniq⟩ := IH2 _ hz'.1 hz'.2
      rw [hinc] at hb
      refine ⟨b, ⟨hb, (key b hb).2 hzb⟩, fun b' ⟨hb', hzb'⟩ ↦ huniq b' ⟨hinc ▸ hb', ?_⟩⟩
      exact (key b' hb').1 hzb'

/-- The branch sizes at a trivalent site add up to `|S| - 1`. -/
theorem combA_branch_card_sum {J : Finset Bond} {S : Finset Site} (hJ : IsOddSpanTree J S)
    (hdeg : ∀ v ∈ S, bondDegree J v ≤ 3) {x : Site} (hx : x ∈ combA_trivalent J S) :
    ∑ b ∈ combA_incident J x, (combA_branch J x b).card = S.card - 1 := by
  classical
  obtain ⟨h1, h2⟩ := combA_branch_props _ J S rfl hJ hdeg x hx
  have hxS : x ∈ S := (Finset.mem_filter.1 hx).1
  have hU : (combA_incident J x).biUnion (fun b ↦ combA_branch J x b) = S.erase x := by
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_erase]
    constructor
    · rintro ⟨b, hb, hzb⟩
      exact ⟨fun h ↦ (h1 b hb).2 (h ▸ hzb), combA_branch_subset hJ x b hzb⟩
    · rintro ⟨hzx, hzS⟩
      obtain ⟨b, ⟨hb, hzb⟩, -⟩ := h2 z hzS hzx
      exact ⟨b, hb, hzb⟩
  have hdisj : Set.PairwiseDisjoint (↑(combA_incident J x)) (fun b ↦ combA_branch J x b) := by
    intro b hb b' hb' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz hz'
    have hzS := combA_branch_subset hJ x b hz
    have hzx : z ≠ x := fun h ↦ (h1 b hb).2 (h ▸ hz)
    obtain ⟨c, -, huniq⟩ := h2 z hzS hzx
    exact hne ((huniq b ⟨hb, hz⟩).trans (huniq b' ⟨hb', hz'⟩).symm)
  rw [← Finset.card_biUnion hdisj, hU, Finset.card_erase_of_mem hxS]

end Branches


/-! ### The uniform case: the manuscript's formula -/

section Uniform

/-- The branch parameters `t_b(v) = (b_b(v) + 1)/2` at a trivalent site of an all-odd tree on
`2r` sites satisfy `2 t_b(v) = b_b(v) + 1`, `1 ≤ t_b(v) ≤ r - 1` and `Σ_b t_b(v) = r + 1`. -/
theorem combA_branch_t_bounds {J : Finset Bond} {S : Finset Site} {r : ℕ}
    (hJ : IsOddSpanTree J S) (hS : S.card = 2 * r) (hdeg : ∀ v ∈ S, bondDegree J v ≤ 3)
    {v : Site} (hv : v ∈ combA_trivalent J S) :
    (∀ b ∈ combA_incident J v, 2 * (((combA_branch J v b).card + 1) / 2) =
        (combA_branch J v b).card + 1 ∧
      1 ≤ ((combA_branch J v b).card + 1) / 2 ∧ ((combA_branch J v b).card + 1) / 2 ≤ r - 1) ∧
      ∑ b ∈ combA_incident J v, ((combA_branch J v b).card + 1) / 2 = r + 1 := by
  obtain ⟨h1, -⟩ := combA_branch_props _ J S rfl hJ hdeg v hv
  have hsum := combA_branch_card_sum hJ hdeg hv
  have h3 : (combA_incident J v).card = 3 := (Finset.mem_filter.1 hv).2
  have hodd : ∀ b ∈ combA_incident J v, 2 * (((combA_branch J v b).card + 1) / 2) =
      (combA_branch J v b).card + 1 := fun b hb ↦ by
    obtain ⟨k, hk⟩ := (h1 b hb).1
    omega
  refine ⟨fun b hb ↦ ⟨hodd b hb, ?_, ?_⟩, ?_⟩
  · obtain ⟨k, hk⟩ := (h1 b hb).1
    omega
  · have hrest : 2 ≤ ∑ b' ∈ (combA_incident J v).erase b, (combA_branch J v b').card := by
      have hc2 : ((combA_incident J v).erase b).card = 2 := by
        rw [Finset.card_erase_of_mem hb, h3]
      calc 2 = ((combA_incident J v).erase b).card • 1 := by rw [hc2]; rfl
        _ ≤ _ := Finset.card_nsmul_le_sum _ _ 1 fun b' hb' ↦ by
          obtain ⟨k, hk⟩ := (h1 b' (Finset.mem_of_mem_erase hb')).1
          omega
    rw [← Finset.add_sum_erase _ _ hb, hS] at hsum
    omega
  · have h2 : 2 * ∑ b ∈ combA_incident J v, ((combA_branch J v b).card + 1) / 2 =
        ∑ b ∈ combA_incident J v, ((combA_branch J v b).card + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl hodd
    rw [Finset.sum_add_distrib, hsum, Finset.sum_const, h3, smul_eq_mul, hS] at h2
    omega

/-- **Tree-amplitude product formula (Lemma `aniso:tree-amplitude`).** Let `J` be an all-odd
spanning tree of a set `S` of `2r` sites all of whose degrees are `1` or `3`, and `ζ` a
primitive `r`-th root of unity. For a trivalent site `v` and a bond `b` at `v` let `b_b(v)` be the
number of sites of the component of `J ∖ {v}` containing the far end of `b` and
`t_b(v) = (b_b(v) + 1)/2`. Then
`a_J(ζ) = ∏_{v trivalent} -2 (1 - ζ) / ∏_{b at v} (1 - ζ^{t_b(v)})`. -/
theorem combA_treeAmp_product {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) {J : Finset Bond}
    {S : Finset Site} (hJ : IsOddSpanTree J S) (hS : S.card = 2 * r)
    (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3) :
    ratEval ζ (bondAmp J) =
      ∏ v ∈ S.filter (fun v ↦ bondDegree J v = 3),
        -2 * (1 - ζ) / ∏ b ∈ combA_incident J v,
          (1 - ζ ^ (((combA_branch J v b).card + 1) / 2)) := by
  have hdeg3 : ∀ v ∈ S, bondDegree J v ≤ 3 := fun v hv ↦ by
    rcases hdeg v hv with h | h <;> omega
  have hr : 1 ≤ r := by
    have := hJ.2.1
    omega
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, ω ^ 2 = ζ := IsAlgClosed.exists_pow_nat_eq ζ (by norm_num)
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hω0 : ω ≠ 0 := by
    rintro rfl
    exact hζ0 (by rw [← hω]; ring)
  have hw : ∀ C : Finset Bond,
      combA_vertWeight (fun _ ↦ ω) C = ζ ^ ((oddSites C).card / 2) := by
    intro C
    rw [combA_vertWeight, Finset.prod_const]
    obtain ⟨k, hk⟩ := card_oddSites_even C
    rw [hk, show k + k = 2 * k by ring, pow_mul, hω, show 2 * k / 2 = k by omega]
  have hprod : ∏ u ∈ S, (fun _ ↦ ω) u = 1 := by
    rw [Finset.prod_const, hS, pow_mul, hω, hζ.pow_eq_one]
  have hnd : ∀ C, C ⊂ J → C ≠ ∅ → combA_vertWeight (fun _ ↦ ω) C ≠ 1 := by
    intro C hC hne
    rw [hw]
    have h := card_oddSites_half_of_isOddSpanTree hJ hC hne
    rw [hS] at h
    exact hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega)
  have hmain := combA_chainSum_vertWeight S.card J S rfl hJ hdeg3 (fun _ ↦ ω)
    (fun _ _ ↦ hω0) hprod hnd
  rw [ratEval_bondAmp hζ hJ hS]
  have hcs : chainSum (bondGainAt ζ) J =
      chainSum (chainGain (combA_vertWeight fun _ ↦ ω)) J :=
    chainSum_congr fun F _ _ ↦ by rw [chainGain, hw, bondGainAt]
  rw [hcs, hmain]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  rw [combA_localFactor, hω]
  congr 1
  refine Finset.prod_congr rfl fun b hb ↦ ?_
  rw [Finset.prod_const, ← pow_succ']
  obtain ⟨⟨k, hk⟩, -⟩ := (combA_branch_props _ J S rfl hJ hdeg3 v hv).1 b hb
  rw [hk, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul, hω,
    show 2 * (k + 1) / 2 = k + 1 by omega]

/-- **The denominators of the product formula do not vanish.** In the situation of
`combA_treeAmp_product`, `1 - ζ^{t_b(v)} ≠ 0` for every trivalent `v` and every bond `b` at
`v`. -/
theorem combA_treeAmp_denom_ne_zero {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r)
    {J : Finset Bond} {S : Finset Site} (hJ : IsOddSpanTree J S) (hS : S.card = 2 * r)
    (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3) {v : Site} (hv : v ∈ S)
    (hv3 : bondDegree J v = 3) {b : Bond} (hb : b ∈ combA_incident J v) :
    1 - ζ ^ (((combA_branch J v b).card + 1) / 2) ≠ 0 := by
  have hdeg3 : ∀ v ∈ S, bondDegree J v ≤ 3 := fun v hv ↦ by
    rcases hdeg v hv with h | h <;> omega
  obtain ⟨h1, -⟩ := combA_branch_t_bounds hJ hS hdeg3 (Finset.mem_filter.2 ⟨hv, hv3⟩)
  obtain ⟨-, hlo, hhi⟩ := h1 b hb
  exact sub_ne_zero.mpr (Ne.symm (hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega)))

end Uniform

end Ising3D
