import Ising.Shared.Lattice.Currents.SourceRecursion
import Ising.Shared.Lattice.Clusters.CutLevels
import Ising.Shared.Pressure.Convergence.IsoPolyBridge

/-!
# A bond set with odd sites `{0, x}` has at least `|x|₁` bonds

Slab argument: if the set of odd-degree sites of `E` is `{0, x}` with `x ≠ 0`, then for every
direction `d` and every level `c` between `0` and `x d`, the cut `{z | z d ≤ c}` separates the
two odd sites, so an odd number (in particular at least one) of bonds of `E` crosses it; these
are bonds of direction `d` based at level `c`. Counting levels gives `|x|₁ ≤ |E|`.
-/

namespace Ising3D

/-- The `ℓ¹` norm `|x|₁ = Σ_d |x_d|` of a site. -/
def suscGermNorm (x : Site) : ℕ := ∑ d, (x d).natAbs

/-- The `ℓ¹` norm of the origin is `0`. -/
theorem suscGerm_norm_zero : suscGermNorm 0 = 0 := by
  simp [suscGermNorm]

/-- The cut lemma with sources, modulo `2`: the number of bonds of `E` joining a set `S` of
sites to its complement has the parity of the number of odd sites of `E` in `S`. -/
theorem suscGerm_card_filter_cross (E : Finset Bond) (S : Site → Prop) [DecidablePred S] :
    ((E.filter fun b ↦ ¬(S b.1 ↔ S (b.1 + unitVec b.2))).card : ZMod 2) =
      (((oddSites E).filter S).card : ZMod 2) := by
  have key := sum_endpoints_eq_sum_bondDegree (M := ZMod 2) E fun x ↦ if S x then 1 else 0
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  have hL : ((E.filter fun b ↦ ¬(S b.1 ↔ S (b.1 + unitVec b.2))).card : ZMod 2) =
      ∑ b ∈ E, ((if S b.1 then 1 else 0) + if S (b.1 + unitVec b.2) then 1 else 0) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases h1 : S b.1 <;> by_cases h2 : S (b.1 + unitVec b.2) <;> simp [h1, h2, h11]
  have hR : (((oddSites E).filter S).card : ZMod 2) =
      ∑ x ∈ sitesOf E, bondDegree E x • (if S x then (1 : ZMod 2) else 0) := by
    rw [oddSites, Finset.filter_filter, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [nsmul_eq_mul]
    rcases Nat.even_or_odd (bondDegree E x) with h | h
    · rw [ZMod.natCast_eq_zero_iff_even.mpr h]
      simp [Nat.not_odd_iff_even.mpr h]
    · rw [ZMod.natCast_eq_one_iff_odd.mpr h]
      simp [h]
  rw [hL, hR, key]

/-- If the odd sites of `E` are `0` and `x ≠ 0`, then `E` has a bond of direction `d` based at
every level `c` between `0` and `x d`. -/
theorem suscGerm_exists_crossing_bond (E : Finset Bond) (x : Site)
    (hE : oddSites E = {0, x}) (d : Fin 3) (c : ℤ)
    (hc : c ∈ Finset.Ico (min 0 (x d)) (max 0 (x d))) : ∃ b ∈ E, b.2 = d ∧ b.1 d = c := by
  rw [Finset.mem_Ico] at hc
  have hxor : ¬((0 : Site) d ≤ c ↔ x d ≤ c) := by
    simp only [Pi.zero_apply]
    omega
  have hone : ((oddSites E).filter fun z : Site ↦ z d ≤ c).card = 1 := by
    rw [hE, Finset.filter_insert, Finset.filter_singleton]
    by_cases h0 : (0 : Site) d ≤ c
    · have hx' : ¬x d ≤ c := fun h ↦ hxor ⟨fun _ ↦ h, fun _ ↦ h0⟩
      simp only [h0, hx', ↓reduceIte, insert_empty_eq, Finset.card_singleton]
    · have hx' : x d ≤ c := by tauto
      simp only [h0, hx', ↓reduceIte, Finset.card_singleton]
  have hcross := suscGerm_card_filter_cross E fun z : Site ↦ z d ≤ c
  rw [hone, Nat.cast_one] at hcross
  have hne : (E.filter fun b ↦ ¬(b.1 d ≤ c ↔ (b.1 + unitVec b.2) d ≤ c)).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h
    rw [h, Finset.card_empty, Nat.cast_zero] at hcross
    exact zero_ne_one hcross
  obtain ⟨b, hb⟩ := hne
  rw [Finset.mem_filter, add_unitVec_apply] at hb
  refine ⟨b, hb.1, ?_⟩
  by_cases h : b.2 = d
  · simp only [h, ↓reduceIte] at hb
    exact ⟨h, by omega⟩
  · simp [h] at hb

/-- **Minimal degree.** A bond set whose odd sites are `0` and `x ≠ 0` has at least `|x|₁`
bonds. -/
theorem suscGerm_norm_le_card (E : Finset Bond) (x : Site) (_hx : x ≠ 0)
    (hE : oddSites E = {0, x}) : suscGermNorm x ≤ E.card := by
  rw [← isoPoly_sum_dirCount, suscGermNorm]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  have hsub : Finset.Ico (min 0 (x d)) (max 0 (x d)) ⊆ dirLevels E d := fun c hc ↦ by
    obtain ⟨b, hb, hbd, hbc⟩ := suscGerm_exists_crossing_bond E x hE d c hc
    exact Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hb, hbd⟩, hbc⟩
  have hcard : (Finset.Ico (min 0 (x d)) (max 0 (x d))).card = (x d).natAbs := by
    rw [Int.card_Ico]
    omega
  calc (x d).natAbs = (Finset.Ico (min 0 (x d)) (max 0 (x d))).card := hcard.symm
    _ ≤ (dirLevels E d).card := Finset.card_le_card hsub
    _ ≤ dirCount E d := Finset.card_image_le

end Ising3D
