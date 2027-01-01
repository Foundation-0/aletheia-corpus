import Ising.Shared.Pressure.Curvature.Calc

/-!
# θ-curvature: the toggle injection

Let `𝒜` be closed under symmetric difference, and let `s_r ∈ 𝒜` (`r ∈ ι`, a finite type) be
"side cycles" with "target edges" `t_r` such that `t_r ∈ s_{r'}` iff `r = r'`, all contained in
a set `cube` on which the edge weights `u` are nonpositive. Toggling the side cycles of the
targets that deviate from a prescribed pattern `P` (`curvTheta_xorU`, the iterated symmetric
difference) maps `𝒜` onto the event "`t_r ∈ A ↔ r ∈ P` for all `r`", each output having at
most `2^|ι|` preimages, and multiplies the weight by at least `exp ℓ_u(cube)`. Hence
(`curvTheta_toggle`)

`exp ℓ_u(cube) · Z ≤ 2^|ι| · Σ_{A ∈ 𝒜, pattern P} exp ℓ_u(A)`.

For a plaquette of the cubic lattice with its four side faces in a unit cube, `|ι| = 4` and
`exp ℓ_u(cube) = Q²`: the plaquette is empty (or full) with probability at least `Q² / 16`.
-/

open Filter Topology
open scoped symmDiff

namespace Ising3D

noncomputable section

variable {α ι : Type*} [DecidableEq α]

/-- The iterated symmetric difference `∆_{r ∈ D} s_r`: the edges lying in an odd number of the
sets `s_r`, `r ∈ D`. -/
def curvTheta_xorU (s : ι → Finset α) (D : Finset ι) : Finset α :=
  (D.biUnion s).filter fun x ↦ Odd (D.filter fun r ↦ x ∈ s r).card

/-- Membership in the iterated symmetric difference. -/
theorem curvTheta_mem_xorU {s : ι → Finset α} {D : Finset ι} {x : α} :
    x ∈ curvTheta_xorU s D ↔ Odd (D.filter fun r ↦ x ∈ s r).card := by
  unfold curvTheta_xorU
  rw [Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  obtain ⟨r, hr⟩ := Finset.card_pos.1 h.pos
  rw [Finset.mem_filter] at hr
  exact Finset.mem_biUnion.2 ⟨r, hr.1, hr.2⟩

/-- The iterated symmetric difference lies in the union. -/
theorem curvTheta_xorU_subset (s : ι → Finset α) (D : Finset ι) :
    curvTheta_xorU s D ⊆ D.biUnion s :=
  Finset.filter_subset _ _

/-- Adding one more set to the iterated symmetric difference. -/
theorem curvTheta_xorU_insert [DecidableEq ι] (s : ι → Finset α) {D : Finset ι} {r : ι}
    (hr : r ∉ D) :
    curvTheta_xorU s (insert r D) = curvTheta_xorU s D ∆ s r := by
  ext x
  rw [Finset.mem_symmDiff, curvTheta_mem_xorU, curvTheta_mem_xorU, Finset.filter_insert]
  by_cases hx : x ∈ s r
  · have hr' : r ∉ D.filter fun r ↦ x ∈ s r := fun h ↦ hr (Finset.mem_filter.1 h).1
    simp only [hx, ↓reduceIte, Finset.card_insert_of_notMem hr', Nat.odd_add_one]
    tauto
  · simp only [hx, ↓reduceIte]
    tauto

/-- The iterated symmetric difference of members of `𝒜` belongs to `𝒜`. -/
theorem curvTheta_xorU_mem [DecidableEq ι] {𝒜 : Finset (Finset α)} (h𝒜 : curvTheta_Closed 𝒜)
    (h0 : ∅ ∈ 𝒜) {s : ι → Finset α} (hs : ∀ r, s r ∈ 𝒜) (D : Finset ι) :
    curvTheta_xorU s D ∈ 𝒜 := by
  induction D using Finset.induction_on with
  | empty =>
    convert h0
    ext x
    simp [curvTheta_mem_xorU]
  | insert r D hr ih =>
    rw [curvTheta_xorU_insert s hr]
    exact h𝒜 _ ih _ (hs r)

/-- A target edge lies in the iterated symmetric difference iff its index does. -/
theorem curvTheta_target_mem_xorU [DecidableEq ι] {s : ι → Finset α} {t : ι → α}
    (hts : ∀ r r', t r ∈ s r' ↔ r = r') (D : Finset ι) (r : ι) :
    t r ∈ curvTheta_xorU s D ↔ r ∈ D := by
  rw [curvTheta_mem_xorU]
  have h : (D.filter fun r' ↦ t r ∈ s r') = D.filter (fun r' ↦ r = r') :=
    Finset.filter_congr fun r' _ ↦ hts r r'
  rw [h, Finset.filter_eq]
  split_ifs with hD <;> simp [hD]

/-- Toggling a subset `U` of `cube`, on which `u ≤ 0`, multiplies the weight by at least
`exp ℓ_u(cube)`: `ℓ_u(A) + ℓ_u(cube) ≤ ℓ_u(A ∆ U)`. -/
theorem curvTheta_ell_symmDiff_ge {u : α → ℝ} {U cube : Finset α} (hU : U ⊆ cube)
    (hu : ∀ x ∈ cube, u x ≤ 0) (A : Finset α) :
    curvTheta_ell u A + curvTheta_ell u cube ≤ curvTheta_ell u (A ∆ U) := by
  unfold curvTheta_ell
  have h1 : ∑ x ∈ A ∆ U, u x = ∑ x ∈ A \ U, u x + ∑ x ∈ U \ A, u x := by
    rw [Finset.symmDiff_def, Finset.sum_union disjoint_sdiff_sdiff]
  have h2 : ∑ x ∈ A, u x = ∑ x ∈ A \ U, u x + ∑ x ∈ A ∩ U, u x := by
    rw [add_comm, Finset.sum_inter_add_sum_sdiff]
  have h3 : ∑ x ∈ A ∩ U, u x ≤ 0 :=
    Finset.sum_nonpos fun x hx ↦ hu x (hU (Finset.mem_inter.1 hx).2)
  have h4 : ∑ x ∈ cube, u x ≤ ∑ x ∈ U \ A, u x := by
    rw [← Finset.sum_sdiff (Finset.sdiff_subset.trans hU)]
    have h5 : ∑ x ∈ cube \ (U \ A), u x ≤ 0 :=
      Finset.sum_nonpos fun x hx ↦ hu x (Finset.mem_sdiff.1 hx).1
    linarith
  linarith

/-- **Toggle injection.** With side cycles `s_r ∈ 𝒜` whose target edges satisfy
`t_r ∈ s_{r'} ↔ r = r'`, all inside `cube` where `u ≤ 0`, every target pattern `P` has
probability at least `exp ℓ_u(cube) / 2^|ι|`:
`exp ℓ_u(cube) · Z ≤ 2^|ι| · Σ_{A ∈ 𝒜, ∀ r, t_r ∈ A ↔ r ∈ P} exp ℓ_u(A)`. -/
theorem curvTheta_toggle [Fintype ι] [DecidableEq ι] {𝒜 : Finset (Finset α)}
    (h𝒜 : curvTheta_Closed 𝒜) (h0 : ∅ ∈ 𝒜) (s : ι → Finset α) (hs : ∀ r, s r ∈ 𝒜) (t : ι → α)
    (hts : ∀ r r', t r ∈ s r' ↔ r = r') (cube : Finset α) (hsc : ∀ r, s r ⊆ cube)
    (u : α → ℝ) (hu : ∀ x ∈ cube, u x ≤ 0) (P : Finset ι) :
    Real.exp (curvTheta_ell u cube) * curvTheta_Z 𝒜 u ≤
      2 ^ Fintype.card ι * ∑ A ∈ 𝒜.filter (fun A ↦ ∀ r, t r ∈ A ↔ r ∈ P),
        Real.exp (curvTheta_ell u A) := by
  have hfib : ∀ D : Finset ι, Real.exp (curvTheta_ell u cube) *
      ∑ A ∈ 𝒜.filter (fun A ↦ Finset.univ.filter (fun r ↦ ¬(t r ∈ A ↔ r ∈ P)) = D),
        Real.exp (curvTheta_ell u A) ≤
      ∑ A ∈ 𝒜.filter (fun A ↦ ∀ r, t r ∈ A ↔ r ∈ P), Real.exp (curvTheta_ell u A) := by
    intro D
    have hUc : curvTheta_xorU s D ⊆ cube :=
      (curvTheta_xorU_subset s D).trans (Finset.biUnion_subset.2 fun r _ ↦ hsc r)
    rw [Finset.mul_sum]
    calc _ ≤ ∑ A ∈ 𝒜.filter (fun A ↦ Finset.univ.filter (fun r ↦ ¬(t r ∈ A ↔ r ∈ P)) = D),
          Real.exp (curvTheta_ell u (A ∆ curvTheta_xorU s D)) :=
          Finset.sum_le_sum fun A _ ↦ by
            rw [← Real.exp_add]
            exact Real.exp_le_exp.2 (by linarith [curvTheta_ell_symmDiff_ge hUc hu A])
      _ = ∑ B ∈ (𝒜.filter (fun A ↦ Finset.univ.filter (fun r ↦ ¬(t r ∈ A ↔ r ∈ P)) = D)).image
            (· ∆ curvTheta_xorU s D), Real.exp (curvTheta_ell u B) :=
          by rw [Finset.sum_image fun A _ B _ h ↦ symmDiff_left_injective (curvTheta_xorU s D) h]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ (Real.exp_pos _).le)
    intro B hB
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hB
    obtain ⟨hA𝒜, hAD⟩ := Finset.mem_filter.1 hA
    refine Finset.mem_filter.2 ⟨h𝒜 _ hA𝒜 _ (curvTheta_xorU_mem h𝒜 h0 hs D), fun r ↦ ?_⟩
    rw [Finset.mem_symmDiff, curvTheta_target_mem_xorU hts, ← hAD]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  calc Real.exp (curvTheta_ell u cube) * curvTheta_Z 𝒜 u =
        ∑ D : Finset ι, Real.exp (curvTheta_ell u cube) *
          ∑ A ∈ 𝒜.filter (fun A ↦ Finset.univ.filter (fun r ↦ ¬(t r ∈ A ↔ r ∈ P)) = D),
            Real.exp (curvTheta_ell u A) := by
        rw [curvTheta_Z, ← Finset.sum_fiberwise 𝒜
          (fun A ↦ Finset.univ.filter (fun r ↦ ¬(t r ∈ A ↔ r ∈ P))), Finset.mul_sum]
    _ ≤ ∑ _D : Finset ι, ∑ A ∈ 𝒜.filter (fun A ↦ ∀ r, t r ∈ A ↔ r ∈ P),
          Real.exp (curvTheta_ell u A) := Finset.sum_le_sum fun D _ ↦ hfib D
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, nsmul_eq_mul]
        push_cast
        ring

end

end Ising3D
