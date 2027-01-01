import Ising.Shared.LowTemperature.PolymerExpansion.Contour

/-!
# Fillings of contours in `ℤ³` without a box

Lines 1259 and 1267 of `manuscript/ising_obstructions_combined.tex`: every contour is the
complete boundary of a unique finite site set `I(γ)`, and each `n_i(γ)` is even, by
intersecting the finite filling with coordinate lines. The library proves the filling relative
to a box (`lowTA_fill_exists`, `lowTA_cut_injective`); here it is stated in `ℤ³`, which makes
the evenness of the `n_i` (audit entry CT3) a statement about every contour.

* `combQL_exists_filling`: a finite set of plaquettes with the even-edge condition is the
  complete boundary of a finite set of sites (translate it into a large cube and use
  `lowTA_fill_exists`).
* `combQL_bdry_injective`: a finite set of sites is determined by its complete boundary.
* `combQL_contour_filling`: every contour has a unique finite filling.
* `combQL_evenEdges_dirCount_even`, `combQL_isContour_dirCount_even`: each `n_i` is even.
* `combQL_norm_contourAct_le_of_isContour`: `|w(γ)| ≤ ρ^{n(γ)/2}` on `|Q|, |V| ≤ ρ` for every
  contour.
-/

set_option autoImplicit false

namespace Ising3D

/-- The translate of a bond by the vector `a`. -/
def combQL_shiftBond (a : Site) (b : Site × Fin 3) : Site × Fin 3 := (b.1 + a, b.2)

/-- Membership in a translated set of bonds. -/
theorem combQL_mem_image_shift {γ : Finset (Site × Fin 3)} {a : Site} {b : Site × Fin 3} :
    b ∈ γ.image (combQL_shiftBond a) ↔ (b.1 - a, b.2) ∈ γ := by
  constructor
  · intro h
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.1 h
    simpa [combQL_shiftBond] using hb₀
  · intro h
    exact Finset.mem_image.2 ⟨_, h, by simp [combQL_shiftBond]⟩

/-- The complete boundary of a translate is the translate of the complete boundary. -/
theorem combQL_bdry_image_add (T : Finset Site) (a : Site) :
    combQL_bdry (T.image (· + a)) = (combQL_bdry T).image (combQL_shiftBond a) := by
  ext b
  rw [combQL_mem_image_shift, combQL_mem_bdry, combQL_mem_bdry, mem_image_add_iff,
    mem_image_add_iff, show b.1 + unitVec b.2 - a = b.1 - a + unitVec b.2 by abel]

/-- The even-edge condition is invariant under translation. -/
theorem combQL_evenEdges_image_shift {γ : Finset (Site × Fin 3)} (h : combQL_evenEdges γ)
    (a : Site) : combQL_evenEdges (γ.image (combQL_shiftBond a)) := by
  have hind : ∀ b : Site × Fin 3,
      peierlsInd (γ.image (combQL_shiftBond a)) b = peierlsInd γ (b.1 - a, b.2) := by
    intro b
    simp only [peierlsInd, combQL_mem_image_shift]
  intro y d d' hdd'
  rw [hind, hind, hind, hind]
  have := h (y - a) d d' hdd'
  rw [show y - a + unitVec d' = y + unitVec d' - a by abel,
    show y - a + unitVec d = y + unitVec d - a by abel] at this
  exact this

/-- **Existence of the finite filling** (l.1259). A finite set of plaquettes having an even
number of incident plaquettes at every dual edge is the complete boundary of a finite set of
sites. -/
theorem combQL_exists_filling (γ : Finset (Site × Fin 3)) (h : combQL_evenEdges γ) :
    ∃ T : Finset Site, combQL_bdry T = γ := by
  set M : ℕ := ∑ b ∈ γ, ∑ d : Fin 3, (b.1 d).natAbs with hM
  have hR : γ.image (combQL_shiftBond fun _ ↦ (M : ℤ)) ⊆ lowTA_R (2 * M + 1) := by
    intro b hb
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.1 hb
    refine lowTA_mem_R.2 (Or.inl (lowTA_mem_cube.2 fun d ↦ ?_))
    have h1 : (b₀.1 d).natAbs ≤ M :=
      (Finset.single_le_sum (f := fun d : Fin 3 ↦ (b₀.1 d).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ d)).trans
      (Finset.single_le_sum (f := fun b : Site × Fin 3 ↦ ∑ d : Fin 3, (b.1 d).natAbs)
        (fun _ _ ↦ Nat.zero_le _) hb₀)
    simp only [combQL_shiftBond, Pi.add_apply]
    omega
  obtain ⟨T, hT, hcut⟩ := lowTA_fill_exists (2 * M + 1) _ hR fun y d d' hdd' _ _ _ _ ↦
    combQL_evenEdges_image_shift h _ y d d' hdd'
  rw [combQL_cut_eq_bdry hT] at hcut
  refine ⟨T.image (· + -(fun _ ↦ (M : ℤ) : Site)), ?_⟩
  rw [combQL_bdry_image_add, hcut, Finset.image_image]
  have hid : combQL_shiftBond (-(fun _ ↦ (M : ℤ) : Site)) ∘
      combQL_shiftBond (fun _ ↦ (M : ℤ)) = id := by
    funext b
    simp [combQL_shiftBond]
  rw [hid, Finset.image_id]

/-- **Uniqueness of the finite filling** (l.1259). A finite set of sites is determined by its
complete boundary. -/
theorem combQL_bdry_injective : Function.Injective combQL_bdry := by
  intro S T h
  have hempty : combQL_bdry (symmDiff S T) = ∅ := by
    rw [combQL_bdry_symmDiff, h, symmDiff_self, Finset.bot_eq_empty]
  have hD : symmDiff S T = ∅ := by
    by_contra hne
    obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image (symmDiff S T) (fun w ↦ w 0)
      (Finset.ne_empty_iff_nonempty.1 hne)
    have hnot : v + unitVec 0 ∉ symmDiff S T := by
      intro h'
      have := hmax _ h'
      rw [lowTA_add_unitVec_apply] at this
      simp at this
    have hb : (v, (0 : Fin 3)) ∈ combQL_bdry (symmDiff S T) :=
      combQL_mem_bdry.2 (by simp only; tauto)
    rw [hempty] at hb
    exact Finset.notMem_empty _ hb
  rw [← Finset.bot_eq_empty, symmDiff_eq_bot] at hD
  exact hD

/-- **Every contour is the complete boundary of a unique finite site set** (l.1259). -/
theorem combQL_contour_filling {γ : Finset (Site × Fin 3)} (hγ : combQL_isContour γ) :
    ∃! T : Finset Site, combQL_bdry T = γ := by
  obtain ⟨T, hT⟩ := combQL_exists_filling γ hγ.2
  exact ⟨T, hT, fun T' hT' ↦ combQL_bdry_injective (hT'.trans hT.symm)⟩

/-- **Each `n_i` is even** (l.1267) for every finite set of plaquettes with the even-edge
condition. -/
theorem combQL_evenEdges_dirCount_even {γ : Finset (Site × Fin 3)} (h : combQL_evenEdges γ)
    (i : Fin 3) : Even (combQL_dirCount i γ) := by
  obtain ⟨T, rfl⟩ := combQL_exists_filling γ h
  exact combQL_dirCount_bdry_even i T

/-- **Each `n_i(γ)` is even** (l.1267) for every contour `γ`. -/
theorem combQL_isContour_dirCount_even {γ : Finset (Site × Fin 3)} (hγ : combQL_isContour γ)
    (i : Fin 3) : Even (combQL_dirCount i γ) :=
  combQL_evenEdges_dirCount_even hγ.2 i

/-- **The modulus of the activity of a contour** (l.1267): on `|Q|, |V| ≤ ρ`,
`|Q^{n_x/2} V^{(n_y + n_z)/2}| ≤ ρ^{n/2}` for every contour. -/
theorem combQL_norm_contourAct_le_of_isContour {q u : ℂ} {ρ : ℝ} (hq : ‖q‖ ≤ ρ) (hu : ‖u‖ ≤ ρ)
    {γ : Finset (Site × Fin 3)} (hγ : combQL_isContour γ) :
    ‖combQL_contourAct q u γ‖ ≤ ρ ^ (γ.card / 2) :=
  combQL_norm_contourAct_le hq hu γ (combQL_isContour_dirCount_even hγ 0)
    ((combQL_isContour_dirCount_even hγ 1).add (combQL_isContour_dirCount_even hγ 2))

end Ising3D
