import Ising.Shared.Criticality.MagnetizationGerm.Shell
import Ising.Shared.Criticality.MagnetizationGerm.Comps

/-!
# Low-temperature germ of the magnetization, part 5: the contour representation

The plus-boundary configurations of `cube M` are in bijection with the families of pairwise
separated contours: a *contour* is a connected (in the proximity graph `peierlsGraph`),
plaquette-even set of bonds touching `cube M`. With a weight `φ b` on every bond, the contour
gas has the activities `magGermAct M φ γ = ∏ b ∈ γ, φ b` and the partition function
`magGermXi M φ` (a polymer partition function of the library, on the region `magGermR M`), and

`magGermXi M φ = Σ_{T ⊆ cube M} ∏_{b ∈ ∂T} φ b`  (`magGermXi_eq`).

The bijection sends `T` to the connected components of its edge boundary `∂T`. It is injective
since `T` is determined by `∂T`; it is onto since the union of a separated family of
plaquette-even sets is plaquette-even (`magGerm_plaqEven_biUnion`), hence an edge boundary in
`cube (M + 1)`, of a set which by the shell lemma may be taken inside `cube M`
(`magGerm_exists_config`).
-/

open Finset

namespace Ising3D

open Classical in
/-- The activity of the contour gas of `cube M` with bond weights `φ`: the product of the
weights of the bonds of `γ` if `γ` is a plaquette-even set of bonds touching `cube M`, and `0`
otherwise (connectedness is imposed separately, by `ottPolymer_trunc`). -/
noncomputable def magGermAct (M : ℕ) (φ : Site × Fin 3 → ℂ) (γ : Finset (Site × Fin 3)) : ℂ :=
  if γ ⊆ magGermR M ∧ peierlsPlaqEven (cube (M + 1)) γ then ∏ b ∈ γ, φ b else 0

/-- The partition function of the contour gas of `cube M` with bond weights `φ`. -/
noncomputable def magGermXi (M : ℕ) (φ : Site × Fin 3 → ℂ) : ℂ :=
  ottPolymer_Xi peierlsGraph (ottPolymer_trunc peierlsGraph (magGermAct M φ)) (magGermR M)

/-- The union of a family of pairwise separated plaquette-even bond sets is plaquette-even:
the bonds of a plaquette are pairwise equal or adjacent, so at most one member of the family
meets a given plaquette. -/
theorem magGerm_plaqEven_biUnion {Λ : Finset Site} {F : Finset (Finset (Site × Fin 3))}
    (heven : ∀ γ ∈ F, peierlsPlaqEven Λ γ)
    (hsep : ∀ γ ∈ F, ∀ γ' ∈ F, γ ≠ γ' → ottPolymer_sep peierlsGraph γ γ') :
    peierlsPlaqEven Λ (F.biUnion fun γ ↦ γ) := by
  intro y d d' hdd' h0 h1 h2 h3
  have hadj := peierlsGraph_adj_of_plaquette y d d'
  by_cases hex : ∃ γ ∈ F, ∃ b ∈ ({(y, d), (y, d'), (y + unitVec d', d), (y + unitVec d, d')} :
      Finset (Site × Fin 3)), b ∈ γ
  · obtain ⟨γ, hγ, b, hb, hbγ⟩ := hex
    have heq : ∀ b' ∈ ({(y, d), (y, d'), (y + unitVec d', d), (y + unitVec d, d')} :
        Finset (Site × Fin 3)), peierlsInd (F.biUnion fun γ ↦ γ) b' = peierlsInd γ b' := by
      intro b' hb'
      by_cases hb'γ : b' ∈ γ
      · have hU : b' ∈ F.biUnion fun γ ↦ γ := Finset.mem_biUnion.2 ⟨γ, hγ, hb'γ⟩
        simp [peierlsInd, hb'γ, hU]
      · have hU : b' ∉ F.biUnion fun γ ↦ γ := by
          intro hU
          obtain ⟨γ', hγ', hb'γ'⟩ := Finset.mem_biUnion.1 hU
          have hne : γ ≠ γ' := fun h ↦ hb'γ (h ▸ hb'γ')
          have hs := hsep γ hγ γ' hγ' hne b hbγ b' hb'γ'
          rcases hadj b hb b' hb' with h | h
          · exact hs.1 h
          · exact hs.2 h
        simp [peierlsInd, hb'γ, hU]
    rw [heq _ (by simp), heq _ (by simp), heq _ (by simp), heq _ (by simp)]
    exact heven γ hγ y d d' hdd' h0 h1 h2 h3
  · push Not at hex
    have hno : ∀ b' ∈ ({(y, d), (y, d'), (y + unitVec d', d), (y + unitVec d, d')} :
        Finset (Site × Fin 3)), b' ∉ F.biUnion fun γ ↦ γ := by
      intro b' hb' hU
      obtain ⟨γ', hγ', hb'γ'⟩ := Finset.mem_biUnion.1 hU
      exact hex γ' hγ' b' hb' hb'γ'
    rw [peierlsInd_of_notMem (hno _ (by simp)), peierlsInd_of_notMem (hno _ (by simp)),
      peierlsInd_of_notMem (hno _ (by simp)), peierlsInd_of_notMem (hno _ (by simp))]
    simp

/-- Inside `Λ`, a set and its complement have the same edge boundary. -/
theorem magGerm_cut_sdiff (Λ A : Finset Site) : peierlsCut Λ (Λ \ A) = peierlsCut Λ A := by
  ext b
  simp only [mem_peierlsCut, Finset.mem_sdiff]
  constructor
  · rintro ⟨hb, h⟩
    obtain ⟨h1, h2⟩ := mem_bonds_iff.1 hb
    refine ⟨hb, ?_⟩
    simp only [h1, h2, true_and] at h
    tauto
  · rintro ⟨hb, h⟩
    obtain ⟨h1, h2⟩ := mem_bonds_iff.1 hb
    refine ⟨hb, ?_⟩
    simp only [h1, h2, true_and]
    tauto

/-- **Every contour family comes from a configuration.** A family of pairwise separated,
connected, plaquette-even sets of bonds touching `cube M` is the family of the connected
components of the edge boundary of some `T ⊆ cube M`. -/
theorem magGerm_exists_config {M : ℕ} {F : Finset (Finset (Site × Fin 3))}
    (hF : F ∈ ottPolymer_fam peierlsGraph (magGermR M))
    (hconn : ∀ γ ∈ F, (peierlsGraph.induce (γ : Set (Site × Fin 3))).Connected)
    (heven : ∀ γ ∈ F, peierlsPlaqEven (cube (M + 1)) γ) :
    ∃ T ⊆ cube M, magGermComps peierlsGraph (peierlsCut (cube (M + 1)) T) = F := by
  obtain ⟨hF1, hF2⟩ := ottPolymer_mem_fam.1 hF
  have hsubR : (F.biUnion fun γ ↦ γ) ⊆ magGermR M :=
    Finset.biUnion_subset.2 fun γ hγ ↦ (hF1 γ hγ).1
  obtain ⟨A, hA, hcut⟩ := peierls_exists_cut_of_plaqEven (M + 1) (F.biUnion fun γ ↦ γ)
    (hsubR.trans (magGermR_subset_bonds M)) (magGerm_plaqEven_biUnion heven hF2)
  have hcomps := magGermComps_biUnion_of_sep hconn hF2
  rcases magGerm_shell (hcut ▸ hsubR) with hshell | hshell
  · refine ⟨A, fun y hy ↦ ?_, by rw [hcut, hcomps]⟩
    by_contra hyM
    exact hshell y (Finset.mem_sdiff.2 ⟨hA hy, hyM⟩) hy
  · refine ⟨cube (M + 1) \ A, fun y hy ↦ ?_, by rw [magGerm_cut_sdiff, hcut, hcomps]⟩
    obtain ⟨hy1, hy2⟩ := Finset.mem_sdiff.1 hy
    by_contra hyM
    exact hy2 (hshell (Finset.mem_sdiff.2 ⟨hy1, hyM⟩))

/-- The weight of the contour family of a configuration is the product of the bond weights
over the broken bonds. -/
theorem magGerm_prod_comps_cut (M : ℕ) (φ : Site × Fin 3 → ℂ) {T : Finset Site}
    (hT : T ⊆ cube M) :
    ∏ γ ∈ magGermComps peierlsGraph (peierlsCut (cube (M + 1)) T),
        ottPolymer_trunc peierlsGraph (magGermAct M φ) γ =
      ∏ b ∈ peierlsCut (cube (M + 1)) T, φ b := by
  rw [← magGermComps_prod peierlsGraph (peierlsCut (cube (M + 1)) T) φ]
  refine Finset.prod_congr rfl fun γ hγ ↦ ?_
  obtain ⟨hsub, hconn, hclosed⟩ := magGerm_mem_comps.1 hγ
  have hcond : γ ⊆ magGermR M ∧ peierlsPlaqEven (cube (M + 1)) γ :=
    ⟨hsub.trans (magGerm_cut_subset_R hT),
      peierlsPlaqEven_of_closed (peierlsPlaqEven_cut _ T) hsub hclosed⟩
  rw [ottPolymer_trunc_of_connected hconn, magGermAct]
  simp only [hcond, and_self, ↓reduceIte]

/-- **Contour representation.** The partition function of the contour gas of `cube M` with
bond weights `φ` is the sum over the sets `T ⊆ cube M` of minus spins of the products of the
weights of the broken bonds. -/
theorem magGermXi_eq (M : ℕ) (φ : Site × Fin 3 → ℂ) :
    magGermXi M φ = ∑ T ∈ (cube M).powerset, ∏ b ∈ peierlsCut (cube (M + 1)) T, φ b := by
  rw [magGermXi, ottPolymer_Xi]
  symm
  refine Finset.sum_bij_ne_zero
    (fun T _ _ ↦ magGermComps peierlsGraph (peierlsCut (cube (M + 1)) T)) ?_ ?_ ?_ ?_
  · intro T hT _
    exact magGermComps_mem_fam (magGerm_cut_subset_R (Finset.mem_powerset.1 hT))
  · intro T hT _ T' hT' _ h
    have h' := congrArg (fun F : Finset (Finset (Site × Fin 3)) ↦ F.biUnion fun γ ↦ γ) h
    simp only [magGermComps_biUnion] at h'
    exact magGerm_cut_injective (Finset.mem_powerset.1 hT) (Finset.mem_powerset.1 hT') h'
  · intro F hF hne
    have hγ : ∀ γ ∈ F, ottPolymer_trunc peierlsGraph (magGermAct M φ) γ ≠ 0 :=
      fun γ hγ h ↦ hne (Finset.prod_eq_zero hγ h)
    have hconn : ∀ γ ∈ F, (peierlsGraph.induce (γ : Set (Site × Fin 3))).Connected :=
      fun γ hγF ↦ by_contra fun hc ↦ hγ γ hγF (ottPolymer_trunc_of_not_connected hc)
    have heven : ∀ γ ∈ F, peierlsPlaqEven (cube (M + 1)) γ := by
      intro γ hγF
      by_contra hc
      refine hγ γ hγF ?_
      rw [ottPolymer_trunc_of_connected (hconn γ hγF), magGermAct]
      simp only [hc, and_false, ↓reduceIte]
    obtain ⟨T, hT, hTF⟩ := magGerm_exists_config hF hconn heven
    refine ⟨T, Finset.mem_powerset.2 hT, ?_, hTF⟩
    rw [← magGerm_prod_comps_cut M φ hT, hTF]
    exact hne
  · intro T hT _
    exact (magGerm_prod_comps_cut M φ (Finset.mem_powerset.1 hT)).symm

end Ising3D
