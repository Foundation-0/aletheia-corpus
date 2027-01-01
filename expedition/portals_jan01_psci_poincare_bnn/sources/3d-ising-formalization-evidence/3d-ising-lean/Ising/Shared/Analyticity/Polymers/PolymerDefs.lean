import Ising.Shared.Foundations.Prelude

/-!
# Abstract polymer models on a graph: partition function and polymer recursion

Sites are the vertices of a simple graph `G` (the adjacency is symmetric; reflexivity is built
into the definitions below, which always treat a site as a neighbour of itself). A *polymer* is a
non-empty finite set of sites, two polymers are *compatible* when they are separated
(`ottPolymer_sep`: disjoint and without an edge between them), and an activity is an arbitrary
function `w : Finset V → ℂ`. Connectedness of polymers is imposed through the activity (it
vanishes on sets that are not connected, see `ottPolymer_trunc` in `OttPolymerSmall`).

The partition function of a region `R` is `ottPolymer_Xi G w R`, and the main result of this
file is the recursion `ottPolymer_Xi_eq_erase_add_sum`.
-/

namespace Ising3D

variable {V : Type*}

/-- Two finite vertex sets of a graph are *separated* (compatible as polymers): no vertex of the
first is equal or adjacent to a vertex of the second. -/
def ottPolymer_sep (G : SimpleGraph V) (γ γ' : Finset V) : Prop :=
  ∀ u ∈ γ, ∀ v ∈ γ', u ≠ v ∧ ¬G.Adj u v

/-- Separation is symmetric. -/
theorem ottPolymer_sep_symm {G : SimpleGraph V} {γ γ' : Finset V} (h : ottPolymer_sep G γ γ') :
    ottPolymer_sep G γ' γ :=
  fun v hv u hu ↦ ⟨fun e ↦ (h u hu v hv).1 e.symm, fun a ↦ (h u hu v hv).2 a.symm⟩

open Classical in
/-- The sites of `R` that are neither in `γ` nor adjacent to a site of `γ`. -/
noncomputable def ottPolymer_far (G : SimpleGraph V) (R γ : Finset V) : Finset V :=
  R.filter fun y ↦ ∀ u ∈ γ, u ≠ y ∧ ¬G.Adj u y

open Classical in
/-- The closed neighbourhood `N[γ]` of `γ` inside `Λ`: the sites of `Λ` that are in `γ` or
adjacent to a site of `γ`. -/
noncomputable def ottPolymer_nbhd (G : SimpleGraph V) (Λ γ : Finset V) : Finset V :=
  Λ.filter fun y ↦ ∃ u ∈ γ, u = y ∨ G.Adj u y

open Classical in
/-- The admissible polymer families of a region `R`: finite sets of non-empty, pairwise separated
subsets of `R`. -/
noncomputable def ottPolymer_fam (G : SimpleGraph V) (R : Finset V) :
    Finset (Finset (Finset V)) :=
  R.powerset.powerset.filter fun F ↦
    (∀ γ ∈ F, γ.Nonempty) ∧ ∀ γ ∈ F, ∀ γ' ∈ F, γ ≠ γ' → ottPolymer_sep G γ γ'

/-- The polymer partition function `Ξ(R) = Σ_F ∏_{γ ∈ F} w γ`, the sum running over the
admissible polymer families of `R` (the empty family contributes `1`). -/
noncomputable def ottPolymer_Xi (G : SimpleGraph V) (w : Finset V → ℂ) (R : Finset V) : ℂ :=
  ∑ F ∈ ottPolymer_fam G R, ∏ γ ∈ F, w γ

/-- Membership in `ottPolymer_far`. -/
theorem ottPolymer_mem_far {G : SimpleGraph V} {R γ : Finset V} {y : V} :
    y ∈ ottPolymer_far G R γ ↔ y ∈ R ∧ ∀ u ∈ γ, u ≠ y ∧ ¬G.Adj u y := by
  simp only [ottPolymer_far, Finset.mem_filter]

/-- Membership in `ottPolymer_nbhd`. -/
theorem ottPolymer_mem_nbhd {G : SimpleGraph V} {Λ γ : Finset V} {y : V} :
    y ∈ ottPolymer_nbhd G Λ γ ↔ y ∈ Λ ∧ ∃ u ∈ γ, u = y ∨ G.Adj u y := by
  simp only [ottPolymer_nbhd, Finset.mem_filter]

/-- Membership in `ottPolymer_fam`. -/
theorem ottPolymer_mem_fam {G : SimpleGraph V} {R : Finset V} {F : Finset (Finset V)} :
    F ∈ ottPolymer_fam G R ↔ (∀ γ ∈ F, γ ⊆ R ∧ γ.Nonempty) ∧
      ∀ γ ∈ F, ∀ γ' ∈ F, γ ≠ γ' → ottPolymer_sep G γ γ' := by
  simp only [ottPolymer_fam, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun γ hγ ↦ ⟨Finset.mem_powerset.1 (h1 hγ), h2 γ hγ⟩, h3⟩
  · rintro ⟨h1, h3⟩
    exact ⟨fun γ hγ ↦ Finset.mem_powerset.2 (h1 γ hγ).1, fun γ hγ ↦ (h1 γ hγ).2, h3⟩

/-- The empty family is admissible in every region. -/
theorem ottPolymer_empty_mem_fam (G : SimpleGraph V) (R : Finset V) :
    ∅ ∈ ottPolymer_fam G R := by
  simp [ottPolymer_mem_fam]

/-- The empty region has partition function `1`. -/
theorem ottPolymer_Xi_empty (G : SimpleGraph V) (w : Finset V → ℂ) :
    ottPolymer_Xi G w ∅ = 1 := by
  have h : ottPolymer_fam G (∅ : Finset V) = {∅} := by
    ext F
    rw [ottPolymer_mem_fam, Finset.mem_singleton]
    refine ⟨fun h ↦ Finset.eq_empty_of_forall_notMem fun γ hγ ↦ ?_, fun h ↦ by simp [h]⟩
    obtain ⟨hsub, hne⟩ := h.1 γ hγ
    exact hne.ne_empty (Finset.subset_empty.1 hsub)
  rw [ottPolymer_Xi, h, Finset.sum_singleton, Finset.prod_empty]

/-- If the activity vanishes on the subsets of `R`, then `Ξ(R) = 1`. -/
theorem ottPolymer_Xi_eq_one_of_zero (G : SimpleGraph V) {w : Finset V → ℂ} {R : Finset V}
    (hw : ∀ γ ⊆ R, w γ = 0) : ottPolymer_Xi G w R = 1 := by
  rw [ottPolymer_Xi, Finset.sum_eq_single ∅ _ fun h ↦ absurd (ottPolymer_empty_mem_fam G R) h,
    Finset.prod_empty]
  intro F hF hne
  obtain ⟨γ, hγ⟩ := Finset.nonempty_of_ne_empty hne
  exact Finset.prod_eq_zero hγ (hw γ ((ottPolymer_mem_fam.1 hF).1 γ hγ).1)

/-- The admissible families of `R` none of whose polymers contains `x` are the admissible
families of `R.erase x`. -/
theorem ottPolymer_fam_filter_avoid [DecidableEq V] (G : SimpleGraph V) (R : Finset V) (x : V) :
    (ottPolymer_fam G R).filter (fun F ↦ ∀ γ ∈ F, x ∉ γ) = ottPolymer_fam G (R.erase x) := by
  ext F
  simp only [Finset.mem_filter, ottPolymer_mem_fam, Finset.subset_erase]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨fun γ hγ ↦ ⟨⟨(h1 γ hγ).1, h3 γ hγ⟩, (h1 γ hγ).2⟩, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun γ hγ ↦ ⟨(h1 γ hγ).1.1, (h1 γ hγ).2⟩, h2⟩, fun γ hγ ↦ (h1 γ hγ).1.2⟩

/-- The admissible families of `R` containing a fixed polymer `γ ∋ x` are obtained by adding
`γ` to an admissible family of the region `ottPolymer_far G R γ`. -/
theorem ottPolymer_sum_fam_through [DecidableEq V] (G : SimpleGraph V) (w : Finset V → ℂ)
    {R γ : Finset V} {x : V} (hγ : γ ⊆ R) (hx : x ∈ γ) :
    ∑ F ∈ (ottPolymer_fam G R).filter (γ ∈ ·), ∏ γ' ∈ F, w γ' =
      w γ * ottPolymer_Xi G w (ottPolymer_far G R γ) := by
  rw [ottPolymer_Xi, Finset.mul_sum]
  refine Finset.sum_nbij' (fun F ↦ F.erase γ) (fun F' ↦ insert γ F') ?_ ?_ ?_ ?_ ?_
  · intro F hF
    obtain ⟨hF, hγF⟩ := Finset.mem_filter.1 hF
    obtain ⟨h1, h2⟩ := ottPolymer_mem_fam.1 hF
    refine ottPolymer_mem_fam.2 ⟨fun γ' hγ' ↦ ?_, fun γ' hγ' γ'' hγ'' ↦
      h2 γ' (Finset.mem_of_mem_erase hγ') γ'' (Finset.mem_of_mem_erase hγ'')⟩
    obtain ⟨hne, hγ'F⟩ := Finset.mem_erase.1 hγ'
    exact ⟨fun y hy ↦ ottPolymer_mem_far.2 ⟨(h1 γ' hγ'F).1 hy, fun u hu ↦
      h2 γ hγF γ' hγ'F hne.symm u hu y hy⟩, (h1 γ' hγ'F).2⟩
  · intro F' hF'
    obtain ⟨h1, h2⟩ := ottPolymer_mem_fam.1 hF'
    have hsep : ∀ γ' ∈ F', ottPolymer_sep G γ γ' := fun γ' hγ' u hu y hy ↦
      (ottPolymer_mem_far.1 ((h1 γ' hγ').1 hy)).2 u hu
    refine Finset.mem_filter.2 ⟨ottPolymer_mem_fam.2 ⟨?_, ?_⟩, Finset.mem_insert_self _ _⟩
    · intro γ' hγ'
      rcases Finset.mem_insert.1 hγ' with h | hγ'
      · rw [h]
        exact ⟨hγ, ⟨x, hx⟩⟩
      · exact ⟨fun y hy ↦ (ottPolymer_mem_far.1 ((h1 γ' hγ').1 hy)).1, (h1 γ' hγ').2⟩
    · intro γ' hγ' γ'' hγ'' hne
      rcases Finset.mem_insert.1 hγ' with h | hγ'
      · rcases Finset.mem_insert.1 hγ'' with h' | hγ''
        · exact absurd (h.trans h'.symm) hne
        · rw [h]
          exact hsep γ'' hγ''
      · rcases Finset.mem_insert.1 hγ'' with h' | hγ''
        · rw [h']
          exact ottPolymer_sep_symm (hsep γ' hγ')
        · exact h2 γ' hγ' γ'' hγ'' hne
  · intro F hF
    exact Finset.insert_erase (Finset.mem_filter.1 hF).2
  · intro F' hF'
    refine Finset.erase_insert fun hγF' ↦ ?_
    obtain ⟨h1, -⟩ := ottPolymer_mem_fam.1 hF'
    exact ((ottPolymer_mem_far.1 ((h1 γ hγF').1 hx)).2 x hx).1 rfl
  · intro F hF
    exact (Finset.mul_prod_erase F w (Finset.mem_filter.1 hF).2).symm

/-- **Polymer recursion.** Splitting the admissible families of `R` according to the polymer
containing the site `x` (if any):
`Ξ(R) = Ξ(R \ {x}) + Σ_{γ ∋ x, γ ⊆ R} w γ · Ξ(R \ N[γ])`. -/
theorem ottPolymer_Xi_eq_erase_add_sum [DecidableEq V] (G : SimpleGraph V) (w : Finset V → ℂ)
    (R : Finset V) (x : V) :
    ottPolymer_Xi G w R = ottPolymer_Xi G w (R.erase x) +
      ∑ γ ∈ R.powerset.filter (x ∈ ·), w γ * ottPolymer_Xi G w (ottPolymer_far G R γ) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (ottPolymer_fam G R)
    (fun F ↦ ∀ γ ∈ F, x ∉ γ) (fun F ↦ ∏ γ ∈ F, w γ)
  have hthrough : (ottPolymer_fam G R).filter (fun F ↦ ¬∀ γ ∈ F, x ∉ γ) =
      (R.powerset.filter (x ∈ ·)).biUnion fun γ ↦ (ottPolymer_fam G R).filter (γ ∈ ·) := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powerset]
    constructor
    · rintro ⟨hF, hx⟩
      push Not at hx
      obtain ⟨γ, hγ, hxγ⟩ := hx
      exact ⟨γ, ⟨((ottPolymer_mem_fam.1 hF).1 γ hγ).1, hxγ⟩, hF, hγ⟩
    · rintro ⟨γ, ⟨-, hxγ⟩, hF, hγ⟩
      exact ⟨hF, fun h ↦ h γ hγ hxγ⟩
  have hdisj : ((R.powerset.filter (x ∈ ·) : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint
      fun γ ↦ (ottPolymer_fam G R).filter (γ ∈ ·) := by
    intro γ hγ γ' hγ' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro F hF hF'
    obtain ⟨hFm, hγF⟩ := Finset.mem_filter.1 hF
    have hsep := (ottPolymer_mem_fam.1 hFm).2 γ hγF γ' (Finset.mem_filter.1 hF').2 hne
    exact (hsep x (Finset.mem_filter.1 (Finset.mem_coe.1 hγ)).2 x
      (Finset.mem_filter.1 (Finset.mem_coe.1 hγ')).2).1 rfl
  have hsum : ∑ F ∈ (ottPolymer_fam G R).filter (fun F ↦ ¬∀ γ ∈ F, x ∉ γ), ∏ γ ∈ F, w γ =
      ∑ γ ∈ R.powerset.filter (x ∈ ·), w γ * ottPolymer_Xi G w (ottPolymer_far G R γ) := by
    rw [hthrough, Finset.sum_biUnion hdisj]
    exact Finset.sum_congr rfl fun γ hγ ↦ ottPolymer_sum_fam_through G w
      (Finset.mem_powerset.1 (Finset.mem_filter.1 hγ).1) (Finset.mem_filter.1 hγ).2
  rw [← hsum, ottPolymer_Xi, ottPolymer_Xi, ← ottPolymer_fam_filter_avoid G R x]
  exact hsplit.symm

end Ising3D
