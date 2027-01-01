import Ising.Shared.MagneticField.Isotropic.Geometry

/-!
# Stage ExAO, geometry: the cut and the coordinate projections of a finite set of sites

Definitions for the droplet inequality (field:droplet) of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex` (tex 4116-4120), with
their bridges to the library.

* `exAO_cutSet S`, `exAO_cut S`: the cut edges of a finite `S ⊆ ℤ³` (the nearest-neighbour bonds
  `{v, v + e_i}` with exactly one end in `S`, a bond being named by its lower end `v` and its
  direction `i`) and their number `b(S)`, the paper's "cut size".
* `exAO_proj i S`, `exAO_P i S`: the coordinate projection of `S` along the direction `i` (the
  coordinate `i` is set to `0`) and its size; the paper's `P_1, P_2, P_3` are
  `exAO_P 0 S, exAO_P 1 S, exAO_P 2 S`.

Bridges: `exAO_cut S = |∂_0 S| + |∂_1 S| + |∂_2 S|` for the directional boundaries `lowT_bdry`
of the library (`exAO_cut_eq_sum`), `exAO_cut S = 2 · isoFld_half S` (`exAO_cut_eq`), and the
projection sizes are those of the pair-valued projections used by `isoFldG_loomis_whitney`
(`exAO_P_zero`, `exAO_P_one`, `exAO_P_two`).

Fibres: `exAO_fibre_two_cut` (at least two cut edges on each occupied coordinate line) and
`exAO_P_le_exits` (`P_i` is at most the number of exits in the direction `i`).
-/

set_option autoImplicit false

namespace Ising3D

/-- The cut edges of `S ⊆ ℤ³`: the pairs `(v, i)`, standing for the nearest-neighbour bond
`{v, v + e_i}`, with exactly one end in `S`. -/
def exAO_cutSet (S : Finset Site) : Set (Site × Fin 3) :=
  {b | ¬(b.1 ∈ S ↔ b.1 + unitVec b.2 ∈ S)}

/-- The cut size `b(S)`: the number of nearest-neighbour bonds of `ℤ³` with exactly one end in
`S` (paper, tex 4116). -/
noncomputable def exAO_cut (S : Finset Site) : ℕ := (exAO_cutSet S).ncard

/-- The coordinate projection of `S` along the direction `i`: the coordinate `i` is forgotten
(set to `0`). -/
def exAO_proj (i : Fin 3) (S : Finset Site) : Finset Site :=
  S.image fun v ↦ Function.update v i 0

/-- The size `P_i` of the coordinate projection of `S` along the direction `i` (paper, tex 4116:
"its three pairwise coordinate projections have sizes `P_1, P_2, P_3`"). -/
def exAO_P (i : Fin 3) (S : Finset Site) : ℕ := (exAO_proj i S).card

/-- A cut edge in direction `i`, named by its lower end, is an element of the directional
boundary `lowT_bdry i S` of the library. -/
theorem exAO_mem_bdry_iff (i : Fin 3) (S : Finset Site) (v : Site) :
    v ∈ lowT_bdry i S ↔ ¬(v ∈ S ↔ v + unitVec i ∈ S) := by
  simp only [lowT_bdry, Finset.mem_filter, Finset.mem_union, Finset.mem_image, ne_eq,
    eq_iff_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  by_cases hv : v ∈ S
  · exact Or.inl hv
  · refine Or.inr ⟨v + unitVec i, ?_, by simp⟩
    by_contra hw
    exact h ⟨fun h1 ↦ absurd h1 hv, fun h1 ↦ absurd h1 hw⟩

/-- The set of cut edges is the finite set of the pairs `(v, i)` with `v ∈ lowT_bdry i S`. -/
theorem exAO_cutSet_eq (S : Finset Site) :
    exAO_cutSet S = ↑((Finset.univ : Finset (Fin 3)).biUnion fun i ↦
      (lowT_bdry i S).image fun v ↦ (v, i)) := by
  ext b
  simp only [exAO_cutSet, Set.mem_ofPred_eq, Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ,
    Set.iUnion_true, Set.mem_iUnion, Finset.coe_image, Set.mem_image, Finset.mem_coe]
  constructor
  · intro h
    exact ⟨b.2, b.1, (exAO_mem_bdry_iff _ _ _).2 h, rfl⟩
  · rintro ⟨i, v, hv, rfl⟩
    exact (exAO_mem_bdry_iff _ _ _).1 hv

/-- The set of cut edges of a finite set is finite. -/
theorem exAO_cutSet_finite (S : Finset Site) : (exAO_cutSet S).Finite := by
  rw [exAO_cutSet_eq]
  exact Finset.finite_toSet _

/-- Bridge to the library: `b(S) = |∂_0 S| + |∂_1 S| + |∂_2 S|`. -/
theorem exAO_cut_eq_sum (S : Finset Site) :
    exAO_cut S = (lowT_bdry 0 S).card + (lowT_bdry 1 S).card + (lowT_bdry 2 S).card := by
  rw [exAO_cut, exAO_cutSet_eq, Set.ncard_coe_finset, Finset.card_biUnion]
  · rw [Fin.sum_univ_three]
    simp only [Finset.card_image_of_injective _ (Prod.mk_left_injective _)]
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro b hi hj
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨w, _, hw⟩ := Finset.mem_image.1 hj
    exact hij (congrArg Prod.snd hw).symm

/-- Bridge to the library: `b(S) = 2 (|X_0(S)| + |X_1(S)| + |X_2(S)|)`, twice the number of
exits `X_i(S) = {v ∈ S : v + e_i ∉ S}`. -/
theorem exAO_cut_eq_exits (S : Finset Site) :
    exAO_cut S = 2 * ((lowTG_exits (unitVec 0) S).card + (lowTG_exits (unitVec 1) S).card +
      (lowTG_exits (unitVec 2) S).card) := by
  rw [exAO_cut_eq_sum, lowTG_bdry_card, lowTG_bdry_card, lowTG_bdry_card]
  ring

/-- Bridge to the library: `b(S) = 2 · isoFld_half S`. -/
theorem exAO_cut_eq (S : Finset Site) : exAO_cut S = 2 * isoFld_half S := by
  rw [exAO_cut_eq_exits, isoFldG_half_eq_exits]

/-- The projection along the direction `0` has as many points as the set of the pairs
`(v_1, v_2)`, `v ∈ S`. -/
theorem exAO_P_zero (S : Finset Site) : exAO_P 0 S = (S.image fun v ↦ (v 1, v 2)).card := by
  have h : exAO_proj 0 S = (S.image fun v ↦ (v 1, v 2)).image fun q : ℤ × ℤ ↦ ![0, q.1, q.2] := by
    rw [exAO_proj, Finset.image_image]
    refine Finset.image_congr fun v _ ↦ ?_
    funext d
    fin_cases d <;> simp [Function.update]
  rw [exAO_P, h, Finset.card_image_of_injective]
  intro q q' hq
  exact Prod.ext (by simpa using congrFun hq 1) (by simpa using congrFun hq 2)

/-- The projection along the direction `1` has as many points as the set of the pairs
`(v_0, v_2)`, `v ∈ S`. -/
theorem exAO_P_one (S : Finset Site) : exAO_P 1 S = (S.image fun v ↦ (v 0, v 2)).card := by
  have h : exAO_proj 1 S = (S.image fun v ↦ (v 0, v 2)).image fun q : ℤ × ℤ ↦ ![q.1, 0, q.2] := by
    rw [exAO_proj, Finset.image_image]
    refine Finset.image_congr fun v _ ↦ ?_
    funext d
    fin_cases d <;> simp [Function.update]
  rw [exAO_P, h, Finset.card_image_of_injective]
  intro q q' hq
  exact Prod.ext (by simpa using congrFun hq 0) (by simpa using congrFun hq 2)

/-- The projection along the direction `2` has as many points as the set of the pairs
`(v_0, v_1)`, `v ∈ S`. -/
theorem exAO_P_two (S : Finset Site) : exAO_P 2 S = (S.image fun v ↦ (v 0, v 1)).card := by
  have h : exAO_proj 2 S = (S.image fun v ↦ (v 0, v 1)).image fun q : ℤ × ℤ ↦ ![q.1, q.2, 0] := by
    rw [exAO_proj, Finset.image_image]
    refine Finset.image_congr fun v _ ↦ ?_
    funext d
    fin_cases d <;> simp [Function.update]
  rw [exAO_P, h, Finset.card_image_of_injective]
  intro q q' hq
  exact Prod.ext (by simpa using congrFun hq 0) (by simpa using congrFun hq 1)

/-- A step in the direction `i` does not change the projection along the direction `i`. -/
theorem exAO_update_add_unitVec (v : Site) (i : Fin 3) :
    Function.update (v + unitVec i) i 0 = Function.update v i 0 := by
  funext d
  by_cases hd : d = i
  · subst hd
    simp
  · simp [Function.update, hd, unitVec]

/-- Every line in the direction `i` that meets `S` contains an exit of `S`:
`P_i ≤ |X_i(S)|`. -/
theorem exAO_P_le_exits (i : Fin 3) (S : Finset Site) :
    exAO_P i S ≤ (lowTG_exits (unitVec i) S).card :=
  isoFldG_card_image_le_exits i (fun v ↦ Function.update v i 0)
    (fun v ↦ exAO_update_add_unitVec v i) S

/-- **Two cut edges in each occupied coordinate fibre** (paper, tex 4116: "a finite nonempty
spin set has at least two cut edges in each occupied coordinate fiber"). If the line through
`v ∈ S` in the direction `i` is considered (the sites with the same projection along `i`), at
least two cut edges of `S` in the direction `i` have their lower end on this line: the bond
above the highest site of `S` on the line and the bond below the lowest one. -/
theorem exAO_fibre_two_cut (S : Finset Site) (i : Fin 3) (v : Site) (hv : v ∈ S) :
    2 ≤ {b ∈ exAO_cutSet S |
      b.2 = i ∧ Function.update b.1 i 0 = Function.update v i 0}.ncard := by
  set F := S.filter fun w ↦ Function.update w i 0 = Function.update v i 0 with hF
  have hne : F.Nonempty := ⟨v, Finset.mem_filter.2 ⟨hv, rfl⟩⟩
  obtain ⟨t, ht, hmax⟩ := F.exists_max_image (fun w ↦ w i) hne
  obtain ⟨u, hu, hmin⟩ := F.exists_min_image (fun w ↦ w i) hne
  rw [hF, Finset.mem_filter] at ht hu
  have htop : t + unitVec i ∉ S := fun h ↦ by
    have := hmax _ (Finset.mem_filter.2 ⟨h, by rw [exAO_update_add_unitVec, ht.2]⟩)
    simp [unitVec] at this
  have hsub : Function.update (u - unitVec i) i 0 = Function.update u i 0 := by
    rw [← exAO_update_add_unitVec (u - unitVec i) i, sub_add_cancel]
  have hbot : u - unitVec i ∉ S := fun h ↦ by
    have := hmin _ (Finset.mem_filter.2 ⟨h, by rw [hsub, hu.2]⟩)
    simp [unitVec] at this
  have hne2 : ((t, i) : Site × Fin 3) ≠ (u - unitVec i, i) := fun h ↦ by
    have h1 := congrFun (congrArg Prod.fst h) i
    have h2 := hmin t (Finset.mem_filter.2 ht)
    simp only [Pi.sub_apply, unitVec, Pi.single_eq_same] at h1
    omega
  have hsubset : ({(t, i), (u - unitVec i, i)} : Set (Site × Fin 3)) ⊆ {b ∈ exAO_cutSet S |
      b.2 = i ∧ Function.update b.1 i 0 = Function.update v i 0} := by
    intro b hb
    rcases hb with rfl | rfl
    · exact ⟨fun h ↦ htop (h.1 ht.1), rfl, ht.2⟩
    · refine ⟨fun h ↦ hbot (h.2 ?_), rfl, hsub.trans hu.2⟩
      rw [sub_add_cancel]
      exact hu.1
  calc 2 = ({(t, i), (u - unitVec i, i)} : Set (Site × Fin 3)).ncard :=
        (Set.ncard_pair hne2).symm
    _ ≤ _ := Set.ncard_le_ncard hsubset
        ((exAO_cutSet_finite S).subset fun b hb ↦ hb.1)

end Ising3D
