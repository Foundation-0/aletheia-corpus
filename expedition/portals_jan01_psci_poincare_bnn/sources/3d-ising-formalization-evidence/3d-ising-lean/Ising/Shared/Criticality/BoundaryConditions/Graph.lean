import Ising.Shared.Foundations.Prelude

/-!
# FV-ADCS, combinatorial layer: connectivity in a finite set of bonds

Purely graph-theoretic definitions and lemmas of the finite-volume
Aizenman–Duminil-Copin–Sidoravicius argument (`AdcsMain`). Nothing here mentions currents,
Gibbs states or analysis: a configuration is a finite set `ξ : Finset (Sym2 V)` of open bonds.

* `adcsConn ξ u v`: `u` and `v` are connected by the bonds of `ξ` (reachability in
  `SimpleGraph.fromEdgeSet ξ`; diagonal bonds are ignored); `adcsConnTo ξ u T`: `u` is connected
  to some point of the finite set `T`.
* `adcsTri η Y D`: three points of `Y`, pairwise not connected in `η`, each connected in `η` to
  the core `D`. With `η = ξ ∩ E_H` this is the event `K_D` of the notes.
* `adcsReach η Y D` (the set `W` of the points of `D` connected to `Y`) and `adcsPairs η Y D`
  (the set `S` of the ordered pairs of points of `W` connected to each other).

* `adcsCT η Y D F`: the core `D` with bond set `F` is a coarse trifurcation of `η`.

Proved here: the induction principle `adcs_conn_induction`, the first-entry truncation
`adcsConnTo_sdiff`, branch creation `adcsTri_sdiff`, `adcsCT_union` (L6), and the two
deterministic ghost
lemmas `adcs_conn_ghost_of_not_conn` (L2b, graph part) and `adcsConnTo_of_conn_ghost` (L3).
-/

open Finset

namespace Ising3D

variable {V : Type*}

/-- `u` and `v` are connected by the bonds of `ξ`. -/
def adcsConn (ξ : Finset (Sym2 V)) (u v : V) : Prop :=
  (SimpleGraph.fromEdgeSet (ξ : Set (Sym2 V))).Reachable u v

/-- `u` is connected by the bonds of `ξ` to some point of `T`. -/
def adcsConnTo (ξ : Finset (Sym2 V)) (u : V) (T : Finset V) : Prop :=
  ∃ b ∈ T, adcsConn ξ u b

/-- Three points of `Y`, pairwise not connected in `η`, each connected in `η` to the core `D`.
-/
def adcsTri (η : Finset (Sym2 V)) (Y D : Finset V) : Prop :=
  ∃ b₁ ∈ Y, ∃ b₂ ∈ Y, ∃ b₃ ∈ Y, ¬ adcsConn η b₁ b₂ ∧ ¬ adcsConn η b₁ b₃ ∧ ¬ adcsConn η b₂ b₃ ∧
    adcsConnTo η b₁ D ∧ adcsConnTo η b₂ D ∧ adcsConnTo η b₃ D

open Classical in
/-- The set `W` of the points of the core `D` that are connected in `η` to `Y`. -/
noncomputable def adcsReach (η : Finset (Sym2 V)) (Y D : Finset V) : Finset V :=
  D.filter fun y ↦ adcsConnTo η y Y

open Classical in
/-- The set `S` of the ordered pairs (diagonal included) of points of `adcsReach η Y D` that are
connected to each other in `η`. -/
noncomputable def adcsPairs (η : Finset (Sym2 V)) (Y D : Finset V) : Finset (V × V) :=
  (adcsReach η Y D ×ˢ adcsReach η Y D).filter fun p ↦ adcsConn η p.1 p.2

/-- Connectivity is reflexive. -/
theorem adcsConn_refl (ξ : Finset (Sym2 V)) (u : V) : adcsConn ξ u u :=
  SimpleGraph.Reachable.refl u

/-- Connectivity is symmetric. -/
theorem adcsConn_symm {ξ : Finset (Sym2 V)} {u v : V} (h : adcsConn ξ u v) : adcsConn ξ v u :=
  SimpleGraph.Reachable.symm h

/-- Connectivity is transitive. -/
theorem adcsConn_trans {ξ : Finset (Sym2 V)} {u v w : V} (h₁ : adcsConn ξ u v)
    (h₂ : adcsConn ξ v w) : adcsConn ξ u w :=
  SimpleGraph.Reachable.trans h₁ h₂

/-- Connectivity is monotone in the set of bonds. -/
theorem adcsConn_mono {ξ ξ' : Finset (Sym2 V)} (h : ξ ⊆ ξ') {u v : V} (huv : adcsConn ξ u v) :
    adcsConn ξ' u v :=
  SimpleGraph.Reachable.mono (SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.2 h)) huv

/-- The two ends of a bond of `ξ` are connected. -/
theorem adcsConn_of_mem {ξ : Finset (Sym2 V)} {u v : V} (h : s(u, v) ∈ ξ) : adcsConn ξ u v := by
  by_cases huv : u = v
  · subst huv
    exact adcsConn_refl ξ u
  · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).2 ⟨Finset.mem_coe.2 h, huv⟩)

/-- **Induction along a connection.** A property that holds at `x` and is transported along
every bond of `ξ` holds at every point connected to `x`. -/
theorem adcs_conn_induction {ξ : Finset (Sym2 V)} {T : V → Prop} {x y : V}
    (h : adcsConn ξ x y) (hx : T x) (hT : ∀ u v, T u → s(u, v) ∈ ξ → T v) : T y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hx
  | cons hadj _ ih =>
    exact ih (hT _ _ hx (Finset.mem_coe.1 ((SimpleGraph.fromEdgeSet_adj _).1 hadj).1))

/-- A point of `T` is connected to `T`. -/
theorem adcsConnTo_of_mem (ξ : Finset (Sym2 V)) {u : V} {T : Finset V} (h : u ∈ T) :
    adcsConnTo ξ u T :=
  ⟨u, h, adcsConn_refl ξ u⟩

/-- Connectivity to a set is monotone in the set of bonds. -/
theorem adcsConnTo_mono {ξ ξ' : Finset (Sym2 V)} (h : ξ ⊆ ξ') {u : V} {T : Finset V}
    (hu : adcsConnTo ξ u T) : adcsConnTo ξ' u T := by
  obtain ⟨b, hb, hub⟩ := hu
  exact ⟨b, hb, adcsConn_mono h hub⟩

/-- Membership in the set `W` of the points of the core connected to `Y`. -/
theorem adcsReach_mem_iff {η : Finset (Sym2 V)} {Y D : Finset V} {y : V} :
    y ∈ adcsReach η Y D ↔ y ∈ D ∧ adcsConnTo η y Y := by
  classical
  simp only [adcsReach, Finset.mem_filter]

/-- Membership in the set `S` of connected pairs. -/
theorem adcsPairs_mem_iff {η : Finset (Sym2 V)} {Y D : Finset V} {p : V × V} :
    p ∈ adcsPairs η Y D ↔
      p.1 ∈ adcsReach η Y D ∧ p.2 ∈ adcsReach η Y D ∧ adcsConn η p.1 p.2 := by
  classical
  simp only [adcsPairs, Finset.mem_filter, Finset.mem_product, and_assoc]

/-- The set `W` is a subset of the core. -/
theorem adcsReach_subset (η : Finset (Sym2 V)) (Y D : Finset V) : adcsReach η Y D ⊆ D :=
  fun _ hy ↦ (adcsReach_mem_iff.1 hy).1

variable [DecidableEq V]

/-- **First-entry truncation.** Let every bond of `F` have both ends in `D`. A point connected
in `η` to `D` is still connected to `D` after the bonds of `F` are removed (cut the connection
at its first visit of `D`). -/
theorem adcsConnTo_sdiff {η F : Finset (Sym2 V)} {D : Finset V}
    (hF : ∀ e ∈ F, ∀ v ∈ e, v ∈ D) {y : V} (h : adcsConnTo η y D) :
    adcsConnTo (η \ F) y D := by
  obtain ⟨z, hz, hyz⟩ := h
  refine adcs_conn_induction (T := fun u ↦ adcsConnTo (η \ F) u D) (adcsConn_symm hyz)
    (adcsConnTo_of_mem _ hz) fun u v hu huv ↦ ?_
  by_cases hv : v ∈ D
  · exact adcsConnTo_of_mem _ hv
  · obtain ⟨b, hb, hub⟩ := hu
    have hmem : s(u, v) ∈ η \ F :=
      Finset.mem_sdiff.2 ⟨huv, fun hF' ↦ hv (hF _ hF' v (Sym2.mem_mk_right u v))⟩
    exact ⟨b, hb, adcsConn_trans (adcsConn_symm (adcsConn_of_mem hmem)) hub⟩

/-- **Branch creation** (L6). Let every bond of `F` have both ends in the core `D`. Three
points of `Y`, pairwise disconnected in `η` and connected to `D`, keep these properties when
the bonds of `F` are removed. -/
theorem adcsTri_sdiff {η F : Finset (Sym2 V)} {Y D : Finset V}
    (hF : ∀ e ∈ F, ∀ v ∈ e, v ∈ D) (h : adcsTri η Y D) : adcsTri (η \ F) Y D := by
  obtain ⟨b₁, h₁, b₂, h₂, b₃, h₃, h12, h13, h23, c₁, c₂, c₃⟩ := h
  exact ⟨b₁, h₁, b₂, h₂, b₃, h₃, fun h ↦ h12 (adcsConn_mono Finset.sdiff_subset h),
    fun h ↦ h13 (adcsConn_mono Finset.sdiff_subset h),
    fun h ↦ h23 (adcsConn_mono Finset.sdiff_subset h),
    adcsConnTo_sdiff hF c₁, adcsConnTo_sdiff hF c₂, adcsConnTo_sdiff hF c₃⟩

/-- The core `D` with bond set `F` is a **coarse trifurcation** of the configuration `η`: all
the bonds of `F` are open, and after removing them three points of `Y`, pairwise disconnected,
are still connected to `D`. -/
def adcsCT (η : Finset (Sym2 V)) (Y D : Finset V) (F : Finset (Sym2 V)) : Prop :=
  F ⊆ η ∧ adcsTri (η \ F) Y D

/-- **Branch creation** (L6), in the form used for insertion tolerance: opening the bonds of a
core that three pairwise disconnected points of `Y` reach creates a coarse trifurcation. -/
theorem adcsCT_union {η F : Finset (Sym2 V)} {Y D : Finset V}
    (hF : ∀ e ∈ F, ∀ v ∈ e, v ∈ D) (h : adcsTri η Y D) : adcsCT (η ∪ F) Y D F := by
  refine ⟨Finset.subset_union_right, ?_⟩
  rw [Finset.union_sdiff_right]
  exact adcsTri_sdiff hF h

/-- **L2b, graph part.** Let every bond of `ξ` outside `E_H` contain the ghost `g`. If `u` and
`v` are connected by bonds of `η ⊆ ξ` but not by the bonds of `ξ ∩ E_H`, then `u` is connected
to the ghost in `ξ`. -/
theorem adcs_conn_ghost_of_not_conn {EH ξ η : Finset (Sym2 V)} {g : V} (hη : η ⊆ ξ)
    (hg : ∀ e ∈ ξ, e ∉ EH → g ∈ e) {u v : V} (h : adcsConn η u v)
    (hn : ¬ adcsConn (ξ ∩ EH) u v) : adcsConn ξ u g := by
  have key : adcsConn ξ u g ∨ adcsConn (ξ ∩ EH) u v := by
    refine adcs_conn_induction (T := fun w ↦ adcsConn ξ u g ∨ adcsConn (ξ ∩ EH) u w) h
      (Or.inr (adcsConn_refl _ u)) fun w x hw hwx ↦ ?_
    rcases hw with hw | hw
    · exact Or.inl hw
    · have hwxξ : s(w, x) ∈ ξ := hη hwx
      by_cases hH : s(w, x) ∈ EH
      · exact Or.inr (adcsConn_trans hw (adcsConn_of_mem (Finset.mem_inter.2 ⟨hwxξ, hH⟩)))
      · have huw : adcsConn ξ u w := adcsConn_mono Finset.inter_subset_left hw
        rcases Sym2.mem_iff.1 (hg _ hwxξ hH) with rfl | rfl
        · exact Or.inl huw
        · exact Or.inl (adcsConn_trans huw (adcsConn_of_mem hwxξ))
  exact key.resolve_right hn

/-- **L3.** Let every bond of `ξ` outside `E_H` contain the ghost `g`, and let every bond
`s(x, g)` of `ξ` have `x ∈ Y`. A point `u ≠ g` connected to the ghost in `ξ` is connected to
`Y` by the bonds of `ξ ∩ E_H`. -/
theorem adcsConnTo_of_conn_ghost {EH ξ : Finset (Sym2 V)} {g : V} {Y : Finset V}
    (hg : ∀ e ∈ ξ, e ∉ EH → g ∈ e) (hY : ∀ x, s(x, g) ∈ ξ → x ∈ Y) {u : V} (hu : u ≠ g)
    (h : adcsConn ξ u g) : adcsConnTo (ξ ∩ EH) u Y := by
  have key : adcsConnTo (ξ ∩ EH) u Y ∨ (adcsConn (ξ ∩ EH) u g ∧ g ≠ g) := by
    refine adcs_conn_induction
      (T := fun w ↦ adcsConnTo (ξ ∩ EH) u Y ∨ (adcsConn (ξ ∩ EH) u w ∧ w ≠ g)) h
      (Or.inr ⟨adcsConn_refl _ u, hu⟩) fun w x hw hwx ↦ ?_
    rcases hw with hw | ⟨hw, hwg⟩
    · exact Or.inl hw
    · by_cases hxg : x = g
      · subst hxg
        exact Or.inl ⟨w, hY w hwx, hw⟩
      · have hH : s(w, x) ∈ EH := by
          by_contra hH
          rcases Sym2.mem_iff.1 (hg _ hwx hH) with h' | h'
          · exact hwg h'.symm
          · exact hxg h'.symm
        exact Or.inr ⟨adcsConn_trans hw (adcsConn_of_mem (Finset.mem_inter.2 ⟨hwx, hH⟩)), hxg⟩
  rcases key with h' | ⟨-, h'⟩
  · exact h'
  · exact absurd rfl h'

end Ising3D
