import Ising.Shared.Lattice.Series.TorusHtGraph
import Ising.Shared.Criticality.InfraredBounds.Torus
import Ising.Shared.Lattice.Graphs.LatticeGibbsBridge
import Ising.Shared.Lattice.Clusters.BoxFormula

/-!
# Boxes inside the torus `(ℤ/L)³`

A box `box n` of `ℤ³` with sides `n d ≤ L` embeds in the torus `(ℤ/L)³` by reduction modulo
`L` followed by a translation `a` (`torusHtBoxMap`); the image of its lattice graph is
`torusHtBoxEdges L a n`.

* `torusHtBoxMap_injOn`: the embedding is injective on the box;
* `torusHtGraphLog_boxEdges`: the embedded box has the even-subgraph series of the box;
* `torusHtBoxEdges_subset`: its edges are bonds of the torus;
* `torusHt_bond_mem_boxEdges`: the bond `{x, x + e_i}` of the torus lies in the embedded box iff
  `(x_d - a_d) mod L + [d = i] < n d` in every direction `d`.
-/

namespace Ising3D

/-- The bond `{x, x + e_i}` of the torus with base point `x` and direction `i`. -/
def torusHtBond (L : ℕ) (p : InfraSite L × Fin 3) : Sym2 (InfraSite L) :=
  s(p.1, p.1 + infraUnit L p.2)

/-- Reduction modulo `L` followed by the translation by `a`. -/
def torusHtBoxMap (L : ℕ) (a : InfraSite L) (x : Site) : InfraSite L :=
  infraEmbed L x + a

/-- The lattice graph of the box `box n`, embedded in the torus by `torusHtBoxMap L a`. -/
def torusHtBoxEdges (L : ℕ) (a : InfraSite L) (n : Fin 3 → ℕ) : Finset (Sym2 (InfraSite L)) :=
  (latticeEdges (box n)).image (Sym2.map (torusHtBoxMap L a))

/-- The bonds of the torus are the images of the oriented bonds. -/
theorem torusHt_infraEdges_eq (L : ℕ) [NeZero L] :
    infraEdges L = Finset.univ.image (torusHtBond L) := rfl

/-- For `L ≥ 3` an oriented bond is determined by its unordered pair of ends. -/
theorem torusHtBond_injective (L : ℕ) (hL : 3 ≤ L) : Function.Injective (torusHtBond L) :=
  infra_bond_injective L hL

/-- The embedding of a box with sides at most `L` in the torus is injective. -/
theorem torusHtBoxMap_injOn {L : ℕ} (a : InfraSite L) {n : Fin 3 → ℕ} (hn : ∀ d, n d ≤ L) :
    Set.InjOn (torusHtBoxMap L a) (box n : Set Site) := by
  intro x hx y hy h
  rw [Finset.mem_coe, mem_box] at hx hy
  have h' : infraEmbed L x = infraEmbed L y := add_right_cancel h
  funext i
  have h1 : ((x i : ℤ) : ZMod L) = ((y i : ℤ) : ZMod L) := congrFun h' i
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
  have hxi := hx i
  have hyi := hy i
  have hni := hn i
  have h2 : |y i - x i| < (L : ℤ) := by
    rw [abs_lt]
    constructor <;> omega
  have h3 := Int.eq_zero_of_abs_lt_dvd h1 h2
  omega

/-- The embedded box has the same logarithmic even-subgraph series as the box. -/
theorem torusHtGraphLog_boxEdges {L : ℕ} (a : InfraSite L) {n : Fin 3 → ℕ}
    (hn : ∀ d, n d ≤ L) :
    torusHtGraphLog (torusHtBoxEdges L a n) = torusHtGraphLog (latticeEdges (box n)) :=
  torusHtGraphLog_image _ _ fun e he e' he' u hu v hv h ↦
    torusHtBoxMap_injOn a hn ((latticeEdges_valid _ e he).2 u hu)
      ((latticeEdges_valid _ e' he').2 v hv) h

/-- The embedding maps the lattice bond `{y, y + e_i}` to the bond of the torus based at the
image of `y`. -/
theorem torusHt_map_boxMap_bond (L : ℕ) (a : InfraSite L) (y : Site) (i : Fin 3) :
    Sym2.map (torusHtBoxMap L a) s(y, y + unitVec i) =
      torusHtBond L (torusHtBoxMap L a y, i) := by
  simp only [Sym2.map_mk, torusHtBond, torusHtBoxMap, infraEmbed_add, infraEmbed_unitVec]
  rw [add_right_comm]

/-- The edges of an embedded box are bonds of the torus. -/
theorem torusHtBoxEdges_subset (L : ℕ) [NeZero L] (a : InfraSite L) (n : Fin 3 → ℕ) :
    torusHtBoxEdges L a n ⊆ infraEdges L := by
  intro e he
  obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 he'
  rw [torusHt_map_boxMap_bond]
  exact infraEdges_mk_add_mem L _ _

/-- **Bonds of an embedded box.** For `L ≥ 3` and sides `n d ≤ L`, the bond `{x, x + e_i}` of
the torus lies in the box embedded at `a` iff `(x_d - a_d) mod L + [i = d] < n d` for every
direction `d`. -/
theorem torusHt_bond_mem_boxEdges {L : ℕ} [NeZero L] (hL : 3 ≤ L) (a : InfraSite L)
    {n : Fin 3 → ℕ} (hn : ∀ d, n d ≤ L) (p : InfraSite L × Fin 3) :
    torusHtBond L p ∈ torusHtBoxEdges L a n ↔
      ∀ d, (p.1 d - a d).val + (if p.2 = d then 1 else 0) < n d := by
  constructor
  · intro h
    obtain ⟨e, he, hep⟩ := Finset.mem_image.1 h
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 he
    rw [mem_bonds_iff] at hb
    rw [torusHt_map_boxMap_bond] at hep
    have hp : (torusHtBoxMap L a b.1, b.2) = p := torusHtBond_injective L hL hep
    subst hp
    intro d
    have h1 := mem_box.1 hb.1 d
    have h2 := mem_box.1 hb.2 d
    rw [add_unitVec_apply] at h2
    have hni := hn d
    have hval : ((torusHtBoxMap L a b.1 d - a d).val : ℤ) = b.1 d := by
      have h3 : torusHtBoxMap L a b.1 d - a d = ((b.1 d : ℤ) : ZMod L) := by
        simp [torusHtBoxMap, infraEmbed]
      rw [h3, ZMod.val_intCast, Int.emod_eq_of_lt h1.1 (by omega)]
    dsimp only
    by_cases hd : b.2 = d
    · simp only [hd, ↓reduceIte] at h2 ⊢
      omega
    · simp only [hd, ↓reduceIte] at h2 ⊢
      omega
  · intro h
    let y : Site := fun d ↦ ((p.1 d - a d).val : ℤ)
    have hy : torusHtBoxMap L a y = p.1 := by
      funext d
      simp [torusHtBoxMap, infraEmbed, y]
    have hmem : (y, p.2) ∈ bonds (box n) := by
      rw [mem_bonds_iff]
      refine ⟨mem_box.2 fun d ↦ ?_, mem_box.2 fun d ↦ ?_⟩
      · have h1 := h d
        dsimp only [y]
        split_ifs at h1 <;> omega
      · have h1 := h d
        rw [add_unitVec_apply]
        dsimp only [y]
        split_ifs at h1 ⊢ <;> omega
    refine Finset.mem_image.2 ⟨s(y, y + unitVec p.2),
      Finset.mem_image.2 ⟨(y, p.2), hmem, rfl⟩, ?_⟩
    rw [torusHt_map_boxMap_bond, hy]

end Ising3D
