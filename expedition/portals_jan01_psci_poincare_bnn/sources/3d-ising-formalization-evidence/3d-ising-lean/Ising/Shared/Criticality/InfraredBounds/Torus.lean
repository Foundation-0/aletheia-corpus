import Ising.Shared.Criticality.InfraredBounds.Definitions
import Ising.Shared.Criticality.BubbleDivergence.Symmetry

/-!
# Infrared bound, stage IR-D: the torus, its symmetries and the embedding of cubes

* Basic facts on the torus `(ℤ/L)³`: `infraEdges_valid` (the bonds are non-diagonal for
  `L ≥ 2`), `infraEdges_mk_mem_iff`, `infra_bond_injective` (the oriented bonds `(x, i)` are in
  bijection with the bonds for `L ≥ 3`), `infraEdges_sum`.
* Relabelling: `infraZ_image`, `infraCount_image` (injective relabelling of the vertices) and
  `infra_graphGibbs_image_of_injOn` (relabelling injective on the vertex set only),
  `infra_graphGibbs_congr`.
* Translation invariance on the torus: `infraEdges_image_add`, `infraZ_translate`,
  `infraCount_translate`, `infraGibbs_translate`, `infra_translate_norm_le`.
* The embedding of the lattice: `infraEmbed_add`, `infraEmbed_unitVec`, `infraEmbed_injOn`
  (`infraEmbed L` is injective on `cube M` when `2M + 1 ≤ L`).
-/

namespace Ising3D

noncomputable section

/-! ### Basic facts on the torus -/

/-- The unit vector in direction `i` has `i`-th coordinate `1`. -/
theorem infraUnit_apply_self (L : ℕ) (i : Fin 3) : infraUnit L i i = 1 := by
  simp [infraUnit]

/-- The unit vector in direction `i` vanishes in the other coordinates. -/
theorem infraUnit_apply_ne (L : ℕ) {i j : Fin 3} (h : j ≠ i) : infraUnit L i j = 0 := by
  simp [infraUnit, h]

/-- In `ZMod L`, `L ≥ 2`, one is not zero. -/
theorem infra_one_ne_zero {L : ℕ} (hL : 2 ≤ L) : (1 : ZMod L) ≠ 0 := by
  intro h
  have h1 := congrArg ZMod.val h
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at h1
  exact one_ne_zero h1

/-- In `ZMod L`, `L ≥ 3`, two is not zero. -/
theorem infra_two_ne_zero {L : ℕ} (hL : 3 ≤ L) : (1 : ZMod L) + 1 ≠ 0 := by
  intro h
  have h1 := congrArg ZMod.val h
  have h2 : ((1 : ZMod L) + 1) = ((2 : ℕ) : ZMod L) := by norm_num
  rw [h2, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at h1
  exact two_ne_zero h1

/-- The unit vectors of the torus are nonzero for `L ≥ 2`. -/
theorem infraUnit_ne_zero {L : ℕ} (hL : 2 ≤ L) (i : Fin 3) : infraUnit L i ≠ 0 := by
  intro h
  have h1 := congrFun h i
  rw [infraUnit_apply_self] at h1
  exact infra_one_ne_zero hL h1

/-- The bonds of the torus are non-diagonal for `L ≥ 2`. -/
theorem infraEdges_valid (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    ∀ e ∈ infraEdges L, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ (Finset.univ : Finset (InfraSite L)) := by
  intro e he
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 he
  refine ⟨?_, fun v _ ↦ Finset.mem_univ v⟩
  rw [Sym2.mk_isDiag_iff]
  intro h
  exact infraUnit_ne_zero hL p.2 (left_eq_add.mp h)

/-- The bond `s(x, x + e_i)` is a bond of the torus. -/
theorem infraEdges_mk_add_mem (L : ℕ) [NeZero L] (x : InfraSite L) (i : Fin 3) :
    s(x, x + infraUnit L i) ∈ infraEdges L :=
  Finset.mem_image.2 ⟨(x, i), Finset.mem_univ _, rfl⟩

/-- Two sites of the torus form a bond iff they differ by a unit vector. -/
theorem infraEdges_mk_mem_iff {L : ℕ} [NeZero L] {u v : InfraSite L} :
    s(u, v) ∈ infraEdges L ↔ ∃ i, v = u + infraUnit L i ∨ u = v + infraUnit L i := by
  constructor
  · intro h
    obtain ⟨p, -, hp⟩ := Finset.mem_image.1 h
    rcases Sym2.eq_iff.1 hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨p.2, Or.inl (by rw [← h1, ← h2])⟩
    · exact ⟨p.2, Or.inr (by rw [← h1, ← h2])⟩
  · rintro ⟨i, rfl | rfl⟩
    · exact infraEdges_mk_add_mem L u i
    · rw [Sym2.eq_swap]
      exact infraEdges_mk_add_mem L v i

/-- For `L ≥ 3` the oriented bonds `(x, i)` are in bijection with the bonds `s(x, x + e_i)`. -/
theorem infra_bond_injective (L : ℕ) (hL : 3 ≤ L) :
    Function.Injective fun p : InfraSite L × Fin 3 ↦ s(p.1, p.1 + infraUnit L p.2) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only at h1 h2
    subst h1
    have hu : infraUnit L i = infraUnit L j := add_left_cancel h2
    have hij : i = j := by
      by_contra hne
      have h3 := congrFun hu i
      rw [infraUnit_apply_self, infraUnit_apply_ne L hne] at h3
      exact infra_one_ne_zero (by omega) h3
    rw [hij]
  · exfalso
    simp only at h1 h2
    have h3 : infraUnit L i + infraUnit L j = 0 := by
      have : y + (infraUnit L i + infraUnit L j) = y := by
        rw [add_comm (infraUnit L i), ← add_assoc, ← h1, h2]
      exact add_eq_left.mp this
    have h4 := congrFun h3 i
    rw [Pi.add_apply, infraUnit_apply_self, Pi.zero_apply] at h4
    by_cases hij : i = j
    · subst hij
      rw [infraUnit_apply_self] at h4
      exact infra_two_ne_zero hL h4
    · rw [infraUnit_apply_ne L hij, add_zero] at h4
      exact infra_one_ne_zero (by omega) h4

/-- A sum over the bonds of the torus is a sum over the oriented bonds, for `L ≥ 3`. -/
theorem infraEdges_sum (L : ℕ) [NeZero L] (hL : 3 ≤ L) (F : Sym2 (InfraSite L) → ℝ) :
    ∑ e ∈ infraEdges L, F e = ∑ x : InfraSite L, ∑ i, F s(x, x + infraUnit L i) := by
  rw [infraEdges, Finset.sum_image fun p _ q _ h ↦ infra_bond_injective L hL h,
    ← Finset.univ_product_univ, Finset.sum_product]

/-! ### Relabelling -/

/-- The partition function with an edge field under an injective relabelling of the
vertices. -/
theorem infraZ_image {V W : Type*} [DecidableEq V] [DecidableEq W] (φ : V → W)
    (hφ : Function.Injective φ) (Vs : Finset V) (E : Finset (Sym2 V)) (β : ℝ)
    (f : W → W → ℝ) :
    infraZ (Vs.image φ) (E.image (Sym2.map φ)) β f =
      infraZ Vs E β (fun x y ↦ f (φ x) (φ y)) := by
  have hp : ∀ (S : Finset V) (e : Sym2 V),
      infraTerm f (S.image φ) (Sym2.map φ e) = infraTerm (fun x y ↦ f (φ x) (φ y)) S e := by
    intro S e
    induction e using Sym2.ind with
    | h x y => simp only [Sym2.map_mk, infraTerm_mk, bubbleSymm_spin_image hφ]
  rw [infraZ, infraZ, Finset.powerset_image,
    Finset.sum_image fun a _ b _ h ↦ Finset.image_injective hφ h]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.sum_image fun a _ b _ h ↦ Sym2.map.injective hφ h]
  simp only [hp]

/-- The number of nonzero bonds under an injective relabelling of the vertices. -/
theorem infraCount_image {V W : Type*} [DecidableEq V] [DecidableEq W] (φ : V → W)
    (hφ : Function.Injective φ) (E : Finset (Sym2 V)) (f : W → W → ℝ) :
    infraCount (E.image (Sym2.map φ)) f = infraCount E (fun x y ↦ f (φ x) (φ y)) := by
  have hq : ∀ e : Sym2 V, infraQuad f (Sym2.map φ e) = infraQuad (fun x y ↦ f (φ x) (φ y)) e := by
    intro e
    induction e using Sym2.ind with
    | h x y => rfl
  rw [infraCount, infraCount, Finset.filter_image,
    Finset.card_image_of_injective _ (Sym2.map.injective hφ)]
  congr 1
  exact Finset.filter_congr fun e _ ↦ by rw [hq]

/-- A graph Gibbs state only sees the observable on the configurations inside the vertex
set. -/
theorem infra_graphGibbs_congr {V : Type*} [DecidableEq V] (Vs : Finset V)
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) {A A' : Finset V → ℝ}
    (h : ∀ S ⊆ Vs, A S = A' S) : graphGibbs Vs E J A = graphGibbs Vs E J A' := by
  unfold graphGibbs
  congr 1
  exact Finset.sum_congr rfl fun S hS ↦ by rw [h S (Finset.mem_powerset.1 hS)]

/-- The spin of a relabelled configuration at a relabelled vertex, for a relabelling injective
on the vertex set. -/
theorem infra_spin_image_of_injOn {V W : Type*} [DecidableEq V] [DecidableEq W] {φ : V → W}
    {Vs : Finset V} (hφ : Set.InjOn φ Vs) {S : Finset V} (hS : S ⊆ Vs) {x : V} (hx : x ∈ Vs) :
    spin (S.image φ) (φ x) = spin S x := by
  have : φ x ∈ S.image φ ↔ x ∈ S := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, hxy⟩
      rwa [← hφ (hS hy) hx hxy]
    · exact fun h ↦ ⟨x, h, rfl⟩
  simp only [spin, this]

/-- **Relabelling along a map injective on the vertex set**: a graph Gibbs state on `Vs` with
bonds inside `Vs` is transported by any map `φ` that is injective on `Vs`. -/
theorem infra_graphGibbs_image_of_injOn {V W : Type*} [DecidableEq V] [DecidableEq W]
    (φ : V → W) (Vs : Finset V) (hφ : Set.InjOn φ Vs) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ∀ v ∈ e, v ∈ Vs) (β : ℝ) (B : Finset W → ℝ) :
    graphGibbs (Vs.image φ) (E.image (Sym2.map φ)) (fun _ ↦ β) B =
      graphGibbs Vs E (fun _ ↦ β) (fun S ↦ B (S.image φ)) := by
  have hspin : ∀ S ⊆ Vs, ∀ x ∈ Vs, spin (S.image φ) (φ x) = spin S x :=
    fun S hS x hx ↦ infra_spin_image_of_injOn hφ hS hx
  have hp : ∀ S ⊆ Vs, ∀ e ∈ E, pairSpin (S.image φ) (Sym2.map φ e) = pairSpin S e := by
    intro S hS e he
    have hv := hE e he
    induction e using Sym2.ind with
    | h x y =>
      simp only [pairSpin, Sym2.map_mk, Sym2.lift_mk]
      rw [hspin S hS x (hv x (Sym2.mem_mk_left x y)), hspin S hS y (hv y (Sym2.mem_mk_right x y))]
  have hinjE : Set.InjOn (Sym2.map φ) (E : Set (Sym2 V)) := by
    intro e he e' he' h
    have hv := hE e he
    have hv' := hE e' he'
    induction e using Sym2.ind with
    | h x y =>
      induction e' using Sym2.ind with
      | h x' y' =>
        have hx := hv x (Sym2.mem_mk_left x y)
        have hy := hv y (Sym2.mem_mk_right x y)
        have hx' := hv' x' (Sym2.mem_mk_left x' y')
        have hy' := hv' y' (Sym2.mem_mk_right x' y')
        simp only [Sym2.map_mk] at h
        rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hφ hx hx' h1, hφ hy hy' h2]
        · rw [hφ hx hy' h1, hφ hy hx' h2, Sym2.eq_swap]
  have hinjS : Set.InjOn (Finset.image φ) (Vs.powerset : Set (Finset V)) := by
    intro A hA B hB h
    rw [Finset.mem_coe, Finset.mem_powerset] at hA hB
    ext x
    constructor
    · intro hx
      have : φ x ∈ B.image φ := h ▸ Finset.mem_image_of_mem φ hx
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 this
      rwa [← hφ (hB hy) (hA hx) hxy]
    · intro hx
      have : φ x ∈ A.image φ := h ▸ Finset.mem_image_of_mem φ hx
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 this
      rwa [← hφ (hA hy) (hB hx) hxy]
  have hE' : ∀ S ∈ Vs.powerset, ∑ e ∈ E.image (Sym2.map φ), β * pairSpin (S.image φ) e =
      ∑ e ∈ E, β * pairSpin S e := by
    intro S hS
    rw [Finset.sum_image hinjE]
    exact Finset.sum_congr rfl fun e he ↦ by rw [hp S (Finset.mem_powerset.1 hS) e he]
  rw [graphGibbs, graphGibbs, Finset.powerset_image, Finset.sum_image hinjS,
    Finset.sum_image hinjS]
  congr 1
  · exact Finset.sum_congr rfl fun S hS ↦ by rw [hE' S hS]
  · exact Finset.sum_congr rfl fun S hS ↦ by rw [hE' S hS]

/-! ### Translation invariance on the torus -/

/-- The bonds of the torus are invariant under translations. -/
theorem infraEdges_image_add (L : ℕ) [NeZero L] (c : InfraSite L) :
    (infraEdges L).image (Sym2.map (· + c)) = infraEdges L := by
  ext e
  constructor
  · intro he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 he'
    rw [Sym2.map_mk, add_right_comm]
    exact infraEdges_mk_add_mem L _ _
  · intro he
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 he
    refine Finset.mem_image.2 ⟨s(p.1 - c, p.1 - c + infraUnit L p.2),
      infraEdges_mk_add_mem L _ _, ?_⟩
    rw [Sym2.map_mk]
    congr 1 <;> abel

/-- The image of the whole torus under a translation is the whole torus. -/
theorem infra_univ_image_add (L : ℕ) [NeZero L] (c : InfraSite L) :
    (Finset.univ : Finset (InfraSite L)).image (· + c) = Finset.univ :=
  Finset.image_univ_of_surjective (add_right_surjective c)

/-- **Translation invariance of the partition function with an edge field** on the torus. -/
theorem infraZ_translate (L : ℕ) [NeZero L] (β : ℝ) (c : InfraSite L)
    (f : InfraSite L → InfraSite L → ℝ) :
    infraZ Finset.univ (infraEdges L) β (fun x y ↦ f (x + c) (y + c)) =
      infraZ Finset.univ (infraEdges L) β f := by
  have h := infraZ_image (· + c) (add_left_injective c) (Finset.univ : Finset (InfraSite L))
    (infraEdges L) β f
  rw [infra_univ_image_add, infraEdges_image_add] at h
  exact h.symm

/-- Translation invariance of the number of nonzero bonds on the torus. -/
theorem infraCount_translate (L : ℕ) [NeZero L] (c : InfraSite L)
    (f : InfraSite L → InfraSite L → ℝ) :
    infraCount (infraEdges L) (fun x y ↦ f (x + c) (y + c)) = infraCount (infraEdges L) f := by
  have h := infraCount_image (· + c) (add_left_injective c) (infraEdges L) f
  rw [infraEdges_image_add] at h
  exact h.symm

/-- A translated edge field has sup norm at most that of the field. -/
theorem infra_translate_norm_le (L : ℕ) [NeZero L] (c : InfraSite L)
    (f : InfraSite L → InfraSite L → ℝ) : ‖fun x y ↦ f (x + c) (y + c)‖ ≤ ‖f‖ := by
  refine pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.2 fun x ↦ ?_
  refine pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.2 fun y ↦ ?_
  exact (norm_le_pi_norm (f (x + c)) (y + c)).trans (norm_le_pi_norm f (x + c))

/-- **Translation invariance of the torus Gibbs state**, for an arbitrary observable. -/
theorem infraGibbs_image_add (L : ℕ) [NeZero L] (β : ℝ) (c : InfraSite L)
    (B : Finset (InfraSite L) → ℝ) :
    infraGibbs L β (fun S ↦ B (S.image (· + c))) = infraGibbs L β B := by
  have h := bubbleSymm_graphGibbs_image_obs (· + c) (add_left_injective c)
    (Finset.univ : Finset (InfraSite L)) (infraEdges L) β B
  rw [infra_univ_image_add, infraEdges_image_add] at h
  exact h.symm

/-- **Translation invariance of the two-point function of the torus.** -/
theorem infraGibbs_translate (L : ℕ) [NeZero L] (β : ℝ) (c y z : InfraSite L) :
    infraGibbs L β (fun S ↦ spin S (y + c) * spin S (z + c)) =
      infraGibbs L β (fun S ↦ spin S y * spin S z) := by
  rw [← infraGibbs_image_add L β c fun S ↦ spin S (y + c) * spin S (z + c)]
  congr 1
  funext S
  rw [bubbleSymm_spin_image (add_left_injective c), bubbleSymm_spin_image (add_left_injective c)]

/-! ### The embedding of the lattice -/

/-- The reduction modulo `L` is additive. -/
theorem infraEmbed_add (L : ℕ) (x y : Site) :
    infraEmbed L (x + y) = infraEmbed L x + infraEmbed L y := by
  funext i
  simp [infraEmbed]

/-- The reduction modulo `L` commutes with subtraction. -/
theorem infraEmbed_sub (L : ℕ) (x y : Site) :
    infraEmbed L (x - y) = infraEmbed L x - infraEmbed L y := by
  funext i
  simp [infraEmbed]

/-- The reduction of the origin is the origin of the torus. -/
theorem infraEmbed_zero (L : ℕ) : infraEmbed L 0 = 0 := by
  funext i
  simp [infraEmbed]

/-- The reduction of a unit vector is a unit vector of the torus. -/
theorem infraEmbed_unitVec (L : ℕ) (d : Fin 3) : infraEmbed L (unitVec d) = infraUnit L d := by
  funext i
  by_cases h : i = d
  · subst h
    simp [infraEmbed, unitVec, infraUnit]
  · simp [infraEmbed, unitVec, infraUnit, h]

/-- The reduction modulo `L` is injective on the cube `[-M, M]³` when `2M + 1 ≤ L`. -/
theorem infraEmbed_injOn {L M : ℕ} (hL : 2 * M + 1 ≤ L) :
    Set.InjOn (infraEmbed L) (cube M : Set Site) := by
  intro x hx y hy h
  rw [Finset.mem_coe, mem_cube_iff_abs_le] at hx hy
  funext i
  have h1 : ((x i : ℤ) : ZMod L) = ((y i : ℤ) : ZMod L) := congrFun h i
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
  have hxi := abs_le.1 (hx i)
  have hyi := abs_le.1 (hy i)
  have h2 : |y i - x i| < (L : ℤ) := by
    rw [abs_lt]
    constructor <;> omega
  have h3 := Int.eq_zero_of_abs_lt_dvd h1 h2
  omega

end

end Ising3D
