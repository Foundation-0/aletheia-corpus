import Ising.Shared.Criticality.BubbleDivergence.LatticeDefs

/-!
# Bubble divergence, stage S9a (L7): coordinate-permutation symmetry and the six directions

* `bubble_graphGibbs_image` (referee L1c, locked): a graph Gibbs state is invariant under an
  injective relabelling of the vertices.
* `bubble_twoPoint_perm` (locked): the two-point function is invariant under permutations of
  the coordinates.
* Consequences for the six directions of the six-box inequality, proved here with the signed
  coordinate permutations `bubbleDirMap k` (and `twoPoint_neg`): `bubble_twoPoint_refl_zero`
  (`G(R_k 0) = g(2n)`) and `bubble_dirTerm_eq` (the six direction terms are equal).
-/

open Filter Topology

namespace Ising3D

/-- The spin of a relabelled configuration at a relabelled vertex. -/
theorem bubbleSymm_spin_image {V W : Type*} [DecidableEq V] [DecidableEq W] {f : V → W}
    (hf : Function.Injective f) (S : Finset V) (x : V) :
    spin (S.image f) (f x) = spin S x := by
  simp only [spin, hf.mem_finset_image]

/-- Transport of a graph Gibbs state along an injective relabelling of the vertices, for an
arbitrary observable (pulled back along the relabelling). -/
theorem bubbleSymm_graphGibbs_image_obs {V W : Type*} [DecidableEq V] [DecidableEq W]
    (f : V → W) (hf : Function.Injective f) (Vs : Finset V) (E : Finset (Sym2 V)) (β : ℝ)
    (B : Finset W → ℝ) :
    graphGibbs (Vs.image f) (E.image (Sym2.map f)) (fun _ ↦ β) B =
      graphGibbs Vs E (fun _ ↦ β) (fun S ↦ B (S.image f)) := by
  have hp : ∀ (S : Finset V) (e : Sym2 V),
      pairSpin (S.image f) (Sym2.map f e) = pairSpin S e := by
    intro S e
    induction e using Sym2.ind with
    | h x y => simp only [pairSpin, Sym2.map_mk, Sym2.lift_mk, bubbleSymm_spin_image hf]
  have hE : ∀ S : Finset V, ∑ e ∈ E.image (Sym2.map f), β * pairSpin (S.image f) e =
      ∑ e ∈ E, β * pairSpin S e := by
    intro S
    rw [Finset.sum_image fun a _ b _ h ↦ Sym2.map.injective hf h]
    simp only [hp]
  rw [graphGibbs, graphGibbs, Finset.powerset_image,
    Finset.sum_image fun a _ b _ h ↦ Finset.image_injective hf h,
    Finset.sum_image fun a _ b _ h ↦ Finset.image_injective hf h]
  simp only [hE]

/-- **Transport** (referee L1c): a graph Gibbs state is invariant under an injective
relabelling of the vertices (and of the bonds accordingly). -/
theorem bubble_graphGibbs_image {V W : Type*} [DecidableEq V] [DecidableEq W] (f : V → W)
    (hf : Function.Injective f) (Vs : Finset V) (E : Finset (Sym2 V)) (β : ℝ) (A : Finset V) :
    graphGibbs (Vs.image f) (E.image (Sym2.map f)) (fun _ ↦ β)
        (fun T ↦ ∏ x ∈ A.image f, spin T x) =
      graphGibbs Vs E (fun _ ↦ β) (fun S ↦ ∏ x ∈ A, spin S x) := by
  rw [bubbleSymm_graphGibbs_image_obs f hf]
  refine congrArg _ (funext fun S ↦ ?_)
  rw [Finset.prod_image fun a _ b _ h ↦ hf h]
  simp only [bubbleSymm_spin_image hf]

/-- Permuting the coordinates of a translate by a unit vector. -/
theorem bubbleSymm_perm_add_unitVec (σ : Equiv.Perm (Fin 3)) (y : Site) (d : Fin 3) :
    (fun j ↦ (y + unitVec d) (σ j)) = (fun j ↦ y (σ j)) + unitVec (σ.symm d) := by
  funext j
  simp only [Pi.add_apply, unitVec, Pi.single_apply, Equiv.eq_symm_apply]

/-- Permuting the coordinates maps a centred cube onto itself. -/
theorem bubbleSymm_cube_image (σ : Equiv.Perm (Fin 3)) (n : ℕ) :
    (cube n).image (fun y : Site ↦ fun j ↦ y (σ j)) = cube n := by
  ext y
  rw [Finset.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_cube_iff_abs_le] at hz ⊢
    exact fun d ↦ hz (σ d)
  · intro hy
    refine ⟨fun j ↦ y (σ.symm j), ?_, funext fun j ↦ by simp⟩
    rw [mem_cube_iff_abs_le] at hy ⊢
    exact fun d ↦ hy (σ.symm d)

/-- Permuting the coordinates maps the lattice edges of a region onto the lattice edges of the
permuted region. -/
theorem bubbleSymm_latticeEdges_image (σ : Equiv.Perm (Fin 3)) (Λ : Finset Site) :
    (latticeEdges Λ).image (Sym2.map fun y : Site ↦ fun j ↦ y (σ j)) =
      latticeEdges (Λ.image fun y : Site ↦ fun j ↦ y (σ j)) := by
  have hinj : Function.Injective fun y : Site ↦ fun j ↦ y (σ j) := fun y z h ↦
    funext fun j ↦ by simpa using congrFun h (σ.symm j)
  ext e
  simp only [latticeEdges, Finset.image_image, Finset.mem_image, mem_bonds_iff,
    Function.comp_def, Sym2.map_mk]
  constructor
  · rintro ⟨⟨y, d⟩, ⟨hy, hyd⟩, rfl⟩
    refine ⟨(fun j ↦ y (σ j), σ.symm d), ⟨⟨y, hy, rfl⟩, ⟨y + unitVec d, hyd,
      bubbleSymm_perm_add_unitVec σ y d⟩⟩, ?_⟩
    rw [bubbleSymm_perm_add_unitVec]
  · rintro ⟨⟨z, d⟩, ⟨⟨y, hy, rfl⟩, ⟨w, hw, hwz⟩⟩, rfl⟩
    have hw' : w = y + unitVec (σ d) := hinj (by
      beta_reduce
      rw [hwz, bubbleSymm_perm_add_unitVec, Equiv.symm_apply_apply])
    subst hw'
    exact ⟨(y, σ d), ⟨hy, hw⟩, by rw [bubbleSymm_perm_add_unitVec, Equiv.symm_apply_apply]⟩

/-- **Coordinate-permutation symmetry** of the two-point function (referee L7). -/
theorem bubble_twoPoint_perm (β : ℝ) (hβ : 0 ≤ β) (σ : Equiv.Perm (Fin 3)) (x : Site) :
    twoPoint β (fun j ↦ x (σ j)) = twoPoint β x := by
  have hinj : Function.Injective fun y : Site ↦ fun j ↦ y (σ j) := fun y z h ↦
    funext fun j ↦ by simpa using congrFun h (σ.symm j)
  have hn : ∀ n : ℕ,
      gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ spin S 0 * spin S fun j ↦ x (σ j)) =
        gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ spin S 0 * spin S x) := by
    intro n
    have e1 := gibbs_eq_graphGibbs (cube n) β (fun S ↦ spin S 0 * spin S fun j ↦ x (σ j))
    have e2 := gibbs_eq_graphGibbs (cube n) β (fun S ↦ spin S 0 * spin S x)
    have h := bubbleSymm_graphGibbs_image_obs _ hinj (cube n) (latticeEdges (cube n)) β
      (fun S ↦ spin S 0 * spin S fun j ↦ x (σ j))
    rw [bubbleSymm_latticeEdges_image, bubbleSymm_cube_image] at h
    rw [e1, e2, h]
    refine congrArg _ (funext fun S ↦ ?_)
    exact congrArg₂ (· * ·) (bubbleSymm_spin_image hinj S 0) (bubbleSymm_spin_image hinj S x)
  -- the finite-volume correlations agree on every cube; pass to the limit
  have hlim := tendsto_twoPoint_of_sandwich β hβ x cube 0 (fun _ ↦ subset_rfl)
    (fun _ ↦ subset_rfl)
  exact ((tendsto_congr hn).2 hlim).limUnder_eq

/-- The signed coordinate permutation taking the direction `(0, +)` to the direction `k`:
it swaps the coordinates `0` and `i` and multiplies by the sign `ε`, for `k = (i, ε)`. -/
def bubbleDirMap (k : Fin 3 × Bool) (x : Site) : Site :=
  fun j ↦ bubbleSign k.2 * x (Equiv.swap 0 k.1 j)

/-- The direction map is an involution. -/
theorem bubbleDirMap_involutive (k : Fin 3 × Bool) : Function.Involutive (bubbleDirMap k) := by
  intro x
  funext j
  simp only [bubbleDirMap, Equiv.swap_apply_self]
  rw [← mul_assoc, bubbleSign_mul_self, one_mul]

/-- The two-point function is invariant under the direction maps. -/
theorem bubble_twoPoint_dirMap (β : ℝ) (hβ : 0 ≤ β) (k : Fin 3 × Bool) (x : Site) :
    twoPoint β (bubbleDirMap k x) = twoPoint β x := by
  rcases bubbleSign_eq k.2 with h | h
  · have e : bubbleDirMap k x = fun j ↦ x (Equiv.swap 0 k.1 j) := by
      funext j
      simp [bubbleDirMap, h]
    rw [e, bubble_twoPoint_perm β hβ]
  · have e : bubbleDirMap k x = -(fun j ↦ x (Equiv.swap 0 k.1 j)) := by
      funext j
      simp [bubbleDirMap, h]
    rw [e, twoPoint_neg β hβ, bubble_twoPoint_perm β hβ]

/-- The direction maps preserve the centred cubes. -/
theorem bubbleDirMap_mem_cube (k : Fin 3 × Bool) {m : ℕ} {x : Site} :
    bubbleDirMap k x ∈ cube m ↔ x ∈ cube m := by
  have habs : ∀ j, |bubbleDirMap k x j| = |x (Equiv.swap 0 k.1 j)| := by
    intro j
    rcases bubbleSign_eq k.2 with hs | hs <;> simp [bubbleDirMap, hs]
  rw [mem_cube_iff_abs_le, mem_cube_iff_abs_le]
  constructor
  · intro h d
    have h1 := h (Equiv.swap 0 k.1 d)
    rwa [habs, Equiv.swap_apply_self] at h1
  · intro h d
    rw [habs]
    exact h _

/-- The direction maps are additive. -/
theorem bubbleDirMap_sub (k : Fin 3 × Bool) (x y : Site) :
    bubbleDirMap k (x - y) = bubbleDirMap k x - bubbleDirMap k y := by
  funext j
  simp [bubbleDirMap, mul_sub]

/-- The direction maps preserve the nearest-neighbour relation. -/
theorem bubbleDirMap_mem_bubbleNbrs (k : Fin 3 × Bool) {x y : Site} (h : y ∈ bubbleNbrs x) :
    bubbleDirMap k y ∈ bubbleNbrs (bubbleDirMap k x) := by
  rw [mem_bubbleNbrs] at h ⊢
  have hsw : ∀ d j : Fin 3, (Equiv.swap 0 k.1 j = d) = (j = Equiv.swap 0 k.1 d) := fun d j ↦
    propext Equiv.swap_apply_eq_iff
  obtain ⟨d, rfl | rfl⟩ := h <;> refine ⟨Equiv.swap 0 k.1 d, ?_⟩ <;>
    rcases bubbleSign_eq k.2 with hs | hs
  · left
    funext j
    simp [bubbleDirMap, hs, unitVec, Pi.single_apply, hsw]
  · right
    funext j
    simp only [bubbleDirMap, hs, unitVec, Pi.single_apply, hsw, Pi.add_apply, Pi.sub_apply]
    split_ifs <;> ring
  · right
    funext j
    simp [bubbleDirMap, hs, unitVec, Pi.single_apply, hsw]
  · left
    funext j
    simp only [bubbleDirMap, hs, unitVec, Pi.single_apply, hsw, Pi.add_apply, Pi.sub_apply]
    split_ifs <;> ring

/-- The direction map intertwines the reflection of the direction `(0, +)` with that of the
direction `k`. -/
theorem bubbleRefl_bubbleDirMap (k : Fin 3 × Bool) (n : ℕ) (x : Site) :
    bubbleRefl k n (bubbleDirMap k x) = bubbleDirMap k (bubbleRefl (0, true) n x) := by
  funext j
  by_cases hj : j = k.1
  · subst hj
    rw [bubbleRefl, bubbleSiteRefl_apply_self]
    simp only [bubbleDirMap, Equiv.swap_apply_right, bubbleRefl, bubbleSiteRefl_apply_self,
      bubbleSign, ↓reduceIte]
    ring
  · have h0 : Equiv.swap 0 k.1 j ≠ 0 := by
      intro h
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at h
      exact hj h
    rw [bubbleRefl, bubbleSiteRefl_apply_of_ne hj]
    simp only [bubbleDirMap, bubbleRefl]
    rw [bubbleSiteRefl_apply_of_ne h0]

/-- The mirror image of the origin in the plane `x₀ = n` is `2n e₀`. -/
theorem bubbleRefl_zero_true_zero (n : ℕ) :
    bubbleRefl (0, true) n 0 = (2 * n) • unitVec 0 := by
  funext j
  by_cases hj : j = 0
  · subst hj
    simp [bubbleRefl, bubbleSiteRefl, bubbleSign, unitVec]
  · simp [bubbleRefl, bubbleSiteRefl, unitVec, hj]

/-- The two-point function at the mirror image of the origin in any of the six planes
`ε x_i = n` is `g(2n)`. -/
theorem bubble_twoPoint_refl_zero (β : ℝ) (hβ : 0 ≤ β) (k : Fin 3 × Bool) (n : ℕ) :
    twoPoint β (bubbleRefl k n 0) = bubbleAxis β (2 * n) := by
  have h0 : bubbleDirMap k 0 = 0 := by
    funext j
    simp [bubbleDirMap]
  have h := bubbleRefl_bubbleDirMap k n 0
  rw [h0] at h
  rw [h, bubble_twoPoint_dirMap β hβ, bubbleRefl_zero_true_zero, bubbleAxis]

/-- The six direction terms of the six-box inequality are equal. -/
theorem bubble_dirTerm_eq (β : ℝ) (hβ : 0 ≤ β) (k : Fin 3 × Bool) (n : ℕ) :
    bubbleDirTerm β k n = bubbleDirTerm β (0, true) n := by
  symm
  unfold bubbleDirTerm
  refine Finset.sum_equiv (bubbleDirMap_involutive k).toPerm
    (fun x ↦ (bubbleDirMap_mem_cube k).symm) fun x _ ↦ ?_
  refine Finset.sum_equiv (bubbleDirMap_involutive k).toPerm (fun y ↦ ?_) fun y _ ↦ ?_
  · refine ⟨bubbleDirMap_mem_bubbleNbrs k, fun h ↦ ?_⟩
    have h' := bubbleDirMap_mem_bubbleNbrs k h
    simp only [Function.Involutive.coe_toPerm] at h'
    rwa [bubbleDirMap_involutive k x, bubbleDirMap_involutive k y] at h'
  · simp only [Function.Involutive.coe_toPerm]
    rw [bubbleRefl_bubbleDirMap, bubbleRefl_bubbleDirMap, ← bubbleDirMap_sub,
      bubble_twoPoint_dirMap β hβ, bubble_twoPoint_dirMap β hβ, bubble_twoPoint_dirMap β hβ]
end Ising3D
