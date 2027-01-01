import Ising.Shared.Criticality.BubbleDivergence.CurrentDefs
import Ising.Shared.Criticality.Peierls.Critical
import Ising.Shared.Criticality.BubbleDivergence.Surface
import Ising.Shared.Analyticity.Pressure.CondBlockEnergy

/-!
# Bubble divergence, definitions II: the lattice objects

* `bubbleNbrs x`: the six nearest neighbours of a site.
* `bubblePhi β S = β Σ_{u ∈ S} Σ_{v ∉ S, v ∼ u} ⟨σ_0 σ_u⟩_{S,β}`: the quantity `φ_β(S)` of
  Duminil-Copin–Panis, Definition 1.1 (the correlation is the free state on `S`).
* `bubbleSiteRefl i c`: reflection in the site plane `x_i = c`; `bubbleRefl k n` for a direction
  `k = (i, ε) : Fin 3 × Bool` is the reflection `R_k` in the plane `ε x_i = n`
  (`bubbleSign ε = ± 1`); `bubbleLeft k n Λ`, `bubblePlane k n Λ` are the parts `ε x_i < n`,
  `ε x_i = n` of a region; `bubbleSymBox k n K = Λ_K ∪ R_k Λ_K` is the symmetric box.
* `bubbleDiagRefl i j c`, `bubbleAntiRefl i j c`: reflections in the diagonal site planes
  `x_i - x_j = c` and `x_i + x_j = c`.
* `bubbleAxis β m = G(m e₀)` (the function `g`), `bubbleChi β m = Σ_{Λ_m} G` (the truncated
  susceptibility `χ_m`), and the direction term
  `bubbleDirTerm β k n = Σ_{x ∈ Λ_{n-1}} Σ_{y ∼ x} (G(x) - G(R_k x)) G(R_k y - y)`
  (for `k = (0, +)` this is the quantity `a(n)` of the plan).

Proved here: every lattice reflection with a "height function" gives a reflection structure
`BubbleRS` on every symmetric finite region (`bubble_latticeRS`), in particular the six
coordinate reflections (`bubble_boxRS`); the induced bonds of a sub-region are its lattice edges;
`⟨σ_a σ_b⟩_β = G(b - a)` (`bubble_gibbsInf_pair`), monotonicity and positivity of two-point
correlations in the region (`bubble_gibbs_pair_mono`, `bubble_gibbs_pair_nonneg`).
-/

open Filter Topology

namespace Ising3D

/-- The six nearest neighbours of a site. -/
def bubbleNbrs (x : Site) : Finset Site :=
  (Finset.univ.image fun d : Fin 3 ↦ x + unitVec d) ∪
    Finset.univ.image fun d : Fin 3 ↦ x - unitVec d

/-- `φ_β(S) = β Σ_{u ∈ S} Σ_{v ∉ S, v ∼ u} ⟨σ_0 σ_u⟩_{S,β}`, with the free state on `S`. -/
noncomputable def bubblePhi (β : ℝ) (S : Finset Site) : ℝ :=
  β * ∑ u ∈ S, ∑ _v ∈ bubbleNbrs u \ S, gibbs S (fun _ ↦ β) 0 (fun T ↦ spin T 0 * spin T u)

/-- The sign `± 1` of a direction. -/
def bubbleSign (b : Bool) : ℤ := if b then 1 else -1

/-- Reflection in the site plane `x_i = c`. -/
def bubbleSiteRefl (i : Fin 3) (c : ℤ) (x : Site) : Site := Function.update x i (2 * c - x i)

/-- The reflection `R_k` in the site plane `ε x_i = n`, for the direction `k = (i, ε)`. -/
def bubbleRefl (k : Fin 3 × Bool) (n : ℕ) : Site → Site :=
  bubbleSiteRefl k.1 (bubbleSign k.2 * n)

/-- The part `ε x_i < n` of a region, strictly on the side of the origin. -/
def bubbleLeft (k : Fin 3 × Bool) (n : ℕ) (Λ : Finset Site) : Finset Site :=
  Λ.filter fun x ↦ bubbleSign k.2 * x k.1 < n

/-- The part `ε x_i = n` of a region, on the reflection plane. -/
def bubblePlane (k : Fin 3 × Bool) (n : ℕ) (Λ : Finset Site) : Finset Site :=
  Λ.filter fun x ↦ bubbleSign k.2 * x k.1 = n

/-- The symmetric box `Λ_K ∪ R_k Λ_K` of the direction `k`. -/
def bubbleSymBox (k : Fin 3 × Bool) (n K : ℕ) : Finset Site :=
  cube K ∪ (cube K).image (bubbleRefl k n)

/-- Reflection in the diagonal site plane `x_i - x_j = c` (for `i ≠ j`). -/
def bubbleDiagRefl (i j : Fin 3) (c : ℤ) (x : Site) : Site :=
  Function.update (Function.update x i (x j + c)) j (x i - c)

/-- Reflection in the anti-diagonal site plane `x_i + x_j = c` (for `i ≠ j`). -/
def bubbleAntiRefl (i j : Fin 3) (c : ℤ) (x : Site) : Site :=
  Function.update (Function.update x i (c - x j)) j (c - x i)

/-- The two-point function on the first coordinate axis, `g(m) = G(m e₀)`. -/
noncomputable def bubbleAxis (β : ℝ) (m : ℕ) : ℝ := twoPoint β (m • unitVec 0)

/-- The truncated susceptibility `χ_m = Σ_{x ∈ Λ_m} G(x)`. -/
noncomputable def bubbleChi (β : ℝ) (m : ℕ) : ℝ := ∑ x ∈ cube m, twoPoint β x

/-- The direction term
`Σ_{x ∈ Λ_{n-1}} Σ_{y ∼ x} (G(x) - G(R_k x)) G(R_k y - y)` of the six-box inequality. -/
noncomputable def bubbleDirTerm (β : ℝ) (k : Fin 3 × Bool) (n : ℕ) : ℝ :=
  ∑ x ∈ cube (n - 1), ∑ y ∈ bubbleNbrs x,
    (twoPoint β x - twoPoint β (bubbleRefl k n x)) * twoPoint β (bubbleRefl k n y - y)

/-! ### Neighbours and lattice edges -/

/-- Membership in the set of nearest neighbours. -/
theorem mem_bubbleNbrs {x y : Site} :
    y ∈ bubbleNbrs x ↔ ∃ d : Fin 3, y = x + unitVec d ∨ y = x - unitVec d := by
  simp only [bubbleNbrs, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨d, rfl⟩ | ⟨d, rfl⟩)
    · exact ⟨d, Or.inl rfl⟩
    · exact ⟨d, Or.inr rfl⟩
  · rintro ⟨d, rfl | rfl⟩
    · exact Or.inl ⟨d, rfl⟩
    · exact Or.inr ⟨d, rfl⟩

/-- Being nearest neighbours is symmetric. -/
theorem bubbleNbrs_symm {x y : Site} (h : y ∈ bubbleNbrs x) : x ∈ bubbleNbrs y := by
  rw [mem_bubbleNbrs] at h ⊢
  obtain ⟨d, rfl | rfl⟩ := h
  · exact ⟨d, Or.inr (by abel)⟩
  · exact ⟨d, Or.inl (by abel)⟩

/-- The neighbours of a site of the cube `Λ_m` lie in `Λ_{m+1}`. -/
theorem bubbleNbrs_subset_cube {m : ℕ} {x : Site} (hx : x ∈ cube m) :
    bubbleNbrs x ⊆ cube (m + 1) := by
  intro y hy
  rw [mem_bubbleNbrs] at hy
  rw [mem_cube_iff_abs_le] at hx ⊢
  intro j
  have hj := hx j
  rw [abs_le] at hj
  rw [abs_le]
  push_cast
  obtain ⟨d, rfl | rfl⟩ := hy
  · by_cases hjd : j = d
    · subst hjd
      simp only [Pi.add_apply, unitVec, Pi.single_eq_same]
      constructor <;> linarith [hj.1, hj.2]
    · simp only [Pi.add_apply, unitVec, Pi.single_eq_of_ne hjd, add_zero]
      constructor <;> linarith [hj.1, hj.2]
  · by_cases hjd : j = d
    · subst hjd
      simp only [Pi.sub_apply, unitVec, Pi.single_eq_same]
      constructor <;> linarith [hj.1, hj.2]
    · simp only [Pi.sub_apply, unitVec, Pi.single_eq_of_ne hjd, sub_zero]
      constructor <;> linarith [hj.1, hj.2]

/-- The lattice edges of a region are the unordered pairs of neighbouring sites of it. -/
theorem mk_mem_latticeEdges_iff {Λ : Finset Site} {u v : Site} :
    s(u, v) ∈ latticeEdges Λ ↔ u ∈ Λ ∧ v ∈ Λ ∧ v ∈ bubbleNbrs u := by
  rw [mem_bubbleNbrs]
  constructor
  · intro h
    obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1 h
    rw [mem_bonds_iff] at hb
    rcases Sym2.eq_iff.1 hbe with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1 h2
      exact ⟨hb.1, hb.2, b.2, Or.inl rfl⟩
    · subst h1 h2
      exact ⟨hb.2, hb.1, b.2, Or.inr (by abel)⟩
  · rintro ⟨hu, hv, d, rfl | rfl⟩
    · exact Finset.mem_image.2 ⟨(u, d), mem_bonds_iff.2 ⟨hu, hv⟩, rfl⟩
    · refine Finset.mem_image.2 ⟨(u - unitVec d, d), mem_bonds_iff.2 ⟨hv, ?_⟩, ?_⟩
      · simpa using hu
      · simp only [sub_add_cancel]
        exact Sym2.eq_swap

/-- The bonds of a region induced by a sub-region are the lattice edges of the sub-region. -/
theorem bubbleInduced_latticeEdges {S Λ : Finset Site} (h : S ⊆ Λ) :
    bubbleInduced (latticeEdges Λ) S = latticeEdges S := by
  ext e
  rw [mem_bubbleInduced]
  constructor
  · rintro ⟨he, hS⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 he
    exact Finset.mem_image.2 ⟨b, mem_bonds_iff.2
      ⟨hS _ (Sym2.mem_mk_left _ _), hS _ (Sym2.mem_mk_right _ _)⟩, rfl⟩
  · intro he
    exact ⟨latticeEdges_mono h he, (latticeEdges_valid S e he).2⟩

/-- The free state on a sub-region as a graph Gibbs state on the induced bonds. -/
theorem gibbs_eq_graphGibbs_bubbleInduced {S Λ : Finset Site} (h : S ⊆ Λ) (β : ℝ)
    (A : Finset Site → ℝ) :
    gibbs S (fun _ ↦ β) 0 A =
      graphGibbs S (bubbleInduced (latticeEdges Λ) S) (fun _ ↦ β) A := by
  rw [bubbleInduced_latticeEdges h, gibbs_eq_graphGibbs]

/-! ### Reflections -/

/-- The sign of a direction is `1` or `-1`. -/
theorem bubbleSign_eq (b : Bool) : bubbleSign b = 1 ∨ bubbleSign b = -1 := by
  cases b <;> simp [bubbleSign]

/-- The sign of a direction squares to one. -/
theorem bubbleSign_mul_self (b : Bool) : bubbleSign b * bubbleSign b = 1 := by
  cases b <;> simp [bubbleSign]

/-- The reflected coordinate of a site-plane reflection. -/
theorem bubbleSiteRefl_apply_self (i : Fin 3) (c : ℤ) (x : Site) :
    bubbleSiteRefl i c x i = 2 * c - x i := by
  simp [bubbleSiteRefl]

/-- A site-plane reflection does not change the other coordinates. -/
theorem bubbleSiteRefl_apply_of_ne {i j : Fin 3} (h : j ≠ i) (c : ℤ) (x : Site) :
    bubbleSiteRefl i c x j = x j := by
  simp [bubbleSiteRefl, h]

/-- A site-plane reflection is an involution. -/
theorem bubbleSiteRefl_involutive (i : Fin 3) (c : ℤ) :
    Function.Involutive (bubbleSiteRefl i c) := by
  intro x
  funext j
  by_cases hj : j = i
  · subst hj
    simp [bubbleSiteRefl]
  · simp [bubbleSiteRefl, hj]

/-- The reflection of a direction is an involution. -/
theorem bubbleRefl_involutive (k : Fin 3 × Bool) (n : ℕ) :
    Function.Involutive (bubbleRefl k n) :=
  bubbleSiteRefl_involutive _ _

/-- A site-plane reflection reverses unit steps in its own direction. -/
theorem bubbleSiteRefl_add_unitVec_self (i : Fin 3) (c : ℤ) (x : Site) :
    bubbleSiteRefl i c (x + unitVec i) + unitVec i = bubbleSiteRefl i c x := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [bubbleSiteRefl, unitVec]
    ring
  · simp [bubbleSiteRefl, unitVec, hj]

/-- A site-plane reflection commutes with unit steps in the other directions. -/
theorem bubbleSiteRefl_add_unitVec_of_ne {i d : Fin 3} (hd : d ≠ i) (c : ℤ) (x : Site) :
    bubbleSiteRefl i c (x + unitVec d) = bubbleSiteRefl i c x + unitVec d := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [bubbleSiteRefl, unitVec, Ne.symm hd]
  · simp [bubbleSiteRefl, unitVec, hj]

/-- **Lattice reflections give reflection structures.** Let `θ` be an involution of the lattice
mapping nearest-neighbour bonds to nearest-neighbour bonds, and `p` an integer height function
with `p ∘ θ = -p`, changing by at most one along a bond, whose zero set is fixed by `θ`. Then
every finite region `Λ` with `θ Λ ⊆ Λ` carries the reflection structure with left part
`{p < 0}` and plane `{p = 0}`. -/
theorem bubble_latticeRS (θ : Site → Site) (hθ : Function.Involutive θ) (p : Site → ℤ)
    (hp : ∀ x, p (θ x) = -p x) (hfix : ∀ x, p x = 0 → θ x = x)
    (hstep : ∀ x d, |p (x + unitVec d) - p x| ≤ 1)
    (hbond : ∀ x d, ∃ d', θ (x + unitVec d) = θ x + unitVec d' ∨
      θ (x + unitVec d) + unitVec d' = θ x)
    (Λ : Finset Site) (hΛ : ∀ x ∈ Λ, θ x ∈ Λ) :
    BubbleRS Λ (latticeEdges Λ) θ (Λ.filter fun x ↦ p x < 0) (Λ.filter fun x ↦ p x = 0) where
  invol := hθ
  valid := latticeEdges_valid Λ
  map_mem := by
    intro e he
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 he
    rw [mem_bonds_iff] at hb
    rw [Sym2.map_mk]
    obtain ⟨d', h | h⟩ := hbond b.1 b.2
    · rw [h]
      exact Finset.mem_image.2 ⟨(θ b.1, d'), mem_bonds_iff.2 ⟨hΛ _ hb.1, h ▸ hΛ _ hb.2⟩, rfl⟩
    · rw [Sym2.eq_swap]
      refine Finset.mem_image.2 ⟨(θ (b.1 + unitVec b.2), d'),
        mem_bonds_iff.2 ⟨hΛ _ hb.2, ?_⟩, ?_⟩
      · rw [h]
        exact hΛ _ hb.1
      · simp only [h]
  verts := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image]
    constructor
    · intro hx
      rcases lt_trichotomy (p x) 0 with h | h | h
      · exact Or.inl (Or.inl ⟨hx, h⟩)
      · exact Or.inl (Or.inr ⟨hx, h⟩)
      · refine Or.inr ⟨θ x, ⟨hΛ x hx, ?_⟩, hθ x⟩
        rw [hp]
        omega
    · rintro ((h | h) | ⟨y, hy, rfl⟩)
      · exact h.1
      · exact h.1
      · exact hΛ y hy.1
  disjoint_plane := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [Finset.mem_filter] at hx hx'
    omega
  disjoint_image := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx'
    rw [Finset.mem_filter] at hx hy
    have := hp y
    omega
  fixed := by
    intro h hh
    exact hfix h (Finset.mem_filter.1 hh).2
  no_cross := by
    intro e he u hu v hv huL hvI
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hvI
    have hpu : p u < 0 := (Finset.mem_filter.1 huL).2
    have hpv : 0 < p (θ y) := by
      have := (Finset.mem_filter.1 hy).2
      rw [hp]
      omega
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 he
    have hs := hstep b.1 b.2
    rw [abs_le] at hs
    rcases Sym2.mem_iff.1 hu with hu' | hu' <;> rcases Sym2.mem_iff.1 hv with hv' | hv' <;>
      rw [hu'] at hpu <;> rw [hv'] at hpv <;> omega

/-- **The reflection structure of a direction.** A finite region invariant under the
reflection `R_k` in the plane `ε x_i = n` carries the reflection structure with left part
`ε x_i < n` and plane `ε x_i = n`. -/
theorem bubble_boxRS (k : Fin 3 × Bool) (n : ℕ) (Λ : Finset Site)
    (hΛ : ∀ x ∈ Λ, bubbleRefl k n x ∈ Λ) :
    BubbleRS Λ (latticeEdges Λ) (bubbleRefl k n) (bubbleLeft k n Λ) (bubblePlane k n Λ) := by
  have hε := bubbleSign_mul_self k.2
  have key := bubble_latticeRS (bubbleRefl k n) (bubbleRefl_involutive k n)
    (fun x ↦ bubbleSign k.2 * x k.1 - n) ?_ ?_ ?_ ?_ Λ hΛ
  · have e1 : (Λ.filter fun x ↦ bubbleSign k.2 * x k.1 - (n : ℤ) < 0) = bubbleLeft k n Λ := by
      unfold bubbleLeft
      refine Finset.filter_congr fun x _ ↦ ?_
      omega
    have e2 : (Λ.filter fun x ↦ bubbleSign k.2 * x k.1 - (n : ℤ) = 0) = bubblePlane k n Λ := by
      unfold bubblePlane
      refine Finset.filter_congr fun x _ ↦ ?_
      omega
    rwa [e1, e2] at key
  · intro x
    rw [bubbleRefl, bubbleSiteRefl_apply_self]
    linear_combination (2 * (n : ℤ)) * hε
  · intro x hx
    funext j
    by_cases hj : j = k.1
    · subst hj
      rw [bubbleRefl, bubbleSiteRefl_apply_self]
      linear_combination (-2 * bubbleSign k.2) * hx + (2 * x k.1) * hε
    · rw [bubbleRefl, bubbleSiteRefl_apply_of_ne hj]
  · intro x d
    rcases bubbleSign_eq k.2 with h | h <;> by_cases hd : k.1 = d
    · subst hd
      simp only [h, Pi.add_apply, unitVec, Pi.single_eq_same]
      rw [abs_le]
      constructor <;> linarith
    · simp only [h, Pi.add_apply, unitVec, Pi.single_eq_of_ne hd, add_zero, sub_self, abs_zero]
      exact zero_le_one
    · subst hd
      simp only [h, Pi.add_apply, unitVec, Pi.single_eq_same]
      rw [abs_le]
      constructor <;> linarith
    · simp only [h, Pi.add_apply, unitVec, Pi.single_eq_of_ne hd, add_zero, sub_self, abs_zero]
      exact zero_le_one
  · intro x d
    by_cases hd : d = k.1
    · rw [hd]
      exact ⟨k.1, Or.inr (bubbleSiteRefl_add_unitVec_self _ _ _)⟩
    · exact ⟨d, Or.inl (bubbleSiteRefl_add_unitVec_of_ne hd _ _)⟩

/-- The origin is strictly on the left of every reflection plane `ε x_i = n` with `n ≥ 1`. -/
theorem zero_mem_bubbleLeft (k : Fin 3 × Bool) {n : ℕ} (hn : 1 ≤ n) {Λ : Finset Site}
    (h0 : (0 : Site) ∈ Λ) : (0 : Site) ∈ bubbleLeft k n Λ := by
  rw [bubbleLeft, Finset.mem_filter]
  refine ⟨h0, ?_⟩
  simp only [Pi.zero_apply, mul_zero]
  exact_mod_cast hn

/-- The cube `Λ_{n-1}` lies strictly on the left of every reflection plane `ε x_i = n`. -/
theorem cube_pred_subset_bubbleLeft (k : Fin 3 × Bool) {n : ℕ} (hn : 1 ≤ n) {Λ : Finset Site}
    (hΛ : cube n ⊆ Λ) : cube (n - 1) ⊆ bubbleLeft k n Λ := by
  intro x hx
  rw [bubbleLeft, Finset.mem_filter]
  refine ⟨hΛ (cube_subset_cube (Nat.sub_le n 1) hx), ?_⟩
  rw [mem_cube_iff_abs_le] at hx
  have h := hx k.1
  rw [abs_le] at h
  have h1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  rw [h1] at h
  rcases bubbleSign_eq k.2 with hs | hs <;> rw [hs] <;> omega

/-- The cube `Λ_n` lies on the left of, or on, every reflection plane `ε x_i = n`. -/
theorem cube_subset_bubbleLeft_union_bubblePlane (k : Fin 3 × Bool) (n : ℕ) {Λ : Finset Site}
    (hΛ : cube n ⊆ Λ) : cube n ⊆ bubbleLeft k n Λ ∪ bubblePlane k n Λ := by
  intro x hx
  rw [Finset.mem_union, bubbleLeft, bubblePlane, Finset.mem_filter, Finset.mem_filter]
  have hxΛ := hΛ hx
  rw [mem_cube_iff_abs_le] at hx
  have h := hx k.1
  rw [abs_le] at h
  have h2 : bubbleSign k.2 * x k.1 ≤ n := by
    rcases bubbleSign_eq k.2 with hs | hs <;> rw [hs] <;> omega
  rcases h2.lt_or_eq with h3 | h3
  · exact Or.inl ⟨hxΛ, h3⟩
  · exact Or.inr ⟨hxΛ, h3⟩

/-! ### The symmetric boxes -/

/-- The symmetric box is invariant under its reflection. -/
theorem bubbleRefl_mem_bubbleSymBox (k : Fin 3 × Bool) (n K : ℕ) {x : Site}
    (hx : x ∈ bubbleSymBox k n K) : bubbleRefl k n x ∈ bubbleSymBox k n K := by
  rcases Finset.mem_union.1 hx with hx | hx
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    rw [bubbleRefl_involutive k n z]
    exact Finset.mem_union_left _ hz

/-- The symmetric box contains the cube `Λ_K`. -/
theorem cube_subset_bubbleSymBox (k : Fin 3 × Bool) (n K : ℕ) : cube K ⊆ bubbleSymBox k n K :=
  Finset.subset_union_left

/-- The symmetric box is contained in the cube `Λ_{K + 2n}`. -/
theorem bubbleSymBox_subset_cube (k : Fin 3 × Bool) (n K : ℕ) :
    bubbleSymBox k n K ⊆ cube (K + 2 * n) := by
  refine Finset.union_subset (cube_subset_cube (Nat.le_add_right K (2 * n)))
    (Finset.image_subset_iff.2 fun y hy ↦ ?_)
  rw [mem_cube_iff_abs_le] at hy ⊢
  intro d
  have hd := hy d
  rw [abs_le] at hd ⊢
  push_cast
  by_cases hdk : d = k.1
  · subst hdk
    rw [bubbleRefl, bubbleSiteRefl_apply_self]
    rcases bubbleSign_eq k.2 with hs | hs <;> rw [hs] <;> constructor <;> linarith
  · rw [bubbleRefl, bubbleSiteRefl_apply_of_ne hdk]
    constructor <;> linarith

/-! ### Two-point correlations of the free state -/

/-- The infinite-volume correlation of two spins is the two-point function of the difference
of their sites. -/
theorem bubble_gibbsInf_pair (β : ℝ) (hβ : 0 ≤ β) (a b : Site) :
    gibbsInf β (fun S ↦ spin S a * spin S b) = twoPoint β (b - a) := by
  have h := gibbsInf_pair_add β hβ 0 (b - a) a
  simp only [zero_add, sub_add_cancel] at h
  exact h

/-- Two-point correlations of the free state increase with the region. -/
theorem bubble_gibbs_pair_mono (β : ℝ) (hβ : 0 ≤ β) {Λ Λ' : Finset Site} (h : Λ ⊆ Λ')
    {a b : Site} (ha : a ∈ Λ) (hb : b ∈ Λ) :
    gibbs Λ (fun _ ↦ β) 0 (fun S ↦ spin S a * spin S b) ≤
      gibbs Λ' (fun _ ↦ β) 0 (fun S ↦ spin S a * spin S b) := by
  have hf : (fun S : Finset Site ↦ spin S a * spin S b) =
      fun S ↦ ∏ v ∈ symmDiff ({a} : Finset Site) {b}, spin S v := by
    funext S
    rw [← prod_spin_mul_prod_spin, Finset.prod_singleton, Finset.prod_singleton]
  rw [hf]
  refine gibbs_mono_region β hβ h _ fun v hv ↦ ?_
  rcases Finset.mem_symmDiff.1 hv with ⟨h1, -⟩ | ⟨h1, -⟩
  · rwa [Finset.mem_singleton.1 h1]
  · rwa [Finset.mem_singleton.1 h1]

/-- Two-point correlations of the free state on a region containing both sites are
nonnegative. -/
theorem bubble_gibbs_pair_nonneg (β : ℝ) (hβ : 0 ≤ β) {Λ : Finset Site} {a b : Site}
    (ha : a ∈ Λ) (hb : b ∈ Λ) : 0 ≤ gibbs Λ (fun _ ↦ β) 0 (fun S ↦ spin S a * spin S b) := by
  rw [gibbs_eq_graphGibbs]
  exact bubble_graphGibbs_pair_nonneg Λ _ _ (latticeEdges_valid Λ) (fun _ _ ↦ hβ) ha hb

/-- The cube `Λ_m` has `(2m + 1)³` sites. -/
theorem bubble_card_cube (m : ℕ) : (cube m).card = (2 * m + 1) ^ 3 := by
  unfold cube
  rw [Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

end Ising3D
