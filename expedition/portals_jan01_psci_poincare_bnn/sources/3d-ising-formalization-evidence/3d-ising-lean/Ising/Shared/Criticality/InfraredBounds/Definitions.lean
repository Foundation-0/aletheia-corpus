import Ising.Shared.Lattice.Graphs.ReflectionGraph

/-!
# Infrared bound: definitions

The averaged infrared bound for the nearest-neighbour Ising model on `ℤ³` is proved on the
discrete torus `(ℤ/L)³`, `L` even, by Gaussian domination with **edge fields**, and transferred
to the free infinite-volume state by Griffiths' inequalities.

## Edge fields on a finite graph

For a field `f : V → V → ℝ` on ordered pairs put `f'(x, y) = (f x y - f y x) / 2` (the
antisymmetric part; only `f'` on the bonds matters).

* `infraTerm f S e = (σ_x - σ_y + f'(x, y))²` for the bond `e = s(x, y)` and the configuration
  with minus spins on `S` (well defined on unordered pairs).
* `infraZ Vs E β f = Σ_{S ⊆ Vs} exp (-(β/2) Σ_{e ∈ E} infraTerm f S e)`, the partition function
  with the edge field `f`; `infraZ Vs E β 0` is `e^{-β|E|}` times the Ising partition function.
* `infraLin f S e = (σ_x - σ_y) f'(x, y)` and `infraQuad f e = f'(x, y)²`, the linear and
  quadratic parts: `infraTerm = 2 - 2 σ_x σ_y + 2 infraLin + infraQuad` (`infraTerm_eq`).
* `infraCount E f`, the number of bonds of `E` with nonzero field.
* `infraMirrorPlus θ L f`, `infraMirrorMinus θ L f`: the two reflected fields of a field `f` on
  a mirror graph with half `L` and reflection `θ`: `f` on the pairs of `L` copied to `θ L`
  (resp. `f` on the pairs of `θ L` copied to `L`), and **zero on all other pairs**, in particular
  on the crossing bonds.

## The torus

* `InfraSite L = Fin 3 → ZMod L`, `infraUnit L i` the unit vector, `infraEdges L` the bonds
  `s(x, x + e_i)`, `infraGibbs L β A` the Ising expectation on the torus with coupling `β` on
  every bond.
* `infraEmbed L : Site → InfraSite L`, reduction modulo `L` of the coordinates.
* `infraRefl L i`, the reflection `x_i ↦ -1 - x_i` (through the two bond planes
  `x_i = -1/2` and `x_i = m - 1/2`, `L = 2m`); `infraHalf m i`, the half `0 ≤ x_i < m`;
  `infraCross m i`, the sites of the half on the two crossing planes `x_i ∈ {0, m - 1}`;
  `infraHalfEdges m i`, the bonds inside the half.

## Flows

A flow is a function `g : InfraSite L → Fin 3 → ℝ`; `g x i` is the flow through the oriented
bond from `x` to `x + e_i`.

* `infraDiv g x = Σ_i (g x i - g (x - e_i) i)`, `infraEnergy g = Σ_{x,i} g(x,i)²`,
  `infraFieldOf g`, the antisymmetric edge field of the flow.
* `infraBlock L s`, the block `{x | ∀ i, (x i).val < s}` of side `s`.
* `infraBox1 L l`, `infraRamp L l`, `infraGam L l`: the one-dimensional profiles
  `u_l(t) = 1[t < l]/l`, `F_l(t) = min(t + 1, l)/l`, `γ_l = F_l - F_{2l}` on `ZMod L` (through
  `ZMod.val`); `infraLevel L l`, the product flow of scale `l`, of divergence `U_l - U_{2l}`
  with `U_l(x) = Π_i u_l(x_i)`; `infraFlow L s k = Σ_{j<k} infraLevel L (2^j s)`, the multiscale
  flow, of divergence `1_B/s³ - 1/L³` when `L = 2^k s`.
-/

namespace Ising3D

noncomputable section

/-! ### Edge fields on a finite graph -/

section Graph

variable {V : Type*} [DecidableEq V]

/-- The energy `(σ_x - σ_y + f'(x, y))²` of the bond `s(x, y)` in the edge field `f`, where
`f'(x, y) = (f x y - f y x) / 2` is the antisymmetric part of `f`. -/
def infraTerm (f : V → V → ℝ) (S : Finset V) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y ↦ (spin S x - spin S y + (f x y - f y x) / 2) ^ 2, fun x y ↦ by ring⟩

/-- The partition function `Z(f) = Σ_S exp (-(β/2) Σ_{e ∈ E} (σ_x - σ_y + f'_e)²)` with an edge
field `f`. -/
def infraZ (Vs : Finset V) (E : Finset (Sym2 V)) (β : ℝ) (f : V → V → ℝ) : ℝ :=
  ∑ S ∈ Vs.powerset, Real.exp (-(β / 2) * ∑ e ∈ E, infraTerm f S e)

/-- The linear part `(σ_x - σ_y) f'(x, y)` of the bond energy. -/
def infraLin (f : V → V → ℝ) (S : Finset V) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y ↦ (spin S x - spin S y) * ((f x y - f y x) / 2), fun x y ↦ by ring⟩

/-- The quadratic part `f'(x, y)²` of the bond energy. -/
def infraQuad (f : V → V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y ↦ ((f x y - f y x) / 2) ^ 2, fun x y ↦ by ring⟩

/-- The number of bonds of `E` on which the edge field `f` does not vanish. -/
def infraCount (E : Finset (Sym2 V)) (f : V → V → ℝ) : ℕ :=
  (E.filter fun e ↦ infraQuad f e ≠ 0).card

/-- The reflected field `f⁺`: `f` on the pairs of the half `L`, its mirror image on the pairs
of `θ L`, and zero on all other pairs (in particular on the crossing bonds). -/
def infraMirrorPlus (θ : V → V) (L : Finset V) (f : V → V → ℝ) : V → V → ℝ := fun x y ↦
  if x ∈ L ∧ y ∈ L then f x y else if θ x ∈ L ∧ θ y ∈ L then f (θ x) (θ y) else 0

/-- The reflected field `f⁻`: `f` on the pairs of `θ L`, its mirror image on the pairs of the
half `L`, and zero on all other pairs (in particular on the crossing bonds). -/
def infraMirrorMinus (θ : V → V) (L : Finset V) (f : V → V → ℝ) : V → V → ℝ := fun x y ↦
  if x ∈ L ∧ y ∈ L then f (θ x) (θ y) else if θ x ∈ L ∧ θ y ∈ L then f x y else 0

/-- The bond energy on the pair `s(x, y)`. -/
theorem infraTerm_mk (f : V → V → ℝ) (S : Finset V) (x y : V) :
    infraTerm f S s(x, y) = (spin S x - spin S y + (f x y - f y x) / 2) ^ 2 := rfl

/-- The linear part on the pair `s(x, y)`. -/
theorem infraLin_mk (f : V → V → ℝ) (S : Finset V) (x y : V) :
    infraLin f S s(x, y) = (spin S x - spin S y) * ((f x y - f y x) / 2) := rfl

omit [DecidableEq V] in
/-- The quadratic part on the pair `s(x, y)`. -/
theorem infraQuad_mk (f : V → V → ℝ) (x y : V) :
    infraQuad f s(x, y) = ((f x y - f y x) / 2) ^ 2 := rfl

/-- A spin squares to one. -/
theorem infra_spin_mul_self (S : Finset V) (x : V) : spin S x * spin S x = 1 := by
  unfold spin
  split_ifs <;> norm_num

/-- The bond energy is `2 - 2 σ_x σ_y + 2 (σ_x - σ_y) f' + f'²`. -/
theorem infraTerm_eq (f : V → V → ℝ) (S : Finset V) (e : Sym2 V) :
    infraTerm f S e = 2 - 2 * pairSpin S e + 2 * infraLin f S e + infraQuad f e := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [infraTerm_mk, infraLin_mk, infraQuad_mk, pairSpin, Sym2.lift_mk]
    linear_combination infra_spin_mul_self S x + infra_spin_mul_self S y

omit [DecidableEq V] in
/-- The quadratic part is nonnegative. -/
theorem infraQuad_nonneg (f : V → V → ℝ) (e : Sym2 V) : 0 ≤ infraQuad f e := by
  induction e using Sym2.ind with
  | _ x y => exact sq_nonneg _

/-- The linear part is homogeneous of degree one in the field. -/
theorem infraLin_smul (t : ℝ) (f : V → V → ℝ) (S : Finset V) (e : Sym2 V) :
    infraLin (fun x y ↦ t * f x y) S e = t * infraLin f S e := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [infraLin_mk]
    ring

omit [DecidableEq V] in
/-- The quadratic part is homogeneous of degree two in the field. -/
theorem infraQuad_smul (t : ℝ) (f : V → V → ℝ) (e : Sym2 V) :
    infraQuad (fun x y ↦ t * f x y) e = t ^ 2 * infraQuad f e := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [infraQuad_mk]
    ring

/-- The partition function with an edge field is positive. -/
theorem infraZ_pos (Vs : Finset V) (E : Finset (Sym2 V)) (β : ℝ) (f : V → V → ℝ) :
    0 < infraZ Vs E β f :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨∅, Finset.empty_mem_powerset Vs⟩

/-- A field with no nonzero bond has the partition function of the zero field. -/
theorem infraZ_eq_zero_field_of_count (Vs : Finset V) (E : Finset (Sym2 V)) (β : ℝ)
    (f : V → V → ℝ) (h : infraCount E f = 0) : infraZ Vs E β f = infraZ Vs E β 0 := by
  have hq : ∀ e ∈ E, infraQuad f e = 0 := by
    intro e he
    by_contra hne
    have : e ∈ E.filter fun e ↦ infraQuad f e ≠ 0 := Finset.mem_filter.2 ⟨he, hne⟩
    rw [infraCount, Finset.card_eq_zero] at h
    rw [h] at this
    exact absurd this (Finset.notMem_empty e)
  unfold infraZ
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 2
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have h0 := hq e he
  induction e using Sym2.ind with
  | _ x y =>
    rw [infraQuad_mk, sq_eq_zero_iff] at h0
    simp only [infraTerm_mk, h0, Pi.zero_apply, sub_self, zero_div]

end Graph

/-! ### The torus -/

/-- The sites of the discrete torus `(ℤ/L)³`. -/
abbrev InfraSite (L : ℕ) : Type := Fin 3 → ZMod L

/-- The unit vector of the torus in direction `i`. -/
def infraUnit (L : ℕ) (i : Fin 3) : InfraSite L := Pi.single i 1

/-- The nearest-neighbour bonds `s(x, x + e_i)` of the torus. -/
def infraEdges (L : ℕ) [NeZero L] : Finset (Sym2 (InfraSite L)) :=
  (Finset.univ : Finset (InfraSite L × Fin 3)).image fun p ↦ s(p.1, p.1 + infraUnit L p.2)

/-- The Ising expectation on the torus `(ℤ/L)³` with coupling `β` on every bond. -/
def infraGibbs (L : ℕ) [NeZero L] (β : ℝ) (A : Finset (InfraSite L) → ℝ) : ℝ :=
  graphGibbs Finset.univ (infraEdges L) (fun _ ↦ β) A

/-- Reduction modulo `L` of the coordinates of a lattice site. -/
def infraEmbed (L : ℕ) (x : Site) : InfraSite L := fun i ↦ ((x i : ℤ) : ZMod L)

/-- The reflection `x_i ↦ -1 - x_i` of the torus; for `L = 2m` it fixes the two bond planes
`x_i = -1/2` and `x_i = m - 1/2`. -/
def infraRefl (L : ℕ) (i : Fin 3) (x : InfraSite L) : InfraSite L :=
  Function.update x i (-1 - x i)

/-- The half `0 ≤ x_i < m` of the torus `(ℤ/2m)³`. -/
def infraHalf (m : ℕ) [NeZero m] (i : Fin 3) : Finset (InfraSite (2 * m)) :=
  Finset.univ.filter fun x ↦ (x i).val < m

/-- The sites of the half on the two crossing planes `x_i = 0` and `x_i = m - 1`. -/
def infraCross (m : ℕ) [NeZero m] (i : Fin 3) : Finset (InfraSite (2 * m)) :=
  (infraHalf m i).filter fun x ↦ (x i).val = 0 ∨ (x i).val = m - 1

/-- The bonds of the torus `(ℤ/2m)³` with both ends in the half `0 ≤ x_i < m`. -/
def infraHalfEdges (m : ℕ) [NeZero m] (i : Fin 3) : Finset (Sym2 (InfraSite (2 * m))) :=
  (infraEdges (2 * m)).filter fun e ↦ ∀ v ∈ e, v ∈ infraHalf m i

/-! ### Flows -/

/-- The divergence `Σ_i (g(x, i) - g(x - e_i, i))` of a flow on the torus. -/
def infraDiv {L : ℕ} (g : InfraSite L → Fin 3 → ℝ) (x : InfraSite L) : ℝ :=
  ∑ i, (g x i - g (x - infraUnit L i) i)

/-- The energy `Σ_{x, i} g(x, i)²` of a flow on the torus. -/
def infraEnergy {L : ℕ} [NeZero L] (g : InfraSite L → Fin 3 → ℝ) : ℝ :=
  ∑ x : InfraSite L, ∑ i, g x i ^ 2

/-- The antisymmetric edge field of a flow: `g x i` on the ordered pair `(x, x + e_i)` and
`-g x i` on `(x + e_i, x)`. -/
def infraFieldOf {L : ℕ} (g : InfraSite L → Fin 3 → ℝ) (x y : InfraSite L) : ℝ :=
  ∑ i, ((if y = x + infraUnit L i then g x i else 0) -
    if x = y + infraUnit L i then g y i else 0)

/-- The block `{x | ∀ i, (x i).val < s}` of side `s` of the torus. -/
def infraBlock (L s : ℕ) [NeZero L] : Finset (InfraSite L) :=
  Finset.univ.filter fun x ↦ ∀ i, (x i).val < s

/-- The one-dimensional box profile `u_l(t) = 1[t < l] / l` on `ZMod L`. -/
def infraBox1 (L l : ℕ) (t : ZMod L) : ℝ := if t.val < l then (l : ℝ)⁻¹ else 0

/-- The one-dimensional ramp `F_l(t) = min(t + 1, l) / l` on `ZMod L`. -/
def infraRamp (L l : ℕ) (t : ZMod L) : ℝ := ((min (t.val + 1) l : ℕ) : ℝ) / l

/-- The one-dimensional flow profile `γ_l = F_l - F_{2l}`: it satisfies
`γ_l(t) - γ_l(t - 1) = u_l(t) - u_{2l}(t)` when `2l ≤ L`. -/
def infraGam (L l : ℕ) (t : ZMod L) : ℝ := infraRamp L l t - infraRamp L (2 * l) t

/-- The product flow of scale `l`: its divergence is `U_l - U_{2l}`, where
`U_l(x) = u_l(x₀) u_l(x₁) u_l(x₂)`. -/
def infraLevel (L l : ℕ) (x : InfraSite L) : Fin 3 → ℝ :=
  ![infraGam L l (x 0) * infraBox1 L l (x 1) * infraBox1 L l (x 2),
    infraBox1 L (2 * l) (x 0) * infraGam L l (x 1) * infraBox1 L l (x 2),
    infraBox1 L (2 * l) (x 0) * infraBox1 L (2 * l) (x 1) * infraGam L l (x 2)]

/-- The multiscale flow `Σ_{j < k} infraLevel L (2^j s)`. -/
def infraFlow (L s k : ℕ) (x : InfraSite L) (i : Fin 3) : ℝ :=
  ∑ j ∈ Finset.range k, infraLevel L (2 ^ j * s) x i

end

end Ising3D
