import Ising.Shared.Criticality.PlusStates.Interface
import Ising.Shared.Criticality.MeanField.Derivatives

/-!
# Mean-field bound for the magnetization: the ghost graph of a uniform field

Let `Λ ⊆ ℤ³` be finite and `g ∉ Λ` a ghost site. The free state of `Λ` at coupling `b` in the
uniform field `h` is the zero-field Ising model on the **field ghost graph**: vertex set
`insert g Λ`, bonds `magMFGhostEdges Λ g` (the lattice bonds of `Λ` and `s(x, g)` for every
`x ∈ Λ`), couplings `magMFGhostJ b h g` (`h` on the bonds through `g`, `b` on the others).

* `magMF_gibbs_eq_ghost`: `⟨A⟩_{Λ,b,h}` is the ghost-graph expectation of the observable `A`
  read in the gauge where the ghost spin is `+`;
* `magMF_gibbs_spin_eq`, `magMF_gibbs_pair_eq`, `magMF_gibbs_triple_eq`, `magMF_gibbs_bond_eq`:
  `⟨σ_o⟩ = Z_{o,g} / Z_∅`, `⟨σ_o σ_x⟩ = Z_{{o} Δ {x}} / Z_∅`,
  `⟨σ_o σ_x σ_y⟩ = Z_{{o,g} Δ {x,y}} / Z_∅`, `⟨σ_x σ_y⟩ = Z_{x,y} / Z_∅` in terms of the
  current sums of the ghost graph;
* `magMF_graphGibbs_induced_eq`: the model on `S ⊆ Λ` with the bonds of the ghost graph inside
  `S` is the zero-field free state of `S`;
* Griffiths inequalities for the free state in a field (`b, h ≥ 0`): `0 ≤ ⟨σ_y⟩ ≤ 1`,
  monotonicity of `⟨σ_y⟩` in the region, in the field and in the coupling;
* `magMF_gibbs_le_plusMagM`: for `0 ≤ b ≤ β'`, `0 ≤ h ≤ h₁`, every finite region `Λ ∋ y` and
  every `K`, `⟨σ_y⟩_{Λ,b,h} ≤ ⟨σ_0⟩⁺_{cube K, β', h₁} = plusMagM β' h₁ (cube K) 0`.
-/

open Finset

namespace Ising3D

/-- Bonds of the field ghost graph: the lattice bonds of `Λ` and `s(x, g)` for every
`x ∈ Λ`. -/
def magMFGhostEdges (Λ : Finset Site) (g : Site) : Finset (Sym2 Site) :=
  latticeEdges Λ ∪ Λ.image fun x ↦ s(x, g)

/-- Couplings of the field ghost graph: `h` on the bonds through `g`, `b` on the others. -/
def magMFGhostJ (b h : ℝ) (g : Site) : Sym2 Site → ℝ :=
  Sym2.lift ⟨fun x y ↦ if x = g ∨ y = g then h else b, fun x y ↦ by simp only [or_comm]⟩

/-! ### Structure of the ghost graph -/

/-- The bonds of the field ghost graph are non-diagonal and have both ends in `insert g Λ`. -/
theorem magMFGhostEdges_valid {Λ : Finset Site} {g : Site} (hg : g ∉ Λ) :
    ∀ e ∈ magMFGhostEdges Λ g, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ insert g Λ := by
  intro e he
  rcases Finset.mem_union.1 he with he | he
  · exact ⟨(latticeEdges_valid Λ e he).1,
      fun v hv ↦ Finset.mem_insert_of_mem ((latticeEdges_valid Λ e he).2 v hv)⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
    refine ⟨?_, fun v hv ↦ ?_⟩
    · rw [Sym2.mk_isDiag_iff]
      exact fun hxg ↦ hg (hxg ▸ hx)
    · rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact Finset.mem_insert_of_mem hx
      · exact Finset.mem_insert_self _ _

/-- The couplings of the field ghost graph are nonnegative for `b, h ≥ 0`. -/
theorem magMFGhostJ_nonneg {b h : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h) (g : Site) (e : Sym2 Site) :
    0 ≤ magMFGhostJ b h g e := by
  induction e using Sym2.ind with
  | _ x y =>
    change 0 ≤ if x = g ∨ y = g then h else b
    split_ifs
    · exact hh
    · exact hb

/-- The field ghost graph grows with the region. -/
theorem magMFGhostEdges_mono {Λ Λ' : Finset Site} (h : Λ ⊆ Λ') (g : Site) :
    magMFGhostEdges Λ g ⊆ magMFGhostEdges Λ' g :=
  Finset.union_subset_union (latticeEdges_mono h) (Finset.image_subset_image h)

/-- The coupling of a bond through the ghost is `h`. -/
theorem magMFGhostJ_mk_ghost (b h : ℝ) (g x : Site) : magMFGhostJ b h g s(x, g) = h := by
  change (if x = g ∨ g = g then h else b) = h
  simp only [or_true, ↓reduceIte]

/-- The coupling of a bond that avoids the ghost is `b`. -/
theorem magMFGhostJ_mk_of_ne (b h : ℝ) {g x y : Site} (hx : x ≠ g) (hy : y ≠ g) :
    magMFGhostJ b h g s(x, y) = b := by
  change (if x = g ∨ y = g then h else b) = b
  simp only [hx, hy, or_self, ↓reduceIte]

/-- On the lattice bonds of a region that avoids the ghost, the coupling is `b`. -/
theorem magMFGhostJ_of_mem_latticeEdges (b h : ℝ) {Λ : Finset Site} {g : Site} (hg : g ∉ Λ)
    {e : Sym2 Site} (he : e ∈ latticeEdges Λ) : magMFGhostJ b h g e = b := by
  have hv := (latticeEdges_valid Λ e he).2
  induction e using Sym2.ind with
  | _ x y =>
    exact magMFGhostJ_mk_of_ne b h (fun hx ↦ hg (hx ▸ hv x (Sym2.mem_mk_left x y)))
      (fun hy ↦ hg (hy ▸ hv y (Sym2.mem_mk_right x y)))

/-- The bonds of the field ghost graph inside a set `S ⊆ Λ` are the lattice bonds of `S`. -/
theorem magMF_bubbleInduced_ghostEdges {Λ S : Finset Site} {g : Site} (hg : g ∉ Λ)
    (hS : S ⊆ Λ) : bubbleInduced (magMFGhostEdges Λ g) S = latticeEdges S := by
  rw [← bubbleInduced_latticeEdges hS]
  ext e
  rw [mem_bubbleInduced, mem_bubbleInduced]
  constructor
  · rintro ⟨he, hv⟩
    refine ⟨?_, hv⟩
    rcases Finset.mem_union.1 he with he | he
    · exact he
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 he
      exact absurd (hS (hv g (Sym2.mem_mk_right x g))) hg
  · rintro ⟨he, hv⟩
    exact ⟨Finset.mem_union_left _ he, hv⟩

/-- The Ising model on `S ⊆ Λ` with the bonds of the field ghost graph inside `S` is the
zero-field free state of `S` at coupling `b`. -/
theorem magMF_graphGibbs_induced_eq {Λ S : Finset Site} {g : Site} (hg : g ∉ Λ) (hS : S ⊆ Λ)
    (b h : ℝ) (A : Finset Site → ℝ) :
    graphGibbs S (bubbleInduced (magMFGhostEdges Λ g) S) (magMFGhostJ b h g) A =
      gibbs S (fun _ ↦ b) 0 A := by
  have hJ : ∀ T : Finset Site, ∑ e ∈ latticeEdges S, magMFGhostJ b h g e * pairSpin T e =
      ∑ e ∈ latticeEdges S, b * pairSpin T e := fun T ↦
    Finset.sum_congr rfl fun e he ↦ by
      rw [magMFGhostJ_of_mem_latticeEdges b h (fun hgS ↦ hg (hS hgS)) he]
  rw [magMF_bubbleInduced_ghostEdges hg hS, gibbs_eq_graphGibbs]
  simp only [graphGibbs, hJ]

/-! ### The ghost identity -/

/-- The energy of the field ghost graph:
`Σ_e J_e σ_e = b Σ_{lattice bonds} σ_e + h Σ_{x ∈ Λ} σ_x σ_g`. -/
theorem magMF_ghost_energy_eq {Λ : Finset Site} {g : Site} (hg : g ∉ Λ) (b h : ℝ)
    (S : Finset Site) :
    ∑ e ∈ magMFGhostEdges Λ g, magMFGhostJ b h g e * pairSpin S e =
      ∑ e ∈ latticeEdges Λ, b * pairSpin S e + h * ∑ x ∈ Λ, spin S x * spin S g := by
  have hne : ∀ x ∈ Λ, x ≠ g := fun x hx hxg ↦ hg (hxg ▸ hx)
  have hdisj : Disjoint (latticeEdges Λ) (Λ.image fun x ↦ s(x, g)) := by
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 he'
    exact hg ((latticeEdges_valid Λ _ he).2 g (Sym2.mem_mk_right x g))
  have hinj : Set.InjOn (fun x : Site ↦ s(x, g)) (Λ : Set Site) := by
    intro x hx x' _ hxx
    rcases Sym2.eq_iff.1 hxx with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h1
    · exact absurd h1 (hne x (Finset.mem_coe.1 hx))
  rw [magMFGhostEdges, Finset.sum_union hdisj, Finset.sum_image hinj, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun e he ↦ by rw [magMFGhostJ_of_mem_latticeEdges b h hg he]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [magMFGhostJ_mk_ghost]
    rfl

/-- The Boltzmann weight at coupling `b` and field `h` in terms of the lattice edges:
`exp (b Σ_{lattice bonds} σ_e + h Σ_{x ∈ Λ} σ_x)`. -/
theorem magMF_boltzmann_eq_exp_latticeEdges (Λ : Finset Site) (b h : ℝ) (S : Finset Site) :
    boltzmann Λ (fun _ ↦ b) h S =
      Real.exp (∑ e ∈ latticeEdges Λ, b * pairSpin S e + h * ∑ x ∈ Λ, spin S x) := by
  rw [boltzmann, latticeEdges, Finset.sum_image fun b _ c _ h ↦ bond_sym2_injective h]
  simp [pairSpin, mul_assoc]

/-- The spin at `o ∈ Λ` of the configuration relative to the ghost spin is `σ_o σ_g`. -/
theorem magMF_spin_gauge (Λ : Finset Site) (g : Site) (S : Finset Site) {o : Site}
    (ho : o ∈ Λ) : spin (if g ∈ S then Λ \ S else S) o = spin S o * spin S g := by
  by_cases hgS : g ∈ S
  · have h1 : spin S g = -1 := by simp only [spin, hgS, ↓reduceIte]
    simp only [hgS, ↓reduceIte, spin_flip_of_mem Λ S ho, h1]
    ring
  · have h1 : spin S g = 1 := by simp only [spin, hgS, ↓reduceIte]
    simp only [hgS, ↓reduceIte, h1, mul_one]

/-- The Boltzmann weight of the field ghost graph is the weight of the free state in the field
`h`, evaluated on the configuration relative to the ghost spin. -/
theorem magMF_ghost_weight_eq {Λ : Finset Site} {g : Site} (hg : g ∉ Λ) (b h : ℝ)
    (S : Finset Site) :
    Real.exp (∑ e ∈ magMFGhostEdges Λ g, magMFGhostJ b h g e * pairSpin S e) =
      boltzmann Λ (fun _ ↦ b) h (if g ∈ S then Λ \ S else S) := by
  have hsq := lebowitzProd_spin_mul_self S g
  rw [magMF_ghost_energy_eq hg, magMF_boltzmann_eq_exp_latticeEdges]
  refine congrArg Real.exp (congrArg₂ (· + ·) ?_ (congrArg (h * ·) ?_))
  · refine Finset.sum_congr rfl fun e he ↦ ?_
    have hv := (latticeEdges_valid Λ e he).2
    induction e using Sym2.ind with
    | _ x y =>
      change b * (spin S x * spin S y) = b * (spin _ x * spin _ y)
      rw [magMF_spin_gauge Λ g S (hv x (Sym2.mem_mk_left x y)),
        magMF_spin_gauge Λ g S (hv y (Sym2.mem_mk_right x y))]
      linear_combination (-(b * spin S x * spin S y)) * hsq
  · exact Finset.sum_congr rfl fun x hx ↦ (magMF_spin_gauge Λ g S hx).symm

/-- Summing a function of the configuration relative to the ghost spin over the configurations
of `insert g Λ` gives twice its sum over the configurations of `Λ`. -/
theorem magMF_sum_powerset_gauge {Λ : Finset Site} {g : Site} (hg : g ∉ Λ)
    (F : Finset Site → ℝ) :
    ∑ S ∈ (insert g Λ).powerset, F (if g ∈ S then Λ \ S else S) =
      2 * ∑ S ∈ Λ.powerset, F S := by
  rw [Finset.sum_powerset_insert hg, two_mul]
  congr 1
  · refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hgS : g ∉ S := fun hgS ↦ hg (Finset.mem_powerset.1 hS hgS)
    simp only [hgS, ↓reduceIte]
  · have h1 : ∀ S ∈ Λ.powerset,
        F (if g ∈ insert g S then Λ \ insert g S else insert g S) = F (Λ \ S) := by
      intro S _
      simp only [Finset.mem_insert_self, ↓reduceIte, Finset.sdiff_insert_of_notMem hg]
    rw [Finset.sum_congr rfl h1]
    refine Finset.sum_nbij' (fun S ↦ Λ \ S) (fun S ↦ Λ \ S) ?_ ?_ ?_ ?_ ?_
    · intro S _
      simp
    · intro S _
      simp
    · intro S hS
      exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS)
    · intro S hS
      exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS)
    · intro S _
      rfl

/-- **Free state in a field = ghost graph at zero field.** For a ghost `g ∉ Λ`, every
observable `A` and all real `b`, `h`: `⟨A⟩_{Λ,b,h}` is the expectation in the field ghost graph
of `A` evaluated on the configuration of `Λ` relative to the ghost spin (the configuration
itself when `σ_g = +`, its global flip `Λ \ S` when `σ_g = -`). -/
theorem magMF_gibbs_eq_ghost {Λ : Finset Site} {g : Site} (hg : g ∉ Λ) (b h : ℝ)
    (A : Finset Site → ℝ) :
    gibbs Λ (fun _ ↦ b) h A =
      graphGibbs (insert g Λ) (magMFGhostEdges Λ g) (magMFGhostJ b h g)
        (fun S ↦ A (if g ∈ S then Λ \ S else S)) := by
  unfold graphGibbs
  simp only [magMF_ghost_weight_eq hg]
  rw [magMF_sum_powerset_gauge hg (fun S ↦ A S * boltzmann Λ (fun _ ↦ b) h S),
    magMF_sum_powerset_gauge hg (fun S ↦ boltzmann Λ (fun _ ↦ b) h S),
    mul_div_mul_left _ _ two_ne_zero]
  rfl

/-- The magnetization as a ghost correlation: `⟨σ_o⟩_{Λ,b,h} = ⟨σ_o σ_g⟩` in the field ghost
graph, for `o ∈ Λ`. -/
theorem magMF_gibbs_spin_eq_ghost {Λ : Finset Site} {g : Site} (hg : g ∉ Λ) (b h : ℝ)
    {o : Site} (ho : o ∈ Λ) :
    gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S o) =
      graphGibbs (insert g Λ) (magMFGhostEdges Λ g) (magMFGhostJ b h g)
        (fun S ↦ spin S o * spin S g) := by
  rw [magMF_gibbs_eq_ghost hg]
  exact congrArg _ (funext fun S ↦ magMF_spin_gauge Λ g S ho)

/-- A two-point function in the field ghost graph: `⟨σ_o σ_x⟩_{Λ,b,h} = ⟨σ_o σ_x⟩`, for
`o, x ∈ Λ`. -/
theorem magMF_gibbs_pair_eq_ghost {Λ : Finset Site} {g : Site} (hg : g ∉ Λ) (b h : ℝ)
    {o x : Site} (ho : o ∈ Λ) (hx : x ∈ Λ) :
    gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S o * spin S x) =
      graphGibbs (insert g Λ) (magMFGhostEdges Λ g) (magMFGhostJ b h g)
        (fun S ↦ spin S o * spin S x) := by
  rw [magMF_gibbs_eq_ghost hg]
  refine congrArg _ (funext fun S ↦ ?_)
  have hsq := lebowitzProd_spin_mul_self S g
  change spin _ o * spin _ x = _
  rw [magMF_spin_gauge Λ g S ho, magMF_spin_gauge Λ g S hx]
  linear_combination (spin S o * spin S x) * hsq

/-- A three-point function in the field ghost graph:
`⟨σ_o σ_x σ_y⟩_{Λ,b,h} = ⟨σ_o σ_g σ_x σ_y⟩`, for `o, x, y ∈ Λ`. -/
theorem magMF_gibbs_triple_eq_ghost {Λ : Finset Site} {g : Site} (hg : g ∉ Λ) (b h : ℝ)
    {o x y : Site} (ho : o ∈ Λ) (hx : x ∈ Λ) (hy : y ∈ Λ) :
    gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S o * (spin S x * spin S y)) =
      graphGibbs (insert g Λ) (magMFGhostEdges Λ g) (magMFGhostJ b h g)
        (fun S ↦ spin S o * spin S g * (spin S x * spin S y)) := by
  rw [magMF_gibbs_eq_ghost hg]
  refine congrArg _ (funext fun S ↦ ?_)
  have hsq := lebowitzProd_spin_mul_self S g
  change spin _ o * (spin _ x * spin _ y) = _
  rw [magMF_spin_gauge Λ g S ho, magMF_spin_gauge Λ g S hx, magMF_spin_gauge Λ g S hy]
  linear_combination (spin S o * spin S g * spin S x * spin S y) * hsq

/-! ### Correlations as ratios of current sums of the ghost graph (`b, h ≥ 0`) -/

/-- For `o ∈ Λ`, the pair `{o, g}` lies in the vertex set of the field ghost graph. -/
theorem magMF_pair_subset_insert {Λ : Finset Site} {o : Site} (ho : o ∈ Λ) (g : Site) :
    ({o, g} : Finset Site) ⊆ insert g Λ := by
  intro v hv
  rcases Finset.mem_insert.1 hv with rfl | hv
  · exact Finset.mem_insert_of_mem ho
  · rw [Finset.mem_singleton.1 hv]
    exact Finset.mem_insert_self g Λ

/-- `⟨σ_o⟩_{Λ,b,h} = Z_{o,g} / Z_∅` for `o ∈ Λ`. -/
theorem magMF_gibbs_spin_eq {Λ : Finset Site} {g : Site} (hg : g ∉ Λ) {b h : ℝ} (hb : 0 ≤ b)
    (hh : 0 ≤ h) {o : Site} (ho : o ∈ Λ) :
    gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S o) =
      currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) {o, g} /
        currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) ∅ := by
  have hog : o ≠ g := fun hog ↦ hg (hog ▸ ho)
  have hf : (fun S : Finset Site ↦ spin S o * spin S g) =
      fun S ↦ ∏ v ∈ ({o, g} : Finset Site), spin S v := by
    funext S
    rw [Finset.prod_pair hog]
  rw [magMF_gibbs_spin_eq_ghost hg b h ho, hf,
    graphGibbs_prod_spin_eq _ _ _ (magMFGhostEdges_valid hg)
      (fun e _ ↦ magMFGhostJ_nonneg hb hh g e) _ (magMF_pair_subset_insert ho g),
    Finset.coe_insert, Finset.coe_singleton]

/-- `⟨σ_o σ_x⟩_{Λ,b,h} = Z_{{o} Δ {x}} / Z_∅` for `o, x ∈ Λ`. -/
theorem magMF_gibbs_pair_eq {Λ : Finset Site} {g : Site} (hg : g ∉ Λ) {b h : ℝ} (hb : 0 ≤ b)
    (hh : 0 ≤ h) {o x : Site} (ho : o ∈ Λ) (hx : x ∈ Λ) :
    gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S o * spin S x) =
      currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) (symmDiff ({o} : Set Site) {x}) /
        currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) ∅ := by
  rw [magMF_gibbs_pair_eq_ghost hg b h ho hx]
  exact bubble_graphGibbs_pair _ _ _ (magMFGhostEdges_valid hg)
    (fun e _ ↦ magMFGhostJ_nonneg hb hh g e) (Finset.mem_insert_of_mem ho)
    (Finset.mem_insert_of_mem hx)

/-- `⟨σ_o σ_x σ_y⟩_{Λ,b,h} = Z_{{o,g} Δ {x,y}} / Z_∅` for `o, x, y ∈ Λ`, `x ≠ y`. -/
theorem magMF_gibbs_triple_eq {Λ : Finset Site} {g : Site} (hg : g ∉ Λ) {b h : ℝ} (hb : 0 ≤ b)
    (hh : 0 ≤ h) {o x y : Site} (ho : o ∈ Λ) (hx : x ∈ Λ) (hy : y ∈ Λ) (hxy : x ≠ y) :
    gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S o * (spin S x * spin S y)) =
      currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g)
          (symmDiff ({o, g} : Set Site) {x, y}) /
        currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) ∅ := by
  have hog : o ≠ g := fun hog ↦ hg (hog ▸ ho)
  have hf : (fun S : Finset Site ↦ spin S o * spin S g * (spin S x * spin S y)) =
      fun S ↦ ∏ v ∈ symmDiff ({o, g} : Finset Site) {x, y}, spin S v := by
    funext S
    rw [← prod_spin_mul_prod_spin, Finset.prod_pair hog, Finset.prod_pair hxy]
  have hsub : symmDiff ({o, g} : Finset Site) {x, y} ⊆ insert g Λ := by
    intro v hv
    rcases Finset.mem_symmDiff.1 hv with ⟨hv, -⟩ | ⟨hv, -⟩
    · exact magMF_pair_subset_insert ho g hv
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · exact Finset.mem_insert_of_mem hx
      · rw [Finset.mem_singleton.1 hv]
        exact Finset.mem_insert_of_mem hy
  rw [magMF_gibbs_triple_eq_ghost hg b h ho hx hy, hf,
    graphGibbs_prod_spin_eq _ _ _ (magMFGhostEdges_valid hg)
      (fun e _ ↦ magMFGhostJ_nonneg hb hh g e) _ hsub]
  simp only [Finset.coe_symmDiff, Finset.coe_insert, Finset.coe_singleton]

/-- `⟨σ_x σ_y⟩_{Λ,b,h} = Z_{x,y} / Z_∅` for `x, y ∈ Λ`, `x ≠ y`. -/
theorem magMF_gibbs_bond_eq {Λ : Finset Site} {g : Site} (hg : g ∉ Λ) {b h : ℝ} (hb : 0 ≤ b)
    (hh : 0 ≤ h) {x y : Site} (hx : x ∈ Λ) (hy : y ∈ Λ) (hxy : x ≠ y) :
    gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S x * spin S y) =
      currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) {x, y} /
        currentSum (magMFGhostEdges Λ g) (magMFGhostJ b h g) ∅ := by
  rw [magMF_gibbs_pair_eq hg hb hh hx hy, adcs_pair_eq_symmDiff hxy]

/-! ### Griffiths inequalities for the free state in a field -/

/-- First Griffiths inequality in a field: `0 ≤ ⟨σ_y⟩_{Λ,b,h}` for `b, h ≥ 0`, `y ∈ Λ`. -/
theorem magMF_gibbs_spin_nonneg {b h : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h) (Λ : Finset Site)
    {y : Site} (hy : y ∈ Λ) : 0 ≤ gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S y) := by
  obtain ⟨g, hg⟩ := Infinite.exists_notMem_finset Λ
  have hJ : ∀ e ∈ magMFGhostEdges Λ g, 0 ≤ magMFGhostJ b h g e :=
    fun e _ ↦ magMFGhostJ_nonneg hb hh g e
  rw [magMF_gibbs_spin_eq hg hb hh hy]
  exact div_nonneg (currentSum_nonneg _ _ hJ _) (currentSum_empty_pos _ _ hJ).le

/-- A magnetization is at most `1`. -/
theorem magMF_gibbs_spin_le_one (Λ : Finset Site) (b h : ℝ) (y : Site) :
    gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S y) ≤ 1 := by
  unfold gibbs
  rw [div_le_one (partitionFn_pos Λ _ h)]
  unfold partitionFn
  refine Finset.sum_le_sum fun S _ ↦ ?_
  have h1 : spin S y ≤ 1 := by
    unfold spin
    split_ifs <;> norm_num
  have h2 : 0 < boltzmann Λ (fun _ ↦ b) h S := Real.exp_pos _
  nlinarith

/-- **Monotonicity in the region** of the free state in a field: for `b, h ≥ 0`, `Λ ⊆ Λ'` and
`y ∈ Λ`, `⟨σ_y⟩_{Λ,b,h} ≤ ⟨σ_y⟩_{Λ',b,h}` (the ghost graph of `Λ` is a subgraph of the one of
`Λ'`). -/
theorem magMF_gibbs_spin_mono_region {b h : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h) {Λ Λ' : Finset Site}
    (hsub : Λ ⊆ Λ') {y : Site} (hy : y ∈ Λ) :
    gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S y) ≤ gibbs Λ' (fun _ ↦ b) h (fun S ↦ spin S y) := by
  obtain ⟨g, hg'⟩ := Infinite.exists_notMem_finset Λ'
  have hg : g ∉ Λ := fun hgΛ ↦ hg' (hsub hgΛ)
  have hyg : y ≠ g := fun hyg ↦ hg (hyg ▸ hy)
  have hf : (fun S : Finset Site ↦ spin S y * spin S g) =
      fun S ↦ ∏ v ∈ ({y, g} : Finset Site), spin S v := by
    funext S
    rw [Finset.prod_pair hyg]
  have hA : ({y, g} : Finset Site) ⊆ insert g Λ := magMF_pair_subset_insert hy g
  have hins : insert g Λ ⊆ insert g Λ' := Finset.insert_subset_insert g hsub
  rw [magMF_gibbs_spin_eq_ghost hg b h hy, magMF_gibbs_spin_eq_ghost hg' b h (hsub hy), hf,
    ← graphGibbs_superset_vertices (insert g Λ) (insert g Λ') (magMFGhostEdges Λ g) _
      (fun e he ↦ (magMFGhostEdges_valid hg e he).2) hins _ hA]
  exact graphGibbs_mono_edges (insert g Λ') _ _ _ (magMFGhostEdges_valid hg')
    (fun e _ ↦ magMFGhostJ_nonneg hb hh g e) (magMFGhostEdges_mono hsub g) _ (hA.trans hins)

/-- **Monotonicity in the field**: for `b ≥ 0` and `h ≤ h'`,
`⟨σ_y⟩_{Λ,b,h} ≤ ⟨σ_y⟩_{Λ,b,h'}` (FKG, `siteField_mag_le_of_field_le`). -/
theorem magMF_gibbs_spin_mono_field {b h h' : ℝ} (hb : 0 ≤ b) (hhh : h ≤ h') (Λ : Finset Site)
    (y : Site) :
    gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S y) ≤ gibbs Λ (fun _ ↦ b) h' (fun S ↦ spin S y) := by
  rw [plusMag_gibbs_eq_siteField, plusMag_gibbs_eq_siteField]
  exact siteField_mag_le_of_field_le Λ _ (fun x z ↦ siteField_latticeCoupling_nonneg hb x z)
    (fun _ _ ↦ hhh) y

/-- **Monotonicity in the coupling**: for `0 ≤ b ≤ b'`, `h ≥ 0` and `y ∈ Λ`,
`⟨σ_y⟩_{Λ,b,h} ≤ ⟨σ_y⟩_{Λ,b',h}`: the derivative in the coupling is a sum of covariances
`⟨σ_y σ_e⟩ - ⟨σ_y⟩ ⟨σ_e⟩`, nonnegative by the second Griffiths inequality on the ghost graph. -/
theorem magMF_gibbs_spin_mono_coupling {b b' h : ℝ} (hb : 0 ≤ b) (hbb : b ≤ b') (hh : 0 ≤ h)
    (Λ : Finset Site) {y : Site} (hy : y ∈ Λ) :
    gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S y) ≤ gibbs Λ (fun _ ↦ b') h (fun S ↦ spin S y) := by
  obtain ⟨g, hg⟩ := Infinite.exists_notMem_finset Λ
  have hyg : y ≠ g := fun hyg ↦ hg (hyg ▸ hy)
  have hd := fun s : ℝ ↦ magMF_hasDerivAt_gibbs_coupling Λ (fun S ↦ spin S y) s h
  have hmono : MonotoneOn (fun s : ℝ ↦ gibbs Λ (fun _ ↦ s) h (fun S ↦ spin S y))
      (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ ↦ (hd s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hd s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [interior_Ici] at hs
    rw [(hd s).deriv]
    refine Finset.sum_nonneg fun e he ↦ sub_nonneg.2 ?_
    rw [mem_bonds_iff] at he
    have hne : e.1 ≠ e.1 + unitVec e.2 := by
      intro hee
      have h' := congrFun (left_eq_add.mp hee) e.2
      simp [unitVec] at h'
    have h1 := magMF_gibbs_spin_eq_ghost hg s h hy
    have h2 : gibbs Λ (fun _ ↦ s) h (bondSpin e) =
        graphGibbs (insert g Λ) (magMFGhostEdges Λ g) (magMFGhostJ s h g)
          (fun S ↦ spin S e.1 * spin S (e.1 + unitVec e.2)) :=
      magMF_gibbs_pair_eq_ghost hg s h he.1 he.2
    have h3 : gibbs Λ (fun _ ↦ s) h (fun S ↦ spin S y * bondSpin e S) =
        graphGibbs (insert g Λ) (magMFGhostEdges Λ g) (magMFGhostJ s h g)
          (fun S ↦ spin S y * spin S g * (spin S e.1 * spin S (e.1 + unitVec e.2))) :=
      magMF_gibbs_triple_eq_ghost hg s h hy he.1 he.2
    have key := graphGibbs_prod_spin_mul_le (insert g Λ) (magMFGhostEdges Λ g)
      (magMFGhostJ s h g) (magMFGhostEdges_valid hg)
      (fun e _ ↦ magMFGhostJ_nonneg hs.le hh g e) {y, g} (magMF_pair_subset_insert hy g)
      e.1 (e.1 + unitVec e.2) (Finset.mem_insert_of_mem he.1) (Finset.mem_insert_of_mem he.2)
      hne
    rw [h1, h2, h3]
    simpa only [Finset.prod_pair hyg] using key
  exact hmono hb (hb.trans hbb) hbb

/-- **Free magnetizations are dominated by one plus magnetization.** For `0 ≤ b ≤ β'`,
`0 ≤ h ≤ h₁`, every finite region `Λ`, every `y ∈ Λ` and every `K`,
`⟨σ_y⟩_{Λ,b,h} ≤ plusMagM β' h₁ (cube K) 0`: raise the coupling, the field and the region (to
`Λ ∪ (y + cube K)`), then use `gibbs_field_le_plusMagM`. -/
theorem magMF_gibbs_le_plusMagM {b β' h h₁ : ℝ} (hb : 0 ≤ b) (hbβ : b ≤ β') (hh : 0 ≤ h)
    (hhh : h ≤ h₁) (Λ : Finset Site) {y : Site} (hy : y ∈ Λ) (K : ℕ) :
    gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S y) ≤ plusMagM β' h₁ (cube K) 0 := by
  have hβ' : 0 ≤ β' := hb.trans hbβ
  have hh₁ : 0 ≤ h₁ := hh.trans hhh
  calc gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S y)
      ≤ gibbs Λ (fun _ ↦ β') h (fun S ↦ spin S y) :=
        magMF_gibbs_spin_mono_coupling hb hbβ hh Λ hy
    _ ≤ gibbs Λ (fun _ ↦ β') h₁ (fun S ↦ spin S y) :=
        magMF_gibbs_spin_mono_field hβ' hhh Λ y
    _ ≤ gibbs (Λ ∪ (cube K).image (· + y)) (fun _ ↦ β') h₁ (fun S ↦ spin S y) :=
        magMF_gibbs_spin_mono_region hβ' hh₁ Finset.subset_union_left hy
    _ ≤ plusMagM β' h₁ (cube K) 0 :=
        gibbs_field_le_plusMagM hβ' h₁ Finset.subset_union_right

/-- The plus magnetization in a nonnegative field is nonnegative. -/
theorem magMF_plusMagM_nonneg {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h) (K : ℕ) :
    0 ≤ plusMagM β h (cube K) 0 :=
  (magMF_gibbs_spin_nonneg hβ hh (cube K) (lebowitzProd_zero_mem_cube K)).trans
    (magMF_gibbs_le_plusMagM hβ le_rfl hh le_rfl (cube K) (lebowitzProd_zero_mem_cube K) K)

end Ising3D
