import Ising.Shared.HighField.LatticeGas.MayerValuesCluster

/-!
# Three-site clusters and the cluster sum for the third Mayer coefficient

Write `a_S = e^{-2K |∂S|}` for the weight of a set `S` of overturned spins. This file evaluates
the coefficient of `z³` in the cluster weights of one, two and three sites:

* `[z³] log f = f₃ - f₁ f₂ + f₁³/3` for the formal logarithm;
* `[z³] w({x}) = a_x³/3`, `[z³] w({x, y}) = (a_x + a_y)(a_x a_y - a_{xy})` and the third Ursell
  function `[z³] w({x, y, z}) = a_{xyz} - a_x a_{yz} - a_y a_{xz} - a_z a_{xy} + 2 a_x a_y a_z`;
* in the bulk `a_S = e^{-12K|S|} q^{β(S)}` with `q = e^{4K}` and `β(S)` the number of bonds
  inside `S`; the bonds of a triple are those of its three pairs and a pair carries at most one
  bond, so a three-site cluster has weight `e^{-36K}(q - 1)²` if it carries exactly two bonds
  (a path of three sites, straight or bent) and `0` if it carries fewer;
* there are exactly `15` normalised three-site paths and no normalised triple carries three
  bonds (two kernel-checked finite enumerations over the `2925` triples of the cube `[0, 3)³`);
* hence `Σ_{T ∈ normClusters 3} [z³] w(T) = [z³] w({0}) + Σ_d [z³] w({0, e_d}) + 15 e^{-36K}(q-1)²`.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-! ### The cubic coefficient of the formal logarithm -/

/-- `[z³] log f = [z³] f - [z] f · [z²] f + ([z] f)³/3` for a real power series `f` with
constant coefficient `1`. -/
theorem mayerValues_coeff_three_logOf (f : ℝ⟦X⟧) (hf : PowerSeries.constantCoeff f = 1) :
    PowerSeries.coeff 3 (PowerSeries.logOf f) =
      PowerSeries.coeff 3 f - PowerSeries.coeff 1 f * PowerSeries.coeff 2 f +
        PowerSeries.coeff 1 f ^ 3 / 3 := by
  have h := congrArg (PowerSeries.coeff 2) (derivative_logOf_mul_self_real f hf)
  have h1 := mayerValues_coeff_one_logOf f hf
  have h2 := mayerValues_coeff_two_logOf f hf
  simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, PowerSeries.coeff_derivative, hf,
    h1, h2] at h
  linarith

/-! ### Sums over the subsets of a triple -/

/-- Three distinct sites form a set of three elements. -/
theorem mayerValues_card_triple {x y z : Site} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Finset Site).card = 3 :=
  Finset.card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩

/-- A sum over the eight subsets of a triple of distinct sites. -/
theorem mayerValues_sum_powerset_triple {M : Type*} [AddCommMonoid M] {x y z : Site}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (f : Finset Site → M) :
    ∑ S ∈ ({x, y, z} : Finset Site).powerset, f S =
      (f ∅ + f {z} + (f {y} + f {y, z})) + (f {x} + f {x, z} + (f {x, y} + f {x, y, z})) := by
  rw [Finset.sum_powerset_insert (by simp [hxy, hxz]), mayerValues_sum_powerset_pair hyz,
    mayerValues_sum_powerset_pair hyz]
  simp

/-! ### Cubic coefficients of the cluster weights, in any region -/

/-- `[z³] Ξ_{{x}} = 0`. -/
theorem mayerValues_coeff_three_subGasPoly_singleton (Λ : Finset Site) (K : ℝ) (x : Site) :
    PowerSeries.coeff 3 (subGasPoly Λ K {x} : ℝ⟦X⟧) = 0 := by
  rw [coeff_subGasPoly, mayerValues_sum_powerset_singleton]
  simp

/-- `[z³] Ξ_{{x, y}} = 0` for `x ≠ y`. -/
theorem mayerValues_coeff_three_subGasPoly_pair (Λ : Finset Site) (K : ℝ) {x y : Site}
    (hxy : x ≠ y) : PowerSeries.coeff 3 (subGasPoly Λ K {x, y} : ℝ⟦X⟧) = 0 := by
  rw [coeff_subGasPoly, mayerValues_sum_powerset_pair hxy]
  simp [Finset.card_pair hxy]

/-- `[z] Ξ_{{x, y, z}} = a_x + a_y + a_z` for distinct `x, y, z`. -/
theorem mayerValues_coeff_one_subGasPoly_triple (Λ : Finset Site) (K : ℝ) {x y z : Site}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    PowerSeries.coeff 1 (subGasPoly Λ K {x, y, z} : ℝ⟦X⟧) =
      Real.exp (-2 * K * (cutCount Λ {x} : ℝ)) + Real.exp (-2 * K * (cutCount Λ {y} : ℝ)) +
        Real.exp (-2 * K * (cutCount Λ {z} : ℝ)) := by
  rw [coeff_subGasPoly, mayerValues_sum_powerset_triple hxy hxz hyz]
  simp only [Finset.card_empty, Finset.card_singleton, Finset.card_pair hxy,
    Finset.card_pair hxz, Finset.card_pair hyz, mayerValues_card_triple hxy hxz hyz]
  norm_num
  ring

/-- `[z²] Ξ_{{x, y, z}} = a_{xy} + a_{xz} + a_{yz}` for distinct `x, y, z`. -/
theorem mayerValues_coeff_two_subGasPoly_triple (Λ : Finset Site) (K : ℝ) {x y z : Site}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    PowerSeries.coeff 2 (subGasPoly Λ K {x, y, z} : ℝ⟦X⟧) =
      Real.exp (-2 * K * (cutCount Λ {x, y} : ℝ)) + Real.exp (-2 * K * (cutCount Λ {x, z} : ℝ)) +
        Real.exp (-2 * K * (cutCount Λ {y, z} : ℝ)) := by
  rw [coeff_subGasPoly, mayerValues_sum_powerset_triple hxy hxz hyz]
  simp only [Finset.card_empty, Finset.card_singleton, Finset.card_pair hxy,
    Finset.card_pair hxz, Finset.card_pair hyz, mayerValues_card_triple hxy hxz hyz]
  norm_num
  ring

/-- `[z³] Ξ_{{x, y, z}} = a_{xyz}` for distinct `x, y, z`. -/
theorem mayerValues_coeff_three_subGasPoly_triple (Λ : Finset Site) (K : ℝ) {x y z : Site}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    PowerSeries.coeff 3 (subGasPoly Λ K {x, y, z} : ℝ⟦X⟧) =
      Real.exp (-2 * K * (cutCount Λ {x, y, z} : ℝ)) := by
  rw [coeff_subGasPoly, mayerValues_sum_powerset_triple hxy hxz hyz]
  simp only [Finset.card_empty, Finset.card_singleton, Finset.card_pair hxy,
    Finset.card_pair hxz, Finset.card_pair hyz, mayerValues_card_triple hxy hxz hyz]
  norm_num

/-- `[z³] log Ξ_{{x}} = a_x³/3`. -/
theorem mayerValues_coeff_three_subGasLog_singleton (Λ : Finset Site) (K : ℝ) (x : Site) :
    PowerSeries.coeff 3 (subGasLog Λ K {x}) =
      Real.exp (-2 * K * (cutCount Λ {x} : ℝ)) ^ 3 / 3 := by
  rw [subGasLog, ← PowerSeries.logOf_eq,
    mayerValues_coeff_three_logOf _ (constantCoeff_subGasPoly Λ K {x}),
    mayerValues_coeff_one_subGasPoly_singleton, mayerValues_coeff_two_subGasPoly_singleton,
    mayerValues_coeff_three_subGasPoly_singleton]
  ring

/-- `[z³] log Ξ_{{x, y}} = -(a_x + a_y) a_{xy} + (a_x + a_y)³/3` for `x ≠ y`. -/
theorem mayerValues_coeff_three_subGasLog_pair (Λ : Finset Site) (K : ℝ) {x y : Site}
    (hxy : x ≠ y) :
    PowerSeries.coeff 3 (subGasLog Λ K {x, y}) =
      -((Real.exp (-2 * K * (cutCount Λ {x} : ℝ)) + Real.exp (-2 * K * (cutCount Λ {y} : ℝ))) *
          Real.exp (-2 * K * (cutCount Λ {x, y} : ℝ))) +
        (Real.exp (-2 * K * (cutCount Λ {x} : ℝ)) +
          Real.exp (-2 * K * (cutCount Λ {y} : ℝ))) ^ 3 / 3 := by
  rw [subGasLog, ← PowerSeries.logOf_eq,
    mayerValues_coeff_three_logOf _ (constantCoeff_subGasPoly Λ K {x, y}),
    mayerValues_coeff_one_subGasPoly_pair Λ K hxy, mayerValues_coeff_two_subGasPoly_pair Λ K hxy,
    mayerValues_coeff_three_subGasPoly_pair Λ K hxy]
  ring

/-- `[z³] w({x}) = a_x³/3`. -/
theorem mayerValues_coeff_three_gasClusterWeight_singleton (Λ : Finset Site) (K : ℝ)
    (x : Site) :
    PowerSeries.coeff 3 (gasClusterWeight Λ K {x}) =
      Real.exp (-2 * K * (cutCount Λ {x} : ℝ)) ^ 3 / 3 := by
  rw [mayerValues_gasClusterWeight_singleton, mayerValues_coeff_three_subGasLog_singleton]

/-- `[z³] w({x, y}) = (a_x + a_y)(a_x a_y - a_{xy})` for `x ≠ y`. -/
theorem mayerValues_coeff_three_gasClusterWeight_pair (Λ : Finset Site) (K : ℝ) {x y : Site}
    (hxy : x ≠ y) :
    PowerSeries.coeff 3 (gasClusterWeight Λ K {x, y}) =
      (Real.exp (-2 * K * (cutCount Λ {x} : ℝ)) + Real.exp (-2 * K * (cutCount Λ {y} : ℝ))) *
        (Real.exp (-2 * K * (cutCount Λ {x} : ℝ)) * Real.exp (-2 * K * (cutCount Λ {y} : ℝ)) -
          Real.exp (-2 * K * (cutCount Λ {x, y} : ℝ))) := by
  rw [mayerValues_gasClusterWeight_pair Λ K hxy, map_sub, map_sub,
    mayerValues_coeff_three_subGasLog_pair Λ K hxy, mayerValues_coeff_three_subGasLog_singleton,
    mayerValues_coeff_three_subGasLog_singleton]
  ring

/-- The cluster weight of three distinct sites: the Möbius transform of `log Ξ` over the eight
subsets, `w = L_{xyz} - L_{xy} - L_{xz} - L_{yz} + L_x + L_y + L_z`. -/
theorem mayerValues_gasClusterWeight_triple (Λ : Finset Site) (K : ℝ) {x y z : Site}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    gasClusterWeight Λ K {x, y, z} =
      subGasLog Λ K {x, y, z} - subGasLog Λ K {x, y} - subGasLog Λ K {x, z} -
        subGasLog Λ K {y, z} + subGasLog Λ K {x} + subGasLog Λ K {y} + subGasLog Λ K {z} := by
  have hT := mayerValues_card_triple hxy hxz hyz
  have hc : ∀ S : Finset Site, S ⊆ {x, y, z} →
      (({x, y, z} : Finset Site) \ S).card = 3 - S.card := fun S hS ↦ by
    rw [Finset.card_sdiff_of_subset hS, hT]
  have s1 : ({z} : Finset Site) ⊆ {x, y, z} := by
    intro w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have s2 : ({y} : Finset Site) ⊆ {x, y, z} := by
    intro w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have s3 : ({y, z} : Finset Site) ⊆ {x, y, z} := Finset.subset_insert _ _
  have s4 : ({x} : Finset Site) ⊆ {x, y, z} := by
    intro w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have s5 : ({x, z} : Finset Site) ⊆ {x, y, z} := by
    intro w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have s6 : ({x, y} : Finset Site) ⊆ {x, y, z} := by
    intro w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [gasClusterWeight, mayerValues_sum_powerset_triple hxy hxz hyz, hc _ (Finset.empty_subset _),
    hc _ s1, hc _ s2, hc _ s3, hc _ s4, hc _ s5, hc _ s6, hc _ (Finset.Subset.refl _)]
  simp only [Finset.card_empty, Finset.card_singleton, Finset.card_pair hxy,
    Finset.card_pair hxz, Finset.card_pair hyz, hT, mayerValues_subGasLog_empty, smul_zero,
    zero_add]
  norm_num
  abel

/-- The third Ursell function: for distinct `x, y, z`,
`[z³] w({x, y, z}) = a_{xyz} - a_x a_{yz} - a_y a_{xz} - a_z a_{xy} + 2 a_x a_y a_z`. -/
theorem mayerValues_coeff_three_gasClusterWeight_triple (Λ : Finset Site) (K : ℝ)
    {x y z : Site} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    PowerSeries.coeff 3 (gasClusterWeight Λ K {x, y, z}) =
      Real.exp (-2 * K * (cutCount Λ {x, y, z} : ℝ)) -
        Real.exp (-2 * K * (cutCount Λ {x} : ℝ)) * Real.exp (-2 * K * (cutCount Λ {y, z} : ℝ)) -
        Real.exp (-2 * K * (cutCount Λ {y} : ℝ)) * Real.exp (-2 * K * (cutCount Λ {x, z} : ℝ)) -
        Real.exp (-2 * K * (cutCount Λ {z} : ℝ)) * Real.exp (-2 * K * (cutCount Λ {x, y} : ℝ)) +
        2 * Real.exp (-2 * K * (cutCount Λ {x} : ℝ)) * Real.exp (-2 * K * (cutCount Λ {y} : ℝ)) *
          Real.exp (-2 * K * (cutCount Λ {z} : ℝ)) := by
  have hL : PowerSeries.coeff 3 (subGasLog Λ K {x, y, z}) =
      PowerSeries.coeff 3 (subGasPoly Λ K {x, y, z} : ℝ⟦X⟧) -
        PowerSeries.coeff 1 (subGasPoly Λ K {x, y, z} : ℝ⟦X⟧) *
          PowerSeries.coeff 2 (subGasPoly Λ K {x, y, z} : ℝ⟦X⟧) +
        PowerSeries.coeff 1 (subGasPoly Λ K {x, y, z} : ℝ⟦X⟧) ^ 3 / 3 :=
    mayerValues_coeff_three_logOf _ (constantCoeff_subGasPoly Λ K {x, y, z})
  rw [mayerValues_gasClusterWeight_triple Λ K hxy hxz hyz]
  simp only [map_sub, map_add]
  rw [hL, mayerValues_coeff_one_subGasPoly_triple Λ K hxy hxz hyz,
    mayerValues_coeff_two_subGasPoly_triple Λ K hxy hxz hyz,
    mayerValues_coeff_three_subGasPoly_triple Λ K hxy hxz hyz,
    mayerValues_coeff_three_subGasLog_pair Λ K hxy, mayerValues_coeff_three_subGasLog_pair Λ K hxz,
    mayerValues_coeff_three_subGasLog_pair Λ K hyz, mayerValues_coeff_three_subGasLog_singleton,
    mayerValues_coeff_three_subGasLog_singleton, mayerValues_coeff_three_subGasLog_singleton]
  ring

/-! ### Bonds inside pairs and triples -/

/-- A bond has two distinct ends. -/
theorem mayerValues_add_unitVec_ne (w : Site) (d : Fin 3) : w + unitVec d ≠ w := fun h ↦
  mayerValues_unitVec_ne_zero d (add_eq_left.1 h)

/-- The bonds of a subregion are bonds of the region. -/
theorem mayerValues_bonds_mono {S T : Finset Site} (h : S ⊆ T) : bonds S ⊆ bonds T := by
  intro b hb
  simp only [bonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hb ⊢
  exact ⟨h hb.1, h hb.2⟩

/-- Two opposite steps do not cancel: `e_d + e_{d'} ≠ 0`. -/
theorem mayerValues_unitVec_add_ne_zero (d d' : Fin 3) : unitVec d + unitVec d' ≠ 0 := fun h ↦ by
  have := congrFun h d
  simp only [Pi.add_apply, mayerValues_unitVec_apply, ↓reduceIte, Pi.zero_apply] at this
  split_ifs at this <;> omega

/-- A pair of sites carries at most one bond. -/
theorem mayerValues_card_bonds_pair_le_one (x y : Site) : (bonds {x, y}).card ≤ 1 := by
  rw [Finset.card_le_one]
  rintro ⟨w₁, d₁⟩ h₁ ⟨w₂, d₂⟩ h₂
  simp only [bonds, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_univ, and_true] at h₁ h₂
  have n₁ := mayerValues_add_unitVec_ne w₁ d₁
  have n₂ := mayerValues_add_unitVec_ne w₂ d₂
  have key : ∀ a b : Site, w₁ = a → w₁ + unitVec d₁ = b → w₂ = b → w₂ + unitVec d₂ = a →
      False := by
    intro a b e₁ e₂ e₃ e₄
    apply mayerValues_unitVec_add_ne_zero d₁ d₂
    have : w₁ + unitVec d₁ + unitVec d₂ = w₁ := by rw [e₂, ← e₃, e₄, e₁]
    rw [add_assoc] at this
    exact add_eq_left.1 this
  have same : w₁ = w₂ → w₁ + unitVec d₁ = w₂ + unitVec d₂ → (w₁, d₁) = (w₂, d₂) := by
    intro e₁ e₂
    subst e₁
    rw [mayerValues_unitVec_injective (add_left_cancel e₂)]
  rcases h₁ with ⟨a₁ | a₁, b₁ | b₁⟩ <;> rcases h₂ with ⟨a₂ | a₂, b₂ | b₂⟩
  all_goals first
    | exact absurd (b₁.trans a₁.symm) n₁
    | exact absurd (b₂.trans a₂.symm) n₂
    | exact same (a₁.trans a₂.symm) (b₁.trans b₂.symm)
    | exact absurd (key _ _ a₁ b₁ a₂ b₂) id

/-- The bonds inside a triple of distinct sites are the bonds inside its three pairs:
`β({x, y, z}) = β({x, y}) + β({x, z}) + β({y, z})`. -/
theorem mayerValues_card_bonds_triple {x y z : Site} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (bonds {x, y, z}).card =
      (bonds {x, y}).card + (bonds {x, z}).card + (bonds {y, z}).card := by
  have hunion : bonds {x, y, z} = bonds {x, y} ∪ bonds {x, z} ∪ bonds {y, z} := by
    ext ⟨w, d⟩
    have n := mayerValues_add_unitVec_ne w d
    simp only [bonds, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨a | a | a, b | b | b⟩
      all_goals first
        | exact absurd (b.trans a.symm) n
        | tauto
    · tauto
  have hd1 : Disjoint (bonds {x, y}) (bonds {x, z}) := by
    rw [Finset.disjoint_left]
    rintro ⟨w, d⟩ h₁ h₂
    have n := mayerValues_add_unitVec_ne w d
    simp only [bonds, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_univ, and_true] at h₁ h₂
    rcases h₁ with ⟨a₁ | a₁, b₁ | b₁⟩ <;> rcases h₂ with ⟨a₂ | a₂, b₂ | b₂⟩
    all_goals first
      | exact n (b₁.trans a₁.symm)
      | exact n (b₂.trans a₂.symm)
      | exact hyz (a₁.symm.trans a₂)
      | exact hyz (b₁.symm.trans b₂)
      | exact hxy (a₂.symm.trans a₁)
      | exact hxz (a₁.symm.trans a₂)
  have hd2 : Disjoint (bonds {x, y} ∪ bonds {x, z}) (bonds {y, z}) := by
    rw [Finset.disjoint_left]
    rintro ⟨w, d⟩ h₁ h₂
    have n := mayerValues_add_unitVec_ne w d
    simp only [bonds, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, and_true] at h₁ h₂
    rcases h₁ with ⟨a₁ | a₁, b₁ | b₁⟩ | ⟨a₁ | a₁, b₁ | b₁⟩ <;>
      rcases h₂ with ⟨a₂ | a₂, b₂ | b₂⟩
    all_goals first
      | exact n (b₁.trans a₁.symm)
      | exact n (b₂.trans a₂.symm)
      | exact hxy (a₁.symm.trans a₂)
      | exact hxy (b₁.symm.trans b₂)
      | exact hxz (a₁.symm.trans a₂)
      | exact hxz (b₁.symm.trans b₂)
  rw [hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]

/-! ### Bulk weights of clusters of one, two and three sites -/

/-- Bulk weight of a set of overturned spins: for `S ⊆ T`,
`e^{-2K |∂S|} = (e^{-12K})^{|S|} (e^{4K})^{β(S)}`, the cut being taken in `nbhd T`. -/
theorem mayerValues_exp_cutCount_nbhd (K : ℝ) {T S : Finset Site} (hS : S ⊆ T) :
    Real.exp (-2 * K * (cutCount (nbhd T) S : ℝ)) =
      Real.exp (-12 * K) ^ S.card * Real.exp (4 * K) ^ (bonds S).card := by
  have hc := cutCount_nbhd_add_two_mul T S hS
  have hc' : (cutCount (nbhd T) S : ℝ) = 6 * S.card - 2 * (bonds S).card := by
    have := congrArg (Nat.cast (R := ℝ)) hc
    push_cast at this
    linarith
  rw [hc', ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
  congr 1
  ring

/-- `e^{-36K} = (e^{-12K})³`, `e^{-32K} = (e^{-12K})³ e^{4K}` and
`e^{-28K} = (e^{-12K})³ (e^{4K})²`. -/
theorem mayerValues_exp_identities (K : ℝ) :
    Real.exp (-36 * K) = Real.exp (-12 * K) ^ 3 ∧
      Real.exp (-32 * K) = Real.exp (-12 * K) ^ 3 * Real.exp (4 * K) ∧
      Real.exp (-28 * K) = Real.exp (-12 * K) ^ 3 * Real.exp (4 * K) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  · rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  · rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring

/-- `[z³] w({0}) = e^{-36K}/3`. -/
theorem mayerValues_coeff_three_bulkWeight_origin (K : ℝ) :
    PowerSeries.coeff 3 (bulkWeight K {0}) = Real.exp (-36 * K) / 3 := by
  rw [bulkWeight, mayerValues_coeff_three_gasClusterWeight_singleton,
    mayerValues_exp_cutCount_nbhd K (Finset.Subset.refl _), mayerValues_bonds_singleton,
    (mayerValues_exp_identities K).1]
  simp

/-- `[z³] w({0, e_d}) = 2 e^{-36K} - 2 e^{-32K}`. -/
theorem mayerValues_coeff_three_bulkWeight_pair (K : ℝ) (d : Fin 3) :
    PowerSeries.coeff 3 (bulkWeight K {0, unitVec d}) =
      2 * Real.exp (-36 * K) - 2 * Real.exp (-32 * K) := by
  have h0 : ({0} : Finset Site) ⊆ {0, unitVec d} :=
    Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)
  have h1 : ({unitVec d} : Finset Site) ⊆ {0, unitVec d} := Finset.subset_insert _ _
  rw [bulkWeight,
    mayerValues_coeff_three_gasClusterWeight_pair _ K (mayerValues_unitVec_ne_zero d).symm,
    mayerValues_exp_cutCount_nbhd K (Finset.Subset.refl _), mayerValues_exp_cutCount_nbhd K h0,
    mayerValues_exp_cutCount_nbhd K h1, mayerValues_bonds_pair, mayerValues_bonds_singleton,
    mayerValues_bonds_singleton, (mayerValues_exp_identities K).1,
    (mayerValues_exp_identities K).2.1]
  simp only [Finset.card_singleton, Finset.card_empty,
    Finset.card_pair (mayerValues_unitVec_ne_zero d).symm]
  ring

/-- Bulk form of the third Ursell function: for distinct `x, y, z`, with `q = e^{4K}` and `β`
the number of internal bonds,
`[z³] w({x, y, z}) = e^{-36K} (q^{β(xyz)} - q^{β(yz)} - q^{β(xz)} - q^{β(xy)} + 2)`. -/
theorem mayerValues_coeff_three_bulkWeight_triple (K : ℝ) {x y z : Site} (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) :
    PowerSeries.coeff 3 (bulkWeight K {x, y, z}) =
      Real.exp (-12 * K) ^ 3 * (Real.exp (4 * K) ^ (bonds {x, y, z}).card -
        Real.exp (4 * K) ^ (bonds {y, z}).card - Real.exp (4 * K) ^ (bonds {x, z}).card -
        Real.exp (4 * K) ^ (bonds {x, y}).card + 2) := by
  have s1 : ({z} : Finset Site) ⊆ {x, y, z} := by
    intro w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have s2 : ({y} : Finset Site) ⊆ {x, y, z} := by
    intro w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have s3 : ({y, z} : Finset Site) ⊆ {x, y, z} := Finset.subset_insert _ _
  have s4 : ({x} : Finset Site) ⊆ {x, y, z} := by
    intro w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have s5 : ({x, z} : Finset Site) ⊆ {x, y, z} := by
    intro w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have s6 : ({x, y} : Finset Site) ⊆ {x, y, z} := by
    intro w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [bulkWeight, mayerValues_coeff_three_gasClusterWeight_triple _ K hxy hxz hyz,
    mayerValues_exp_cutCount_nbhd K (Finset.Subset.refl _), mayerValues_exp_cutCount_nbhd K s1,
    mayerValues_exp_cutCount_nbhd K s2, mayerValues_exp_cutCount_nbhd K s3,
    mayerValues_exp_cutCount_nbhd K s4, mayerValues_exp_cutCount_nbhd K s5,
    mayerValues_exp_cutCount_nbhd K s6]
  simp only [mayerValues_bonds_singleton, Finset.card_singleton, Finset.card_empty,
    Finset.card_pair hxy, Finset.card_pair hxz, Finset.card_pair hyz,
    mayerValues_card_triple hxy hxz hyz]
  ring

/-- A three-site cluster carrying exactly two bonds (a path of three sites, straight or bent)
has `[z³] w(T) = e^{-28K} - 2 e^{-32K} + e^{-36K} = e^{-36K} (e^{4K} - 1)²`. -/
theorem mayerValues_coeff_three_bulkWeight_of_card_bonds_eq_two (K : ℝ) {T : Finset Site}
    (hT : T.card = 3) (hb : (bonds T).card = 2) :
    PowerSeries.coeff 3 (bulkWeight K T) =
      Real.exp (-28 * K) - 2 * Real.exp (-32 * K) + Real.exp (-36 * K) := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 hT
  have hsum := mayerValues_card_bonds_triple hxy hxz hyz
  have h1 := mayerValues_card_bonds_pair_le_one x y
  have h2 := mayerValues_card_bonds_pair_le_one x z
  have h3 := mayerValues_card_bonds_pair_le_one y z
  obtain ⟨e1, e2, e3⟩ := mayerValues_exp_identities K
  have hcases : ((bonds {x, y}).card = 1 ∧ (bonds {x, z}).card = 1 ∧ (bonds {y, z}).card = 0) ∨
      ((bonds {x, y}).card = 1 ∧ (bonds {x, z}).card = 0 ∧ (bonds {y, z}).card = 1) ∨
      ((bonds {x, y}).card = 0 ∧ (bonds {x, z}).card = 1 ∧ (bonds {y, z}).card = 1) := by
    omega
  rw [mayerValues_coeff_three_bulkWeight_triple K hxy hxz hyz, hb, e1, e2, e3]
  rcases hcases with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ <;>
    · rw [c1, c2, c3]
      ring

/-- A three-site cluster carrying at most one bond is disconnected and has `[z³] w(T) = 0`. -/
theorem mayerValues_coeff_three_bulkWeight_of_card_bonds_le_one (K : ℝ) {T : Finset Site}
    (hT : T.card = 3) (hb : (bonds T).card ≤ 1) : PowerSeries.coeff 3 (bulkWeight K T) = 0 := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 hT
  have hsum := mayerValues_card_bonds_triple hxy hxz hyz
  have hcases : ((bonds {x, y, z}).card = 0 ∧ (bonds {x, y}).card = 0 ∧
        (bonds {x, z}).card = 0 ∧ (bonds {y, z}).card = 0) ∨
      ((bonds {x, y, z}).card = 1 ∧ (bonds {x, y}).card = 1 ∧
        (bonds {x, z}).card = 0 ∧ (bonds {y, z}).card = 0) ∨
      ((bonds {x, y, z}).card = 1 ∧ (bonds {x, y}).card = 0 ∧
        (bonds {x, z}).card = 1 ∧ (bonds {y, z}).card = 0) ∨
      ((bonds {x, y, z}).card = 1 ∧ (bonds {x, y}).card = 0 ∧
        (bonds {x, z}).card = 0 ∧ (bonds {y, z}).card = 1) := by
    omega
  rw [mayerValues_coeff_three_bulkWeight_triple K hxy hxz hyz]
  rcases hcases with ⟨c0, c1, c2, c3⟩ | ⟨c0, c1, c2, c3⟩ | ⟨c0, c1, c2, c3⟩ | ⟨c0, c1, c2, c3⟩ <;>
    · rw [c0, c1, c2, c3]
      ring

/-! ### Enumeration of the normalised three-site clusters -/

/-- The normalised three-site clusters of extent less than `3`: the three-element subsets of the
cube `[0, 3)³` meeting each of the three coordinate planes through the origin. -/
def mayerValuesTriples : Finset (Finset Site) :=
  ((box fun _ ↦ 3).powersetCard 3).filter fun T ↦ ∀ d : Fin 3, ∃ x ∈ T, x d = 0

/-- The normalised three-site paths: the normalised three-site clusters carrying exactly two
bonds (three collinear sites, or a bent path). -/
def mayerValuesPaths : Finset (Finset Site) :=
  mayerValuesTriples.filter fun T ↦ (bonds T).card = 2

/-- The normalised three-site clusters are the members of `normClusters 3` with three sites. -/
theorem mayerValues_mem_triples {T : Finset Site} :
    T ∈ mayerValuesTriples ↔ T ∈ normClusters 3 ∧ T.card = 3 := by
  simp only [mayerValuesTriples, normClusters, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.mem_powerset]
  tauto

/-- There are exactly `15` normalised three-site paths (`3` straight and `12` bent); a
kernel-checked enumeration over the `2925` three-element subsets of the cube `[0, 3)³`. -/
theorem mayerValues_card_paths : mayerValuesPaths.card = 15 := by
  decide +kernel

/-- The cubic lattice has no triangles: a normalised three-site cluster carries at most two
bonds (kernel-checked enumeration). -/
theorem mayerValues_card_bonds_le_two_of_mem_triples :
    ∀ T ∈ mayerValuesTriples, (bonds T).card ≤ 2 := by
  decide +kernel

/-! ### The cluster sum for `b₃` -/

/-- The normalised clusters contributing to `b₃`: a cluster `T ∈ normClusters 3` with
`[z³] w(T) ≠ 0` is the origin, a nearest-neighbour pair `{0, e_d}`, or a three-site path. -/
theorem mayerValues_normClusters_three_support {K : ℝ} {T : Finset Site}
    (hT : T ∈ normClusters 3) (hw : PowerSeries.coeff 3 (bulkWeight K T) ≠ 0) :
    T = {0} ∨ (∃ d : Fin 3, T = {0, unitVec d}) ∨ T ∈ mayerValuesPaths := by
  have hcard : T.card ≤ 3 := by
    by_contra hlt
    exact hw (coeff_gasClusterWeight_eq_zero_of_card _ K T 3 (not_le.mp hlt))
  rcases Nat.lt_or_ge T.card 2 with h1 | h2
  · exact Or.inl (mayerValues_eq_origin_of_card_le_one hT (by omega))
  rcases Nat.lt_or_ge T.card 3 with h3 | h3
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 (le_antisymm (by omega) h2)
    exact Or.inr (Or.inl (mayerValues_pair_eq_of_bulkWeight_ne_zero hxy hT
      fun h0 ↦ hw (by rw [h0, map_zero])))
  · have hc : T.card = 3 := le_antisymm hcard h3
    have hmem : T ∈ mayerValuesTriples := mayerValues_mem_triples.2 ⟨hT, hc⟩
    have hle := mayerValues_card_bonds_le_two_of_mem_triples T hmem
    refine Or.inr (Or.inr (Finset.mem_filter.2 ⟨hmem, ?_⟩))
    by_contra hne
    exact hw (mayerValues_coeff_three_bulkWeight_of_card_bonds_le_one K hc (by omega))

/-- The cluster sum for `b₃`: the origin, the three nearest-neighbour pairs and the fifteen
three-site paths,
`Σ_{T ∈ normClusters 3} [z³] w(T) = [z³] w({0}) + Σ_d [z³] w({0, e_d}) +
15 (e^{-28K} - 2 e^{-32K} + e^{-36K})`. -/
theorem mayerValues_clusterSum_three (K : ℝ) :
    ∑ T ∈ normClusters 3, PowerSeries.coeff 3 (bulkWeight K T) =
      PowerSeries.coeff 3 (bulkWeight K {0}) +
        ∑ d : Fin 3, PowerSeries.coeff 3 (bulkWeight K {0, unitVec d}) +
        15 * (Real.exp (-28 * K) - 2 * Real.exp (-32 * K) + Real.exp (-36 * K)) := by
  classical
  set F : Finset (Finset Site) :=
    insert {0} (Finset.univ.image fun d : Fin 3 ↦ ({0, unitVec d} : Finset Site)) with hF
  have hFcard : ∀ T ∈ F, T.card ≤ 2 := by
    intro T hT
    rw [hF, Finset.mem_insert, Finset.mem_image] at hT
    rcases hT with rfl | ⟨d, -, rfl⟩
    · simp
    · rw [Finset.card_pair (mayerValues_unitVec_ne_zero d).symm]
  have hPcard : ∀ T ∈ mayerValuesPaths, T ∈ normClusters 3 ∧ T.card = 3 := fun T hT ↦
    mayerValues_mem_triples.1 (Finset.mem_filter.1 hT).1
  have hdisj : Disjoint F mayerValuesPaths := by
    rw [Finset.disjoint_left]
    intro T hT hT'
    have := hFcard T hT
    have := (hPcard T hT').2
    omega
  have hsub : F ∪ mayerValuesPaths ⊆ normClusters 3 := by
    intro T hT
    rcases Finset.mem_union.1 hT with hT | hT
    · rw [hF, Finset.mem_insert, Finset.mem_image] at hT
      rcases hT with rfl | ⟨d, -, rfl⟩
      · exact mayerValues_origin_mem_normClusters (by norm_num)
      · exact mayerValues_pair_mem_normClusters (by norm_num) d
    · exact (hPcard T hT).1
  have hzero : ∀ T ∈ normClusters 3, T ∉ F ∪ mayerValuesPaths →
      PowerSeries.coeff 3 (bulkWeight K T) = 0 := by
    intro T hT hTF
    by_contra hw
    apply hTF
    rcases mayerValues_normClusters_three_support hT hw with rfl | ⟨d, rfl⟩ | hP
    · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    · exact Finset.mem_union_left _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ d)))
    · exact Finset.mem_union_right _ hP
  have hnot : ({0} : Finset Site) ∉
      Finset.univ.image fun d : Fin 3 ↦ ({0, unitVec d} : Finset Site) := by
    intro h
    obtain ⟨d, -, hd⟩ := Finset.mem_image.1 h
    have := congrArg Finset.card hd
    rw [Finset.card_pair (mayerValues_unitVec_ne_zero d).symm, Finset.card_singleton] at this
    omega
  have hinj : ∀ d ∈ (Finset.univ : Finset (Fin 3)), ∀ d' ∈ (Finset.univ : Finset (Fin 3)),
      ({0, unitVec d} : Finset Site) = {0, unitVec d'} → d = d' := by
    intro d _ d' _ h
    have hmem : unitVec d ∈ ({0, unitVec d'} : Finset Site) := by
      rw [← h]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.1 hmem with h0 | h1
    · exact absurd h0 (mayerValues_unitVec_ne_zero d)
    · exact mayerValues_unitVec_injective (Finset.mem_singleton.1 h1)
  have hpaths : ∑ T ∈ mayerValuesPaths, PowerSeries.coeff 3 (bulkWeight K T) =
      15 * (Real.exp (-28 * K) - 2 * Real.exp (-32 * K) + Real.exp (-36 * K)) := by
    rw [Finset.sum_congr rfl fun T hT ↦
      mayerValues_coeff_three_bulkWeight_of_card_bonds_eq_two K (hPcard T hT).2
        (Finset.mem_filter.1 hT).2, Finset.sum_const, mayerValues_card_paths, nsmul_eq_mul]
    norm_num
  rw [← Finset.sum_subset hsub hzero, Finset.sum_union hdisj, hpaths, hF,
    Finset.sum_insert hnot, Finset.sum_image hinj]

end Ising3D
