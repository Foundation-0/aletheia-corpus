import Ising.Shared.HighField.LatticeGas.MayerBulkLimit
import Ising.Shared.HighField.LatticeGas.GasBulkForm

/-!
# Low-order bulk cluster weights of the lattice gas

The Mayer coefficient `b_n(K)` is the sum of `[zⁿ] bulkWeight K T` over the normalised clusters
`T ∈ normClusters n` (`mayerValues_clusterSum`). This file evaluates the ingredients for
`n ≤ 2`:

* `[z] log f = [z] f` and `[z²] log f = [z²] f - ([z] f)²/2` for the formal logarithm;
* the cluster weight of a single site `x` is `log (1 + a_x z)` and the coefficient of `z²` in
  the cluster weight of a pair `{x, y}` is `a_{xy} - a_x a_y`, where `a_S = e^{-2K |∂S|}`;
* in the bulk a single site cuts `6` bonds and a nearest-neighbour pair cuts `10`, hence
  `[z] w({0}) = e^{-12K}`, `[z²] w({0}) = -e^{-24K}/2` and
  `[z²] w({0, e_d}) = e^{-20K} - e^{-24K}`;
* the only normalised clusters with at most two sites and nonzero weight are `{0}` and the
  three nearest-neighbour pairs `{0, e_d}`.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- The Mayer coefficient `b_n(K)` is the sum, over the normalised clusters `T`, of the
coefficient of `zⁿ` in the bulk cluster weight of `T`; valid for every real `K`. -/
theorem mayerValues_clusterSum (n : ℕ) (K : ℝ) :
    mayerCoeff n K = ∑ T ∈ normClusters n, PowerSeries.coeff n (bulkWeight K T) :=
  (tendsto_gasLogCoeff_box_div K n).limUnder_eq

/-! ### Low-order coefficients of the formal logarithm -/

/-- `[z] log f = [z] f` for a real power series `f` with constant coefficient `1`. -/
theorem mayerValues_coeff_one_logOf (f : ℝ⟦X⟧) (hf : PowerSeries.constantCoeff f = 1) :
    PowerSeries.coeff 1 (PowerSeries.logOf f) = PowerSeries.coeff 1 f := by
  have h := congrArg (PowerSeries.coeff 0) (derivative_logOf_mul_self_real f hf)
  simpa [PowerSeries.coeff_mul, PowerSeries.coeff_derivative, hf] using h

/-- `[z²] log f = [z²] f - ([z] f)²/2` for a real power series `f` with constant
coefficient `1`. -/
theorem mayerValues_coeff_two_logOf (f : ℝ⟦X⟧) (hf : PowerSeries.constantCoeff f = 1) :
    PowerSeries.coeff 2 (PowerSeries.logOf f) =
      PowerSeries.coeff 2 f - PowerSeries.coeff 1 f ^ 2 / 2 := by
  have h := congrArg (PowerSeries.coeff 1) (derivative_logOf_mul_self_real f hf)
  have h1 := mayerValues_coeff_one_logOf f hf
  simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, PowerSeries.coeff_derivative, hf,
    h1] at h
  linarith

/-! ### Sums over the subsets of a singleton and of a pair -/

/-- A sum over the subsets of a singleton: `Σ_{S ⊆ {x}} f(S) = f(∅) + f({x})`. -/
theorem mayerValues_sum_powerset_singleton {M : Type*} [AddCommMonoid M] (x : Site)
    (f : Finset Site → M) : ∑ S ∈ ({x} : Finset Site).powerset, f S = f ∅ + f {x} := by
  rw [← insert_empty_eq x, Finset.sum_powerset_insert (Finset.notMem_empty x)]
  simp

/-- A sum over the subsets of a pair:
`Σ_{S ⊆ {x, y}} f(S) = f(∅) + f({y}) + (f({x}) + f({x, y}))`. -/
theorem mayerValues_sum_powerset_pair {M : Type*} [AddCommMonoid M] {x y : Site} (hxy : x ≠ y)
    (f : Finset Site → M) :
    ∑ S ∈ ({x, y} : Finset Site).powerset, f S = f ∅ + f {y} + (f {x} + f {x, y}) := by
  rw [Finset.sum_powerset_insert (by simpa using hxy), mayerValues_sum_powerset_singleton,
    mayerValues_sum_powerset_singleton]
  simp

/-! ### Cluster weights of a single site and of a pair, in any region -/

/-- The formal logarithm of `subGasPoly` of the empty set vanishes (`Ξ_∅ = 1`). -/
theorem mayerValues_subGasLog_empty (Λ : Finset Site) (K : ℝ) : subGasLog Λ K ∅ = 0 := by
  have hpoly : subGasPoly Λ K ∅ = 1 := by
    simp [subGasPoly, cutCount_empty]
  simp [subGasLog, hpoly]

/-- `[z] Ξ_{{x}} = e^{-2K |∂{x}|}`. -/
theorem mayerValues_coeff_one_subGasPoly_singleton (Λ : Finset Site) (K : ℝ) (x : Site) :
    PowerSeries.coeff 1 (subGasPoly Λ K {x} : ℝ⟦X⟧) =
      Real.exp (-2 * K * (cutCount Λ {x} : ℝ)) := by
  rw [coeff_subGasPoly, mayerValues_sum_powerset_singleton]
  simp

/-- `[z²] Ξ_{{x}} = 0`. -/
theorem mayerValues_coeff_two_subGasPoly_singleton (Λ : Finset Site) (K : ℝ) (x : Site) :
    PowerSeries.coeff 2 (subGasPoly Λ K {x} : ℝ⟦X⟧) = 0 := by
  rw [coeff_subGasPoly, mayerValues_sum_powerset_singleton]
  simp

/-- `[z] Ξ_{{x, y}} = e^{-2K |∂{x}|} + e^{-2K |∂{y}|}` for `x ≠ y`. -/
theorem mayerValues_coeff_one_subGasPoly_pair (Λ : Finset Site) (K : ℝ) {x y : Site}
    (hxy : x ≠ y) :
    PowerSeries.coeff 1 (subGasPoly Λ K {x, y} : ℝ⟦X⟧) =
      Real.exp (-2 * K * (cutCount Λ {x} : ℝ)) + Real.exp (-2 * K * (cutCount Λ {y} : ℝ)) := by
  rw [coeff_subGasPoly, mayerValues_sum_powerset_pair hxy]
  simp [Finset.card_pair hxy, add_comm]

/-- `[z²] Ξ_{{x, y}} = e^{-2K |∂{x, y}|}` for `x ≠ y`. -/
theorem mayerValues_coeff_two_subGasPoly_pair (Λ : Finset Site) (K : ℝ) {x y : Site}
    (hxy : x ≠ y) :
    PowerSeries.coeff 2 (subGasPoly Λ K {x, y} : ℝ⟦X⟧) =
      Real.exp (-2 * K * (cutCount Λ {x, y} : ℝ)) := by
  rw [coeff_subGasPoly, mayerValues_sum_powerset_pair hxy]
  simp [Finset.card_pair hxy]

/-- The cluster weight of a single site is the logarithm of its restricted polynomial:
`w({x}) = log Ξ_{{x}} = log (1 + e^{-2K |∂{x}|} z)`. -/
theorem mayerValues_gasClusterWeight_singleton (Λ : Finset Site) (K : ℝ) (x : Site) :
    gasClusterWeight Λ K {x} = subGasLog Λ K {x} := by
  rw [gasClusterWeight, mayerValues_sum_powerset_singleton]
  simp [mayerValues_subGasLog_empty]

/-- The cluster weight of a pair of distinct sites:
`w({x, y}) = log Ξ_{{x, y}} - log Ξ_{{x}} - log Ξ_{{y}}`. -/
theorem mayerValues_gasClusterWeight_pair (Λ : Finset Site) (K : ℝ) {x y : Site}
    (hxy : x ≠ y) :
    gasClusterWeight Λ K {x, y} =
      subGasLog Λ K {x, y} - subGasLog Λ K {x} - subGasLog Λ K {y} := by
  have h1 : (({x, y} : Finset Site) \ {y}).card = 1 := by
    rw [Finset.card_sdiff_of_subset (by simp), Finset.card_pair hxy, Finset.card_singleton]
  have h2 : (({x, y} : Finset Site) \ {x}).card = 1 := by
    rw [Finset.card_sdiff_of_subset (by simp), Finset.card_pair hxy, Finset.card_singleton]
  rw [gasClusterWeight, mayerValues_sum_powerset_pair hxy]
  simp only [h1, h2, mayerValues_subGasLog_empty, smul_zero, zero_add, pow_one, neg_smul,
    one_smul, sdiff_self, Finset.bot_eq_empty, Finset.card_empty, pow_zero]
  abel

/-- `[z] w({x}) = e^{-2K |∂{x}|}`. -/
theorem mayerValues_coeff_one_gasClusterWeight_singleton (Λ : Finset Site) (K : ℝ) (x : Site) :
    PowerSeries.coeff 1 (gasClusterWeight Λ K {x}) =
      Real.exp (-2 * K * (cutCount Λ {x} : ℝ)) := by
  rw [mayerValues_gasClusterWeight_singleton, subGasLog, ← PowerSeries.logOf_eq,
    mayerValues_coeff_one_logOf _ (constantCoeff_subGasPoly Λ K {x}),
    mayerValues_coeff_one_subGasPoly_singleton]

/-- `[z²] log Ξ_{{x}} = -(e^{-2K |∂{x}|})²/2`. -/
theorem mayerValues_coeff_two_subGasLog_singleton (Λ : Finset Site) (K : ℝ) (x : Site) :
    PowerSeries.coeff 2 (subGasLog Λ K {x}) =
      -(Real.exp (-2 * K * (cutCount Λ {x} : ℝ)) ^ 2 / 2) := by
  rw [subGasLog, ← PowerSeries.logOf_eq,
    mayerValues_coeff_two_logOf _ (constantCoeff_subGasPoly Λ K {x}),
    mayerValues_coeff_one_subGasPoly_singleton, mayerValues_coeff_two_subGasPoly_singleton,
    zero_sub]

/-- `[z²] w({x}) = -(e^{-2K |∂{x}|})²/2`. -/
theorem mayerValues_coeff_two_gasClusterWeight_singleton (Λ : Finset Site) (K : ℝ) (x : Site) :
    PowerSeries.coeff 2 (gasClusterWeight Λ K {x}) =
      -(Real.exp (-2 * K * (cutCount Λ {x} : ℝ)) ^ 2 / 2) := by
  rw [mayerValues_gasClusterWeight_singleton, mayerValues_coeff_two_subGasLog_singleton]

/-- The Mayer function of a pair: `[z²] w({x, y}) = a_{xy} - a_x a_y` with
`a_S = e^{-2K |∂S|}`, for `x ≠ y`. -/
theorem mayerValues_coeff_two_gasClusterWeight_pair (Λ : Finset Site) (K : ℝ) {x y : Site}
    (hxy : x ≠ y) :
    PowerSeries.coeff 2 (gasClusterWeight Λ K {x, y}) =
      Real.exp (-2 * K * (cutCount Λ {x, y} : ℝ)) -
        Real.exp (-2 * K * (cutCount Λ {x} : ℝ)) * Real.exp (-2 * K * (cutCount Λ {y} : ℝ)) := by
  rw [mayerValues_gasClusterWeight_pair Λ K hxy, map_sub, map_sub,
    mayerValues_coeff_two_subGasLog_singleton, mayerValues_coeff_two_subGasLog_singleton,
    subGasLog, ← PowerSeries.logOf_eq,
    mayerValues_coeff_two_logOf _ (constantCoeff_subGasPoly Λ K {x, y}),
    mayerValues_coeff_one_subGasPoly_pair Λ K hxy, mayerValues_coeff_two_subGasPoly_pair Λ K hxy]
  ring

/-! ### Bulk cut counts -/

/-- The coordinates of a unit lattice vector. -/
theorem mayerValues_unitVec_apply (d d' : Fin 3) : unitVec d d' = if d' = d then 1 else 0 := by
  simp [unitVec, Pi.single_apply]

/-- A unit lattice vector is nonzero. -/
theorem mayerValues_unitVec_ne_zero (d : Fin 3) : unitVec d ≠ 0 := fun h ↦ by
  have := congrFun h d
  simp [mayerValues_unitVec_apply] at this

/-- Distinct directions have distinct unit vectors. -/
theorem mayerValues_unitVec_injective : Function.Injective unitVec := fun d d' h ↦ by
  have := congrFun h d
  simp only [mayerValues_unitVec_apply, ↓reduceIte] at this
  by_contra hne
  simp [hne] at this

/-- A single site carries no bond. -/
theorem mayerValues_bonds_singleton (x : Site) : bonds {x} = ∅ := by
  ext b
  simp only [bonds, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
    Finset.mem_univ, and_true, Finset.notMem_empty, iff_false, not_and]
  intro hb h
  rw [hb, add_eq_left] at h
  exact mayerValues_unitVec_ne_zero _ h

/-- The nearest-neighbour pair `{0, e_d}` carries exactly one bond. -/
theorem mayerValues_bonds_pair (d : Fin 3) :
    bonds {0, unitVec d} = {((0 : Site), d)} := by
  ext ⟨z, d'⟩
  simp only [bonds, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_univ, and_true, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl | rfl, h | h⟩
    · rw [zero_add] at h
      exact absurd h (mayerValues_unitVec_ne_zero d')
    · rw [zero_add] at h
      exact ⟨rfl, mayerValues_unitVec_injective h⟩
    · have := congrFun h d
      simp only [Pi.add_apply, mayerValues_unitVec_apply, ↓reduceIte, Pi.zero_apply] at this
      split_ifs at this <;> omega
    · rw [add_eq_left] at h
      exact absurd h (mayerValues_unitVec_ne_zero d')
  · rintro ⟨rfl, rfl⟩
    exact ⟨Or.inl rfl, Or.inr (zero_add _)⟩

/-- In the bulk a single site cuts its six bonds. -/
theorem mayerValues_cutCount_nbhd_singleton {T : Finset Site} {x : Site} (hx : x ∈ T) :
    cutCount (nbhd T) {x} = 6 := by
  have h := cutCount_nbhd_add_two_mul T {x} (Finset.singleton_subset_iff.2 hx)
  rw [mayerValues_bonds_singleton, Finset.card_empty, Finset.card_singleton] at h
  omega

/-- In the bulk a nearest-neighbour pair cuts ten bonds. -/
theorem mayerValues_cutCount_nbhd_pair (d : Fin 3) :
    cutCount (nbhd {0, unitVec d}) {0, unitVec d} = 10 := by
  have h := cutCount_nbhd_add_two_mul {0, unitVec d} {0, unitVec d} (Finset.Subset.refl _)
  rw [mayerValues_bonds_pair, Finset.card_singleton,
    Finset.card_pair (mayerValues_unitVec_ne_zero d).symm] at h
  omega

/-! ### Bulk weights of the origin and of the nearest-neighbour pairs -/

/-- `[z] w({0}) = e^{-12K}`: one overturned spin breaks six bonds. -/
theorem mayerValues_coeff_one_bulkWeight_origin (K : ℝ) :
    PowerSeries.coeff 1 (bulkWeight K {0}) = Real.exp (-12 * K) := by
  rw [bulkWeight, mayerValues_coeff_one_gasClusterWeight_singleton,
    mayerValues_cutCount_nbhd_singleton (Finset.mem_singleton_self _)]
  congr 1
  push_cast
  ring

/-- `[z²] w({0}) = -e^{-24K}/2`. -/
theorem mayerValues_coeff_two_bulkWeight_origin (K : ℝ) :
    PowerSeries.coeff 2 (bulkWeight K {0}) = -(1 / 2) * Real.exp (-24 * K) := by
  rw [bulkWeight, mayerValues_coeff_two_gasClusterWeight_singleton,
    mayerValues_cutCount_nbhd_singleton (Finset.mem_singleton_self _), ← Real.exp_natCast_mul]
  have e : ((2 : ℕ) : ℝ) * (-2 * K * ((6 : ℕ) : ℝ)) = -24 * K := by
    push_cast
    ring
  rw [e]
  ring

/-- `[z²] w({0, e_d}) = e^{-20K} - e^{-24K}`: a nearest-neighbour pair of overturned spins
breaks ten bonds, two separate overturned spins break twelve. -/
theorem mayerValues_coeff_two_bulkWeight_pair (K : ℝ) (d : Fin 3) :
    PowerSeries.coeff 2 (bulkWeight K {0, unitVec d}) =
      Real.exp (-20 * K) - Real.exp (-24 * K) := by
  rw [bulkWeight,
    mayerValues_coeff_two_gasClusterWeight_pair _ K (mayerValues_unitVec_ne_zero d).symm,
    mayerValues_cutCount_nbhd_pair,
    mayerValues_cutCount_nbhd_singleton (Finset.mem_insert_self _ _),
    mayerValues_cutCount_nbhd_singleton
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), ← Real.exp_add]
  congr 2 <;> push_cast <;> ring

/-! ### The normalised clusters with at most two sites -/

/-- Membership in the normalised clusters. -/
theorem mayerValues_mem_normClusters {n : ℕ} {T : Finset Site} :
    T ∈ normClusters n ↔ (∀ x ∈ T, ∀ d, 0 ≤ x d ∧ x d < n) ∧ ∀ d : Fin 3, ∃ x ∈ T, x d = 0 := by
  rw [normClusters, Finset.mem_filter, Finset.mem_powerset]
  refine and_congr_left fun _ ↦ ⟨fun h x hx ↦ mem_box.1 (h hx), fun h x hx ↦ mem_box.2 (h x hx)⟩

/-- The single site at the origin is a normalised cluster of every extent `n ≥ 1`. -/
theorem mayerValues_origin_mem_normClusters {n : ℕ} (hn : 1 ≤ n) :
    ({0} : Finset Site) ∈ normClusters n := by
  rw [mayerValues_mem_normClusters]
  refine ⟨fun x hx d ↦ ?_, fun d ↦ ⟨0, Finset.mem_singleton_self _, rfl⟩⟩
  rw [Finset.mem_singleton.1 hx, Pi.zero_apply]
  omega

/-- The nearest-neighbour pair `{0, e_d}` is a normalised cluster of every extent `n ≥ 2`. -/
theorem mayerValues_pair_mem_normClusters {n : ℕ} (hn : 2 ≤ n) (d : Fin 3) :
    ({0, unitVec d} : Finset Site) ∈ normClusters n := by
  rw [mayerValues_mem_normClusters]
  refine ⟨fun x hx d' ↦ ?_, fun d' ↦ ⟨0, Finset.mem_insert_self _ _, rfl⟩⟩
  have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact ⟨le_rfl, by simp only [Pi.zero_apply]; omega⟩
  · rw [Finset.mem_singleton.1 hx, mayerValues_unitVec_apply]
    split_ifs <;> constructor <;> omega

/-- A normalised cluster with at most one site is the origin. -/
theorem mayerValues_eq_origin_of_card_le_one {n : ℕ} {T : Finset Site}
    (hT : T ∈ normClusters n) (hc : T.card ≤ 1) : T = {0} := by
  rw [mayerValues_mem_normClusters] at hT
  obtain ⟨x, hx, -⟩ := hT.2 0
  have hTx : T = {x} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy ↦ ?_⟩
    exact Finset.card_le_one.1 hc y hy x hx
  rw [hTx] at hT ⊢
  congr 1
  funext d
  obtain ⟨y, hy, hy0⟩ := hT.2 d
  rw [Finset.mem_singleton.1 hy] at hy0
  exact hy0

/-- A normalised cluster of the form `{x, x + e_d}` has `x = 0`. -/
theorem mayerValues_eq_zero_of_pair_mem_normClusters {n : ℕ} {x : Site} {d : Fin 3}
    (hT : ({x, x + unitVec d} : Finset Site) ∈ normClusters n) : x = 0 := by
  rw [mayerValues_mem_normClusters] at hT
  funext d'
  have h0 := (hT.1 x (Finset.mem_insert_self _ _) d').1
  obtain ⟨z, hz, hz0⟩ := hT.2 d'
  rcases Finset.mem_insert.1 hz with rfl | hz
  · exact hz0
  · rw [Finset.mem_singleton.1 hz, Pi.add_apply, mayerValues_unitVec_apply] at hz0
    simp only [Pi.zero_apply]
    split_ifs at hz0 <;> omega

/-- A normalised two-site cluster with nonzero bulk weight is a nearest-neighbour pair
`{0, e_d}`: the weight of two sites not joined by a bond vanishes. -/
theorem mayerValues_pair_eq_of_bulkWeight_ne_zero {n : ℕ} {K : ℝ} {x y : Site} (hxy : x ≠ y)
    (hT : ({x, y} : Finset Site) ∈ normClusters n) (hw : bulkWeight K {x, y} ≠ 0) :
    ∃ d : Fin 3, ({x, y} : Finset Site) = {0, unitVec d} := by
  by_contra hno
  push Not at hno
  apply hw
  rw [bulkWeight, Finset.insert_eq x {y}]
  refine gasClusterWeight_union_eq_zero _ K {x} {y} (Finset.singleton_nonempty x)
    (Finset.singleton_nonempty y) (Finset.disjoint_singleton.2 hxy) fun b _ ↦ ⟨?_, ?_⟩
  · rintro ⟨h1, h2⟩
    rw [Finset.mem_singleton] at h1 h2
    rw [h1] at h2
    subst h2
    have hx0 := mayerValues_eq_zero_of_pair_mem_normClusters hT
    subst hx0
    exact hno b.2 (by rw [zero_add])
  · rintro ⟨h1, h2⟩
    rw [Finset.mem_singleton] at h1 h2
    rw [h1] at h2
    subst h2
    rw [Finset.pair_comm] at hT
    have hy0 := mayerValues_eq_zero_of_pair_mem_normClusters hT
    subst hy0
    exact hno b.2 (by rw [zero_add, Finset.pair_comm])

/-- The normalised clusters contributing to `b₂`: a cluster `T ∈ normClusters 2` with
`[z²] w(T) ≠ 0` is the origin or one of the three nearest-neighbour pairs `{0, e_d}`. -/
theorem mayerValues_normClusters_two_support {K : ℝ} {T : Finset Site}
    (hT : T ∈ normClusters 2) (hw : PowerSeries.coeff 2 (bulkWeight K T) ≠ 0) :
    T = {0} ∨ ∃ d : Fin 3, T = {0, unitVec d} := by
  have hcard : T.card ≤ 2 := by
    by_contra hlt
    exact hw (coeff_gasClusterWeight_eq_zero_of_card _ K T 2 (not_le.mp hlt))
  rcases Nat.lt_or_ge T.card 2 with h1 | h2
  · exact Or.inl (mayerValues_eq_origin_of_card_le_one hT (by omega))
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 (le_antisymm hcard h2)
    exact Or.inr (mayerValues_pair_eq_of_bulkWeight_ne_zero hxy hT
      fun h0 ↦ hw (by rw [h0, map_zero]))

/-- The cluster sum for `b₂` reduces to the origin and the three nearest-neighbour pairs:
`Σ_{T ∈ normClusters 2} [z²] w(T) = [z²] w({0}) + Σ_d [z²] w({0, e_d})`. -/
theorem mayerValues_clusterSum_two (K : ℝ) :
    ∑ T ∈ normClusters 2, PowerSeries.coeff 2 (bulkWeight K T) =
      PowerSeries.coeff 2 (bulkWeight K {0}) +
        ∑ d : Fin 3, PowerSeries.coeff 2 (bulkWeight K {0, unitVec d}) := by
  classical
  set F : Finset (Finset Site) :=
    insert {0} (Finset.univ.image fun d : Fin 3 ↦ ({0, unitVec d} : Finset Site)) with hF
  have hsub : F ⊆ normClusters 2 := by
    intro T hT
    rw [hF, Finset.mem_insert, Finset.mem_image] at hT
    rcases hT with rfl | ⟨d, -, rfl⟩
    · exact mayerValues_origin_mem_normClusters (by norm_num)
    · exact mayerValues_pair_mem_normClusters le_rfl d
  have hzero : ∀ T ∈ normClusters 2, T ∉ F → PowerSeries.coeff 2 (bulkWeight K T) = 0 := by
    intro T hT hTF
    by_contra hw
    apply hTF
    rcases mayerValues_normClusters_two_support hT hw with rfl | ⟨d, rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ d))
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
  rw [← Finset.sum_subset hsub hzero, hF, Finset.sum_insert hnot, Finset.sum_image hinj]

end Ising3D
