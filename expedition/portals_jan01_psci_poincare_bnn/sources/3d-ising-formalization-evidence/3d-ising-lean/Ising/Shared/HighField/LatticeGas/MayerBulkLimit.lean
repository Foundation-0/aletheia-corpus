import Ising.Shared.HighField.LatticeGas.GasClusterBasic
import Ising.Shared.HighField.LatticeGas.GasClusterExtent
import Ising.Shared.HighField.LatticeGas.GasClusterBound
import Ising.Shared.Lattice.Coefficients.MixedDifference
import Ising.Shared.Foundations.BondsDensity

/-!
# The Mayer coefficients as sums of bulk cluster weights (all real `K`)
-/

open Filter Topology
open scoped Polynomial PowerSeries

namespace Ising3D

/-- The empty set cuts no bond. -/
theorem cutCount_empty (Λ : Finset Site) : cutCount Λ ∅ = 0 := by
  simp [cutCount]

/-- The cluster weight of the empty set is `0`. -/
theorem gasClusterWeight_empty (Λ : Finset Site) (K : ℝ) : gasClusterWeight Λ K ∅ = 0 := by
  have hpoly : subGasPoly Λ K ∅ = 1 := by
    simp [subGasPoly, cutCount_empty]
  simp [gasClusterWeight, subGasLog, hpoly]

/-- Every site of `nbhd T` is within distance one, in each coordinate, of a site of `T`. -/
theorem exists_mem_near_of_mem_nbhd {T : Finset Site} {y : Site} (hy : y ∈ nbhd T) :
    ∃ x ∈ T, ∀ d, x d - 1 ≤ y d ∧ y d ≤ x d + 1 := by
  simp only [nbhd, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with hy | ⟨x, hx, c, rfl | rfl⟩
  · exact ⟨y, hy, fun d ↦ ⟨by omega, by omega⟩⟩
  · refine ⟨x, hx, fun d ↦ ?_⟩
    simp only [Pi.add_apply, unitVec, Pi.single_apply]
    split_ifs <;> omega
  · refine ⟨x, hx, fun d ↦ ?_⟩
    simp only [Pi.sub_apply, unitVec, Pi.single_apply]
    split_ifs <;> omega

/-- A vector of `1 + [0, L_d - n - 1)` lies in the box `L`. -/
theorem mem_box_of_mem_image_add_one {n : ℕ} {L : Fin 3 → ℕ} {a : Site}
    (ha : a ∈ (box fun d ↦ L d - (n + 1)).image (· + 1)) : a ∈ box L := by
  have ha' := mem_box.1 (mem_image_add_iff.1 ha)
  rw [mem_box]
  intro d
  have h := ha' d
  simp only [Pi.sub_apply, Pi.one_apply] at h
  omega

/-- A translate of a normalised cluster by a vector of `1 + [0, L_d - n - 1)` has its whole
neighbourhood inside the box `L`. -/
theorem nbhd_image_add_subset_box {n : ℕ} {L : Fin 3 → ℕ} {T : Finset Site}
    (hT : T ∈ normClusters n) {a : Site}
    (ha : a ∈ (box fun d ↦ L d - (n + 1)).image (· + 1)) :
    nbhd (T.image (· + a)) ⊆ box L := by
  intro y hy
  rw [nbhd_image_add, mem_image_add_iff] at hy
  obtain ⟨x, hx, hxy⟩ := exists_mem_near_of_mem_nbhd hy
  have hxn := mem_box.1 ((Finset.mem_powerset.1 (Finset.mem_filter.1 hT).1) hx)
  have ha' := mem_box.1 (mem_image_add_iff.1 ha)
  rw [mem_box]
  intro d
  have h1 := hxy d
  have h2 := hxn d
  have h3 := ha' d
  simp only [Pi.sub_apply, Pi.one_apply] at h1 h3
  omega

/-- The clusters inside a box with nonzero weight are exactly the translates `T₀ + a ⊆ box L`
of the normalised clusters `T₀ ∈ normClusters n`, each obtained exactly once. -/
theorem sum_powerset_box_eq_sum_sigma (K : ℝ) (n : ℕ) (L : Fin 3 → ℕ) :
    ∑ T ∈ (box L).powerset, PowerSeries.coeff n (gasClusterWeight (box L) K T) =
      ∑ p ∈ (normClusters n).sigma fun T₀ ↦ (box L).filter fun a ↦ T₀.image (· + a) ⊆ box L,
        PowerSeries.coeff n (gasClusterWeight (box L) K (p.1.image (· + p.2))) := by
  classical
  symm
  refine Finset.sum_bij_ne_zero (fun p _ _ ↦ p.1.image (· + p.2)) ?_ ?_ ?_ fun _ _ _ ↦ rfl
  · rintro ⟨T₀, a⟩ hp -
    exact Finset.mem_powerset.2 (Finset.mem_filter.1 (Finset.mem_sigma.1 hp).2).2
  · rintro ⟨T₁, a₁⟩ h₁ - ⟨T₂, a₂⟩ h₂ - h
    simp only [Finset.mem_sigma] at h₁ h₂ h
    have hmin : ∀ T T' : Finset Site, T ∈ normClusters n → T' ∈ normClusters n →
        ∀ b b' : Site, T.image (· + b) = T'.image (· + b') → ∀ d, b' d ≤ b d := by
      intro T T' hT hT' b b' hb d
      obtain ⟨x, hx, hx0⟩ := (Finset.mem_filter.1 hT).2 d
      have hx' : x + b - b' ∈ T' := by
        rw [← mem_image_add_iff, ← hb, mem_image_add_iff, add_sub_cancel_right]
        exact hx
      have := (mem_box.1 ((Finset.mem_powerset.1 (Finset.mem_filter.1 hT').1) hx') d).1
      simp only [Pi.sub_apply, Pi.add_apply] at this
      omega
    have ha : a₁ = a₂ := funext fun d ↦
      le_antisymm (hmin _ _ h₂.1 h₁.1 _ _ h.symm d) (hmin _ _ h₁.1 h₂.1 _ _ h d)
    subst ha
    have hT : T₁ = T₂ := Finset.image_injective (add_left_injective a₁) h
    subst hT
    rfl
  · intro T hT hw
    have hTL := Finset.mem_powerset.1 hT
    have hne : T.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      rintro rfl
      exact hw (by rw [gasClusterWeight_empty, map_zero])
    obtain ⟨a, ha_le, ha_mem⟩ : ∃ a : Site, (∀ y ∈ T, ∀ d, a d ≤ y d) ∧
        ∀ d, ∃ z ∈ T, z d = a d := by
      refine ⟨fun d ↦ T.inf' hne fun x ↦ x d, fun y hy d ↦
        Finset.inf'_le (fun x : Site ↦ x d) hy, fun d ↦ ?_⟩
      obtain ⟨z, hz, h⟩ := Finset.exists_mem_eq_inf' hne fun x : Site ↦ x d
      exact ⟨z, hz, h.symm⟩
    have hback : (T.image (· - a)).image (· + a) = T := by
      rw [Finset.image_image]
      simp [Function.comp_def]
    have hT₀ : T.image (· - a) ∈ normClusters n := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun y hy ↦ ?_, fun d ↦ ?_⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        rw [mem_box]
        intro d
        obtain ⟨z, hz, hza⟩ := ha_mem d
        have h1 := ha_le x hx d
        have h2 := gasClusterWeight_extent (box L) K T n hw d x z hx hz
        rw [abs_lt] at h2
        simp only [Pi.sub_apply]
        omega
      · obtain ⟨z, hz, hza⟩ := ha_mem d
        exact ⟨z - a, Finset.mem_image_of_mem _ hz, by simp [hza]⟩
    refine ⟨⟨T.image (· - a), a⟩, Finset.mem_sigma.2 ⟨hT₀, Finset.mem_filter.2 ⟨?_, ?_⟩⟩,
      ?_, ?_⟩
    · show a ∈ box L
      rw [mem_box]
      intro d
      obtain ⟨z, hz, hza⟩ := ha_mem d
      rw [← hza]
      exact mem_box.1 (hTL hz) d
    · rw [hback]
      exact hTL
    · dsimp only
      rw [hback]
      exact hw
    · exact hback

/-- Finite-volume estimate: the coefficient of `zⁿ` in `log Ξ` of a box differs from the bulk
sum times the number of interior translates by at most `C` times the number of the remaining
translates, for each normalised cluster. -/
theorem abs_gasLogCoeff_box_sub_le (K : ℝ) (n : ℕ) (C : ℝ)
    (hC : ∀ Λ T : Finset Site, |PowerSeries.coeff n (gasClusterWeight Λ K T)| ≤ C)
    (L : Fin 3 → ℕ) :
    |gasLogCoeff (box L) K n - ((box fun d ↦ L d - (n + 1)).card : ℝ) *
        ∑ T ∈ normClusters n, PowerSeries.coeff n (bulkWeight K T)| ≤
      (normClusters n).card *
        (C * (((L 0 * L 1 * L 2 : ℕ) : ℝ) - (box fun d ↦ L d - (n + 1)).card)) := by
  classical
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC ∅ ∅)
  set J : Finset Site := (box fun d ↦ L d - (n + 1)).image (· + 1) with hJ
  have hJcard : J.card = (box fun d ↦ L d - (n + 1)).card :=
    Finset.card_image_of_injective _ (add_left_injective 1)
  rw [gasLogCoeff_eq_sum_gasClusterWeight, sum_powerset_box_eq_sum_sigma, Finset.sum_sigma,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← hJcard]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun T₀ hT₀ ↦ ?_
  set A : Finset Site := (box L).filter fun a ↦ T₀.image (· + a) ⊆ box L with hA
  have hJA : J ⊆ A := fun a ha ↦ Finset.mem_filter.2 ⟨mem_box_of_mem_image_add_one ha,
    fun y hy ↦ nbhd_image_add_subset_box hT₀ ha (mem_nbhd_of_mem hy)⟩
  have hJsum : ∑ a ∈ J, PowerSeries.coeff n (gasClusterWeight (box L) K (T₀.image (· + a))) =
      J.card * PowerSeries.coeff n (bulkWeight K T₀) := by
    rw [Finset.sum_congr rfl fun a ha ↦ by
      rw [gasClusterWeight_eq_bulkWeight K (nbhd_image_add_subset_box hT₀ ha),
        bulkWeight_image_add], Finset.sum_const, nsmul_eq_mul]
  rw [← Finset.sum_sdiff hJA, hJsum, add_sub_cancel_right]
  have hcard := Finset.card_sdiff_add_card_eq_card hJA
  have hAcard : A.card ≤ L 0 * L 1 * L 2 := (Finset.card_filter_le _ _).trans (card_box L).le
  calc |∑ a ∈ A \ J, PowerSeries.coeff n (gasClusterWeight (box L) K (T₀.image (· + a)))|
      ≤ ∑ a ∈ A \ J, |PowerSeries.coeff n (gasClusterWeight (box L) K (T₀.image (· + a)))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ A \ J, C := Finset.sum_le_sum fun a _ ↦ hC _ _
    _ = (A \ J).card * C := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ C * (((L 0 * L 1 * L 2 : ℕ) : ℝ) - J.card) := by
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ hC0
      have h1 : ((A \ J).card : ℝ) + J.card = A.card := by exact_mod_cast hcard
      have h2 : (A.card : ℝ) ≤ ((L 0 * L 1 * L 2 : ℕ) : ℝ) := by exact_mod_cast hAcard
      linarith

/-- For every real `K`, the per-site coefficient of `zⁿ` in `log Ξ` of a box tends to the sum of
the bulk cluster weights over the normalised clusters. -/
theorem tendsto_gasLogCoeff_box_div (K : ℝ) (n : ℕ) :
    Tendsto (fun L : Fin 3 → ℕ ↦ gasLogCoeff (box L) K n / ((L 0 * L 1 * L 2 : ℕ) : ℝ)) atTop
      (𝓝 (∑ T ∈ normClusters n, PowerSeries.coeff n (bulkWeight K T))) := by
  obtain ⟨C, hC⟩ := exists_abs_coeff_gasClusterWeight_le K n
  set β : ℝ := ∑ T ∈ normClusters n, PowerSeries.coeff n (bulkWeight K T) with hβ
  set M : ℝ := ((normClusters n).card : ℝ) with hM
  set N : (Fin 3 → ℕ) → ℝ := fun L ↦ ((L 0 * L 1 * L 2 : ℕ) : ℝ) with hN
  set t : (Fin 3 → ℕ) → ℝ := fun L ↦ ((box fun d ↦ L d - (n + 1)).card : ℝ) with ht
  have htlim : Tendsto (fun L ↦ t L / N L) atTop (𝓝 1) := by
    have h := (Rat.continuous_coe_real.tendsto _).comp
      (tendsto_prod_sub_div_box fun _ ↦ n + 1)
    rw [Rat.cast_one] at h
    refine h.congr fun L ↦ ?_
    simp only [Function.comp_apply, ht, hN, card_box_eq_prod, Rat.cast_div, Rat.cast_prod,
      Rat.cast_natCast, Nat.cast_prod]
  have hf : Tendsto (fun L ↦ t L / N L * β) atTop (𝓝 β) := by
    simpa using htlim.mul_const β
  have hg : Tendsto (fun L ↦ M * (C * (1 - t L / N L))) atTop (𝓝 0) := by
    have h := ((htlim.const_sub 1).const_mul C).const_mul M
    rwa [sub_self, mul_zero, mul_zero] at h
  have hbound : ∀ᶠ L in atTop, ‖gasLogCoeff (box L) K n / N L - t L / N L * β‖ ≤
      M * (C * (1 - t L / N L)) := by
    filter_upwards [eventually_ge_atTop (fun _ : Fin 3 ↦ 1)] with L hL
    have hNpos : 0 < N L := by
      simp only [hN]
      exact_mod_cast Nat.mul_pos (Nat.mul_pos (hL 0) (hL 1)) (hL 2)
    have h := abs_gasLogCoeff_box_sub_le K n C hC L
    have e1 : gasLogCoeff (box L) K n / N L - t L / N L * β =
        (gasLogCoeff (box L) K n - t L * β) / N L := by ring
    have e2 : M * (C * (1 - t L / N L)) = M * (C * (N L - t L)) / N L := by
      field_simp
    rw [e1, e2, Real.norm_eq_abs, abs_div, abs_of_pos hNpos]
    exact div_le_div_of_nonneg_right h hNpos.le
  have hlim := (squeeze_zero_norm' hbound hg).add hf
  rw [zero_add] at hlim
  exact hlim.congr fun L ↦ sub_add_cancel _ _

end Ising3D
