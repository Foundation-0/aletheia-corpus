import Ising.Shared.HighField.Virial.ExpFormula
import Ising.Shared.HighField.Virial.Local
import Ising.Shared.HighField.Virial.MayerLog

/-!
# The Mayer bridge: `n! b_n = aⁿ c_n` (stage K2)

The Mayer coefficients `b_n(K) = mayerCoeff n K` of the library are sums of bulk cluster weights
over normalised clusters (`mayerValues_clusterSum`, every real `K`).  For `S ⊆ T` the cut of `S`
in the neighbourhood of `T` is `6|S| - 2e(S)`, so the restricted gas polynomial of `T' ⊆ T` is
`Σ_{S ⊆ T'} (a z)^{|S|} β^{e(S)}` (step A, `blockEq_mayer_coeff_subGasPoly`), whose logarithm
is, by the exponential formula (`blockEq_exp_formula`), the series of the connected sums over
positions in `T'` (step B, `blockEq_mayer_coeff_subGasLog`).  Möbius inversion over `T' ⊆ T`
keeps the position vectors with image exactly `T` (step C, `blockEq_mayer_coeff_bulkWeight`),
and summing over the normalised clusters `T` (one representative of each translation class)
gives the rooted connected sum `c_n` of `ℤ³` (step D: `blockEq_mayer_sum_normClusters` and
`blockEq_mayer_sum_normVectors`).

Stage 2 of the catalog skeleton is `blockRed_mayerCoeff_eq_connSum`.
-/

open Filter Topology Metric
open scoped PowerSeries

namespace Ising3D

noncomputable section

open Classical

/-- Translating all positions by `t` does not change the connected weight. -/
theorem blockEq_mayer_connWeight_add (β : ℝ) {n : ℕ} (x : Fin n → Site) (t : Site) :
    blockEq_mayer_connWeight β (fun i ↦ x i + t) = blockEq_mayer_connWeight β x :=
  Finset.sum_congr rfl fun H _ ↦ blockEq_weight_cubic_add β H x t

/-- The normalised position vectors with `n` labels: all positions lie in the cube `[0, n)³`
and every coordinate plane through the origin contains a position. -/
def blockEq_mayer_normVectors (n : ℕ) : Finset (Fin n → Site) :=
  (Fintype.piFinset fun _ : Fin n ↦ box fun _ ↦ n).filter fun x ↦ ∀ d : Fin 3, ∃ i, x i d = 0

/-- Membership in the set of normalised position vectors. -/
theorem blockEq_mayer_mem_normVectors {n : ℕ} {x : Fin n → Site} :
    x ∈ blockEq_mayer_normVectors n ↔
      (∀ i d, 0 ≤ x i d ∧ x i d < (n : ℤ)) ∧ ∀ d : Fin 3, ∃ i, x i d = 0 := by
  simp only [blockEq_mayer_normVectors, Finset.mem_filter, Fintype.mem_piFinset, mem_box]

/-- **Step D, regrouping.** Summing over the normalised clusters `T` and then over the position
vectors with image exactly `T` is summing over the normalised position vectors. -/
theorem blockEq_mayer_sum_normClusters {M : Type*} [AddCommMonoid M] (n : ℕ)
    (g : (Fin n → Site) → M) :
    ∑ T ∈ normClusters n,
      ∑ x ∈ (Fintype.piFinset fun _ : Fin n ↦ T).filter (fun x ↦ Finset.univ.image x = T), g x =
      ∑ x ∈ blockEq_mayer_normVectors n, g x := by
  have hmem : ∀ T : Finset Site, T ∈ normClusters n ↔
      (∀ p ∈ T, ∀ d, 0 ≤ p d ∧ p d < (n : ℤ)) ∧ ∀ d : Fin 3, ∃ p ∈ T, p d = 0 := by
    intro T
    simp only [normClusters, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff, mem_box]
  have hmaps : ∀ x ∈ blockEq_mayer_normVectors n, Finset.univ.image x ∈ normClusters n := by
    intro x hx
    rw [blockEq_mayer_mem_normVectors] at hx
    refine (hmem _).2 ⟨fun p hp ↦ ?_, fun d ↦ ?_⟩
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hp
      exact hx.1 k
    · obtain ⟨i, hi⟩ := hx.2 d
      exact ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i), hi⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun T hT ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  rw [hmem] at hT
  ext x
  simp only [Finset.mem_filter, Fintype.mem_piFinset, blockEq_mayer_mem_normVectors]
  constructor
  · rintro ⟨hx, himg⟩
    refine ⟨⟨fun i ↦ hT.1 _ (hx i), fun d ↦ ?_⟩, himg⟩
    obtain ⟨p, hp, hpd⟩ := hT.2 d
    rw [← himg] at hp
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨k, hpd⟩
  · rintro ⟨-, himg⟩
    exact ⟨fun i ↦ himg ▸ Finset.mem_image_of_mem x (Finset.mem_univ i), himg⟩

/-- **Step D, translation classes.** Every position vector of nonzero connected weight has
exactly one normalised translate, and exactly one translate rooted at the origin: the sum of
the connected weights over the normalised position vectors is the rooted sum over the box
`[-m, m]³`. -/
theorem blockEq_mayer_sum_normVectors (β : ℝ) (m : ℕ) :
    ∑ x ∈ blockEq_mayer_normVectors (m + 1), blockEq_mayer_connWeight β x =
      ∑ y ∈ Fintype.piFinset (fun _ : Fin m ↦ Fintype.piFinset fun _ : Fin 3 ↦
          Finset.Icc (-(m : ℤ)) m),
        blockEq_mayer_connWeight β (Fin.cons 0 y : Fin (m + 1) → Site) := by
  refine Finset.sum_bij_ne_zero (fun x _ _ ↦ fun j d ↦ x j.succ d - x 0 d) ?_ ?_ ?_ ?_
  · intro x hx _
    rw [blockEq_mayer_mem_normVectors] at hx
    simp only [Fintype.mem_piFinset, Finset.mem_Icc]
    intro j d
    have h1 := hx.1 j.succ d
    have h2 := hx.1 0 d
    push_cast at h1 h2
    constructor <;> omega
  · intro x₁ hx₁ _ x₂ hx₂ _ h
    rw [blockEq_mayer_mem_normVectors] at hx₁ hx₂
    have hdiff : ∀ i d, x₁ i d - x₁ 0 d = x₂ i d - x₂ 0 d := by
      intro i d
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp
      · exact congrFun (congrFun h j) d
    have ht : ∀ d, x₁ 0 d = x₂ 0 d := by
      intro d
      obtain ⟨i₁, hi₁⟩ := hx₁.2 d
      obtain ⟨i₂, hi₂⟩ := hx₂.2 d
      have a1 := hdiff i₁ d
      have a2 := hdiff i₂ d
      have b1 := (hx₁.1 i₂ d).1
      have b2 := (hx₂.1 i₁ d).1
      omega
    funext i d
    have := hdiff i d
    have := ht d
    omega
  · intro y _ hne
    set v : Fin (m + 1) → Site := Fin.cons 0 y with hv
    obtain ⟨H, hH, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hconn : H.Connected := (Finset.mem_filter.1 hH).2
    have hext : ∀ i j d, v i d - v j d < (m + 1 : ℤ) := by
      intro i j d
      have h1 := blockEq_weight_cubic_extent β hconn hw i j
      have h2 : |v i d - v j d| ≤ ∑ d : Fin 3, |v i d - v j d| :=
        Finset.single_le_sum (f := fun d ↦ |v i d - v j d|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ d)
      have h3 := le_abs_self (v i d - v j d)
      push_cast at h1
      omega
    choose i₀ _ hi₀ using fun d : Fin 3 ↦
      Finset.exists_min_image Finset.univ (fun i ↦ v i d) ⟨0, Finset.mem_univ 0⟩
    set t : Site := fun d ↦ v (i₀ d) d with ht
    have hx : ∀ i d, (v i + -t) d = v i d - v (i₀ d) d := fun i d ↦ by
      simp [ht, sub_eq_add_neg]
    refine ⟨fun i ↦ v i + -t, ?_, ?_, ?_⟩
    · rw [blockEq_mayer_mem_normVectors]
      refine ⟨fun i d ↦ ?_, fun d ↦ ⟨i₀ d, ?_⟩⟩
      · rw [hx]
        have h1 := hi₀ d i (Finset.mem_univ i)
        have h2 := hext i (i₀ d) d
        push_cast
        constructor <;> omega
      · rw [hx, sub_self]
    · rw [blockEq_mayer_connWeight_add]
      exact hne
    · funext j d
      have e1 : v j.succ d = y j d := by rw [hv, Fin.cons_succ]
      have e2 : v 0 d = 0 := by
        rw [hv, Fin.cons_zero]
        rfl
      change (v j.succ + -t) d - (v 0 + -t) d = y j d
      rw [hx, hx, e1, e2]
      ring
  · intro x _ _
    rw [← blockEq_mayer_connWeight_add β x (-(x 0))]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp
    · funext d
      simp [sub_eq_add_neg]

/-- **Stage 2 (Mayer connected representation, the physical bridge).** For every real `K` and
`n ≥ 1`: `n! b_n(K) = a^n c_{n,ℤ³}` (the per-site log of the lattice gas is the rooted sum over
connected labelled graphs with repeated positions allowed). -/
theorem blockRed_mayerCoeff_eq_connSum (K : ℝ) (m : ℕ) :
    ((m + 1).factorial : ℝ) * mayerCoeff (m + 1) K =
      blockRed_act K ^ (m + 1) * blockRed_connSum blockRed_cubicGraph 0 (blockRed_beta K) m := by
  have hfac : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
  rw [mayerValues_clusterSum,
    Finset.sum_congr rfl fun T _ ↦ blockEq_mayer_coeff_bulkWeight K T (m + 1),
    ← Finset.mul_sum, blockEq_mayer_sum_normClusters, blockEq_mayer_sum_normVectors,
    blockEq_connSum_cubic_eq_finset, ← mul_assoc, mul_div_cancel₀ _ hfac]
  rfl

end

end Ising3D
