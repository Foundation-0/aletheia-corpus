import Ising.Shared.Criticality.BoundaryConditions.Box

/-!
# FV-ADCS: the plus-boundary magnetization vanishes along cubes, given an averaged infrared
input

The finite-volume form of the Aizenman–Duminil-Copin–Sidoravicius theorem (notes
`NOTES_adcs.txt`, route "FV-ADCS"; referee report `REFEREE_adcs.txt`), for the
nearest-neighbour Ising model on `ℤ³` at inverse temperature `β > 0`:

> if the pair averages `adcsPairAvg β n` of the infinite-volume free two-point function have
> infimum `0`, then the plus-boundary magnetizations `adcsPlusMag β M` at the origin of the
> boxes `cube M` have infimum `0`.

* `adcsPlusMag_sq_le_pair` (GKS II): `(⟨σ_0⟩⁺_{cube 2M})² ≤ ⟨σ_y σ_z⟩_G` for `y, z ∈ cube M`.
* `adcsPlusMag_sq_le` (**L9**, quantitative): with `M = (2n+1) k + n + ‖d‖_∞`,
  `(⟨σ_0⟩⁺_{cube 2M})² ≤ twoPoint β d +
    tanh(β/2)^{-‖d‖₁} (√(2 ε_n) + c_n⁻¹ |∂ cube M| / |cube k|)`.
* `adcs_plusMag_le_of_pairAvg` (**main theorem**): the limits `k → ∞`, then `n`, then `d`.

Everything in this file, and in the files `Adcs*.lean` it rests on, is proved (the four core
lemmas are `adcsMixedWeight_switch`, `adcsMixedWeight_flip_le`, `adcsMixedWeight_union_ge` and
`adcs_card_le_of_compatible`): the main theorem depends on no axiom beyond the three standard
ones. The hypothesis
`hIR` is the only input from outside this development.
-/

open Finset

namespace Ising3D

/-- The radius `(2n+1) k + n + ‖d‖_∞` of the box that contains the cores `adcsCore n a`,
`a ∈ cube k`, together with their translates by `d`. -/
def adcsBoxSize (n k : ℕ) (d : Site) : ℕ := (2 * n + 1) * k + n + adcsSup d

/-- The plus magnetization is nonnegative (first Griffiths inequality). -/
theorem adcsPlusMag_nonneg {β : ℝ} (hβ : 0 ≤ β) (M : ℕ) : 0 ≤ adcsPlusMag β M :=
  (adcsPlus_pair_mem_Icc hβ M (Finset.mem_insert_of_mem (lebowitzProd_zero_mem_cube M))
    (Finset.mem_insert_self _ _)).1

/-- A coordinate of a lattice vector is at most its `ℓ^∞` norm. -/
theorem adcs_natAbs_le_adcsSup (d : Site) (i : Fin 3) : (d i).natAbs ≤ adcsSup d :=
  Finset.le_sup (f := fun i ↦ (d i).natAbs) (Finset.mem_univ i)

/-- Translating a point of `cube m` by `d` lands in `cube (m + ‖d‖_∞)`. -/
theorem adcs_add_mem_cube {m : ℕ} {y : Site} (hy : y ∈ cube m) (d : Site) :
    y + d ∈ cube (m + adcsSup d) := by
  rw [mem_cube_iff_abs_le] at hy ⊢
  intro i
  have h1 := abs_le.1 (hy i)
  have h2 : |d i| ≤ (adcsSup d : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast adcs_natAbs_le_adcsSup d i
  have h3 := abs_le.1 h2
  rw [Pi.add_apply, abs_le]
  push_cast
  constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]

/-- **Second Griffiths inequality and the uniform lower bound.** For `β ≥ 0` and
`y, z ∈ cube M`, `(⟨σ_0⟩⁺_{cube 2M})² ≤ ⟨σ_y⟩⁺ ⟨σ_z⟩⁺ ≤ ⟨σ_y σ_z⟩_G` in the ghost graph of
`cube M`. -/
theorem adcsPlusMag_sq_le_pair {β : ℝ} (hβ : 0 ≤ β) (M : ℕ) {y z : Site} (hy : y ∈ cube M)
    (hz : z ∈ cube M) :
    adcsPlusMag β (2 * M) ^ 2 ≤
      adcsPlus β (cube M) (adcsGhost M) (fun S ↦ spin S y * spin S z) := by
  have hg := adcsGhost_notMem_cube M
  have hyg : y ≠ adcsGhost M := fun h ↦ hg (h ▸ hy)
  have hzg : z ≠ adcsGhost M := fun h ↦ hg (h ▸ hz)
  have h1 := adcsPlusMag_two_mul_le hβ M hy
  have h2 := adcsPlusMag_two_mul_le hβ M hz
  have h0 := adcsPlusMag_nonneg hβ (2 * M)
  have hsub : ({y, adcsGhost M} : Finset Site) ⊆ insert (adcsGhost M) (cube M) := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Finset.mem_insert_of_mem hy
    · rw [Finset.mem_singleton.1 hx]
      exact Finset.mem_insert_self _ _
  have hgks := graphGibbs_prod_spin_mul_le (insert (adcsGhost M) (cube M))
    (adcsEdges (cube M) (adcsGhost M)) (adcsCoupling β (cube M) (adcsGhost M))
    (adcsEdges_valid hg) (adcsBoxJ_nonneg hβ M) {y, adcsGhost M} hsub z (adcsGhost M)
    (Finset.mem_insert_of_mem hz) (Finset.mem_insert_self _ _) hzg
  have e1 : (fun S : Finset Site ↦ ∏ x ∈ ({y, adcsGhost M} : Finset Site), spin S x) =
      fun S ↦ spin S y * spin S (adcsGhost M) := funext fun S ↦ Finset.prod_pair hyg
  have e2 : (fun S : Finset Site ↦ (∏ x ∈ ({y, adcsGhost M} : Finset Site), spin S x) *
      (spin S z * spin S (adcsGhost M))) = fun S ↦ spin S y * spin S z := by
    funext S
    rw [Finset.prod_pair hyg]
    have h := lebowitzProd_spin_mul_self S (adcsGhost M)
    linear_combination (spin S y * spin S z) * h
  rw [e1, e2] at hgks
  unfold adcsPlus at h1 h2 ⊢
  nlinarith

/-- The arithmetic of the averaging step of L9: from `K N m² ≤ K N G + T P` and
`P ≤ K N R + N c Y` to `m² ≤ G + T (R + c Y / K)`. -/
theorem adcs_real_average {K N m G T P R c Y : ℝ} (hK : 0 < K) (hN : 0 < N) (hT : 0 ≤ T)
    (hsum : K * (N * m ^ 2) ≤ K * (N * G) + T * P) (hL8 : P ≤ K * (N * R) + N * c * Y) :
    m ^ 2 ≤ G + T * (R + c * Y / K) := by
  have h1 := mul_le_mul_of_nonneg_left hL8 hT
  have h2 : K * N * (G + T * (R + c * Y / K)) =
      K * (N * G) + T * (K * (N * R) + N * c * Y) := by
    field_simp
  have h3 : K * N * m ^ 2 ≤ K * N * (G + T * (R + c * Y / K)) := by
    rw [h2]
    linarith
  exact le_of_mul_le_mul_left h3 (mul_pos hK hN)

/-- **L9, quantitative form.** For `β > 0`, `n, k : ℕ` and `d ∈ ℤ³`, in the box of radius
`M = adcsBoxSize n k d`,
`(⟨σ_0⟩⁺_{cube 2M})² ≤ twoPoint β d +
  tanh(β/2)^{-‖d‖₁} · (√(2 ε_n) + c_n⁻¹ · |∂ cube M| / |cube k|)`:
average `(⟨σ_0⟩⁺)² ≤ ⟨σ_y σ_{y+d}⟩_G ≤ twoPoint β d + tanh(β/2)^{-‖d‖₁} μ(y ↔_H ∂Λ)` over the
points `y` of the `|cube k|` cores `adcsCore n a`, `a ∈ cube k`, and use L8. -/
theorem adcsPlusMag_sq_le {β : ℝ} (hβ : 0 < β) (n k : ℕ) (d : Site) :
    adcsPlusMag β (2 * adcsBoxSize n k d) ^ 2 ≤
      twoPoint β d + (Real.tanh (β / 2))⁻¹ ^ adcsL1 d *
        (√(2 * adcsPairAvg β n) +
          (adcsTol β n)⁻¹ * #(adcsBdry (cube (adcsBoxSize n k d))) / #(cube k)) := by
  set M := adcsBoxSize n k d with hM
  set m := adcsPlusMag β (2 * M) with hm
  set T := (Real.tanh (β / 2))⁻¹ ^ adcsL1 d with hT
  have hT0 : 0 ≤ T := pow_nonneg (inv_nonneg.2 (adcs_tanh_pos (by linarith)).le) _
  have hcore : ∀ a ∈ cube k, adcsCore n a ⊆ cube M := fun a ha ↦
    (adcsCore_subset_cube n k ha).trans (cube_subset_cube (Nat.le_add_right _ _))
  have hpt : ∀ a ∈ cube k, ∀ y ∈ adcsCore n a, m ^ 2 ≤ twoPoint β d + T *
      adcsBoxProb β M (fun ξ ↦ adcsConnTo (ξ ∩ latticeEdges (cube M)) y (adcsBdry (cube M))) := by
    intro a ha y hy
    have hyM : y ∈ cube M := hcore a ha hy
    have hydM : y + d ∈ cube M := adcs_add_mem_cube (adcsCore_subset_cube n k ha hy) d
    have h1 := adcsPlusMag_sq_le_pair hβ.le M hyM hydM
    have h2 := adcsPlus_pair_le hβ M hyM hydM
    rw [add_sub_cancel_left] at h2
    exact h1.trans h2
  have hK : (0 : ℝ) < #(cube k) := by
    rw [bubble_card_cube]
    positivity
  have hN : (0 : ℝ) < #(cube n) := by
    rw [bubble_card_cube]
    positivity
  have hsum : (#(cube k) : ℝ) * (#(cube n) * m ^ 2) ≤
      #(cube k) * (#(cube n) * twoPoint β d) + T * ∑ a ∈ cube k, ∑ y ∈ adcsCore n a,
        adcsBoxProb β M
          (fun ξ ↦ adcsConnTo (ξ ∩ latticeEdges (cube M)) y (adcsBdry (cube M))) := by
    have h := Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum (hpt a ha)
    simp only [Finset.sum_add_distrib, Finset.sum_const, adcsCore_card, nsmul_eq_mul,
      ← Finset.mul_sum] at h
    exact h
  exact adcs_real_average hK hN hT0 hsum (adcsBox_sum_connTo_le hβ M n k hcore)

/-- Some value of the two-point function is at most the pair average. -/
theorem adcs_exists_twoPoint_le (β : ℝ) (n : ℕ) : ∃ d : Site, twoPoint β d ≤ adcsPairAvg β n := by
  have hc : (0 : ℝ) < #(cube n) := by
    rw [bubble_card_cube]
    positivity
  have hne : (cube n ×ˢ cube n).Nonempty :=
    ⟨(0, 0), Finset.mem_product.2 ⟨lebowitzProd_zero_mem_cube n, lebowitzProd_zero_mem_cube n⟩⟩
  have hsum : ∑ p ∈ cube n ×ˢ cube n, twoPoint β (p.2 - p.1) =
      ∑ _p ∈ cube n ×ˢ cube n, adcsPairAvg β n := by
    rw [Finset.sum_product, Finset.sum_const, Finset.card_product, nsmul_eq_mul, adcsPairAvg]
    push_cast
    field_simp
  obtain ⟨p, -, hp⟩ := Finset.exists_le_of_sum_le hne hsum.le
  exact ⟨p.2 - p.1, hp⟩

/-- The inner boundary of the box of radius `adcsBoxSize n k d` has at most
`6 (2k+1)² (2n+1+2‖d‖_∞)²` sites. -/
theorem adcs_card_adcsBdry_boxSize_le (n k : ℕ) (d : Site) :
    #(adcsBdry (cube (adcsBoxSize n k d))) ≤
      6 * ((2 * k + 1) * (2 * n + 1 + 2 * adcsSup d)) ^ 2 := by
  refine (adcs_card_adcsBdry_cube_le _).trans ?_
  have h : 2 * adcsBoxSize n k d + 1 ≤ (2 * k + 1) * (2 * n + 1 + 2 * adcsSup d) := by
    unfold adcsBoxSize
    nlinarith [Nat.zero_le (k * adcsSup d)]
  exact Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left h 2)

/-- **Averaged infrared input ⇒ the plus-boundary magnetization at the origin of `cube M`
tends to zero along a sequence of boxes** (finite-volume ADCS theorem). Let `β > 0` and suppose
that the pair averages `adcsPairAvg β n = |cube n|⁻² Σ_{u,v ∈ cube n} twoPoint β (v - u)` of the
infinite-volume free two-point function are arbitrarily small. Then the plus-boundary
magnetizations `adcsPlusMag β M = ⟨σ_0⟩⁺_{cube M}` are arbitrarily small.

Proof: by `adcsPlusMag_sq_le`, for all `n, k, d`,
`(⟨σ_0⟩⁺_{cube 2M})² ≤ twoPoint β d + tanh(β/2)^{-‖d‖₁} (√(2 ε_n) + c_n⁻¹ |∂ cube M| / (2k+1)³)`
with `M = (2n+1) k + n + ‖d‖_∞` and `|∂ cube M| = O(k²)`. Choose `d` with `twoPoint β d` small
(some value of the two-point function is at most a small pair average), then `n` with
`ε_n` small, then `k` large. -/
theorem adcs_plusMag_le_of_pairAvg (β : ℝ) (hβ : 0 < β)
    (hIR : ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, adcsPairAvg β n ≤ δ) :
    ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, adcsPlusMag β M ≤ δ := by
  intro δ hδ
  -- the displacement `d`
  obtain ⟨n₀, hn₀⟩ := hIR (δ ^ 2 / 3) (by positivity)
  obtain ⟨d, hd⟩ := adcs_exists_twoPoint_le β n₀
  have hd' : twoPoint β d ≤ δ ^ 2 / 3 := hd.trans hn₀
  -- the cost of the path flip
  set T := (Real.tanh (β / 2))⁻¹ ^ adcsL1 d with hT
  have hTpos : 0 < T := pow_pos (inv_pos.2 (adcs_tanh_pos (by linarith))) _
  -- the side of the cores
  obtain ⟨n, hn⟩ := hIR ((δ ^ 2 / (3 * T)) ^ 2 / 2) (by positivity)
  have hsqrt : √(2 * adcsPairAvg β n) ≤ δ ^ 2 / (3 * T) := by
    rw [Real.sqrt_le_left (by positivity)]
    linarith
  -- the number of cores
  have hc := adcsTol_pos hβ n
  set A : ℝ := 2 * n + 1 + 2 * adcsSup d with hA
  obtain ⟨k, hk⟩ := exists_nat_gt (18 * T * (adcsTol β n)⁻¹ * A ^ 2 / δ ^ 2)
  refine ⟨2 * adcsBoxSize n k d, ?_⟩
  have hbd : (adcsTol β n)⁻¹ * #(adcsBdry (cube (adcsBoxSize n k d))) / #(cube k) ≤
      δ ^ 2 / (3 * T) := by
    have hY : (#(adcsBdry (cube (adcsBoxSize n k d))) : ℝ) ≤ 6 * ((2 * k + 1) * A) ^ 2 := by
      have h := adcs_card_adcsBdry_boxSize_le n k d
      have h' : ((#(adcsBdry (cube (adcsBoxSize n k d))) : ℕ) : ℝ) ≤
          ((6 * ((2 * k + 1) * (2 * n + 1 + 2 * adcsSup d)) ^ 2 : ℕ) : ℝ) := Nat.cast_le.2 h
      rw [hA]
      push_cast at h'
      exact h'
    have hK : (#(cube k) : ℝ) = (2 * k + 1) ^ 3 := by
      rw [bubble_card_cube]
      push_cast
      ring
    have hk1 : (0 : ℝ) < 2 * k + 1 := by positivity
    have hcinv : 0 < (adcsTol β n)⁻¹ := inv_pos.2 hc
    rw [hK, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 18 * T * (adcsTol β n)⁻¹ * A ^ 2 < k * δ ^ 2 := by
      rwa [div_lt_iff₀ (by positivity)] at hk
    have h2 : (adcsTol β n)⁻¹ * #(adcsBdry (cube (adcsBoxSize n k d))) * (3 * T) ≤
        (adcsTol β n)⁻¹ * (6 * ((2 * k + 1) * A) ^ 2) * (3 * T) := by
      gcongr
    refine h2.trans ?_
    have h3 : (adcsTol β n)⁻¹ * (6 * ((2 * k + 1) * A) ^ 2) * (3 * T) =
        (2 * k + 1) ^ 2 * (18 * T * (adcsTol β n)⁻¹ * A ^ 2) := by ring
    have h4 : δ ^ 2 * (2 * k + 1) ^ 3 = (2 * k + 1) ^ 2 * ((2 * k + 1) * δ ^ 2) := by ring
    rw [h3, h4]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [sq_nonneg δ, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg δ)]
  have hsq : adcsPlusMag β (2 * adcsBoxSize n k d) ^ 2 ≤ δ ^ 2 := by
    refine (adcsPlusMag_sq_le hβ n k d).trans ?_
    have h1 : T * (√(2 * adcsPairAvg β n) +
        (adcsTol β n)⁻¹ * #(adcsBdry (cube (adcsBoxSize n k d))) / #(cube k)) ≤
        T * (δ ^ 2 / (3 * T) + δ ^ 2 / (3 * T)) :=
      mul_le_mul_of_nonneg_left (add_le_add hsqrt hbd) hTpos.le
    have h2 : T * (δ ^ 2 / (3 * T) + δ ^ 2 / (3 * T)) = 2 * δ ^ 2 / 3 := by
      field_simp
      ring
    rw [← hT]
    linarith
  exact (pow_le_pow_iff_left₀ (adcsPlusMag_nonneg hβ.le _) hδ.le two_ne_zero).1 hsq

end Ising3D
