import Ising.PaperII.MagneticField.Activity.GeomDefs

/-!
# Stage ExAO, geometry: the equality case of the discrete projection inequality

The discrete projection (Loomis-Whitney) inequality `|S|² ≤ P_1 P_2 P_3` of the library
(`isoFldG_loomis_whitney`) is proved by slicing `S ⊆ ℤ³` along the coordinate `0`: the slice
`S_j = {v ∈ S : v_0 = j}` has at most `P_0` points and at most `b_j c_j` points, where `b_j`,
`c_j` count the points of the two other projections over `j`, and the Cauchy-Schwarz inequality
is applied to the sum over `j`.

Here the equality case is analysed (paper, tex 4120: "the three indicators describe a Cartesian
product, and equality in the first counting bound implies `S` is that product").

* `exAO_sum_sq_eq`: if `n_j ≤ P`, `n_j ≤ b_j c_j` and `(∑ n_j)² ≥ P (∑ b_j)(∑ c_j)`, then
  `n_j² = P b_j c_j` for every `j` (termwise equality in the symmetrised double sum).
* `exAO_slice_card`, `exAO_slice_full`: in the equality case every occupied slice is the full
  projection: `(j, y, z) ∈ S` whenever `j` is an occupied coordinate `0` and `(y, z)` lies in
  the projection along the direction `0`.
* `exAO_product_of_eq`: in the equality case `S` is the Cartesian product of its three
  coordinate sets.
-/

set_option autoImplicit false

namespace Ising3D

/-- `4xy ≤ (x + y)²` for natural numbers. -/
theorem exAO_four_mul_le (x y : ℕ) : 4 * (x * y) ≤ (x + y) ^ 2 := by
  have h : (4 : ℤ) * (x * y) ≤ ((x : ℤ) + y) ^ 2 := by nlinarith [sq_nonneg ((x : ℤ) - y)]
  exact_mod_cast h

/-- Equality in the Cauchy-Schwarz step of the projection inequality is termwise: if
`n_j ≤ P` and `n_j ≤ b_j c_j` for all `j ∈ X`, and `P (∑ b_j)(∑ c_j) ≤ (∑ n_j)²`, then
`n_j² = P b_j c_j` for all `j ∈ X`. Proof: `2 n_j n_k ≤ P (b_j c_k + b_k c_j)` for all `j, k`,
and the two double sums are `2 (∑ n_j)²` and `2 P (∑ b_j)(∑ c_j)`. -/
theorem exAO_sum_sq_eq {ι : Type*} (X : Finset ι) (n b c : ι → ℕ) (P : ℕ)
    (h1 : ∀ j ∈ X, n j ≤ P) (h2 : ∀ j ∈ X, n j ≤ b j * c j)
    (h : P * (∑ j ∈ X, b j) * (∑ j ∈ X, c j) ≤ (∑ j ∈ X, n j) ^ 2) :
    ∀ j ∈ X, n j ^ 2 = P * (b j * c j) := by
  have hsq : ∀ j ∈ X, n j ^ 2 ≤ P * (b j * c j) := fun j hj ↦ by
    rw [sq]
    exact Nat.mul_le_mul (h1 j hj) (h2 j hj)
  have key : ∀ j ∈ X, ∀ k ∈ X, 2 * (n j * n k) ≤ P * (b j * c k + b k * c j) := by
    intro j hj k hk
    have h3 : (2 * (n j * n k)) ^ 2 ≤ (P * (b j * c k + b k * c j)) ^ 2 := by
      calc (2 * (n j * n k)) ^ 2 = 4 * (n j ^ 2 * n k ^ 2) := by ring
        _ ≤ 4 * ((P * (b j * c j)) * (P * (b k * c k))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul (hsq j hj) (hsq k hk))
        _ = P ^ 2 * (4 * ((b j * c k) * (b k * c j))) := by ring
        _ ≤ P ^ 2 * (b j * c k + b k * c j) ^ 2 :=
            Nat.mul_le_mul_left _ (exAO_four_mul_le _ _)
        _ = (P * (b j * c k + b k * c j)) ^ 2 := by ring
    exact (Nat.pow_le_pow_iff_left two_ne_zero).1 h3
  have hL : 2 * (∑ j ∈ X, n j) ^ 2 = ∑ j ∈ X, ∑ k ∈ X, 2 * (n j * n k) := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
  have hR : 2 * (P * (∑ j ∈ X, b j) * (∑ j ∈ X, c j)) =
      ∑ j ∈ X, ∑ k ∈ X, P * (b j * c k + b k * c j) := by
    have e1 : (∑ j ∈ X, b j) * (∑ k ∈ X, c k) = ∑ j ∈ X, ∑ k ∈ X, b j * c k :=
      Finset.sum_mul_sum _ _ _ _
    have e2 : (∑ j ∈ X, b j) * (∑ k ∈ X, c k) = ∑ j ∈ X, ∑ k ∈ X, b k * c j := by
      rw [e1, Finset.sum_comm]
    have e3 : ∑ j ∈ X, ∑ k ∈ X, P * (b j * c k + b k * c j) =
        P * (∑ j ∈ X, ∑ k ∈ X, b j * c k) + P * (∑ j ∈ X, ∑ k ∈ X, b k * c j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, mul_add]
    rw [e3, ← e1, ← e2]
    ring
  have hle : ∀ j ∈ X, ∑ k ∈ X, 2 * (n j * n k) ≤ ∑ k ∈ X, P * (b j * c k + b k * c j) :=
    fun j hj ↦ Finset.sum_le_sum fun k hk ↦ key j hj k hk
  have heq : ∑ j ∈ X, ∑ k ∈ X, 2 * (n j * n k) =
      ∑ j ∈ X, ∑ k ∈ X, P * (b j * c k + b k * c j) :=
    le_antisymm (Finset.sum_le_sum hle) (by rw [← hL, ← hR]; omega)
  intro j hj
  have h4 := (Finset.sum_eq_sum_iff_of_le hle).1 heq j hj
  have h5 := (Finset.sum_eq_sum_iff_of_le fun k hk ↦ key j hj k hk).1 h4 j hj
  rw [sq]
  linarith

/-- **Full slices.** If `P_0 P_1 P_2 ≤ |S|²` (equality in the projection inequality), every
occupied slice `{v ∈ S : v_0 = j}` has exactly `P_0` points. -/
theorem exAO_slice_card (S : Finset Site)
    (h : (S.image fun v ↦ (v 1, v 2)).card * (S.image fun v ↦ (v 0, v 2)).card *
      (S.image fun v ↦ (v 0, v 1)).card ≤ S.card ^ 2) (j : ℤ) (hj : j ∈ S.image fun v ↦ v 0) :
    (S.filter fun v ↦ v 0 = j).card = (S.image fun v ↦ (v 1, v 2)).card := by
  set P0 := S.image fun v ↦ (v 1, v 2)
  set P1 := S.image fun v ↦ (v 0, v 2)
  set P2 := S.image fun v ↦ (v 0, v 1)
  set X := S.image fun v ↦ v 0
  have hS : S.card = ∑ j ∈ X, (S.filter fun v ↦ v 0 = j).card :=
    Finset.card_eq_sum_card_fiberwise fun v hv ↦ Finset.mem_image_of_mem _ hv
  have hc1 : P1.card = ∑ j ∈ X, (P1.filter fun q ↦ q.1 = j).card := by
    refine Finset.card_eq_sum_card_fiberwise fun q hq ↦ ?_
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hq
    exact Finset.mem_image_of_mem _ hv
  have hc2 : P2.card = ∑ j ∈ X, (P2.filter fun q ↦ q.1 = j).card := by
    refine Finset.card_eq_sum_card_fiberwise fun q hq ↦ ?_
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hq
    exact Finset.mem_image_of_mem _ hv
  have hn0 : ∀ j, (S.filter fun v ↦ v 0 = j).card ≤ P0.card := by
    intro j
    refine Finset.card_le_card_of_injOn (fun v ↦ (v 1, v 2)) (fun v hv ↦ ?_)
      (fun v hv w hw h ↦ ?_)
    · exact Finset.mem_image_of_mem _ (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).1
    · have hv' := (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2
      have hw' := (Finset.mem_filter.1 (Finset.mem_coe.1 hw)).2
      simp only [Prod.mk.injEq] at h
      rw [lowTG_site_eta v, lowTG_site_eta w, hv', hw', h.1, h.2]
  have hn12 : ∀ j, (S.filter fun v ↦ v 0 = j).card ≤
      (P2.filter fun q ↦ q.1 = j).card * (P1.filter fun q ↦ q.1 = j).card := by
    intro j
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun v ↦ ((v 0, v 1), (v 0, v 2))) (fun v hv ↦ ?_)
      (fun v _ w _ h ↦ ?_)
    · obtain ⟨hvS, rfl⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hv)
      exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hvS, rfl⟩,
        Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hvS, rfl⟩⟩
    · simp only [Prod.mk.injEq] at h
      rw [lowTG_site_eta v, lowTG_site_eta w, h.1.1, h.1.2, h.2.2]
  have hnum := exAO_sum_sq_eq X (fun j ↦ (S.filter fun v ↦ v 0 = j).card)
    (fun j ↦ (P2.filter fun q ↦ q.1 = j).card) (fun j ↦ (P1.filter fun q ↦ q.1 = j).card)
    P0.card (fun j _ ↦ hn0 j) (fun j _ ↦ hn12 j) (by
      rw [← hc2, ← hc1, ← hS]
      calc P0.card * P2.card * P1.card = P0.card * P1.card * P2.card := by ring
        _ ≤ S.card ^ 2 := h) j hj
  have hpos : 0 < (S.filter fun v ↦ v 0 = j).card := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hj
    exact Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨hv, rfl⟩⟩
  have hge : P0.card * (S.filter fun v ↦ v 0 = j).card ≤
      (S.filter fun v ↦ v 0 = j).card * (S.filter fun v ↦ v 0 = j).card := by
    rw [← sq, hnum]
    exact Nat.mul_le_mul_left _ (hn12 j)
  exact le_antisymm (hn0 j) (Nat.le_of_mul_le_mul_right hge hpos)

/-- **Full slices, pointwise.** If `P_0 P_1 P_2 ≤ |S|²`, then `(j, y, z) ∈ S` whenever `j` is
the coordinate `0` of a point of `S` and `(y, z)` is the pair of the other coordinates of a
point of `S`. -/
theorem exAO_slice_full (S : Finset Site)
    (h : (S.image fun v ↦ (v 1, v 2)).card * (S.image fun v ↦ (v 0, v 2)).card *
      (S.image fun v ↦ (v 0, v 1)).card ≤ S.card ^ 2) {j : ℤ} (hj : j ∈ S.image fun v ↦ v 0)
    {q : ℤ × ℤ} (hq : q ∈ S.image fun v ↦ (v 1, v 2)) : ![j, q.1, q.2] ∈ S := by
  have hcard := exAO_slice_card S h j hj
  have himg : ((S.filter fun v ↦ v 0 = j).image fun v ↦ (v 1, v 2)) =
      S.image fun v ↦ (v 1, v 2) := by
    refine Finset.eq_of_subset_of_card_le
      (Finset.image_subset_image (Finset.filter_subset _ _)) ?_
    rw [Finset.card_image_of_injOn (s := S.filter fun v ↦ v 0 = j), hcard]
    intro v hv w hw hvw
    have hv' := (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2
    have hw' := (Finset.mem_filter.1 (Finset.mem_coe.1 hw)).2
    simp only [Prod.mk.injEq] at hvw
    rw [lowTG_site_eta v, lowTG_site_eta w, hv', hw', hvw.1, hvw.2]
  rw [← himg] at hq
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hq
  obtain ⟨hvS, rfl⟩ := Finset.mem_filter.1 hv
  rwa [← lowTG_site_eta v]

/-- **Equality in the projection inequality forces a Cartesian product** (paper, tex 4120). If
`P_0 P_1 P_2 ≤ |S|²`, then `S` is the product of its three coordinate sets: `v ∈ S` iff every
coordinate `v_d` is the coordinate `d` of some point of `S`. -/
theorem exAO_product_of_eq (S : Finset Site)
    (h : (S.image fun v ↦ (v 1, v 2)).card * (S.image fun v ↦ (v 0, v 2)).card *
      (S.image fun v ↦ (v 0, v 1)).card ≤ S.card ^ 2) (v : Site) :
    v ∈ S ↔ ∀ d : Fin 3, v d ∈ S.image fun w ↦ w d := by
  refine ⟨fun hv d ↦ Finset.mem_image_of_mem _ hv, fun hv ↦ ?_⟩
  have hne : S.Nonempty := by
    obtain ⟨w, hw, -⟩ := Finset.mem_image.1 (hv 0)
    exact ⟨w, hw⟩
  set T := S.image fun v ↦ (v 1, v 2) with hT
  set X := S.image fun v ↦ v 0 with hX
  set Y := S.image fun v ↦ v 1 with hY
  set Z := S.image fun v ↦ v 2 with hZ
  have hT1 : T.image Prod.fst = Y := by
    rw [hT, Finset.image_image]
    rfl
  have hT2 : T.image Prod.snd = Z := by
    rw [hT, Finset.image_image]
    rfl
  have hScard : S.card = X.card * T.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun v : Site ↦ v 0) (t := X)
      fun v hv ↦ Finset.mem_image_of_mem _ hv,
      Finset.sum_congr rfl fun j hj ↦ exAO_slice_card S h j hj, Finset.sum_const, smul_eq_mul]
  have hP1 : X.card * Z.card ≤ (S.image fun v ↦ (v 0, v 2)).card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card fun p hp ↦ ?_
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
    rw [← hT2] at hp2
    obtain ⟨q, hq, hq2⟩ := Finset.mem_image.1 hp2
    refine Finset.mem_image.2 ⟨_, exAO_slice_full S h hp1 hq, ?_⟩
    exact Prod.ext rfl hq2
  have hP2 : X.card * Y.card ≤ (S.image fun v ↦ (v 0, v 1)).card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card fun p hp ↦ ?_
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
    rw [← hT1] at hp2
    obtain ⟨q, hq, hq2⟩ := Finset.mem_image.1 hp2
    refine Finset.mem_image.2 ⟨_, exAO_slice_full S h hp1 hq, ?_⟩
    exact Prod.ext rfl hq2
  have hXpos : 0 < X.card := Finset.card_pos.2 (hne.image _)
  have hTpos : 0 < T.card := Finset.card_pos.2 (hne.image _)
  have hYZ : Y.card * Z.card ≤ T.card := by
    have h6 : X.card * X.card * T.card * (Y.card * Z.card) ≤ X.card * X.card * T.card * T.card :=
      calc X.card * X.card * T.card * (Y.card * Z.card)
          = T.card * (X.card * Z.card) * (X.card * Y.card) := by ring
        _ ≤ T.card * (S.image fun v ↦ (v 0, v 2)).card * (S.image fun v ↦ (v 0, v 1)).card :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hP1) hP2
        _ ≤ S.card ^ 2 := h
        _ = X.card * X.card * T.card * T.card := by rw [hScard]; ring
    exact Nat.le_of_mul_le_mul_left h6 (Nat.mul_pos (Nat.mul_pos hXpos hXpos) hTpos)
  have hTprod : T = Y ×ˢ Z := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_product]; exact hYZ)
    rw [← hT1, ← hT2]
    exact lowTG_subset_proj T
  have hmem := exAO_slice_full S h (hv 0) (q := (v 1, v 2))
    (by rw [← hT, hTprod]; exact Finset.mem_product.2 ⟨hv 1, hv 2⟩)
  rwa [← lowTG_site_eta v] at hmem

end Ising3D
