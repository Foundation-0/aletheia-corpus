import Ising.Shared.MagneticField.Isotropic.Definitions
import Ising.Shared.LowTemperature.Expansion.Geom
import Ising.Shared.Foundations.BondsDensity

/-!
# The isotropic model in a field: isoperimetry (locked statements)

For a finite `S ⊆ ℤ³` let `a_i = |∂_i S| / 2`. Every line in direction `i` that meets `S`
carries at least two boundary bonds, so `a_i` is at least the size of the projection of `S`
along direction `i`. The discrete Loomis–Whitney inequality `|S|² ≤ |π_0 S| |π_1 S| |π_2 S|`
and the inequality of arithmetic and geometric means give `27 |S|² ≤ (|∂S|/2)³`. For the cube
`[0, k)³` both sides equal `27 k⁶`.

The half-boundary counts are the exit counts `a_i = |X_{e_i}(S)|` of `LowTGeomCore`.
-/

namespace Ising3D

/-- `|∂S|/2 = |X_{e_0}(S)| + |X_{e_1}(S)| + |X_{e_2}(S)|`, a sum of exit counts. -/
theorem isoFldG_half_eq_exits (S : Finset Site) :
    isoFld_half S = (lowTG_exits (unitVec 0) S).card + (lowTG_exits (unitVec 1) S).card +
      (lowTG_exits (unitVec 2) S).card := by
  unfold isoFld_half
  rw [lowTG_bdry_card, lowTG_bdry_card, lowTG_bdry_card]
  omega

/-- Projection bound: every line in direction `i` meeting `S` contains an exit of `S` (its top
site). So if `f` is constant along direction `i`, then `|f(S)| ≤ |X_{e_i}(S)|`. -/
theorem isoFldG_card_image_le_exits {β : Type*} [DecidableEq β] (i : Fin 3) (f : Site → β)
    (hf : ∀ v, f (v + unitVec i) = f v) (S : Finset Site) :
    (S.image f).card ≤ (lowTG_exits (unitVec i) S).card := by
  calc (S.image f).card ≤ ((lowTG_exits (unitVec i) S).image f).card := by
        apply Finset.card_le_card
        intro y hy
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
        have hne : (S.filter fun q ↦ f q = f p).Nonempty := ⟨p, Finset.mem_filter.2 ⟨hp, rfl⟩⟩
        obtain ⟨q, hq, hmax⟩ := (S.filter fun q ↦ f q = f p).exists_max_image (fun w ↦ w i) hne
        rw [Finset.mem_filter] at hq
        refine Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨hq.1, fun h ↦ ?_⟩, hq.2⟩
        have := hmax _ (Finset.mem_filter.2 ⟨h, by rw [hf, hq.2]⟩)
        simp [unitVec] at this
    _ ≤ _ := Finset.card_image_le

/-- **Discrete Loomis–Whitney inequality** in `ℤ³`: `|S|² ≤ |π_0 S| |π_1 S| |π_2 S|`, where
`π_i` forgets the `i`-th coordinate. Proof: slice by the coordinate `0`; the slice `S_j` has at
most `|π_0 S|` sites and at most `b_j c_j` sites, where `b_j, c_j` count the points of `π_2 S`,
`π_1 S` over `j`; conclude by the Cauchy–Schwarz inequality. -/
theorem isoFldG_loomis_whitney (S : Finset Site) :
    S.card ^ 2 ≤ (S.image fun v ↦ (v 1, v 2)).card * (S.image fun v ↦ (v 0, v 2)).card *
      (S.image fun v ↦ (v 0, v 1)).card := by
  set P0 := S.image fun v ↦ (v 1, v 2)
  set P1 := S.image fun v ↦ (v 0, v 2)
  set P2 := S.image fun v ↦ (v 0, v 1)
  set X := S.image fun v ↦ v 0
  have hS : S.card = ∑ j ∈ X, (S.filter fun v ↦ v 0 = j).card :=
    Finset.card_eq_sum_card_fiberwise fun v hv ↦ Finset.mem_image_of_mem _ hv
  have h1 : P1.card = ∑ j ∈ X, (P1.filter fun q ↦ q.1 = j).card := by
    refine Finset.card_eq_sum_card_fiberwise fun q hq ↦ ?_
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hq
    exact Finset.mem_image_of_mem _ hv
  have h2 : P2.card = ∑ j ∈ X, (P2.filter fun q ↦ q.1 = j).card := by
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
  calc S.card ^ 2 ≤ (∑ j ∈ X, P0.card * (P2.filter fun q ↦ q.1 = j).card) *
        ∑ j ∈ X, (P1.filter fun q ↦ q.1 = j).card := by
        rw [hS]
        refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul X (fun _ _ ↦ Nat.zero_le _)
          (fun _ _ ↦ Nat.zero_le _) fun j _ ↦ ?_
        rw [sq, mul_assoc]
        exact Nat.mul_le_mul (hn0 j) (hn12 j)
    _ = P0.card * P1.card * P2.card := by
        rw [← Finset.mul_sum, ← h1, ← h2]
        ring

/-- The inequality of arithmetic and geometric means for three naturals:
`27 a b c ≤ (a + b + c)³`. -/
theorem isoFldG_amgm (a b c : ℕ) : 27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  have ha : (0 : ℤ) ≤ a := Int.natCast_nonneg a
  have hb : (0 : ℤ) ≤ b := Int.natCast_nonneg b
  have hc : (0 : ℤ) ≤ c := Int.natCast_nonneg c
  have key : 27 * ((a : ℤ) * b * c) ≤ ((a : ℤ) + b + c) ^ 3 := by
    nlinarith [mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg ((a : ℤ) - b)),
      mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg ((b : ℤ) - c)),
      mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg ((a : ℤ) - c)),
      mul_nonneg ha (sq_nonneg ((b : ℤ) - c)), mul_nonneg hb (sq_nonneg ((a : ℤ) - c)),
      mul_nonneg hc (sq_nonneg ((a : ℤ) - b))]
  exact_mod_cast key

/-- `|∂S|/2 = A(S) + B(S)`: the directional boundary counts are even. -/
theorem isoFld_half_eq (S : Finset Site) : isoFld_half S = lowT_A S + lowT_B S := by
  rw [isoFldG_half_eq_exits, lowTG_A_eq, lowTG_B_eq, add_assoc]

/-- **Isoperimetric inequality.** `27 |S|² ≤ (|∂S|/2)³` for every finite `S ⊆ ℤ³`. -/
theorem isoFld_card_sq_le (S : Finset Site) : 27 * S.card ^ 2 ≤ isoFld_half S ^ 3 := by
  have h0 := isoFldG_card_image_le_exits 0 (fun v ↦ (v 1, v 2)) (fun v ↦ by simp [unitVec]) S
  have h1 := isoFldG_card_image_le_exits 1 (fun v ↦ (v 0, v 2)) (fun v ↦ by simp [unitVec]) S
  have h2 := isoFldG_card_image_le_exits 2 (fun v ↦ (v 0, v 1)) (fun v ↦ by simp [unitVec]) S
  rw [isoFldG_half_eq_exits]
  calc 27 * S.card ^ 2 ≤ 27 * ((S.image fun v ↦ (v 1, v 2)).card *
        (S.image fun v ↦ (v 0, v 2)).card * (S.image fun v ↦ (v 0, v 1)).card) :=
        Nat.mul_le_mul_left _ (isoFldG_loomis_whitney S)
    _ ≤ 27 * ((lowTG_exits (unitVec 0) S).card * (lowTG_exits (unitVec 1) S).card *
        (lowTG_exits (unitVec 2) S).card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2)
    _ ≤ _ := isoFldG_amgm _ _ _

/-- Membership in the cube: `v ∈ [0, k)³` iff `0 ≤ v_d < k` for every direction `d`. -/
theorem isoFldG_mem_cube {k : ℕ} {v : Site} : v ∈ lowT_cube k ↔ ∀ d, 0 ≤ v d ∧ v d < k := by
  simp [lowT_cube, box, Fintype.mem_piFinset, Finset.mem_Ico]

/-- The exits of the cube `[0, k)³` in direction `i` are its sites with `v_i = k - 1`. -/
theorem isoFldG_mem_exits_cube {k : ℕ} (i : Fin 3) {v : Site} :
    v ∈ lowTG_exits (unitVec i) (lowT_cube k) ↔ v ∈ lowT_cube k ∧ v i = k - 1 := by
  simp only [lowTG_exits, Finset.mem_filter, isoFldG_mem_cube]
  constructor
  · rintro ⟨hv, hout⟩
    refine ⟨hv, ?_⟩
    by_contra hne
    apply hout
    intro d
    by_cases hd : d = i
    · subst hd
      have := hv d
      simp only [unitVec, Pi.add_apply, Pi.single_eq_same]
      omega
    · simp only [unitVec, Pi.add_apply, Pi.single_apply, hd, ↓reduceIte, add_zero]
      exact hv d
  · rintro ⟨hv, hvi⟩
    refine ⟨hv, fun h ↦ ?_⟩
    have := (h i).2
    simp only [unitVec, Pi.add_apply, Pi.single_eq_same] at this
    omega

/-- The cube `[0, k)³` has `k²` exits in each direction. -/
theorem isoFldG_card_exits_cube (k : ℕ) (i : Fin 3) :
    (lowTG_exits (unitVec i) (lowT_cube k)).card = k ^ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hc : (lowT_cube 0).card = 0 := by rw [lowT_cube, card_box]
    have h : (lowTG_exits (unitVec i) (lowT_cube 0)).card ≤ (lowT_cube 0).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [hc] at h
    rw [zero_pow two_ne_zero]
    omega
  have hbox : (box (Function.update (fun _ ↦ k) i 1)).card = k ^ 2 := by
    rw [card_box_eq_prod]
    fin_cases i <;> simp [Fin.prod_univ_three, Function.update_apply] <;> ring
  rw [← hbox]
  refine Finset.card_nbij' (fun v ↦ Function.update v i 0)
    (fun w ↦ Function.update w i ((k : ℤ) - 1)) (fun v hv ↦ ?_) (fun w hw ↦ ?_)
    (fun v hv ↦ ?_) (fun w hw ↦ ?_)
  · rw [Finset.mem_coe, isoFldG_mem_exits_cube, isoFldG_mem_cube] at hv
    simp only [Finset.mem_coe, box, Fintype.mem_piFinset, Finset.mem_Ico]
    intro d
    by_cases hd : d = i
    · subst hd
      simp
    · simp only [Function.update_apply, hd, ↓reduceIte]
      exact hv.1 d
  · simp only [Finset.mem_coe, box, Fintype.mem_piFinset, Finset.mem_Ico] at hw
    rw [Finset.mem_coe, isoFldG_mem_exits_cube, isoFldG_mem_cube]
    refine ⟨fun d ↦ ?_, by simp⟩
    by_cases hd : d = i
    · subst hd
      simp only [Function.update_self]
      omega
    · have := hw d
      simp only [Function.update_apply, hd, ↓reduceIte] at this ⊢
      exact this
  · rw [Finset.mem_coe, isoFldG_mem_exits_cube] at hv
    simp only [Function.update_idem]
    rw [← hv.2]
    exact Function.update_eq_self i v
  · simp only [Finset.mem_coe, box, Fintype.mem_piFinset, Finset.mem_Ico] at hw
    have h0 : w i = 0 := by
      have := hw i
      simp only [Function.update_self] at this
      omega
    simp only [Function.update_idem]
    rw [← h0]
    exact Function.update_eq_self i w

/-- The cube `[0, k)³` has `k³` sites. -/
theorem isoFld_cube_card (k : ℕ) : (lowT_cube k).card = k ^ 3 := by
  rw [lowT_cube, card_box]
  ring

/-- The cube `[0, k)³` has `6k²` boundary bonds. -/
theorem isoFld_cube_half (k : ℕ) : isoFld_half (lowT_cube k) = 3 * k ^ 2 := by
  rw [isoFldG_half_eq_exits, isoFldG_card_exits_cube, isoFldG_card_exits_cube,
    isoFldG_card_exits_cube]
  ring

end Ising3D
