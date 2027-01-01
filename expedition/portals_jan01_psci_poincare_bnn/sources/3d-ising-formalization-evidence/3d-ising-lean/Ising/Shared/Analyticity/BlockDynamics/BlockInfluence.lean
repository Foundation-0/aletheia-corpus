import Ising.Shared.Analyticity.BlockDynamics.BlockDefs
import Ising.Shared.Analyticity.BlockDynamics.BlockConst

/-!
# Stage B of the Ott route: boundary influence on a block and the counting bound

For the block conditional measure `μ^σ_Q = ottBlock_gibbs β Λ Q σ` (coupling `β ≥ 0`):

* `ottBlock_gibbs_spin_mono` (**B1′**, lower bound, FKG): `⟨σ_x⟩` is monotone in the boundary
  condition.
* `ottBlock_gibbs_spin_sub_le` (**B1′**, upper bound, Ding–Song–Sun): raising the boundary
  condition on a set `A ⊆ ∂Q` raises `⟨σ_x⟩` by at most `2 Σ_{y ∈ A} ⟨σ_0 σ_{y - x}⟩_β`.
* `ottBlock_sum_bdry_twoPoint_le` (**B2**, counting): summing the two-point function over the
  boundaries of the blocks containing `x` gives at most `6 (2 l + 1)² χ`.

With `θ = 6 χ / (2 l + 1) ≤ 1/8` (`ottConst_blockOK`, satisfied by `ottConst_l β`, see
`ottConst_blockOK_l` in `OttBlockChoice`) these give the contraction of stage D.
-/

namespace Ising3D

/-- The boundary field is monotone in the boundary condition: fewer minus spins outside give a
larger field. -/
theorem ottBlock_field_mono {β : ℝ} (hβ : 0 ≤ β) (Λ Q : Finset Site) {σ σ' : Finset Site}
    (hσ : σ' ⊆ σ) (x : Site) : ottBlock_field β Λ Q σ x ≤ ottBlock_field β Λ Q σ' x :=
  Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right (siteField_spin_anti hσ y)
    (siteField_link_nonneg (siteField_latticeCoupling_nonneg hβ) y x)

/-- **B1′, lower bound (FKG).** The block magnetisation is monotone in the boundary condition:
if `σ' ⊆ σ` (the configuration `σ'` has fewer minus spins) then `μ^σ_Q(σ_x) ≤ μ^{σ'}_Q(σ_x)`. -/
theorem ottBlock_gibbs_spin_mono {β : ℝ} (hβ : 0 ≤ β) (Λ Q : Finset Site) {σ σ' : Finset Site}
    (hσ : σ' ⊆ σ) (x : Site) :
    ottBlock_gibbs β Λ Q σ (fun S ↦ spin S x) ≤ ottBlock_gibbs β Λ Q σ' fun S ↦ spin S x :=
  siteField_mag_le_of_field_le Q _ (siteField_latticeCoupling_nonneg hβ)
    (fun y _ ↦ ottBlock_field_mono hβ Λ Q hσ y) x

/-- A site of `Λ \ Q` outside the exterior boundary `∂Q` exerts no field on the sites of `Q`. -/
theorem ottBlock_link_eq_zero_of_not_mem_bdry (β : ℝ) {Λ Q : Finset Site} {y z : Site}
    (hy : y ∈ Λ \ Q) (hyb : y ∉ ottBlock_bdry Λ Q) (hz : z ∈ Q) :
    siteField_link (siteField_latticeCoupling β) y z = 0 := by
  rw [siteField_link_latticeCoupling]
  have h : ¬((∃ d : Fin 3, z = y + unitVec d) ∨ ∃ d : Fin 3, y = z + unitVec d) := fun h ↦
    hyb (ottBlock_mem_bdry.2 ⟨Finset.mem_sdiff.1 hy, z, hz, h.symm⟩)
  simp only [h, ↓reduceIte]

/-- On `Q`, lowering the boundary condition from `σ'` to `σ ⊇ σ'` subtracts twice the field of
the boundary sites where they differ. -/
theorem ottBlock_field_eq_sub_link {β : ℝ} {Λ Q : Finset Site} {σ σ' : Finset Site}
    (hσ : σ' ⊆ σ) {z : Site} (hz : z ∈ Q) :
    ottBlock_field β Λ Q σ z = ottBlock_field β Λ Q σ' z - 2 *
      ∑ y ∈ (ottBlock_bdry Λ Q).filter (fun y ↦ y ∈ σ ∧ y ∉ σ'),
        siteField_link (siteField_latticeCoupling β) y z := by
  set A := (ottBlock_bdry Λ Q).filter (fun y ↦ y ∈ σ ∧ y ∉ σ')
  have hAsub : A ⊆ Λ \ Q := fun y hy ↦ by
    have h := ottBlock_mem_bdry.1 (Finset.mem_filter.1 hy).1
    exact Finset.mem_sdiff.2 h.1
  have hpt : ∀ y ∈ Λ \ Q, (spin σ' y - spin σ y) *
      siteField_link (siteField_latticeCoupling β) y z =
      if y ∈ A then 2 * siteField_link (siteField_latticeCoupling β) y z else 0 := by
    intro y hy
    by_cases h' : y ∈ σ'
    · have h : y ∈ σ := hσ h'
      have hyA : y ∉ A := fun hyA ↦ (Finset.mem_filter.1 hyA).2.2 h'
      simp only [spin, h, h', hyA, ↓reduceIte, sub_self, zero_mul]
    · by_cases h : y ∈ σ
      · by_cases hb : y ∈ ottBlock_bdry Λ Q
        · have hyA : y ∈ A := Finset.mem_filter.2 ⟨hb, h, h'⟩
          simp only [spin, h, h', hyA, ↓reduceIte]
          ring
        · have hyA : y ∉ A := fun hyA ↦ hb (Finset.mem_filter.1 hyA).1
          simp only [ottBlock_link_eq_zero_of_not_mem_bdry β hy hb hz, hyA, ↓reduceIte,
            mul_zero]
      · have hyA : y ∉ A := fun hyA ↦ h (Finset.mem_filter.1 hyA).2.1
        simp only [spin, h, h', hyA, ↓reduceIte, sub_self, zero_mul]
  have hdiff : ottBlock_field β Λ Q σ' z - ottBlock_field β Λ Q σ z =
      2 * ∑ y ∈ A, siteField_link (siteField_latticeCoupling β) y z := by
    unfold ottBlock_field
    rw [← Finset.sum_sub_distrib]
    simp_rw [← sub_mul]
    rw [Finset.sum_congr rfl hpt, Finset.sum_ite_mem, Finset.inter_eq_right.2 hAsub,
      Finset.mul_sum]
  linarith

/-- **B1′, upper bound (Ding–Song–Sun).** If `σ' ⊆ σ`, then for `x ∈ Q`
`μ^{σ'}_Q(σ_x) - μ^σ_Q(σ_x) ≤ 2 Σ_y ⟨σ_0 σ_{y - x}⟩_β`, the sum running over the sites `y` of the
exterior boundary of `Q` where the two boundary conditions differ. -/
theorem ottBlock_gibbs_spin_sub_le {β : ℝ} (hβ : 0 ≤ β) (Λ Q : Finset Site)
    {σ σ' : Finset Site} (hσ : σ' ⊆ σ) {x : Site} (hx : x ∈ Q) :
    ottBlock_gibbs β Λ Q σ' (fun S ↦ spin S x) - ottBlock_gibbs β Λ Q σ (fun S ↦ spin S x) ≤
      2 * ∑ y ∈ (ottBlock_bdry Λ Q).filter (fun y ↦ y ∈ σ ∧ y ∉ σ'), twoPoint β (y - x) := by
  set A := (ottBlock_bdry Λ Q).filter (fun y ↦ y ∈ σ ∧ y ∉ σ')
  set L : Site → ℝ := ∑ y ∈ A, siteField_link (siteField_latticeCoupling β) y with hL
  obtain ⟨n, hn⟩ := exists_subset_cube (Q ∪ A)
  have hAQ : ∀ y ∈ A, y ∉ Q := fun y hy ↦
    (ottBlock_mem_bdry.1 (Finset.mem_filter.1 hy).1).1.2
  have key := dss_lattice_boundary_influence_sum hβ
    (fun z hz ↦ hn (Finset.mem_union_left _ hz)) A hAQ
    (fun z hz ↦ hn (Finset.mem_union_right _ hz)) (ottBlock_field β Λ Q σ' - L) hx
  have e2 : ∀ z ∈ Q, (ottBlock_field β Λ Q σ' - L - L) z = ottBlock_field β Λ Q σ z := by
    intro z hz
    rw [ottBlock_field_eq_sub_link hσ hz, Pi.sub_apply, Pi.sub_apply, hL, Finset.sum_apply]
    ring
  rw [sub_add_cancel, siteField_gibbs_congr Q _ e2] at key
  exact key

/-- If `y` lies in the exterior boundary of the block `Λ ∩ B_l(w)`, then `y - w` lies on one of
the six faces of the cube `B_{l+1}(0)`: one coordinate `d` equals `± (l + 1)` and the other
coordinates lie in `[-l, l]`. -/
theorem ottBlock_bdry_sub_mem_face {Λ : Finset Site} {w y : Site} {l : ℕ}
    (hy : y ∈ ottBlock_bdry Λ (Λ ∩ ottBlock_ball w l)) :
    ∃ d : Fin 3, ∃ t ∈ ({-((l : ℤ) + 1), (l : ℤ) + 1} : Finset ℤ),
      y - w ∈ Fintype.piFinset fun i ↦ if i = d then {t} else Finset.Icc (-(l : ℤ)) l := by
  obtain ⟨⟨hyΛ, hyQ⟩, z, hz, hzy⟩ := ottBlock_mem_bdry.1 hy
  have hyB : ¬∀ i, |y i - w i| ≤ l := fun h ↦
    hyQ (Finset.mem_inter.2 ⟨hyΛ, ottBlock_mem_ball.2 h⟩)
  have hzB := ottBlock_mem_ball.1 (Finset.mem_inter.1 hz).2
  push Not at hyB
  obtain ⟨j, hj⟩ := hyB
  have hu : ∀ d i : Fin 3, unitVec d i = if i = d then 1 else 0 := fun d i ↦ by
    simp [unitVec, Pi.single_apply]
  rcases hzy with ⟨d, rfl⟩ | ⟨d, rfl⟩
  · refine ⟨d, (l : ℤ) + 1, by simp, Fintype.mem_piFinset.2 fun i ↦ ?_⟩
    have hj' := hzB j
    have hi := hzB i
    simp only [Pi.add_apply, Pi.sub_apply, hu] at hj hi hj' ⊢
    rw [abs_le] at hi hj'
    rw [lt_abs] at hj
    by_cases hjd : j = d
    · subst hjd
      by_cases hid : i = j
      · subst hid
        simp only [↓reduceIte, Finset.mem_singleton] at hj ⊢
        omega
      · simp only [hid, ↓reduceIte, Finset.mem_Icc] at hi ⊢
        omega
    · simp only [hjd, ↓reduceIte] at hj
      omega
  · refine ⟨d, -((l : ℤ) + 1), by simp, Fintype.mem_piFinset.2 fun i ↦ ?_⟩
    have hj' := hzB j
    have hi := hzB i
    simp only [Pi.add_apply, Pi.sub_apply, hu] at hi hj' ⊢
    rw [abs_le] at hi hj'
    rw [lt_abs] at hj
    by_cases hjd : j = d
    · subst hjd
      by_cases hid : i = j
      · subst hid
        simp only [↓reduceIte, Finset.mem_singleton] at hj' ⊢
        omega
      · simp only [hid, ↓reduceIte, Finset.mem_Icc, add_zero] at hi ⊢
        omega
    · simp only [hjd, ↓reduceIte] at hj'
      omega

/-- **B2, counting.** For every site `x`, the two-point function summed over the exterior
boundaries of all the blocks `B_l(w) ∩ Λ` with `x ∈ B_l(w)` is at most `6 (2 l + 1)² χ`: for a
fixed boundary site `y`, the centre `w` has one coordinate pinned to `y_d ± (l + 1)`. -/
theorem ottBlock_sum_bdry_twoPoint_le {β : ℝ} (hβ : 0 ≤ β) (hsum : Summable (twoPoint β))
    (Λ : Finset Site) (l : ℕ) (x : Site) :
    ∑ w ∈ ottBlock_ball x l, ∑ y ∈ ottBlock_bdry Λ (Λ ∩ ottBlock_ball w l), twoPoint β (y - x) ≤
      6 * (2 * (l : ℝ) + 1) ^ 2 * ottConst_chi β := by
  set O : Finset Site := Finset.univ.biUnion fun d : Fin 3 ↦
    ({-((l : ℤ) + 1), (l : ℤ) + 1} : Finset ℤ).biUnion fun t ↦
      Fintype.piFinset fun i ↦ if i = d then {t} else Finset.Icc (-(l : ℤ)) l
  have hχ : ∀ (c : Site) (T : Finset Site), ∑ w ∈ T, twoPoint β (w + c) ≤ ottConst_chi β := by
    intro c T
    have hs : Summable fun w ↦ twoPoint β (w + c) := (Equiv.addRight c).summable_iff.2 hsum
    calc ∑ w ∈ T, twoPoint β (w + c) ≤ ∑' w, twoPoint β (w + c) :=
          hs.sum_le_tsum T fun w _ ↦ twoPoint_nonneg β hβ _
      _ = ottConst_chi β := (Equiv.addRight c).tsum_eq (twoPoint β)
  have hcard : (O.card : ℝ) ≤ 6 * (2 * (l : ℝ) + 1) ^ 2 := by
    have h : O.card ≤ 6 * (2 * l + 1) ^ 2 := by
      have hI : (Finset.Icc (-(l : ℤ)) l).card = 2 * l + 1 := by
        rw [Int.card_Icc]
        omega
      have hface : ∀ (d : Fin 3) (t : ℤ), (Fintype.piFinset fun i ↦
          if i = d then ({t} : Finset ℤ) else Finset.Icc (-(l : ℤ)) l).card =
            (2 * l + 1) ^ 2 := by
        intro d t
        rw [Fintype.card_piFinset]
        fin_cases d <;> simp [Fin.prod_univ_three, hI] <;> ring
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ d : Fin 3, _ ≤ ∑ _d : Fin 3, 2 * (2 * l + 1) ^ 2 :=
            Finset.sum_le_sum fun d _ ↦ by
              refine Finset.card_biUnion_le.trans ?_
              simp only [hface, Finset.sum_const, smul_eq_mul]
              exact Nat.mul_le_mul_right _ Finset.card_le_two
        _ = 6 * (2 * l + 1) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
    exact_mod_cast h
  have hstep : ∀ w, ∑ y ∈ ottBlock_bdry Λ (Λ ∩ ottBlock_ball w l), twoPoint β (y - x) ≤
      ∑ v ∈ O, twoPoint β (v + (w - x)) := by
    intro w
    have hsub : ottBlock_bdry Λ (Λ ∩ ottBlock_ball w l) ⊆ O.image (· + w) := by
      intro y hy
      obtain ⟨d, t, ht, hmem⟩ := ottBlock_bdry_sub_mem_face hy
      exact Finset.mem_image.2 ⟨y - w, Finset.mem_biUnion.2 ⟨d, Finset.mem_univ _,
        Finset.mem_biUnion.2 ⟨t, ht, hmem⟩⟩, sub_add_cancel y w⟩
    calc _ ≤ ∑ y ∈ O.image (· + w), twoPoint β (y - x) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ twoPoint_nonneg β hβ _
      _ = ∑ v ∈ O, twoPoint β (v + w - x) :=
          Finset.sum_image fun a _ b _ h ↦ add_right_cancel h
      _ = _ := by simp only [add_sub_assoc]
  calc _ ≤ ∑ w ∈ ottBlock_ball x l, ∑ v ∈ O, twoPoint β (v + (w - x)) :=
        Finset.sum_le_sum fun w _ ↦ hstep w
    _ = ∑ v ∈ O, ∑ w ∈ ottBlock_ball x l, twoPoint β (w + (v - x)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
        congr 1
        abel
    _ ≤ ∑ _v ∈ O, ottConst_chi β := Finset.sum_le_sum fun v _ ↦ hχ _ _
    _ = O.card * ottConst_chi β := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (tsum_nonneg fun _ ↦ twoPoint_nonneg β hβ _)

end Ising3D
