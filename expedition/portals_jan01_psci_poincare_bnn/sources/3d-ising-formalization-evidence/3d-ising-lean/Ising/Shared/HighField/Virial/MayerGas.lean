import Ising.Shared.HighField.Virial.ExpFormula

/-!
# The Mayer bridge, step A: the restricted gas polynomial is a labelled gas sum

For the Mayer bond `f` of the cubic lattice (`f(p, p) = -1`, `f(p, q) = β - 1` on adjacent
sites, `0` otherwise) the product `Π_{i<j} (1 + f(x_i, x_j))` of a position vector `x` vanishes
when two positions coincide and equals `β^{e(S)}` when `x` is injective with image `S`, where
`e(S) = |bonds S|` is the number of lattice bonds inside `S`.  A set of `n` sites is the image
of exactly `n!` injective vectors, hence
`W_n(T') = n! Σ_{S ⊆ T', |S| = n} β^{e(S)}` (`blockEq_mayer_gasSum_eq`), and, since a set
`S ⊆ T` cuts `6|S| - 2e(S)` bonds of the neighbourhood of `T`,
`[zⁿ] Ξ_{T'} = aⁿ W_n(T')/n!` for `T' ⊆ T` (`blockEq_mayer_coeff_subGasPoly`).
-/

open scoped Polynomial PowerSeries

namespace Ising3D

noncomputable section

open Classical

/-- The directed bond factor: `β` if `q = p + e_d` for some direction `d`, and `1` otherwise. -/
def blockEq_mayer_dirFactor (β : ℝ) (p q : Site) : ℝ :=
  if ∃ d : Fin 3, q = p + unitVec d then β else 1

/-- The directed bond factor of a site with itself is `1`. -/
theorem blockEq_mayer_dirFactor_self (β : ℝ) (p : Site) : blockEq_mayer_dirFactor β p p = 1 := by
  unfold blockEq_mayer_dirFactor
  refine ite_eq_right ?_
  rintro ⟨d, hd⟩
  exact mayerValues_unitVec_ne_zero d (left_eq_add.1 hd)

/-- The directed bond factor as a product over the three directions. -/
theorem blockEq_mayer_dirFactor_eq_prod (β : ℝ) (p q : Site) :
    blockEq_mayer_dirFactor β p q = ∏ d : Fin 3, if q = p + unitVec d then β else 1 := by
  unfold blockEq_mayer_dirFactor
  split_ifs with h
  · obtain ⟨d, rfl⟩ := h
    rw [Finset.prod_eq_single d]
    · simp
    · intro d' _ hd'
      refine ite_eq_right fun e ↦ ?_
      exact hd' (mayerValues_unitVec_injective (add_left_cancel e)).symm
    · exact fun hd ↦ absurd (Finset.mem_univ d) hd
  · exact (Finset.prod_eq_one fun d _ ↦ ite_eq_right fun e ↦ h ⟨d, e⟩).symm

/-- `1 + f(p, p) = 0`: coinciding positions are excluded. -/
theorem blockEq_mayer_one_add_mayerF_self (β : ℝ) (p : Site) :
    1 + blockRed_mayerF blockRed_cubicGraph β p p = 0 := by
  simp [blockRed_mayerF]

/-- For distinct sites, `1 + f(p, q)` is the product of the two directed bond factors (at most
one of which differs from `1`). -/
theorem blockEq_mayer_one_add_mayerF_of_ne (β : ℝ) {p q : Site} (h : p ≠ q) :
    1 + blockRed_mayerF blockRed_cubicGraph β p q =
      blockEq_mayer_dirFactor β p q * blockEq_mayer_dirFactor β q p := by
  have hnot : ¬((∃ d : Fin 3, q = p + unitVec d) ∧ ∃ d : Fin 3, p = q + unitVec d) := by
    rintro ⟨⟨d, hd⟩, ⟨d', hd'⟩⟩
    have h0 : unitVec d + unitVec d' = 0 := by
      have : p + (unitVec d + unitVec d') = p + 0 := by rw [add_zero, ← add_assoc, ← hd, ← hd']
      exact add_left_cancel this
    have h1 := congrFun h0 d
    simp only [unitVec, Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at h1
    by_cases hdd : d = d'
    · subst hdd
      simp at h1
    · rw [Pi.single_eq_of_ne hdd] at h1
      omega
  unfold blockRed_mayerF blockEq_mayer_dirFactor blockRed_cubicGraph
  simp only [SimpleGraph.fromRel_adj]
  by_cases h1 : ∃ d : Fin 3, q = p + unitVec d <;> by_cases h2 : ∃ d : Fin 3, p = q + unitVec d
  · exact absurd ⟨h1, h2⟩ hnot
  · simp [h, h1, h2]
  · simp [h, h1, h2]
  · simp [h, h1, h2]

/-- The product of the directed bond factors over all ordered pairs of sites of `S` is
`β^{e(S)}`, `e(S)` the number of bonds inside `S`. -/
theorem blockEq_mayer_prod_dirFactor (β : ℝ) (S : Finset Site) :
    ∏ p ∈ S, ∏ q ∈ S, blockEq_mayer_dirFactor β p q = β ^ (bonds S).card := by
  have h2 : ∀ p ∈ S, ∏ q ∈ S, blockEq_mayer_dirFactor β p q =
      ∏ d : Fin 3, if p + unitVec d ∈ S then β else 1 := by
    intro p _
    simp only [blockEq_mayer_dirFactor_eq_prod]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun d _ ↦ ?_
    rw [Finset.prod_ite_eq']
  rw [Finset.prod_congr rfl h2, ← Finset.prod_const, bonds, Finset.prod_filter,
    Finset.prod_product' (f := fun p d ↦ if p + unitVec d ∈ S then β else 1)]

/-- A position vector with a repeated position has gas weight `0`. -/
theorem blockEq_mayer_gasProd_eq_zero (β : ℝ) {n : ℕ} {x : Fin n → Site}
    (hx : ¬Function.Injective x) :
    (∏ i : Fin n, ∏ j : Fin n,
      if i < j then 1 + blockRed_mayerF blockRed_cubicGraph β (x i) (x j) else 1) = 0 := by
  have hex : ∃ i j, i < j ∧ x i = x j := by
    by_contra hcon
    push Not at hcon
    refine hx fun i j hij ↦ ?_
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (hcon i j h)
    · exact h
    · exact absurd hij.symm (hcon j i h)
  obtain ⟨i, j, hij, hxij⟩ := hex
  refine Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
  rw [ite_eq_left hij, hxij, blockEq_mayer_one_add_mayerF_self]

/-- An injective position vector with image `S` has gas weight `β^{e(S)}`. -/
theorem blockEq_mayer_gasProd_of_injective (β : ℝ) {n : ℕ} {x : Fin n → Site}
    (hx : Function.Injective x) :
    (∏ i : Fin n, ∏ j : Fin n,
      if i < j then 1 + blockRed_mayerF blockRed_cubicGraph β (x i) (x j) else 1) =
      β ^ (bonds (Finset.univ.image x)).card := by
  have h1 : ∀ i j : Fin n,
      (if i < j then 1 + blockRed_mayerF blockRed_cubicGraph β (x i) (x j) else 1) =
      (if i < j then blockEq_mayer_dirFactor β (x i) (x j) else 1) *
        (if i < j then blockEq_mayer_dirFactor β (x j) (x i) else 1) := by
    intro i j
    split_ifs with hij
    · exact blockEq_mayer_one_add_mayerF_of_ne β fun e ↦ hij.ne (hx e)
    · simp
  have h2 : ∀ i j : Fin n, (if i < j then blockEq_mayer_dirFactor β (x i) (x j) else 1) *
      (if j < i then blockEq_mayer_dirFactor β (x i) (x j) else 1) =
      blockEq_mayer_dirFactor β (x i) (x j) := by
    intro i j
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [hij, hij.not_gt]
    · subst hij
      simp [blockEq_mayer_dirFactor_self]
    · simp [hij, hij.not_gt]
  simp only [h1, Finset.prod_mul_distrib]
  rw [Finset.prod_comm (f := fun i j ↦ if i < j then blockEq_mayer_dirFactor β (x j) (x i) else 1)]
  simp only [← Finset.prod_mul_distrib, h2]
  rw [← blockEq_mayer_prod_dirFactor, Finset.prod_image fun a _ b _ e ↦ hx e]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_image fun a _ b _ e ↦ hx e]

/-- A set `S ⊆ T` of `n` sites is the image of exactly `n!` injective position vectors. -/
theorem blockEq_mayer_card_injective {n : ℕ} {T S : Finset Site} (hST : S ⊆ T)
    (hS : S.card = n) :
    ((Fintype.piFinset fun _ : Fin n ↦ T).filter fun x ↦
      Finset.univ.image x = S ∧ Function.Injective x).card = n.factorial := by
  have hcard : Fintype.card (Fin n ↪ S) = n.factorial := by
    rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin, hS, Nat.descFactorial_self]
  rw [← hcard, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun e _ ↦ fun k ↦ (e k : Site)) ?_ ?_ ?_
  · intro e _
    simp only [Finset.mem_filter, Fintype.mem_piFinset]
    have hinj : Function.Injective fun k ↦ (e k : Site) :=
      fun a b hab ↦ e.injective (Subtype.ext hab)
    refine ⟨fun k ↦ hST (e k).2, ?_, hinj⟩
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro p hp
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hp
      exact (e k).2
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hS]
  · intro e₁ _ e₂ _ h
    exact DFunLike.ext _ _ fun k ↦ Subtype.ext (congrFun h k)
  · intro x hx
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hx
    obtain ⟨-, himg, hinj⟩ := hx
    have hmem : ∀ k, x k ∈ S := fun k ↦ himg ▸ Finset.mem_image_of_mem x (Finset.mem_univ k)
    exact ⟨⟨fun k ↦ ⟨x k, hmem k⟩, fun a b hab ↦ hinj (congrArg Subtype.val hab)⟩,
      Finset.mem_univ _, rfl⟩

/-- The labelled gas sum of the cubic Mayer bond over positions in `T` counts the subsets of
`T`: `W_n(T) = n! Σ_{S ⊆ T, |S| = n} β^{e(S)}`. -/
theorem blockEq_mayer_gasSum_eq (β : ℝ) (T : Finset Site) (n : ℕ) :
    blockEq_gasSum (blockRed_mayerF blockRed_cubicGraph β) T n =
      ∑ S ∈ T.powerset, if S.card = n then (n.factorial : ℝ) * β ^ (bonds S).card else 0 := by
  unfold blockEq_gasSum
  have hmaps : ∀ x ∈ Fintype.piFinset fun _ : Fin n ↦ T, Finset.univ.image x ∈ T.powerset := by
    intro x hx
    rw [Finset.mem_powerset]
    intro p hp
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hp
    exact Fintype.mem_piFinset.1 hx k
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  split_ifs with hcard
  · have hterm : ∀ x ∈ (Fintype.piFinset fun _ : Fin n ↦ T).filter
        (fun x ↦ Finset.univ.image x = S),
        (∏ i : Fin n, ∏ j : Fin n,
          if i < j then 1 + blockRed_mayerF blockRed_cubicGraph β (x i) (x j) else 1) =
        if Function.Injective x then β ^ (bonds S).card else 0 := by
      intro x hx
      split_ifs with hinj
      · rw [blockEq_mayer_gasProd_of_injective β hinj, (Finset.mem_filter.1 hx).2]
      · exact blockEq_mayer_gasProd_eq_zero β hinj
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, Finset.filter_filter,
      blockEq_mayer_card_injective (Finset.mem_powerset.1 hS) hcard, nsmul_eq_mul]
  · refine Finset.sum_eq_zero fun x hx ↦ blockEq_mayer_gasProd_eq_zero β fun hinj ↦ hcard ?_
    rw [← (Finset.mem_filter.1 hx).2, Finset.card_image_of_injective _ hinj, Finset.card_univ,
      Fintype.card_fin]

/-- **Step A.** For `T' ⊆ T` the restricted gas polynomial in the neighbourhood of `T` is the
labelled gas series of the cubic Mayer bond: `[zⁿ] Ξ_{T'} = aⁿ W_n(T')/n!`. -/
theorem blockEq_mayer_coeff_subGasPoly (K : ℝ) {T T' : Finset Site} (hT : T' ⊆ T) (n : ℕ) :
    PowerSeries.coeff n ((subGasPoly (nbhd T) K T' : ℝ[X]) : ℝ⟦X⟧) =
      blockRed_act K ^ n *
        (blockEq_gasSum (blockRed_mayerF blockRed_cubicGraph (blockRed_beta K)) T' n /
          n.factorial) := by
  rw [coeff_subGasPoly, blockEq_mayer_gasSum_eq, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  split_ifs with hcard
  · have hc := cutCount_nbhd_add_two_mul T S ((Finset.mem_powerset.mp hS).trans hT)
    have hc' : (cutCount (nbhd T) S : ℝ) = 6 * S.card - 2 * (bonds S).card := by
      have := congrArg (Nat.cast (R := ℝ)) hc
      push_cast at this
      linarith
    have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    rw [mul_div_cancel_left₀ _ hfac, hc', hcard]
    unfold blockRed_act blockRed_beta
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    ring
  · simp

end

end Ising3D
