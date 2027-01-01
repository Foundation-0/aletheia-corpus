import Ising.Shared.Strips.Slices.XorConv
import Ising.Shared.Lattice.Coefficients.BitTreeTab

/-!
# The tree model computes the high-temperature polynomial of a box
-/

namespace Ising3D

/-- The index `y * W' + z` of the site `(0, y, z)` of the cross-section of width `W'`. -/
def siteIdx (W' : ℕ) (x : Site) : ℕ := (x 1).toNat * W' + (x 2).toNat

/-- The site of the cross-section of width `W'` with index `i`. -/
def idxSite (W' i : ℕ) : Site := ![0, ((i / W' : ℕ) : ℤ), ((i % W' : ℕ) : ℤ)]

/-- The set of sites of the cross-section whose indices are the set bits of the mask `s`. -/
def maskSet (W W' s : ℕ) : Finset Site :=
  ((Finset.range (W * W')).filter fun i ↦ s.testBit i).image (idxSite W')

/-- The index of the site with index `i` is `i`. -/
theorem siteIdx_idxSite (W' i : ℕ) : siteIdx W' (idxSite W' i) = i := by
  simp only [siteIdx, idxSite, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Int.toNat_natCast]
  exact Nat.div_add_mod' i W'

/-- Distinct indices give distinct sites. -/
theorem idxSite_injective (W' : ℕ) : Function.Injective (idxSite W') :=
  Function.LeftInverse.injective (siteIdx_idxSite W')

/-- The site with index `i < W * W'` lies in the cross-section. -/
theorem idxSite_mem {W W' i : ℕ} (hi : i < W * W') : idxSite W' i ∈ crossSection W W' := by
  have hW' : 0 < W' := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hi
  have h₁ : i / W' < W := (Nat.div_lt_iff_lt_mul hW').mpr hi
  have h₂ : i % W' < W' := Nat.mod_lt i hW'
  rw [crossSection, mem_box_three_iff, idxSite]
  generalize i / W' = a at h₁
  generalize i % W' = b at h₂
  simp
  omega

/-- A site of the cross-section is the site of its index. -/
theorem idxSite_siteIdx {W W' : ℕ} {x : Site} (hx : x ∈ crossSection W W') :
    idxSite W' (siteIdx W' x) = x := by
  rw [crossSection, mem_box_three_iff] at hx
  have hW' : 0 < W' := by omega
  have h₁ : (siteIdx W' x) / W' = (x 1).toNat := by
    rw [siteIdx, Nat.mul_comm, Nat.mul_add_div hW', Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have h₂ : (siteIdx W' x) % W' = (x 2).toNat := by
    rw [siteIdx, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  funext k
  fin_cases k
  · simp [idxSite]
    omega
  · simp [idxSite, h₁]
    omega
  · simp [idxSite, h₂]
    omega

/-- The index of a site of the cross-section is below `W * W'`. -/
theorem siteIdx_lt {W W' : ℕ} {x : Site} (hx : x ∈ crossSection W W') :
    siteIdx W' x < W * W' := by
  rw [crossSection, mem_box_three_iff] at hx
  have h₁ : (x 1).toNat + 1 ≤ W := by omega
  have h₂ : (x 2).toNat < W' := by omega
  calc siteIdx W' x < (x 1).toNat * W' + W' := by rw [siteIdx]; omega
    _ = ((x 1).toNat + 1) * W' := by ring
    _ ≤ W * W' := Nat.mul_le_mul_right W' h₁

/-- The empty mask gives the empty set. -/
theorem maskSet_zero (W W' : ℕ) : maskSet W W' 0 = ∅ := by
  simp [maskSet]

/-- A mask set lies in the cross-section. -/
theorem maskSet_subset (W W' s : ℕ) : maskSet W W' s ⊆ crossSection W W' := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  exact idxSite_mem (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)

/-- The size of a mask set is the number of set bits of the mask below `W * W'`. -/
theorem card_maskSet (W W' s : ℕ) :
    (maskSet W W' s).card = ((Finset.range (W * W')).filter fun i ↦ s.testBit i).card :=
  Finset.card_image_of_injective _ (idxSite_injective W')

/-- A mask below `2 ^ (W * W')` with empty mask set is zero. -/
theorem eq_zero_of_maskSet_eq_empty {W W' s : ℕ} (hs : s < 2 ^ (W * W'))
    (h : maskSet W W' s = ∅) : s = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  by_cases hi : i < W * W'
  · rw [maskSet, Finset.image_eq_empty, Finset.filter_eq_empty_iff] at h
    simpa using h (Finset.mem_range.mpr hi)
  · exact Nat.testBit_eq_false_of_lt
      (lt_of_lt_of_le hs (Nat.pow_le_pow_right (by norm_num) (by omega)))

/-- Flipping the bits `i ≠ i'` of a mask flips the corresponding sites of its mask set. -/
theorem maskSet_xor {W W' i i' : ℕ} (hi : i < W * W') (hi' : i' < W * W') (hne : i ≠ i')
    (s : ℕ) :
    maskSet W W' (s ^^^ 2 ^ i ^^^ 2 ^ i') =
      symmDiff (maskSet W W' s) {idxSite W' i, idxSite W' i'} := by
  have hpair : ({idxSite W' i, idxSite W' i'} : Finset Site) =
      ({i, i'} : Finset ℕ).image (idxSite W') := by
    simp [Finset.image_insert]
  rw [hpair, maskSet, maskSet, ← Finset.image_symmDiff _ _ (idxSite_injective W')]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_symmDiff, Finset.mem_insert,
    Finset.mem_singleton, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases h₁ : j = i
  · subst h₁
    simp [hi, Ne.symm hne]
  · by_cases h₂ : j = i'
    · subst h₂
      simp [hi', hne]
    · simp [h₁, h₂, Ne.symm h₁, Ne.symm h₂]

/-- Adding a bond of the cross-section flips the two ends of the bond in the mask set. -/
theorem maskSet_xor_bond {W W' : ℕ} {b : Bond} (hb : b ∈ bonds (crossSection W W')) (s : ℕ) :
    maskSet W W' (s ^^^ 2 ^ siteIdx W' b.1 ^^^ 2 ^ siteIdx W' (b.1 + unitVec b.2)) =
      symmDiff (maskSet W W' s) {b.1, b.1 + unitVec b.2} := by
  have hb' := Finset.mem_filter.mp hb
  have h₁ : b.1 ∈ crossSection W W' := (Finset.mem_product.mp hb'.1).1
  have h₂ : b.1 + unitVec b.2 ∈ crossSection W W' := hb'.2
  have hne : siteIdx W' b.1 ≠ siteIdx W' (b.1 + unitVec b.2) := by
    intro h
    have h' := congrArg (idxSite W') h
    rw [idxSite_siteIdx h₁, idxSite_siteIdx h₂] at h'
    have h'' := congrFun (left_eq_add.mp h') b.2
    simp [unitVec] at h''
  rw [maskSet_xor (siteIdx_lt h₁) (siteIdx_lt h₂) hne, idxSite_siteIdx h₁,
    idxSite_siteIdx h₂]

/-- The `d`-bonds based at the sites `(0, i, i')` with `i < A` and `i' < B`, in the order of
`layerBonds`. -/
def gridBonds (A B : ℕ) (d : Fin 3) : List Bond :=
  (List.range A).flatMap fun i : ℕ ↦
    (List.range B).map fun i' : ℕ ↦ ((![0, (i : ℤ), (i' : ℤ)] : Site), d)

/-- The bonds of the cross-section, in the order of `layerBonds`. -/
def stripBondList (W W' : ℕ) : List Bond := gridBonds (W - 1) W' 1 ++ gridBonds W (W' - 1) 2

/-- Membership in `gridBonds`, coordinate by coordinate. -/
theorem mem_gridBonds {A B : ℕ} {d : Fin 3} {b : Bond} :
    b ∈ gridBonds A B d ↔
      b.2 = d ∧ b.1 0 = 0 ∧ 0 ≤ b.1 1 ∧ b.1 1 < A ∧ 0 ≤ b.1 2 ∧ b.1 2 < B := by
  obtain ⟨x, e⟩ := b
  simp only [gridBonds, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, i', hi', rfl, rfl⟩
    simp
    omega
  · rintro ⟨rfl, h0, h1, h1', h2, h2'⟩
    refine ⟨(x 1).toNat, by omega, (x 2).toNat, by omega, ?_, rfl⟩
    funext k
    fin_cases k <;> simp <;> omega

/-- The list `gridBonds` has no duplicates. -/
theorem nodup_gridBonds (A B : ℕ) (d : Fin 3) : (gridBonds A B d).Nodup := by
  rw [gridBonds, List.nodup_flatMap]
  refine ⟨fun i _ ↦ List.nodup_range.map fun i' j' h ↦ ?_, ?_⟩
  · have h' := congrFun (Prod.mk.inj h).1 2
    simpa using h'
  · refine List.nodup_range.imp fun {i j} hij ↦ ?_
    intro a ha ha'
    obtain ⟨i', -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j', -, h⟩ := List.mem_map.mp ha'
    have h' := congrFun (Prod.mk.inj h).1 1
    simp at h'
    omega

/-- The list `stripBondList` has no duplicates. -/
theorem nodup_stripBondList (W W' : ℕ) : (stripBondList W W').Nodup := by
  rw [stripBondList, List.nodup_append]
  refine ⟨nodup_gridBonds _ _ _, nodup_gridBonds _ _ _, fun a ha b hb hab ↦ ?_⟩
  rw [mem_gridBonds] at ha hb
  subst hab
  exact absurd (ha.1.symm.trans hb.1) (by decide)

/-- The list `stripBondList` lists the bonds of the cross-section. -/
theorem toFinset_stripBondList (W W' : ℕ) :
    (stripBondList W W').toFinset = bonds (crossSection W W') := by
  ext ⟨x, d⟩
  simp only [stripBondList, List.mem_toFinset, List.mem_append, mem_gridBonds, bonds,
    Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true, crossSection,
    mem_box_three_iff]
  fin_cases d <;> simp [unitVec] <;> omega

/-- A bond of the cross-section as a weighted pair of site indices. -/
def bondTriple (w : Fin 3 → ℕ) (W' : ℕ) (b : Bond) : ℕ × ℕ × ℕ :=
  (w b.2, siteIdx W' b.1, siteIdx W' (b.1 + unitVec b.2))

/-- The bonds of one layer of the tree model are the bonds of `stripBondList`. -/
theorem layerBonds_eq_map (W W' : ℕ) (w : Fin 3 → ℕ) :
    layerBonds W W' (w 1) (w 2) = (stripBondList W W').map (bondTriple w W') := by
  have h₁ : ∀ i i' : ℕ, bondTriple w W' ((![0, (i : ℤ), (i' : ℤ)] : Site), 1) =
      (w 1, i * W' + i', (i + 1) * W' + i') := by
    intro i i'
    have hi : ((i : ℤ) + 1).toNat = i + 1 := by omega
    simp [bondTriple, siteIdx, unitVec, hi]
  have h₂ : ∀ i i' : ℕ, bondTriple w W' ((![0, (i : ℤ), (i' : ℤ)] : Site), 2) =
      (w 2, i * W' + i', i * W' + i' + 1) := by
    intro i i'
    have hi : ((i' : ℤ) + 1).toNat = i' + 1 := by omega
    simp [bondTriple, siteIdx, unitVec, hi]
    omega
  simp only [layerBonds, stripBondList, gridBonds, List.map_append, List.map_flatMap,
    List.map_map, Function.comp_def, h₁, h₂]

/-- Folding a list of bonds of the cross-section into a table: the tree updates compute the set
updates `bondOpSet` on mask sets. -/
theorem foldl_treeBond_treeTab (W W' : ℕ) (w : Fin 3 → ℕ) (l : List Bond)
    (hl : ∀ b ∈ l, b ∈ bonds (crossSection W W')) (γ : ℕ → ℕ) (H : Finset Site → ℤ)
    (hγ : ∀ s, (γ s : ℤ) = H (maskSet W W' s)) :
    ∃ γ' : ℕ → ℕ,
      (∀ s, (γ' s : ℤ) =
        (l.foldl (fun h b ↦ bondOpSet (fun d ↦ ((w d : ℕ) : ℤ)) b h) H) (maskSet W W' s)) ∧
      (l.map (bondTriple w W')).foldl (fun t b ↦ treeBond b.1 b.2.1 b.2.2 t)
        (treeTab (W * W') γ) = treeTab (W * W') γ' := by
  induction l generalizing γ H with
  | nil => exact ⟨γ, hγ, rfl⟩
  | cons b l ih =>
    have hb := hl b List.mem_cons_self
    have hb' := Finset.mem_filter.mp hb
    have h₁ : b.1 ∈ crossSection W W' := (Finset.mem_product.mp hb'.1).1
    have h₂ : b.1 + unitVec b.2 ∈ crossSection W W' := hb'.2
    obtain ⟨γ', hγ', ht⟩ := ih (fun b' hb' ↦ hl b' (List.mem_cons_of_mem b hb'))
      (fun s ↦ γ s +
        w b.2 * γ (s ^^^ 2 ^ siteIdx W' b.1 ^^^ 2 ^ siteIdx W' (b.1 + unitVec b.2)))
      (bondOpSet (fun d ↦ ((w d : ℕ) : ℤ)) b H) (fun s ↦ by
        push_cast
        rw [hγ, hγ, maskSet_xor_bond hb]
        rfl)
    refine ⟨γ', hγ', ?_⟩
    rw [List.map_cons, List.foldl_cons, ← ht]
    congr 1
    exact treeBond_treeTab (siteIdx_lt h₁) (siteIdx_lt h₂) _ _

/-- The iterated layer steps of the tree model compute the strip vector on mask sets. -/
theorem exists_treeTab_eq_iterate_layerStep (W W' : ℕ) (w : Fin 3 → ℕ) (L : ℕ) :
    ∃ g : ℕ → ℕ, (∀ s, (g s : ℤ) = MvPolynomial.eval (fun d ↦ ((w d : ℕ) : ℤ))
        (stripVec W W' L (maskSet W W' s))) ∧
      treeTab (W * W') g = (layerStep W W' (w 0) (w 1) (w 2))^[L] (treeDelta (W * W')) := by
  induction L with
  | zero =>
    refine ⟨fun s ↦ if maskSet W W' s = ∅ then 1 else 0, fun s ↦ ?_, ?_⟩
    · by_cases h : maskSet W W' s = ∅ <;> simp [h, stripVec]
    · rw [Function.iterate_zero, id, treeDelta_eq_treeTab]
      refine treeTab_congr _ fun s hs ↦ ?_
      by_cases h : s = 0
      · simp [h, maskSet_zero]
      · have h' : maskSet W W' s ≠ ∅ := fun h' ↦ h (eq_zero_of_maskSet_eq_empty hs h')
        simp [h, h']
  | succ L ih =>
    obtain ⟨g, hg, ht⟩ := ih
    obtain ⟨γ', hγ', ht'⟩ := foldl_treeBond_treeTab W W' w (stripBondList W W')
      (fun b hb ↦ toFinset_stripBondList W W' ▸ List.mem_toFinset.mpr hb)
      (fun s ↦ w 0 ^ ((Finset.range (W * W')).filter fun i ↦ s.testBit i).card * g s)
      (fun S ↦ ((w 0 : ℕ) : ℤ) ^ S.card *
        MvPolynomial.eval (fun d ↦ ((w d : ℕ) : ℤ)) (stripVec W W' L S))
      (fun s ↦ by push_cast; rw [hg, card_maskSet])
    refine ⟨γ', fun s ↦ ?_, ?_⟩
    · rw [hγ', eval_stripVec_succ_eq_foldl W W' _ _ (nodup_stripBondList W W')
        (toFinset_stripBondList W W') L _ (maskSet_subset W W' s)]
    · rw [Function.iterate_succ_apply', ← ht, layerStep, treeMulPop_treeTab, layerBonds_eq_map,
        ht']

/-- The high-temperature polynomial of the box `L × W × W'`, evaluated at natural numbers, is the
output of the tree model. -/
theorem eval_htPolynomial_box_eq_stripModel (L W W' : ℕ) (w : Fin 3 → ℕ) :
    MvPolynomial.eval (fun d ↦ ((w d : ℕ) : ℤ)) (htPolynomial (box ![L, W, W'])) =
      ((stripModel W W' (w 0) (w 1) (w 2) L : ℕ) : ℤ) := by
  obtain ⟨g, hg, ht⟩ := exists_treeTab_eq_iterate_layerStep W W' w L
  have h0 := hg 0
  rw [maskSet_zero] at h0
  rw [htPolynomial_box_eq_stripVec, ← h0, stripModel, ← ht, treeHead_treeTab]

end Ising3D
