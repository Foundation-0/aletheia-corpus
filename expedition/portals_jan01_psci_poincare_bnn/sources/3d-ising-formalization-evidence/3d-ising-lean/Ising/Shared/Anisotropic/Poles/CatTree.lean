import Ising.Shared.Strips.Bonds.BondTrees

/-!
# The caterpillar tree

The witness tree of L9. For a base site `x₀` and `r ≥ 1`, the caterpillar `catBonds r x₀` has

* a spine of `r` bonds in direction `1` through the sites `catSpineSite x₀ k = x₀ + k e₁`,
  `0 ≤ k ≤ r`, and
* one leg in direction `2` at each interior spine site `1 ≤ k < r`, pointing up (`+e₂`) for odd
  `k` and down (`-e₂`) for even `k`; its other end is `catTip x₀ k`.

The `2r` sites `catSites r x₀` have degree `1` or `3`, and because the legs alternate, the only
bonds of `ℤ³` joining two of these sites are the `2r - 1` bonds of the tree. Hence
`catBonds r x₀` is an all-odd spanning tree of `catSites r x₀` (`isOddSpanTree_catBonds`) and
it is the only one (`eq_catBonds_of_isOddSpanTree`).

The last section computes how the number of odd sites changes when the two bonds
`catLeg x₀ (n + 1)`, `catSpine x₀ (n + 1)` of the next cubic vertex are added to a sub-bond-set
of `catBonds (n + 1) x₀`; this is the input of the spine transfer in `CatWitness.lean`.
-/

open Finset

namespace Ising3D

/-! ### Definitions -/

/-- The `k`-th site of the spine of the caterpillar based at `x₀`: the site `x₀ + k e₁`. -/
def catSpineSite (x₀ : Site) (k : ℕ) : Site := x₀ + (k : ℤ) • unitVec 1

/-- The tip of the leg at the `k`-th spine site: one step in direction `2` away from the spine,
downwards for even `k` and upwards for odd `k`. -/
def catTip (x₀ : Site) (k : ℕ) : Site :=
  if Even k then catSpineSite x₀ k - unitVec 2 else catSpineSite x₀ k + unitVec 2

/-- The `k`-th spine bond: it joins the spine sites `k` and `k + 1`. -/
def catSpine (x₀ : Site) (k : ℕ) : Bond := (catSpineSite x₀ k, 1)

/-- The leg at the `k`-th spine site: the bond in direction `2` joining `catSpineSite x₀ k` and
`catTip x₀ k` (based at the tip for even `k`, at the spine site for odd `k`). -/
def catLeg (x₀ : Site) (k : ℕ) : Bond :=
  if Even k then (catSpineSite x₀ k - unitVec 2, 2) else (catSpineSite x₀ k, 2)

/-- The caterpillar with `r` spine bonds based at `x₀`: the spine bonds `0, …, r - 1` and the
legs at the interior spine sites `1, …, r - 1`. -/
def catBonds (r : ℕ) (x₀ : Site) : Finset Bond :=
  (Finset.range r).image (catSpine x₀) ∪ (Finset.Ico 1 r).image (catLeg x₀)

/-- The sites of the caterpillar: the spine sites `0, …, r` and the tips of the legs
`1, …, r - 1`. -/
def catSites (r : ℕ) (x₀ : Site) : Finset Site :=
  (Finset.range (r + 1)).image (catSpineSite x₀) ∪ (Finset.Ico 1 r).image (catTip x₀)

/-! ### Coordinates and endpoints -/

/-- The coordinates of a spine site. -/
theorem catSpineSite_apply (x₀ : Site) (k : ℕ) (d : Fin 3) :
    catSpineSite x₀ k d = x₀ d + if d = 1 then (k : ℤ) else 0 := by
  simp [catSpineSite, unitVec, Pi.single_apply]

/-- The coordinates of the tip of a leg. -/
theorem catTip_apply (x₀ : Site) (k : ℕ) (d : Fin 3) :
    catTip x₀ k d =
      x₀ d + (if d = 1 then (k : ℤ) else 0) + if d = 2 then (if Even k then -1 else 1) else 0 := by
  unfold catTip
  split_ifs <;> simp_all [catSpineSite_apply, unitVec, sub_eq_add_neg]

/-- The spine starts at the base site. -/
theorem catSpineSite_zero (x₀ : Site) : catSpineSite x₀ 0 = x₀ := by
  simp [catSpineSite]

/-- The far end of the `k`-th spine bond is the spine site `k + 1`. -/
theorem catSpine_far (x₀ : Site) (k : ℕ) :
    (catSpine x₀ k).1 + unitVec (catSpine x₀ k).2 = catSpineSite x₀ (k + 1) := by
  simp [catSpine, catSpineSite, add_smul, add_assoc]

/-- The two ends of the leg at the `k`-th spine site are the spine site and the tip (in one of
the two orders, depending on the parity of `k`). -/
theorem catLeg_endpoints (x₀ : Site) (k : ℕ) :
    ((catLeg x₀ k).1 = catSpineSite x₀ k ∧
        (catLeg x₀ k).1 + unitVec (catLeg x₀ k).2 = catTip x₀ k) ∨
      ((catLeg x₀ k).1 = catTip x₀ k ∧
        (catLeg x₀ k).1 + unitVec (catLeg x₀ k).2 = catSpineSite x₀ k) := by
  unfold catLeg catTip
  split_ifs
  · exact Or.inr ⟨rfl, sub_add_cancel _ _⟩
  · exact Or.inl ⟨rfl, rfl⟩

/-- The set of the two ends of the leg at the `k`-th spine site. -/
theorem catLeg_pair (x₀ : Site) (k : ℕ) :
    ({(catLeg x₀ k).1, (catLeg x₀ k).1 + unitVec (catLeg x₀ k).2} : Finset Site) =
      {catSpineSite x₀ k, catTip x₀ k} := by
  rcases catLeg_endpoints x₀ k with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2, h1]
  · rw [h2, h1, Finset.pair_comm]

/-- The spine sites are pairwise distinct. -/
theorem catSpineSite_injective (x₀ : Site) : Function.Injective (catSpineSite x₀) := by
  intro k k' h
  have h1 := congrFun h 1
  simpa [catSpineSite_apply] using h1

/-- The tips of the legs are pairwise distinct. -/
theorem catTip_injective (x₀ : Site) : Function.Injective (catTip x₀) := by
  intro k k' h
  have h1 := congrFun h 1
  simpa [catTip_apply] using h1

/-- A spine site is not the tip of a leg. -/
theorem catSpineSite_ne_catTip (x₀ : Site) (k k' : ℕ) : catSpineSite x₀ k ≠ catTip x₀ k' := by
  intro h
  have h2 := congrFun h 2
  rw [catSpineSite_apply, catTip_apply] at h2
  split_ifs at h2 <;> simp_all

/-- The spine bonds are pairwise distinct. -/
theorem catSpine_injective (x₀ : Site) : Function.Injective (catSpine x₀) := by
  intro k k' h
  exact catSpineSite_injective x₀ (congrArg Prod.fst h)

/-- A spine bond is not a leg (the directions differ). -/
theorem catSpine_ne_catLeg (x₀ : Site) (k k' : ℕ) : catSpine x₀ k ≠ catLeg x₀ k' := by
  intro h
  have h2 := congrArg Prod.snd h
  unfold catSpine catLeg at h2
  split_ifs at h2 <;> simp at h2

/-- The base point of the leg at the `k`-th spine site lies in the column `x₀ 1 + k`. -/
theorem catLeg_fst_apply_one (x₀ : Site) (k : ℕ) : (catLeg x₀ k).1 1 = x₀ 1 + k := by
  unfold catLeg
  split_ifs <;> simp [catSpineSite_apply, unitVec]

/-- The legs are pairwise distinct. -/
theorem catLeg_injective (x₀ : Site) : Function.Injective (catLeg x₀) := by
  intro k k' h
  have h1 := congrArg (fun b : Bond ↦ b.1 1) h
  simp only [catLeg_fst_apply_one] at h1
  omega

/-! ### Membership and the recursive structure -/

/-- Membership in the caterpillar. -/
theorem mem_catBonds {r : ℕ} {x₀ : Site} {b : Bond} :
    b ∈ catBonds r x₀ ↔
      (∃ k, k < r ∧ catSpine x₀ k = b) ∨ ∃ k, (1 ≤ k ∧ k < r) ∧ catLeg x₀ k = b := by
  simp [catBonds]

/-- Membership in the set of sites of the caterpillar. -/
theorem mem_catSites {r : ℕ} {x₀ : Site} {x : Site} :
    x ∈ catSites r x₀ ↔
      (∃ k, k < r + 1 ∧ catSpineSite x₀ k = x) ∨ ∃ k, (1 ≤ k ∧ k < r) ∧ catTip x₀ k = x := by
  simp [catSites]

/-- The spine bonds `k < r` belong to the caterpillar. -/
theorem catSpine_mem_catBonds {r k : ℕ} (hk : k < r) (x₀ : Site) :
    catSpine x₀ k ∈ catBonds r x₀ :=
  mem_catBonds.mpr (Or.inl ⟨k, hk, rfl⟩)

/-- The legs `1 ≤ k < r` belong to the caterpillar. -/
theorem catLeg_mem_catBonds {r k : ℕ} (hk : 1 ≤ k) (hk' : k < r) (x₀ : Site) :
    catLeg x₀ k ∈ catBonds r x₀ :=
  mem_catBonds.mpr (Or.inr ⟨k, ⟨hk, hk'⟩, rfl⟩)

/-- The spine sites `k ≤ r` are sites of the caterpillar. -/
theorem catSpineSite_mem_catSites {r k : ℕ} (hk : k ≤ r) (x₀ : Site) :
    catSpineSite x₀ k ∈ catSites r x₀ :=
  mem_catSites.mpr (Or.inl ⟨k, Nat.lt_succ_of_le hk, rfl⟩)

/-- The tips of the legs `1 ≤ k < r` are sites of the caterpillar. -/
theorem catTip_mem_catSites {r k : ℕ} (hk : 1 ≤ k) (hk' : k < r) (x₀ : Site) :
    catTip x₀ k ∈ catSites r x₀ :=
  mem_catSites.mpr (Or.inr ⟨k, ⟨hk, hk'⟩, rfl⟩)

/-- The caterpillar without spine bonds is empty. -/
theorem catBonds_zero (x₀ : Site) : catBonds 0 x₀ = ∅ := by
  simp [catBonds]

/-- The caterpillar with one spine bond is a single bond. -/
theorem catBonds_one (x₀ : Site) : catBonds 1 x₀ = {catSpine x₀ 0} := by
  simp [catBonds]

/-- The caterpillar with `n + 2` spine bonds is the caterpillar with `n + 1` spine bonds
together with the leg and the spine bond at the spine site `n + 1`. -/
theorem catBonds_succ_succ (n : ℕ) (x₀ : Site) :
    catBonds (n + 2) x₀ =
      insert (catLeg x₀ (n + 1)) (insert (catSpine x₀ (n + 1)) (catBonds (n + 1) x₀)) := by
  ext b
  simp only [catBonds, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Ico,
    Finset.mem_insert]
  constructor
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
      · exact Or.inr (Or.inr (Or.inl ⟨k, h, rfl⟩))
      · exact Or.inr (Or.inl rfl)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk.2 with h | rfl
      · exact Or.inr (Or.inr (Or.inr ⟨k, ⟨hk.1, h⟩, rfl⟩))
      · exact Or.inl rfl
  · rintro (rfl | rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact Or.inr ⟨n + 1, ⟨by omega, by omega⟩, rfl⟩
    · exact Or.inl ⟨n + 1, by omega, rfl⟩
    · exact Or.inl ⟨k, by omega, rfl⟩
    · exact Or.inr ⟨k, ⟨hk.1, by omega⟩, rfl⟩

/-- The sites of the caterpillar with `n + 2` spine bonds: two new sites, the tip of the leg at
the spine site `n + 1` and the spine site `n + 2`. -/
theorem catSites_succ_succ (n : ℕ) (x₀ : Site) :
    catSites (n + 2) x₀ =
      insert (catTip x₀ (n + 1)) (insert (catSpineSite x₀ (n + 2)) (catSites (n + 1) x₀)) := by
  ext b
  simp only [catSites, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Ico,
    Finset.mem_insert]
  constructor
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
      · exact Or.inr (Or.inr (Or.inl ⟨k, h, rfl⟩))
      · exact Or.inr (Or.inl rfl)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk.2 with h | rfl
      · exact Or.inr (Or.inr (Or.inr ⟨k, ⟨hk.1, h⟩, rfl⟩))
      · exact Or.inl rfl
  · rintro (rfl | rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact Or.inr ⟨n + 1, ⟨by omega, by omega⟩, rfl⟩
    · exact Or.inl ⟨n + 2, by omega, rfl⟩
    · exact Or.inl ⟨k, by omega, rfl⟩
    · exact Or.inr ⟨k, ⟨hk.1, by omega⟩, rfl⟩

/-- The sites of the caterpillar with one spine bond. -/
theorem catSites_one (x₀ : Site) : catSites 1 x₀ = {x₀, catSpineSite x₀ 1} := by
  ext x
  simp [catSites, Finset.range_add_one, catSpineSite_zero, or_comm]

/-- The leg at the spine site `n` is not a bond of the caterpillar with `n` spine bonds. -/
theorem catLeg_notMem_catBonds (n : ℕ) (x₀ : Site) : catLeg x₀ n ∉ catBonds n x₀ := by
  rw [mem_catBonds]
  rintro (⟨k, _, h⟩ | ⟨k, ⟨_, hk⟩, h⟩)
  · exact catSpine_ne_catLeg x₀ k n h
  · exact hk.ne (catLeg_injective x₀ h)

/-- The spine bond `n` is not a bond of the caterpillar with `n` spine bonds. -/
theorem catSpine_notMem_catBonds (n : ℕ) (x₀ : Site) : catSpine x₀ n ∉ catBonds n x₀ := by
  rw [mem_catBonds]
  rintro (⟨k, hk, h⟩ | ⟨k, _, h⟩)
  · exact hk.ne (catSpine_injective x₀ h)
  · exact catSpine_ne_catLeg x₀ n k h.symm

/-- The tip of the leg at the spine site `n` is not a site of the caterpillar with `n` spine
bonds. -/
theorem catTip_notMem_catSites (n : ℕ) (x₀ : Site) : catTip x₀ n ∉ catSites n x₀ := by
  rw [mem_catSites]
  rintro (⟨k, _, h⟩ | ⟨k, ⟨_, hk⟩, h⟩)
  · exact catSpineSite_ne_catTip x₀ k n h
  · exact hk.ne (catTip_injective x₀ h)

/-- The spine sites beyond `r` are not sites of the caterpillar with `r` spine bonds. -/
theorem catSpineSite_notMem_catSites {r k : ℕ} (hk : r < k) (x₀ : Site) :
    catSpineSite x₀ k ∉ catSites r x₀ := by
  rw [mem_catSites]
  rintro (⟨k', hk', h⟩ | ⟨k', _, h⟩)
  · have := catSpineSite_injective x₀ h
    omega
  · exact catSpineSite_ne_catTip x₀ k k' h.symm

/-- The coordinates of the sites of the caterpillar: they lie in the plane `x 0 = x₀ 0`, in the
columns `x₀ 1, …, x₀ 1 + r` and at the heights `x₀ 2 - 1, x₀ 2, x₀ 2 + 1`. -/
theorem catSites_coord {r : ℕ} {x₀ x : Site} (hx : x ∈ catSites r x₀) :
    x 0 = x₀ 0 ∧ x₀ 1 ≤ x 1 ∧ x 1 ≤ x₀ 1 + r ∧ x₀ 2 - 1 ≤ x 2 ∧ x 2 ≤ x₀ 2 + 1 := by
  rcases mem_catSites.mp hx with ⟨k, hk, rfl⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩
  · simp only [catSpineSite_apply]
    simp
    omega
  · simp only [catTip_apply]
    simp
    split_ifs <;> omega

/-! ### The caterpillar is an all-odd spanning tree, and the only one -/

/-- The caterpillar with `r ≥ 1` spine bonds has `2r - 1` bonds. -/
theorem card_catBonds {r : ℕ} (hr : 1 ≤ r) (x₀ : Site) : (catBonds r x₀).card + 1 = 2 * r := by
  rw [catBonds, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ (catSpine_injective x₀),
    Finset.card_image_of_injective _ (catLeg_injective x₀), Finset.card_range, Nat.card_Ico]
  · omega
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k', _, h⟩ := Finset.mem_image.mp hx'
    exact catSpine_ne_catLeg x₀ k k' h.symm

/-- The caterpillar with `r ≥ 1` spine bonds has `2r` sites. -/
theorem card_catSites {r : ℕ} (hr : 1 ≤ r) (x₀ : Site) : (catSites r x₀).card = 2 * r := by
  rw [catSites, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ (catSpineSite_injective x₀),
    Finset.card_image_of_injective _ (catTip_injective x₀), Finset.card_range, Nat.card_Ico]
  · omega
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k', _, h⟩ := Finset.mem_image.mp hx'
    exact catSpineSite_ne_catTip x₀ k k' h.symm

/-- Every site of the caterpillar has odd degree (`1` at the two ends of the spine and at the
tips of the legs, `3` at the interior spine sites), and no other site is met. -/
theorem oddSites_catBonds {r : ℕ} (hr : 1 ≤ r) (x₀ : Site) :
    oddSites (catBonds r x₀) = catSites r x₀ := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  clear hr
  induction n with
  | zero =>
    rw [catBonds_one, ← insert_empty_eq, oddSites_insert ∅ _ (Finset.notMem_empty _),
      oddSites_empty, catSpine_far, catSites_one]
    ext y
    simp [Finset.mem_symmDiff, catSpine, catSpineSite_zero]
  | succ n ih =>
    have hb : catSpine x₀ (n + 1) ∉ catBonds (n + 1) x₀ := catSpine_notMem_catBonds (n + 1) x₀
    have hl : catLeg x₀ (n + 1) ∉ insert (catSpine x₀ (n + 1)) (catBonds (n + 1) x₀) := by
      rw [Finset.mem_insert, not_or]
      exact ⟨(catSpine_ne_catLeg x₀ _ _).symm, catLeg_notMem_catBonds (n + 1) x₀⟩
    have hv : catSpineSite x₀ (n + 1) ∈ catSites (n + 1) x₀ :=
      catSpineSite_mem_catSites le_rfl x₀
    have hv' : catSpineSite x₀ (n + 1 + 1) ∉ catSites (n + 1) x₀ :=
      catSpineSite_notMem_catSites (Nat.lt_succ_self _) x₀
    have ht : catTip x₀ (n + 1) ∉ catSites (n + 1) x₀ := catTip_notMem_catSites (n + 1) x₀
    have hvv' : catSpineSite x₀ (n + 1) ≠ catSpineSite x₀ (n + 1 + 1) := fun h ↦
      absurd (catSpineSite_injective x₀ h) (by omega)
    rw [catBonds_succ_succ, oddSites_insert _ _ hl, oddSites_insert _ _ hb, ih, catLeg_pair,
      catSpine_far, show (catSpine x₀ (n + 1)).1 = catSpineSite x₀ (n + 1) from rfl,
      catSites_succ_succ]
    ext y
    simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
    by_cases e1 : y = catSpineSite x₀ (n + 1)
    · subst e1
      simp [hv, hvv', catSpineSite_ne_catTip]
    by_cases e2 : y = catSpineSite x₀ (n + 1 + 1)
    · subst e2
      simp [hv', hvv'.symm, catSpineSite_ne_catTip]
    by_cases e3 : y = catTip x₀ (n + 1)
    · subst e3
      simp [ht, (catSpineSite_ne_catTip x₀ _ _).symm]
    simp [e1, e2, e3]

/-- The caterpillar connects its sites. -/
theorem bondConnects_catBonds (r : ℕ) (x₀ : Site) :
    bondConnects (catBonds r x₀) (catSites r x₀) := by
  have hspine : ∀ k, k ≤ r →
      (bondGraph (catBonds r x₀)).Reachable x₀ (catSpineSite x₀ k) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [catSpineSite_zero]
    | succ k ih =>
      intro hk
      have hadj := bondGraph_adj_of_mem (catSpine_mem_catBonds (Nat.lt_of_succ_le hk) x₀)
      rw [catSpine_far] at hadj
      exact (ih (Nat.le_of_succ_le hk)).trans hadj.reachable
  have hall : ∀ y ∈ catSites r x₀, (bondGraph (catBonds r x₀)).Reachable x₀ y := by
    intro y hy
    rcases mem_catSites.mp hy with ⟨k, hk, rfl⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩
    · exact hspine k (Nat.lt_succ_iff.mp hk)
    · have hadj := bondGraph_adj_of_mem (catLeg_mem_catBonds hk1 hk2 x₀)
      rcases catLeg_endpoints x₀ k with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h2, h1] at hadj
        exact (hspine k hk2.le).trans hadj.reachable
      · rw [h2, h1] at hadj
        exact (hspine k hk2.le).trans hadj.symm.reachable
  exact fun x hx y hy ↦ (hall x hx).symm.trans (hall y hy)

/-- **(U), existence.** The caterpillar with `r ≥ 1` spine bonds is an all-odd spanning tree of
its `2r` sites. -/
theorem isOddSpanTree_catBonds {r : ℕ} (hr : 1 ≤ r) (x₀ : Site) :
    IsOddSpanTree (catBonds r x₀) (catSites r x₀) :=
  ⟨bondConnects_catBonds r x₀, by rw [card_catSites hr, card_catBonds hr],
    oddSites_catBonds hr x₀⟩

/-- The sites met by the bonds of the caterpillar are the sites of the caterpillar. -/
theorem sitesOf_catBonds {r : ℕ} (hr : 1 ≤ r) (x₀ : Site) :
    sitesOf (catBonds r x₀) = catSites r x₀ :=
  sitesOf_eq_of_isOddSpanTree (isOddSpanTree_catBonds hr x₀)

/-- **No extra adjacency.** A bond of `ℤ³` both of whose ends are sites of the caterpillar is a
bond of the caterpillar (this is where the alternation of the legs is used). -/
theorem mem_catBonds_of_mem_catSites {r : ℕ} {x₀ : Site} {b : Bond}
    (h1 : b.1 ∈ catSites r x₀) (h2 : b.1 + unitVec b.2 ∈ catSites r x₀) :
    b ∈ catBonds r x₀ := by
  obtain ⟨y, d⟩ := b
  change y ∈ catSites r x₀ at h1
  change y + unitVec d ∈ catSites r x₀ at h2
  have hu : ∀ d j : Fin 3, unitVec d j = if j = d then 1 else 0 := fun d j ↦ by
    simp [unitVec, Pi.single_apply]
  have hd0 : d ≠ 0 := by
    rintro rfl
    have a := (catSites_coord h1).1
    have b := (catSites_coord h2).1
    rw [Pi.add_apply, hu] at b
    simp only [↓reduceIte] at b
    omega
  have hd : d = 1 ∨ d = 2 := by
    revert hd0
    fin_cases d <;> simp
  rcases mem_catSites.mp h1 with ⟨k, hk, rfl⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩ <;>
    rcases mem_catSites.mp h2 with ⟨k', hk', h⟩ | ⟨k', ⟨hk1', hk2'⟩, h⟩ <;>
    rcases hd with rfl | rfl
  · -- spine, spine, direction 1
    have e1 : x₀ 1 + (k' : ℤ) = x₀ 1 + k + 1 := by
      simpa [catSpineSite_apply, hu] using congrFun h 1
    exact catSpine_mem_catBonds (by omega) x₀
  · -- spine, spine, direction 2
    have e2 : x₀ 2 = x₀ 2 + 1 := by simpa [catSpineSite_apply, hu] using congrFun h 2
    omega
  · -- spine, tip, direction 1
    have e2 : x₀ 2 + (if Even k' then (-1 : ℤ) else 1) = x₀ 2 := by
      simpa [catSpineSite_apply, catTip_apply, hu] using congrFun h 2
    split_ifs at e2 <;> omega
  · -- spine, tip, direction 2
    have e1 : x₀ 1 + (k' : ℤ) = x₀ 1 + k := by
      simpa [catSpineSite_apply, catTip_apply, hu] using congrFun h 1
    have e2 : x₀ 2 + (if Even k' then (-1 : ℤ) else 1) = x₀ 2 + 1 := by
      simpa [catSpineSite_apply, catTip_apply, hu] using congrFun h 2
    have hkk : k' = k := by omega
    subst hkk
    split_ifs at e2 with hev
    · omega
    · have hleg : catLeg x₀ k' = (catSpineSite x₀ k', 2) := by simp [catLeg, hev]
      exact hleg ▸ catLeg_mem_catBonds hk1' hk2' x₀
  · -- tip, spine, direction 1
    have e2 : x₀ 2 = x₀ 2 + (if Even k then (-1 : ℤ) else 1) := by
      simpa [catSpineSite_apply, catTip_apply, hu] using congrFun h 2
    split_ifs at e2 <;> omega
  · -- tip, spine, direction 2
    have e2 : x₀ 2 = x₀ 2 + (if Even k then (-1 : ℤ) else 1) + 1 := by
      simpa [catSpineSite_apply, catTip_apply, hu] using congrFun h 2
    split_ifs at e2 with hev
    · have hleg : catLeg x₀ k = (catTip x₀ k, 2) := by simp [catLeg, catTip, hev]
      exact hleg ▸ catLeg_mem_catBonds hk1 hk2 x₀
    · omega
  · -- tip, tip, direction 1
    have e1 : x₀ 1 + (k' : ℤ) = x₀ 1 + k + 1 := by
      simpa [catSpineSite_apply, catTip_apply, hu] using congrFun h 1
    have e2 : x₀ 2 + (if Even k' then (-1 : ℤ) else 1) =
        x₀ 2 + (if Even k then (-1 : ℤ) else 1) := by
      simpa [catSpineSite_apply, catTip_apply, hu] using congrFun h 2
    have hkk : k' = k + 1 := by omega
    subst hkk
    rw [if_congr (Nat.even_add_one (n := k)) rfl rfl] at e2
    split_ifs at e2 <;> omega
  · -- tip, tip, direction 2
    have e2 : x₀ 2 + (if Even k' then (-1 : ℤ) else 1) =
        x₀ 2 + (if Even k then (-1 : ℤ) else 1) + 1 := by
      simpa [catSpineSite_apply, catTip_apply, hu] using congrFun h 2
    have e1 : x₀ 1 + (k' : ℤ) = x₀ 1 + k := by
      simpa [catSpineSite_apply, catTip_apply, hu] using congrFun h 1
    have hkk : k' = k := by omega
    subst hkk
    split_ifs at e2 <;> omega

/-- The bonds of `ℤ³` between sites of the caterpillar are exactly the bonds of the
caterpillar. -/
theorem bonds_catSites (r : ℕ) (x₀ : Site) : bonds (catSites r x₀) = catBonds r x₀ := by
  ext b
  rw [mem_bonds_iff]
  refine ⟨fun h ↦ mem_catBonds_of_mem_catSites h.1 h.2, fun hb ↦ ?_⟩
  rcases mem_catBonds.mp hb with ⟨k, hk, rfl⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩
  · exact ⟨catSpineSite_mem_catSites hk.le x₀,
      catSpine_far x₀ k ▸ catSpineSite_mem_catSites (Nat.succ_le_of_lt hk) x₀⟩
  · rcases catLeg_endpoints x₀ k with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2, h1]
      exact ⟨catSpineSite_mem_catSites hk2.le x₀, catTip_mem_catSites hk1 hk2 x₀⟩
    · rw [h2, h1]
      exact ⟨catTip_mem_catSites hk1 hk2 x₀, catSpineSite_mem_catSites hk2.le x₀⟩

/-- **(U), uniqueness.** The caterpillar is the only all-odd spanning tree of its set of sites
(true for every `r`; for `r = 0` there is none). -/
theorem eq_catBonds_of_isOddSpanTree {r : ℕ} {x₀ : Site} {J : Finset Bond}
    (h : IsOddSpanTree J (catSites r x₀)) : J = catBonds r x₀ := by
  have hsites := sitesOf_eq_of_isOddSpanTree h
  have hsub : J ⊆ catBonds r x₀ := fun b hb ↦
    mem_catBonds_of_mem_catSites (hsites ▸ (mem_sitesOf_iff J _).2 ⟨b, hb, Or.inl rfl⟩)
      (hsites ▸ (mem_sitesOf_iff J _).2 ⟨b, hb, Or.inr rfl⟩)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [catBonds_zero] at hsub ⊢
    exact Finset.subset_empty.mp hsub
  · refine Finset.eq_of_subset_of_card_le hsub ?_
    have h1 := h.2.1
    rw [card_catSites hr] at h1
    have h2 := card_catBonds hr x₀
    omega

/-! ### Position of the caterpillar -/

/-- A caterpillar based in the plane `x 0 = 0` lies in that plane. -/
theorem catSites_plane {r : ℕ} {x₀ : Site} (h0 : x₀ 0 = 0) :
    ∀ x ∈ catSites r x₀, x 0 = 0 :=
  fun _ hx ↦ (catSites_coord hx).1.trans h0

/-- A caterpillar based at a site `x₀` of the plane `x 0 = 0` with `0 ≤ x₀ 1`,
`x₀ 1 + r < W`, `1 ≤ x₀ 2` and `x₀ 2 + 1 < W'` lies in the cross-section `W × W'`. -/
theorem catSites_subset_crossSection {r W W' : ℕ} {x₀ : Site} (h0 : x₀ 0 = 0)
    (h1 : 0 ≤ x₀ 1) (h1' : x₀ 1 + r < W) (h2 : 1 ≤ x₀ 2) (h2' : x₀ 2 + 1 < W') :
    catSites r x₀ ⊆ crossSection W W' := by
  intro x hx
  obtain ⟨hx0, hx1, hx1', hx2, hx2'⟩ := catSites_coord hx
  rw [crossSection, mem_box_three_iff]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega⟩

/-! ### Adding the bonds of the next cubic vertex -/

/-- For a sub-bond-set `F` of the caterpillar with `n + 1` spine bonds, the end
`catSpineSite x₀ (n + 1)` of the spine is an odd site of `F` iff `F` contains the last spine
bond `catSpine x₀ n` (the only bond of the caterpillar at this site). -/
theorem mem_oddSites_catSpineSite_iff {n : ℕ} {x₀ : Site} {F : Finset Bond}
    (hF : F ⊆ catBonds (n + 1) x₀) :
    catSpineSite x₀ (n + 1) ∈ oddSites F ↔ catSpine x₀ n ∈ F := by
  have key : ∀ b ∈ catBonds (n + 1) x₀,
      (b.1 = catSpineSite x₀ (n + 1) ∨ b.1 + unitVec b.2 = catSpineSite x₀ (n + 1)) ↔
        b = catSpine x₀ n := by
    intro b hb
    constructor
    · rcases mem_catBonds.mp hb with ⟨k, hk, rfl⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩
      · rintro (h | h)
        · have := catSpineSite_injective x₀ h
          omega
        · rw [catSpine_far] at h
          have hkn : k = n := by
            have := catSpineSite_injective x₀ h
            omega
          rw [hkn]
      · rcases catLeg_endpoints x₀ k with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h2, h1]
          rintro (h | h)
          · have := catSpineSite_injective x₀ h
            omega
          · exact absurd h.symm (catSpineSite_ne_catTip x₀ (n + 1) k)
        · rw [h2, h1]
          rintro (h | h)
          · exact absurd h.symm (catSpineSite_ne_catTip x₀ (n + 1) k)
          · have := catSpineSite_injective x₀ h
            omega
    · rintro rfl
      exact Or.inr (catSpine_far x₀ n)
  have hfilter : F.filter (fun b ↦ b.1 = catSpineSite x₀ (n + 1) ∨
      b.1 + unitVec b.2 = catSpineSite x₀ (n + 1)) = F.filter (fun b ↦ b = catSpine x₀ n) :=
    Finset.filter_congr fun b hb ↦ key b (hF hb)
  rw [mem_oddSites, bondDegree, hfilter, Finset.filter_eq']
  split_ifs with h <;> simp [h]

/-- The cardinality of the symmetric difference of a set of sites with a pair `{a, b}` whose
second element is new: unchanged if `a` belongs to the set, two more otherwise. -/
theorem card_symmDiff_pair_of_notMem {A : Finset Site} {a b : Site} (hab : a ≠ b)
    (hb : b ∉ A) : (symmDiff A {a, b}).card = if a ∈ A then A.card else A.card + 2 := by
  have hinter : (A ∩ {a, b}).card = if a ∈ A then 1 else 0 := by
    split_ifs with ha
    · have : A ∩ {a, b} = {a} := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hy, rfl | rfl⟩
          · rfl
          · exact absurd hy hb
        · rintro rfl
          exact ⟨ha, Or.inl rfl⟩
      rw [this, Finset.card_singleton]
    · have : A ∩ {a, b} = ∅ := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false]
        rintro ⟨hy, rfl | rfl⟩
        · exact ha hy
        · exact hb hy
      rw [this, Finset.card_empty]
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have h1 := Finset.card_sdiff_add_card_inter A {a, b}
  have h2 := Finset.card_sdiff_add_card_inter {a, b} A
  rw [Finset.card_pair hab, Finset.inter_comm] at h2
  split_ifs at hinter ⊢ <;> omega

/-- Adding the leg at the spine site `n + 1` to a sub-bond-set `F` of the caterpillar with
`n + 1` spine bonds: the half-number of odd sites grows by `1` if `F` does not contain the last
spine bond, and does not change otherwise. -/
theorem card_oddSites_insert_catLeg {n : ℕ} {x₀ : Site} {F : Finset Bond}
    (hF : F ⊆ catBonds (n + 1) x₀) :
    (oddSites (insert (catLeg x₀ (n + 1)) F)).card / 2 =
      (oddSites F).card / 2 + if catSpine x₀ n ∈ F then 0 else 1 := by
  have hb : catLeg x₀ (n + 1) ∉ F := fun h ↦ catLeg_notMem_catBonds (n + 1) x₀ (hF h)
  have hsub : oddSites F ⊆ catSites (n + 1) x₀ := (oddSites_subset_sitesOf F).trans
    ((sitesOf_mono hF).trans (sitesOf_catBonds (Nat.succ_le_succ (Nat.zero_le n)) x₀).subset)
  have htip : catTip x₀ (n + 1) ∉ oddSites F := fun h ↦
    catTip_notMem_catSites (n + 1) x₀ (hsub h)
  have heven := card_oddSites_even F
  rw [Nat.even_iff] at heven
  rw [oddSites_insert F _ hb, catLeg_pair,
    card_symmDiff_pair_of_notMem (catSpineSite_ne_catTip x₀ _ _) htip]
  simp only [mem_oddSites_catSpineSite_iff hF]
  split_ifs <;> omega

/-- Adding the spine bond `n + 1` to a sub-bond-set `F` of the caterpillar with `n + 1` spine
bonds: the half-number of odd sites grows by `1` if `F` does not contain the spine bond `n`,
and does not change otherwise. -/
theorem card_oddSites_insert_catSpine {n : ℕ} {x₀ : Site} {F : Finset Bond}
    (hF : F ⊆ catBonds (n + 1) x₀) :
    (oddSites (insert (catSpine x₀ (n + 1)) F)).card / 2 =
      (oddSites F).card / 2 + if catSpine x₀ n ∈ F then 0 else 1 := by
  have hb : catSpine x₀ (n + 1) ∉ F := fun h ↦ catSpine_notMem_catBonds (n + 1) x₀ (hF h)
  have hsub : oddSites F ⊆ catSites (n + 1) x₀ := (oddSites_subset_sitesOf F).trans
    ((sitesOf_mono hF).trans (sitesOf_catBonds (Nat.succ_le_succ (Nat.zero_le n)) x₀).subset)
  have hnew : catSpineSite x₀ (n + 1 + 1) ∉ oddSites F := fun h ↦
    catSpineSite_notMem_catSites (Nat.lt_succ_self (n + 1)) x₀ (hsub h)
  have hne : catSpineSite x₀ (n + 1) ≠ catSpineSite x₀ (n + 1 + 1) := fun h ↦
    absurd (catSpineSite_injective x₀ h) (by omega)
  have heven := card_oddSites_even F
  rw [Nat.even_iff] at heven
  rw [oddSites_insert F _ hb, catSpine_far,
    show (catSpine x₀ (n + 1)).1 = catSpineSite x₀ (n + 1) from rfl,
    card_symmDiff_pair_of_notMem hne hnew]
  simp only [mem_oddSites_catSpineSite_iff hF]
  split_ifs <;> omega

/-- Adding both the leg at the spine site `n + 1` and the spine bond `n + 1` to a sub-bond-set
`F` of the caterpillar with `n + 1` spine bonds: the half-number of odd sites grows by `1`. -/
theorem card_oddSites_insert_catLeg_catSpine {n : ℕ} {x₀ : Site} {F : Finset Bond}
    (hF : F ⊆ catBonds (n + 1) x₀) :
    (oddSites (insert (catLeg x₀ (n + 1)) (insert (catSpine x₀ (n + 1)) F))).card / 2 =
      (oddSites F).card / 2 + 1 := by
  have hb : catSpine x₀ (n + 1) ∉ F := fun h ↦ catSpine_notMem_catBonds (n + 1) x₀ (hF h)
  have hl : catLeg x₀ (n + 1) ∉ insert (catSpine x₀ (n + 1)) F := by
    rw [Finset.mem_insert, not_or]
    exact ⟨(catSpine_ne_catLeg x₀ _ _).symm, fun h ↦ catLeg_notMem_catBonds (n + 1) x₀ (hF h)⟩
  have hsub : oddSites F ⊆ catSites (n + 1) x₀ := (oddSites_subset_sitesOf F).trans
    ((sitesOf_mono hF).trans (sitesOf_catBonds (Nat.succ_le_succ (Nat.zero_le n)) x₀).subset)
  have hnew : catSpineSite x₀ (n + 1 + 1) ∉ oddSites F := fun h ↦
    catSpineSite_notMem_catSites (Nat.lt_succ_self (n + 1)) x₀ (hsub h)
  have htip : catTip x₀ (n + 1) ∉ oddSites F := fun h ↦
    catTip_notMem_catSites (n + 1) x₀ (hsub h)
  have hne : catSpineSite x₀ (n + 1) ≠ catSpineSite x₀ (n + 1 + 1) := fun h ↦
    absurd (catSpineSite_injective x₀ h) (by omega)
  have htip' : catTip x₀ (n + 1) ∉
      symmDiff (oddSites F) {catSpineSite x₀ (n + 1), catSpineSite x₀ (n + 1 + 1)} := by
    rw [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
    rintro (⟨h, -⟩ | ⟨h | h, -⟩)
    · exact htip h
    · exact catSpineSite_ne_catTip x₀ _ _ h.symm
    · exact catSpineSite_ne_catTip x₀ _ _ h.symm
  have hv : catSpineSite x₀ (n + 1) ∈
      symmDiff (oddSites F) {catSpineSite x₀ (n + 1), catSpineSite x₀ (n + 1 + 1)} ↔
        catSpineSite x₀ (n + 1) ∉ oddSites F := by
    rw [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨-, h⟩ | ⟨-, h⟩)
      · exact absurd (Or.inl rfl) h
      · exact h
    · exact fun h ↦ Or.inr ⟨Or.inl rfl, h⟩
  have heven := card_oddSites_even F
  rw [Nat.even_iff] at heven
  rw [oddSites_insert _ _ hl, oddSites_insert F _ hb, catLeg_pair, catSpine_far,
    show (catSpine x₀ (n + 1)).1 = catSpineSite x₀ (n + 1) from rfl,
    card_symmDiff_pair_of_notMem (catSpineSite_ne_catTip x₀ _ _) htip',
    card_symmDiff_pair_of_notMem hne hnew]
  simp only [hv]
  split_ifs <;> omega

end Ising3D
