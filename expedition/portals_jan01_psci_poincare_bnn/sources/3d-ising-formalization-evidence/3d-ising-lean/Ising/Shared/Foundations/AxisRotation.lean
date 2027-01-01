import Ising.Shared.Lattice.Clusters.ClusterDefs
import Ising.Shared.Foundations.BoxSplit

/-!
# The quarter-turn about a lattice axis, acting on bonds

`rotSite k` is the rotation by `π/2` about the coordinate axis `k` through the origin, and
`rotBond k` its action on bonds.  The cube `axisCube k R` is invariant, and an even subgraph of
it that is invariant under the half-turn cannot contain the axis bond at the origin.
-/

namespace Ising3D

/-- Rotation by `π/2` about the axis `k`: `(x_{k+1}, x_{k+2}) ↦ (-x_{k+2}, x_{k+1})`. -/
def rotSite (k : Fin 3) (x : Site) : Site := fun c ↦
  if c = k then x k else if c = k + 1 then -x (k + 2) else x (k + 1)

/-- The action of the quarter-turn on bonds (a bond `(s, d)` joins `s` and `s + unitVec d`). -/
def rotBond (k : Fin 3) (b : Bond) : Bond :=
  if b.2 = k then (rotSite k b.1, k)
  else if b.2 = k + 1 then (rotSite k b.1, k + 2)
  else (rotSite k b.1 - unitVec (k + 1), k + 1)

/-- The cube `[-R, R]² × [-R, R + 1]` around the bond `(0, k)` (long side along the axis). -/
def axisCube (k : Fin 3) (R : ℕ) : Finset Site :=
  Fintype.piFinset fun c : Fin 3 ↦
    if c = k then Finset.Icc (-(R : ℤ)) (R + 1) else Finset.Icc (-(R : ℤ)) R

/-- Every direction is one of `k`, `k + 1`, `k + 2`. -/
theorem fin_three_eq_or (k d : Fin 3) : d = k ∨ d = k + 1 ∨ d = k + 2 := by
  fin_cases k <;> fin_cases d <;> decide

/-- A sum over `Fin 3` listed starting from `k`. -/
theorem sum_fin_three_rot (k : Fin 3) (f : Fin 3 → ℕ) :
    ∑ d, f d = f k + f (k + 1) + f (k + 2) := by
  fin_cases k <;> simp [Fin.sum_univ_three] <;> omega

/-- The quarter-turn is additive. -/
theorem rotSite_add (k : Fin 3) (x y : Site) :
    rotSite k (x + y) = rotSite k x + rotSite k y := by
  funext c
  simp only [rotSite, Pi.add_apply]
  split_ifs <;> ring

/-- The quarter-turn commutes with negation. -/
theorem rotSite_neg (k : Fin 3) (x : Site) : rotSite k (-x) = -rotSite k x := by
  funext c
  simp only [rotSite, Pi.neg_apply]
  split_ifs <;> ring

/-- The quarter-turn commutes with subtraction. -/
theorem rotSite_sub (k : Fin 3) (x y : Site) :
    rotSite k (x - y) = rotSite k x - rotSite k y := by
  rw [sub_eq_add_neg, rotSite_add, rotSite_neg, ← sub_eq_add_neg]

/-- The quarter-turn fixes the axis direction. -/
theorem rotSite_unitVec_self (k : Fin 3) : rotSite k (unitVec k) = unitVec k := by
  fin_cases k <;> funext c <;> fin_cases c <;> simp [rotSite, unitVec]

/-- The quarter-turn maps `e_{k+1}` to `e_{k+2}`. -/
theorem rotSite_unitVec_add_one (k : Fin 3) :
    rotSite k (unitVec (k + 1)) = unitVec (k + 2) := by
  fin_cases k <;> funext c <;> fin_cases c <;> simp [rotSite, unitVec]

/-- The quarter-turn maps `e_{k+2}` to `-e_{k+1}`. -/
theorem rotSite_unitVec_add_two (k : Fin 3) :
    rotSite k (unitVec (k + 2)) = -unitVec (k + 1) := by
  fin_cases k <;> funext c <;> fin_cases c <;> simp [rotSite, unitVec]

/-- The quarter-turn fixes the sites on the axis. -/
theorem rotSite_smul_unitVec_self (k : Fin 3) (z : ℤ) :
    rotSite k (z • unitVec k) = z • unitVec k := by
  fin_cases k <;> funext c <;> fin_cases c <;> simp [rotSite, unitVec]

/-- The quarter-turn has order four on sites. -/
theorem rotSite_four (k : Fin 3) (x : Site) :
    rotSite k (rotSite k (rotSite k (rotSite k x))) = x := by
  fin_cases k <;> funext c <;> fin_cases c <;> simp [rotSite]

/-- The quarter-turn is injective on sites. -/
theorem rotSite_injective (k : Fin 3) : Function.Injective (rotSite k) := by
  intro x y h
  rw [← rotSite_four k x, ← rotSite_four k y, h]

/-- The quarter-turn is surjective on sites. -/
theorem rotSite_surjective (k : Fin 3) : Function.Surjective (rotSite k) :=
  fun y ↦ ⟨rotSite k (rotSite k (rotSite k y)), rotSite_four k y⟩

/-- The quarter-turn on an axis bond. -/
theorem rotBond_self (k : Fin 3) (s : Site) : rotBond k (s, k) = (rotSite k s, k) := by
  simp [rotBond]

/-- The quarter-turn on a bond in direction `k + 1`. -/
theorem rotBond_add_one (k : Fin 3) (s : Site) :
    rotBond k (s, k + 1) = (rotSite k s, k + 2) := by
  simp [rotBond]

/-- The quarter-turn on a bond in direction `k + 2`. -/
theorem rotBond_add_two (k : Fin 3) (s : Site) :
    rotBond k (s, k + 2) = (rotSite k s - unitVec (k + 1), k + 1) := by
  simp [rotBond]

/-- The quarter-turn has order four on bonds. -/
theorem rotBond_iterate_four (k : Fin 3) (b : Bond) : (rotBond k)^[4] b = b := by
  obtain ⟨s, d⟩ := b
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
  rcases fin_three_eq_or k d with rfl | rfl | rfl
  · simp only [rotBond_self, rotSite_four]
  all_goals simp only [rotBond_add_one, rotBond_add_two, rotSite_sub, rotSite_four,
      rotSite_unitVec_add_one, rotSite_unitVec_add_two, sub_neg_eq_add, add_sub_cancel_right]

/-- The quarter-turn is injective on bonds. -/
theorem rotBond_injective (k : Fin 3) : Function.Injective (rotBond k) := by
  refine Function.LeftInverse.injective (g := (rotBond k)^[3]) fun b ↦ ?_
  rw [← Function.iterate_succ_apply]
  exact rotBond_iterate_four k b

/-- The two endpoints of `rotBond k b` are the images of the two endpoints of `b`. -/
theorem rotBond_endpoints (k : Fin 3) (b : Bond) :
    ((rotBond k b).1 = rotSite k b.1 ∧
      (rotBond k b).1 + unitVec (rotBond k b).2 = rotSite k (b.1 + unitVec b.2)) ∨
    ((rotBond k b).1 = rotSite k (b.1 + unitVec b.2) ∧
      (rotBond k b).1 + unitVec (rotBond k b).2 = rotSite k b.1) := by
  obtain ⟨s, d⟩ := b
  rcases fin_three_eq_or k d with rfl | rfl | rfl
  · left
    simp [rotBond_self, rotSite_add, rotSite_unitVec_self]
  · left
    simp [rotBond_add_one, rotSite_add, rotSite_unitVec_add_one]
  · right
    simp [rotBond_add_two, rotSite_add, rotSite_unitVec_add_two, sub_eq_add_neg]

/-- `rotBond k b` meets `rotSite k x` if and only if `b` meets `x`. -/
theorem rotBond_meets_iff (k : Fin 3) (b : Bond) (x : Site) :
    ((rotBond k b).1 = rotSite k x ∨ (rotBond k b).1 + unitVec (rotBond k b).2 = rotSite k x) ↔
      (b.1 = x ∨ b.1 + unitVec b.2 = x) := by
  rcases rotBond_endpoints k b with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [h2, h1, (rotSite_injective k).eq_iff, (rotSite_injective k).eq_iff]
  exact or_comm

/-- The degree of `rotSite k x` in the rotated bond set is the degree of `x`. -/
theorem bondDegree_image_rotBond (k : Fin 3) (E : Finset Bond) (x : Site) :
    bondDegree (E.image (rotBond k)) (rotSite k x) = bondDegree E x := by
  unfold bondDegree
  rw [Finset.filter_image, Finset.card_image_of_injective _ (rotBond_injective k)]
  exact congrArg Finset.card (Finset.filter_congr fun b _ ↦ rotBond_meets_iff k b x)

/-- The quarter-turn preserves evenness of bond sets. -/
theorem isEvenSet_image_rotBond (k : Fin 3) (E : Finset Bond) :
    IsEvenSet (E.image (rotBond k)) ↔ IsEvenSet E := by
  constructor
  · intro h x
    rw [← bondDegree_image_rotBond k E x]
    exact h _
  · intro h y
    obtain ⟨x, rfl⟩ := rotSite_surjective k y
    rw [bondDegree_image_rotBond]
    exact h x

/-- The quarter-turn maps the cube around the axis into itself. -/
theorem rotSite_mem_axisCube {k : Fin 3} {R : ℕ} {x : Site} (hx : x ∈ axisCube k R) :
    rotSite k x ∈ axisCube k R := by
  simp only [axisCube, Fintype.mem_piFinset] at hx ⊢
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  intro c
  fin_cases k <;> fin_cases c <;> simp_all [rotSite] <;> omega

/-- The bonds of the cube around the axis are invariant under the quarter-turn. -/
theorem image_rotBond_bonds_axisCube (k : Fin 3) (R : ℕ) :
    (bonds (axisCube k R)).image (rotBond k) = bonds (axisCube k R) := by
  apply Finset.eq_of_subset_of_card_le
  · intro b' hb'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hb'
    rw [mem_bonds_iff] at hb ⊢
    rcases rotBond_endpoints k b with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2, h1]
    · exact ⟨rotSite_mem_axisCube hb.1, rotSite_mem_axisCube hb.2⟩
    · exact ⟨rotSite_mem_axisCube hb.2, rotSite_mem_axisCube hb.1⟩
  · rw [Finset.card_image_of_injective _ (rotBond_injective k)]

/-- The quarter-turn fixes the axis bond at the origin. -/
theorem rotBond_origin (k : Fin 3) : rotBond k ((0 : Site), k) = ((0 : Site), k) := by
  have h := rotSite_smul_unitVec_self k 0
  rw [zero_smul] at h
  rw [rotBond_self, h]

/-- The degree of a site, as a sum over the six bonds that meet it. -/
theorem bondDegree_eq_sum_dir (E : Finset Bond) (x : Site) :
    bondDegree E x = ∑ d : Fin 3,
      ((if (x, d) ∈ E then 1 else 0) + (if (x - unitVec d, d) ∈ E then 1 else 0)) := by
  have hdisj : Disjoint (E.filter fun b ↦ b.1 = x)
      (E.filter fun b ↦ b.1 + unitVec b.2 = x) := by
    rw [Finset.disjoint_filter]
    rintro ⟨s, d⟩ _ rfl h
    have := congrFun h d
    simp [unitVec] at this
  have h1 : (E.filter fun b ↦ b.1 = x) =
      (Finset.univ.filter fun d ↦ (x, d) ∈ E).image fun d ↦ (x, d) := by
    ext ⟨s, d⟩
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨d, h, rfl, rfl⟩
    · rintro ⟨d', h, rfl, rfl⟩
      exact ⟨h, rfl⟩
  have h2 : (E.filter fun b ↦ b.1 + unitVec b.2 = x) =
      (Finset.univ.filter fun d ↦ (x - unitVec d, d) ∈ E).image
        fun d ↦ (x - unitVec d, d) := by
    ext ⟨s, d⟩
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨d, by rwa [add_sub_cancel_right], by rw [add_sub_cancel_right], rfl⟩
    · rintro ⟨d', h, rfl, rfl⟩
      exact ⟨h, sub_add_cancel _ _⟩
  unfold bondDegree
  rw [Finset.filter_or, Finset.card_union_of_disjoint hdisj, h1, h2,
    Finset.card_image_of_injective _ fun d d' h ↦ congrArg Prod.snd h,
    Finset.card_image_of_injective _ fun d d' h ↦ congrArg Prod.snd h,
    Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]

/-- An even subgraph of the cube that is invariant under the half-turn about the axis does not
contain the axis bond at the origin: its axis bonds would form an even subgraph of a path. -/
theorem origin_not_mem_of_image_rotBond_sq_eq (k : Fin 3) (R : ℕ) (E : Finset Bond)
    (hsub : E ⊆ bonds (axisCube k R)) (hE : IsEvenSet E)
    (hinv : E.image (rotBond k ∘ rotBond k) = E) : ((0 : Site), k) ∉ E := by
  have hT : ∀ b, rotBond k (rotBond k b) ∈ E ↔ b ∈ E := by
    intro b
    constructor
    · intro h
      have h' : rotBond k (rotBond k (rotBond k (rotBond k b))) ∈ E := by
        rw [← hinv]
        exact Finset.mem_image_of_mem (rotBond k ∘ rotBond k) h
      rwa [show rotBond k (rotBond k (rotBond k (rotBond k b))) = b from
        rotBond_iterate_four k b] at h'
    · intro h
      rw [← hinv]
      exact Finset.mem_image_of_mem (rotBond k ∘ rotBond k) h
  have hstep : ∀ z : ℤ, (z • unitVec k, k) ∈ E → ((z + 1) • unitVec k, k) ∈ E := by
    intro z hz
    by_contra hne
    have hak : (z + 1) • unitVec k - unitVec k = z • unitVec k := by
      rw [add_smul, one_smul, add_sub_cancel_right]
    have hRa : rotSite k (rotSite k ((z + 1) • unitVec k)) = (z + 1) • unitVec k := by
      rw [rotSite_smul_unitVec_self, rotSite_smul_unitVec_self]
    have h1 : ((z + 1) • unitVec k - unitVec (k + 1), k + 1) ∈ E ↔
        ((z + 1) • unitVec k, k + 1) ∈ E := by
      have := hT ((z + 1) • unitVec k, k + 1)
      rwa [rotBond_add_one, rotBond_add_two, hRa] at this
    have h2 : ((z + 1) • unitVec k - unitVec (k + 2), k + 2) ∈ E ↔
        ((z + 1) • unitVec k, k + 2) ∈ E := by
      have := hT ((z + 1) • unitVec k, k + 2)
      rwa [rotBond_add_two, rotBond_add_one, rotSite_sub, hRa, rotSite_unitVec_add_one] at this
    have hdeg := hE ((z + 1) • unitVec k)
    rw [bondDegree_eq_sum_dir, sum_fin_three_rot k, hak] at hdeg
    simp only [h1, h2, hz, hne] at hdeg
    by_cases hB : ((z + 1) • unitVec k, k + 1) ∈ E <;>
      by_cases hC : ((z + 1) • unitVec k, k + 2) ∈ E <;>
      simp only [hB, hC, ↓reduceIte, Nat.even_iff] at hdeg <;> omega
  intro h0
  have hall : ∀ n : ℕ, ((n : ℤ) • unitVec k, k) ∈ E := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      push_cast
      exact hstep _ ih
  have hmem := (mem_bonds_iff.1 (hsub (hall (R + 1)))).2
  simp only [axisCube, Fintype.mem_piFinset] at hmem
  have hk := hmem k
  simp [unitVec] at hk

end Ising3D
