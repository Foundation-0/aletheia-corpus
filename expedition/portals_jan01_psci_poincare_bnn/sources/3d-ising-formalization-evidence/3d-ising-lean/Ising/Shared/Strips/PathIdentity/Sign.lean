import Ising.Shared.Foundations.Prelude

/-!
# Inversion signs of labelled families in a linear order

Sign bookkeeping for the hop identity (`HopInvMain.lean`), for a family of keys
`k : Fin n → K` in a linear order `K` (later: the row-major keys of a labelled configuration).

* `hopInvSign k` is the inversion sign `(-1) ^ #{a < b : k b ≤ k a}` of the family.
* `hopKeySign k i q` is `(-1) ^ #{j : k j lies strictly between k i and q}`.
* `hopInvSign_update`: replacing the key of the label `i` by a new key `q` multiplies the
  inversion sign by `hopKeySign k i q`, provided no other label has the key `k i` or `q`.
* `hopKeySign_comp_perm`: `hopKeySign` is compatible with relabelling.
* `hopInvSign_comp_perm`: for a strictly increasing family `b`, the inversion sign of `b ∘ π`
  is the sign of the permutation `π`.
* `hopAltEnd b e` is `Σ_π sgn π · [e = b ∘ π]`; it is alternating in `e` (`hopAltEnd_comp`) and
  equals the inversion sign of `e` when `e` is a bijection onto the points of `b`
  (`hopAltEnd_eq`).
-/

open Finset

namespace Ising3D

variable {K : Type*} [LinearOrder K] {n : ℕ}

/-- The inversion sign of a family of keys: one factor `-1` for every pair of labels `a < b`
whose keys are not in increasing order. -/
def hopInvSign (k : Fin n → K) : ℤ :=
  ∏ a, ∏ b, if a < b ∧ k b ≤ k a then -1 else 1

/-- The sign `(-1) ^ m`, where `m` is the number of labels whose key lies strictly between
the key of the label `i` and the key `q`. -/
def hopKeySign (k : Fin n → K) (i : Fin n) (q : K) : ℤ :=
  ∏ j, if (k i < k j ∧ k j < q) ∨ (q < k j ∧ k j < k i) then -1 else 1

/-- `hopKeySign` is a sign: its square is `1`. -/
theorem hopKeySign_mul_self (k : Fin n → K) (i : Fin n) (q : K) :
    hopKeySign k i q * hopKeySign k i q = 1 := by
  unfold hopKeySign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  split_ifs <;> norm_num

/-- Relabelling: the sign `hopKeySign` of the relabelled family at `i` is the sign of the
original family at `σ i`. -/
theorem hopKeySign_comp_perm (k : Fin n → K) (σ : Equiv.Perm (Fin n)) (i : Fin n) (q : K) :
    hopKeySign (k ∘ σ) i q = hopKeySign k (σ i) q :=
  Equiv.prod_comp σ fun j ↦
    if (k (σ i) < k j ∧ k j < q) ∨ (q < k j ∧ k j < k (σ i)) then (-1 : ℤ) else 1

/-- Moving the key of the label `i` to `q` multiplies the inversion sign by the sign of the
number of keys strictly between the old and the new key, provided no other label has the old
or the new key. -/
theorem hopInvSign_update (k : Fin n → K) (i : Fin n) (q : K)
    (h : ∀ j, j ≠ i → k j ≠ k i ∧ k j ≠ q) :
    hopInvSign (Function.update k i q) = hopKeySign k i q * hopInvSign k := by
  set β : Fin n → ℤ := fun j ↦
    if (k i < k j ∧ k j < q) ∨ (q < k j ∧ k j < k i) then -1 else 1 with hβ
  have key : ∀ a b : Fin n,
      (if a < b ∧ Function.update k i q b ≤ Function.update k i q a then (-1 : ℤ) else 1) =
        ((if a = i then (if i < b then β b else 1) else 1) *
          (if b = i then (if a < i then β a else 1) else 1)) *
        (if a < b ∧ k b ≤ k a then -1 else 1) := by
    intro a b
    by_cases hab : a < b
    · by_cases ha : a = i
      · subst ha
        have hb : b ≠ a := hab.ne'
        obtain ⟨h1, h2⟩ := h b hb
        simp only [Function.update_self, Function.update_of_ne hb, hab, true_and, ↓reduceIte,
          hb, mul_one, hβ]
        rcases lt_or_gt_of_ne h1 with h1 | h1 <;> rcases lt_or_gt_of_ne h2 with h2 | h2 <;>
          simp [h1, h2, h1.le, h2.le, h1.not_gt, h2.not_gt, h1.not_ge, h2.not_ge]
      · by_cases hb : b = i
        · subst hb
          obtain ⟨h1, h2⟩ := h a ha
          simp only [Function.update_self, Function.update_of_ne ha, hab, true_and, ↓reduceIte,
            ha, one_mul, hβ]
          rcases lt_or_gt_of_ne h1 with h1 | h1 <;> rcases lt_or_gt_of_ne h2 with h2 | h2 <;>
            simp [h1, h2, h1.le, h2.le, h1.not_gt, h2.not_gt, h1.not_ge, h2.not_ge]
        · simp [ha, hb]
    · by_cases ha : a = i
      · subst ha
        simp [hab]
      · by_cases hb : b = i
        · subst hb
          simp [hab, ha]
        · simp [hab, ha, hb]
  have e1 : ∏ a : Fin n, ∏ b : Fin n, (if a = i then (if i < b then β b else 1) else 1) =
      ∏ b, if i < b then β b else 1 := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro a _ ha
      simp [ha]
    · simp
  have e2 : ∏ a : Fin n, ∏ b : Fin n, (if b = i then (if a < i then β a else 1) else 1) =
      ∏ a, if a < i then β a else 1 := by
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    simp
  unfold hopInvSign hopKeySign
  simp_rw [key, Finset.prod_mul_distrib]
  rw [e1, e2, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [hij, hij.not_gt, hβ]
  · simp
  · simp [hij, hij.not_gt, hβ]

/-- For a strictly increasing family `b`, the inversion sign of `b ∘ π` is the sign of `π`. -/
theorem hopInvSign_comp_perm (b : Fin n → K) (hb : StrictMono b) (π : Equiv.Perm (Fin n)) :
    hopInvSign (b ∘ π) = ((Equiv.Perm.sign π : ℤˣ) : ℤ) := by
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi, Units.coe_prod]
  unfold hopInvSign
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [Units.coe_prod, ← Finset.filter_lt_eq_Ioi, Finset.prod_filter]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  by_cases hac : a < c
  · by_cases hπ : π a < π c
    · simp [hac, hπ, (hb hπ).not_ge]
    · have hle : π c ≤ π a := not_lt.mp hπ
      simp [hac, hπ, hb.monotone hle]
  · simp [hac]

variable {V : Type*} [DecidableEq V]

/-- The alternating end weight `Σ_π sgn π · [e = b ∘ π]`: the sign of the permutation that
carries the labelling `b` to the labelling `e`, and `0` if there is none. -/
def hopAltEnd (b e : Fin n → V) : ℤ :=
  ∑ π : Equiv.Perm (Fin n), if e = b ∘ π then ((Equiv.Perm.sign π : ℤˣ) : ℤ) else 0

/-- `hopAltEnd` is alternating in the final labelling. -/
theorem hopAltEnd_comp (b e : Fin n → V) (σ : Equiv.Perm (Fin n)) :
    hopAltEnd b (e ∘ σ) = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * hopAltEnd b e := by
  unfold hopAltEnd
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulRight σ)]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hiff : (e ∘ σ = b ∘ ⇑(π * σ)) ↔ e = b ∘ π := by
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc]
    exact σ.surjective.injective_comp_right.eq_iff
  simp only [Equiv.coe_mulRight, hiff, Equiv.Perm.sign_mul, Units.val_mul]
  split_ifs <;> ring

/-- For an injective labelling `e` and a labelling `b` with strictly increasing keys, the
alternating end weight is the inversion sign of the keys of `e` if `e` and `b` have the same
points, and `0` otherwise. -/
theorem hopAltEnd_eq (κ : V → K) (b : Fin n → V) (hb : StrictMono (κ ∘ b)) (e : Fin n → V)
    (he : Function.Injective e) :
    hopAltEnd b e = if univ.image e = univ.image b then hopInvSign (κ ∘ e) else 0 := by
  have hbinj : Function.Injective b := fun x y hxy ↦ hb.injective (congrArg κ hxy)
  split_ifs with him
  · have hmem : ∀ i, ∃ j, b j = e i := fun i ↦ by
      have hi : e i ∈ univ.image b := him ▸ Finset.mem_image_of_mem e (Finset.mem_univ i)
      simpa using hi
    choose f hf using hmem
    have hfinj : Function.Injective f := fun x y hxy ↦ he (by rw [← hf x, ← hf y, hxy])
    let π : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    have hπ : e = b ∘ π := funext fun i ↦ (hf i).symm
    unfold hopAltEnd
    rw [Finset.sum_eq_single π]
    · simp only [hπ, ↓reduceIte]
      rw [← Function.comp_assoc, hopInvSign_comp_perm _ hb]
    · intro π' _ hne
      have hne' : ¬ e = b ∘ π' := fun h' ↦ hne (Equiv.ext fun i ↦
        hbinj ((congrFun h' i).symm.trans (congrFun hπ i)))
      simp only [hne', ↓reduceIte]
    · simp
  · unfold hopAltEnd
    refine Finset.sum_eq_zero fun π _ ↦ ?_
    have hne : ¬ e = b ∘ π := by
      rintro rfl
      apply him
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨π i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨π.symm j, by simpa using hj⟩⟩
    simp only [hne, ↓reduceIte]

end Ising3D
