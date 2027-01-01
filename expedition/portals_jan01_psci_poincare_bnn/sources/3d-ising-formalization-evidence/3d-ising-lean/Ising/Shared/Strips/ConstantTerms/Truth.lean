import Ising.Shared.Strips.ConstantTerms.Seq
import Ising.Shared.Strips.ConstantTerms.Free

/-!
# The signed free path sums as a represented state (stage E2a)

Fix the start configuration `c` of `n` labelled particles. For a number `v` of vertical steps
and a row vector `ρ`, `hopCT_state K c v ρ` is the state (levels indexed by the number `h` of
horizontal steps) built by the transfer recursion

* `v = 0`: the resolvent of the point state `s^{x(c)}` if `ρ` is the row vector of `c`
  (and of `0` otherwise);
* `v + 1`: the resolvent of the sum, over the label `i` and the direction (north/south) of the
  last vertical step, of the Jordan–Wigner sign operator applied to the state of `v` and of the
  rows before that step.

The Jordan–Wigner sign of a vertical step of the label `i` is a product over the labels `j` of
signs of half-spaces `±(x_j - x_i) ≥ 1` (which `j` are relevant, and with which sign, is
determined by the rows): `hopCT_lamN`, `hopCT_lamS`, `hopCT_jwN`, `hopCT_jwS`.

* `hopCT_spec_state`: at `u = 1` the level `h` of `hopCT_state K c v ρ` is
  `x ↦ hopFreeSum h v c (x, ρ)`.
* `hopCT_repr_state`: the state is represented by a constant term of a rational element.
* `hopCT_seq_freeSum`: `h ↦ Σ_{t ∈ ℤ} hopFreeSum h v c (e + (t, 0))` is a sequence of row sums
  of a constant term of a rational element (the consumer statement of stage E2a).
-/

noncomputable section

open Finset

namespace Ising3D

variable {n : ℕ}

/-! ### Configurations by positions and rows -/

/-- The configuration with positions `x` and rows `ρ`. -/
def hopCT_cfg (x ρ : Fin n → ℤ) : Fin n → ℤ × ℤ := fun i ↦ (x i, ρ i)

/-- A configuration is determined by its positions and rows. -/
theorem hopCT_cfg_eq_iff (c : Fin n → ℤ × ℤ) (x ρ : Fin n → ℤ) :
    c = hopCT_cfg x ρ ↔ (fun i ↦ (c i).1) = x ∧ ρ = fun i ↦ (c i).2 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- A horizontal unit translation of the label `i`. -/
theorem hopCT_cfg_sub_fst (x ρ : Fin n → ℤ) (i : Fin n) :
    hopCT_cfg x ρ - Pi.single i ((1, 0) : ℤ × ℤ) = hopCT_cfg (x - Pi.single i 1) ρ := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [hopCT_cfg]
  · simp [hopCT_cfg, Pi.single_eq_of_ne hj]

/-- A horizontal unit translation of the label `i`, other direction. -/
theorem hopCT_cfg_add_fst (x ρ : Fin n → ℤ) (i : Fin n) :
    hopCT_cfg x ρ + Pi.single i ((1, 0) : ℤ × ℤ) = hopCT_cfg (x + Pi.single i 1) ρ := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [hopCT_cfg]
  · simp [hopCT_cfg, Pi.single_eq_of_ne hj]

/-- A vertical unit translation of the label `i`. -/
theorem hopCT_cfg_sub_snd (x ρ : Fin n → ℤ) (i : Fin n) :
    hopCT_cfg x ρ - Pi.single i ((0, 1) : ℤ × ℤ) = hopCT_cfg x (ρ - Pi.single i 1) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [hopCT_cfg]
  · simp [hopCT_cfg, Pi.single_eq_of_ne hj]

/-- A vertical unit translation of the label `i`, other direction. -/
theorem hopCT_cfg_add_snd (x ρ : Fin n → ℤ) (i : Fin n) :
    hopCT_cfg x ρ + Pi.single i ((0, 1) : ℤ × ℤ) = hopCT_cfg x (ρ + Pi.single i 1) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [hopCT_cfg]
  · simp [hopCT_cfg, Pi.single_eq_of_ne hj]

/-! ### The Jordan–Wigner signs as products of signs of half-spaces -/

/-- The linear form of the positions whose half-space `≥ 1` carries the sign `-1` contributed
by the label `j` to a step north of the label `i`, in rows `ρ` (before the step): `x_j - x_i`
if `j` is in the row of `i`, `x_i - x_j` if `j` is in the row above, `0` otherwise. -/
def hopCT_lamN (ρ : Fin n → ℤ) (i j : Fin n) : (Fin n → ℤ) →+ ℤ :=
  if ρ j = ρ i then
    Pi.evalAddMonoidHom (fun _ : Fin n ↦ ℤ) j - Pi.evalAddMonoidHom (fun _ : Fin n ↦ ℤ) i
  else if ρ j = ρ i + 1 then
    Pi.evalAddMonoidHom (fun _ : Fin n ↦ ℤ) i - Pi.evalAddMonoidHom (fun _ : Fin n ↦ ℤ) j
  else 0

/-- The same for a step south: `x_i - x_j` if `j` is in the row of `i`, `x_j - x_i` if `j` is
in the row below, `0` otherwise. -/
def hopCT_lamS (ρ : Fin n → ℤ) (i j : Fin n) : (Fin n → ℤ) →+ ℤ :=
  if ρ j = ρ i then
    Pi.evalAddMonoidHom (fun _ : Fin n ↦ ℤ) i - Pi.evalAddMonoidHom (fun _ : Fin n ↦ ℤ) j
  else if ρ j = ρ i - 1 then
    Pi.evalAddMonoidHom (fun _ : Fin n ↦ ℤ) j - Pi.evalAddMonoidHom (fun _ : Fin n ↦ ℤ) i
  else 0

/-- The half-space of `hopCT_lamN` is the condition of the Jordan–Wigner sign of a step
north. -/
theorem hopCT_one_le_lamN (ρ x : Fin n → ℤ) (i j : Fin n) :
    1 ≤ hopCT_lamN ρ i j x ↔
      (ρ j = ρ i ∧ x i < x j) ∨ (ρ j = ρ i + 1 ∧ x j < x i) := by
  unfold hopCT_lamN
  split_ifs with h1 h2
  · simp only [AddMonoidHom.sub_apply, Pi.evalAddMonoidHom_apply]
    omega
  · simp only [AddMonoidHom.sub_apply, Pi.evalAddMonoidHom_apply]
    omega
  · simp only [AddMonoidHom.zero_apply]
    omega

/-- The half-space of `hopCT_lamS` is the condition of the Jordan–Wigner sign of a step
south. -/
theorem hopCT_one_le_lamS (ρ x : Fin n → ℤ) (i j : Fin n) :
    1 ≤ hopCT_lamS ρ i j x ↔
      (ρ j = ρ i ∧ x j < x i) ∨ (ρ j = ρ i - 1 ∧ x i < x j) := by
  unfold hopCT_lamS
  split_ifs with h1 h2
  · simp only [AddMonoidHom.sub_apply, Pi.evalAddMonoidHom_apply]
    omega
  · simp only [AddMonoidHom.sub_apply, Pi.evalAddMonoidHom_apply]
    omega
  · simp only [AddMonoidHom.zero_apply]
    omega

section ops

variable {K : Type*} [CommRing K]

/-- The `u`-weighted Jordan–Wigner sign of a step north of the label `i` in rows `ρ`. -/
def hopCT_jwN (ρ : Fin n → ℤ) (i : Fin n) (g : (Fin n → ℤ) × ℕ →₀ K) :
    (Fin n → ℤ) × ℕ →₀ K :=
  hopCT_sgnList (((List.finRange n).map fun j ↦ hopCT_lamN ρ i j).map
    fun l : (Fin n → ℤ) →+ ℤ ↦ (⇑l : (Fin n → ℤ) → ℤ)) g

/-- The `u`-weighted Jordan–Wigner sign of a step south of the label `i` in rows `ρ`. -/
def hopCT_jwS (ρ : Fin n → ℤ) (i : Fin n) (g : (Fin n → ℤ) × ℕ →₀ K) :
    (Fin n → ℤ) × ℕ →₀ K :=
  hopCT_sgnList (((List.finRange n).map fun j ↦ hopCT_lamS ρ i j).map
    fun l : (Fin n → ℤ) →+ ℤ ↦ (⇑l : (Fin n → ℤ) → ℤ)) g

/-- At `u = 1`, `hopCT_jwN` multiplies by the Jordan–Wigner sign of the step north. -/
theorem hopCT_spec_jwN (ρ : Fin n → ℤ) (i : Fin n) (g : (Fin n → ℤ) × ℕ →₀ K)
    (x : Fin n → ℤ) :
    hopCT_spec (hopCT_jwN ρ i g) x =
      ((hopJW (hopCT_cfg x ρ) (i, HopDir.north) : ℤ) : K) * hopCT_spec g x := by
  rw [hopCT_jwN, hopCT_spec_sgnList, List.map_map, List.map_map, ← List.ofFn_eq_map,
    List.prod_ofFn, hopJW_north, Int.cast_prod]
  refine congrArg (· * _) (Finset.prod_congr rfl fun j _ ↦ ?_)
  have hiff : 1 ≤ hopCT_lamN ρ i j x ↔
      ((hopCT_cfg x ρ j).2 = (hopCT_cfg x ρ i).2 ∧
          (hopCT_cfg x ρ i).1 < (hopCT_cfg x ρ j).1) ∨
        ((hopCT_cfg x ρ j).2 = (hopCT_cfg x ρ i).2 + 1 ∧
          (hopCT_cfg x ρ j).1 < (hopCT_cfg x ρ i).1) := hopCT_one_le_lamN ρ x i j
  simp only [Function.comp_apply]
  by_cases hc : 1 ≤ hopCT_lamN ρ i j x
  · simp only [hc, hiff.mp hc, ↓reduceIte, Int.cast_neg, Int.cast_one]
  · simp only [hc, (not_congr hiff).mp hc, ↓reduceIte, Int.cast_one]

/-- At `u = 1`, `hopCT_jwS` multiplies by the Jordan–Wigner sign of the step south. -/
theorem hopCT_spec_jwS (ρ : Fin n → ℤ) (i : Fin n) (g : (Fin n → ℤ) × ℕ →₀ K)
    (x : Fin n → ℤ) :
    hopCT_spec (hopCT_jwS ρ i g) x =
      ((hopJW (hopCT_cfg x ρ) (i, HopDir.south) : ℤ) : K) * hopCT_spec g x := by
  rw [hopCT_jwS, hopCT_spec_sgnList, List.map_map, List.map_map, ← List.ofFn_eq_map,
    List.prod_ofFn, hopJW_south, Int.cast_prod]
  refine congrArg (· * _) (Finset.prod_congr rfl fun j _ ↦ ?_)
  have hiff : 1 ≤ hopCT_lamS ρ i j x ↔
      ((hopCT_cfg x ρ j).2 = (hopCT_cfg x ρ i).2 ∧
          (hopCT_cfg x ρ j).1 < (hopCT_cfg x ρ i).1) ∨
        ((hopCT_cfg x ρ j).2 = (hopCT_cfg x ρ i).2 - 1 ∧
          (hopCT_cfg x ρ i).1 < (hopCT_cfg x ρ j).1) := hopCT_one_le_lamS ρ x i j
  simp only [Function.comp_apply]
  by_cases hc : 1 ≤ hopCT_lamS ρ i j x
  · simp only [hc, hiff.mp hc, ↓reduceIte, Int.cast_neg, Int.cast_one]
  · simp only [hc, (not_congr hiff).mp hc, ↓reduceIte, Int.cast_one]

/-- `hopCT_jwN` preserves representability. -/
theorem hopCT_repr_jwN (ρ : Fin n → ℤ) (i : Fin n) {Φ : ℕ → ((Fin n → ℤ) × ℕ →₀ K)}
    (hΦ : hopCT_repr Φ) : hopCT_repr fun h ↦ hopCT_jwN ρ i (Φ h) :=
  hopCT_repr_sgnList _ hΦ

/-- `hopCT_jwS` preserves representability. -/
theorem hopCT_repr_jwS (ρ : Fin n → ℤ) (i : Fin n) {Φ : ℕ → ((Fin n → ℤ) × ℕ →₀ K)}
    (hΦ : hopCT_repr Φ) : hopCT_repr fun h ↦ hopCT_jwS ρ i (Φ h) :=
  hopCT_repr_sgnList _ hΦ

end ops

/-! ### The state of the free paths -/

section state

variable (K : Type*) [CommRing K]

/-- The inhomogeneous term of the transfer recursion for `v = 0`: the point state at the
positions of `c` if `ρ` is the row vector of `c`. -/
def hopCT_init (c : Fin n → ℤ × ℤ) (ρ : Fin n → ℤ) (h : ℕ) : (Fin n → ℤ) × ℕ →₀ K :=
  if h = 0 ∧ ρ = (fun i ↦ (c i).2) then Finsupp.single ((fun i ↦ (c i).1), 0) 1 else 0

/-- The state of the signed free labelled paths from `c` with `v` vertical steps that end in
the rows `ρ`: level `h` collects the paths with `h` horizontal steps, by final positions (and
with the auxiliary weights `u`). See `hopCT_spec_state`. -/
def hopCT_state (c : Fin n → ℤ × ℤ) : ℕ → (Fin n → ℤ) → ℕ → ((Fin n → ℤ) × ℕ →₀ K)
  | 0, ρ => hopCT_res (hopCT_init K c ρ)
  | v + 1, ρ => hopCT_res fun h ↦ ∑ i : Fin n,
      (hopCT_jwN (ρ - Pi.single i 1) i (hopCT_state c v (ρ - Pi.single i 1) h) +
        hopCT_jwS (ρ + Pi.single i 1) i (hopCT_state c v (ρ + Pi.single i 1) h))

/-- At `u = 1` the initial term is the free sum without steps. -/
theorem hopCT_spec_init (c : Fin n → ℤ × ℤ) (ρ : Fin n → ℤ) (h : ℕ) (x : Fin n → ℤ) :
    hopCT_spec (hopCT_init K c ρ h) x =
      if h = 0 then ((hopFreeSum 0 0 c (hopCT_cfg x ρ) : ℤ) : K) else 0 := by
  classical
  rw [hopCT_init, hopCT_freeSum_zero_zero]
  by_cases hh : h = 0
  · by_cases hρ : ρ = fun i ↦ (c i).2
    · simp only [hh, hρ, and_self, ↓reduceIte, hopCT_spec_single, hopCT_cfg_eq_iff, and_true,
        Int.cast_ite, Int.cast_one, Int.cast_zero]
    · simp only [hh, hρ, and_false, ↓reduceIte, map_zero, Finsupp.coe_zero, Pi.zero_apply,
        hopCT_cfg_eq_iff, Int.cast_zero]
  · simp only [hh, false_and, ↓reduceIte, map_zero, Finsupp.coe_zero, Pi.zero_apply]

/-- **The state computes the signed free path sums.** At `u = 1`, the level `h` of
`hopCT_state K c v ρ` is the function `x ↦ hopFreeSum h v c (x, ρ)`. -/
theorem hopCT_spec_state (c : Fin n → ℤ × ℤ) (v : ℕ) :
    ∀ (ρ : Fin n → ℤ) (h : ℕ) (x : Fin n → ℤ),
      hopCT_spec (hopCT_state K c v ρ h) x = ((hopFreeSum h v c (hopCT_cfg x ρ) : ℤ) : K) := by
  induction v with
  | zero =>
    intro ρ h
    induction h with
    | zero =>
      intro x
      rw [hopCT_state, hopCT_res_zero, hopCT_spec_init]
      simp only [↓reduceIte]
    | succ h ih =>
      intro x
      rw [hopCT_state, hopCT_spec_res_succ, hopCT_spec_init, ← hopCT_state,
        hopCT_freeSum_rec (h + 1) 0 c _ (by omega)]
      simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, add_zero, Nat.add_sub_cancel,
        Int.cast_sum, Int.cast_add, hopCT_cfg_sub_fst, hopCT_cfg_add_fst, ih]
  | succ v ihv =>
    intro ρ h
    have hinner : ∀ (h : ℕ) (x : Fin n → ℤ), hopCT_spec (∑ i : Fin n,
        (hopCT_jwN (ρ - Pi.single i 1) i (hopCT_state K c v (ρ - Pi.single i 1) h) +
          hopCT_jwS (ρ + Pi.single i 1) i (hopCT_state K c v (ρ + Pi.single i 1) h))) x =
        ((∑ i : Fin n,
          (hopJW (hopCT_cfg x ρ - Pi.single i (0, 1)) (i, HopDir.north) *
              hopFreeSum h v c (hopCT_cfg x ρ - Pi.single i (0, 1)) +
            hopJW (hopCT_cfg x ρ + Pi.single i (0, 1)) (i, HopDir.south) *
              hopFreeSum h v c (hopCT_cfg x ρ + Pi.single i (0, 1))) : ℤ) : K) := by
      intro h x
      rw [map_sum, Finsupp.finsetSum_apply, Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_add, Finsupp.add_apply, hopCT_spec_jwN, hopCT_spec_jwS, ihv, ihv,
        hopCT_cfg_sub_snd, hopCT_cfg_add_snd]
      push_cast
      rfl
    induction h with
    | zero =>
      intro x
      rw [hopCT_state, hopCT_res_zero, hinner, hopCT_freeSum_rec 0 (v + 1) c _ (by omega)]
      simp only [↓reduceIte, Nat.succ_ne_zero, zero_add, Nat.add_sub_cancel]
    | succ h ih =>
      intro x
      rw [hopCT_state, hopCT_spec_res_succ, hinner, ← hopCT_state,
        hopCT_freeSum_rec (h + 1) (v + 1) c _ (by omega)]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Int.cast_add, Int.cast_sum,
        hopCT_cfg_sub_fst, hopCT_cfg_add_fst, ih]
      rw [add_comm]

/-- The state of the free paths is represented by a constant term of a rational element. -/
theorem hopCT_repr_state (c : Fin n → ℤ × ℤ) (v : ℕ) :
    ∀ ρ : Fin n → ℤ, hopCT_repr (hopCT_state K c v ρ) := by
  induction v with
  | zero =>
    intro ρ
    rw [hopCT_state]
    refine hopCT_repr_res ?_
    by_cases hρ : ρ = fun i ↦ (c i).2
    · refine hopCT_repr_congr (fun h ↦ ?_) (hopCT_repr_delta (K := K) fun i ↦ (c i).1)
      simp only [hopCT_init, hρ, and_true]
    · refine hopCT_repr_congr (fun h ↦ ?_) (hopCT_repr_zero (K := K) (n := n))
      simp only [hopCT_init, hρ, and_false, ↓reduceIte]
  | succ v ih =>
    intro ρ
    rw [hopCT_state]
    exact hopCT_repr_res (hopCT_repr_sum Finset.univ _ fun i _ ↦
      hopCT_repr_add (hopCT_repr_jwN _ i (ih _)) (hopCT_repr_jwS _ i (ih _)))

/-- **Stage E2a, consumer statement.** For `n ≥ 1` labels, a start configuration `c`, an end
configuration `e` and a number `v` of vertical steps, the sequence
`h ↦ Σ_{t ∈ ℤ} hopFreeSum h v c (e + (t, 0))` (signed labelled free paths with `h` horizontal
steps, summed over the horizontal translations of the end configuration) is the sequence of the
row sums at `u = 1` of the constant term of a rational element of `K[w^{±1}]⟦y, u⟧`. -/
theorem hopCT_seq_freeSum (hn : 0 < n) (v : ℕ) (c e : Fin n → ℤ × ℤ) :
    hopCT_seq fun h ↦ ∑ᶠ t : ℤ, ((hopFreeSum h v c fun i ↦ e i + (t, 0) : ℤ) : K) := by
  refine hopCT_seq_congr (fun h ↦ finsum_congr fun t ↦ ?_)
    (hopCT_seq_line hn (hopCT_repr_state K c v fun i ↦ (e i).2) fun i ↦ (e i).1)
  rw [hopCT_spec_state]
  have he : hopCT_cfg (fun i ↦ (e i).1 + t) (fun i ↦ (e i).2) = fun i ↦ e i + (t, 0) := by
    funext i
    exact Prod.ext rfl (add_zero _).symm
  rw [he]

end state

end Ising3D
