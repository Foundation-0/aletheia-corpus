import Ising.Shared.Lattice.Periods.CubicPhiWalks

/-!
# Rotations of words, periods and primitive roots

For a word `w : Fin n → S` let `ρ w = w ∘ finRotate n` be its cyclic rotation
(`combR_neckRot`), so that `(ρ^k w)_i = w_{(i + k) mod n}` (`combR_neckRot_iterate_apply`). The
period of `w` is its minimal period under `ρ`; it is positive and divides `n`
(`combR_neck_period_pos`, `combR_neck_period_dvd`), and it equals `n` exactly when no rotation
`ρ^k`, `0 < k < n`, fixes `w` (`combR_neck_period_eq_iff`). This file proves:

* `combR_neck_card_dvd`: `n` divides the number of words of length `n` and period `n`
  (primitive words) satisfying any rotation-invariant condition, since the rotation class of a
  primitive word has exactly `n` elements;
* `combR_neck_card_balanced`: for a weight `σ : S → ℤ³`, the number of words of length `n ≥ 1`
  with total weight zero is the sum over the divisors `d ∣ n` of the number of primitive words
  of length `d` with total weight zero: a word of period `d` is the `n / d`-th power of its
  prefix of length `d`, which is primitive.
-/

namespace Ising3D

section

variable {S : Type*}

/-- The cyclic rotation of words of length `n`: `(ρ w)_i = w_{i + 1 mod n}`. -/
def combR_neckRot (n : ℕ) (w : Fin n → S) : Fin n → S := w ∘ ⇑(finRotate n)

/-- The powers of the cyclic permutation `finRotate n` act by `i ↦ i + k mod n`. -/
theorem combR_neck_finRotate_pow_val (n k : ℕ) (i : Fin n) :
    ((finRotate n ^ k) i : ℕ) = (i + k) % n := by
  induction k generalizing i with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    cases n with
    | zero => exact i.elim0
    | succ m =>
      rw [pow_succ, Equiv.Perm.mul_apply, ih, coe_finRotate]
      split_ifs with h
      · rw [h, Fin.val_last, zero_add, show m + (k + 1) = k + (m + 1) by omega,
          Nat.add_mod_right]
      · congr 1
        omega

/-- The iterates of the rotation: `ρ^k w = w ∘ (finRotate n)^k`. -/
theorem combR_neckRot_iterate (n k : ℕ) (w : Fin n → S) :
    (combR_neckRot n)^[k] w = w ∘ ⇑(finRotate n ^ k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ, Equiv.Perm.coe_mul]
    rfl

/-- `(ρ^k w)_i = w_{(i + k) mod n}`. -/
theorem combR_neckRot_iterate_apply (n k : ℕ) (w : Fin n → S) (i : Fin n) :
    (combR_neckRot n)^[k] w i = w ⟨(i + k) % n, Nat.mod_lt _ i.pos⟩ := by
  rw [combR_neckRot_iterate, Function.comp_apply]
  exact congrArg w (Fin.ext (combR_neck_finRotate_pow_val n k i))

/-- Every word of length `n` is fixed by `ρ^n`. -/
theorem combR_neckRot_isPeriodicPt (n : ℕ) (w : Fin n → S) :
    Function.IsPeriodicPt (combR_neckRot n) n w := by
  show (combR_neckRot n)^[n] w = w
  funext i
  rw [combR_neckRot_iterate_apply]
  exact congrArg w (Fin.ext (by
    show (i + n) % n = i
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]))

/-- The period of a word of positive length is positive. -/
theorem combR_neck_period_pos {n : ℕ} (hn : 0 < n) (w : Fin n → S) :
    0 < Function.minimalPeriod (combR_neckRot n) w :=
  Function.minimalPeriod_pos_of_mem_periodicPts ⟨n, hn, combR_neckRot_isPeriodicPt n w⟩

/-- The period of a word of length `n` divides `n`. -/
theorem combR_neck_period_dvd (n : ℕ) (w : Fin n → S) :
    Function.minimalPeriod (combR_neckRot n) w ∣ n :=
  (combR_neckRot_isPeriodicPt n w).minimalPeriod_dvd

/-- A word of length `n > 0` has period `n` iff no rotation `ρ^k`, `0 < k < n`, fixes it. -/
theorem combR_neck_period_eq_iff {n : ℕ} (hn : 0 < n) (w : Fin n → S) :
    Function.minimalPeriod (combR_neckRot n) w = n ↔
      ∀ k ∈ Finset.Ioo 0 n, w ∘ ⇑(finRotate n ^ k) ≠ w := by
  constructor
  · intro h k hk hkw
    rw [Finset.mem_Ioo] at hk
    have hp : Function.IsPeriodicPt (combR_neckRot n) k w :=
      (combR_neckRot_iterate n k w).trans hkw
    have := hp.minimalPeriod_le hk.1
    omega
  · intro h
    have hle := (combR_neckRot_isPeriodicPt n w).minimalPeriod_le hn
    by_contra hne
    exact h _ (Finset.mem_Ioo.2 ⟨combR_neck_period_pos hn w, lt_of_le_of_ne hle hne⟩)
      ((combR_neckRot_iterate n _ w).symm.trans (Function.isPeriodicPt_minimalPeriod _ w))

/-- A word fixed by `ρ^d`, `d > 0`, is determined by its first `d` letters:
`w_a = w_{a mod d}`. -/
theorem combR_neck_apply_mod {n d : ℕ} (hd : 0 < d) {w : Fin n → S}
    (hw : Function.IsPeriodicPt (combR_neckRot n) d w) (a : ℕ) (ha : a < n) :
    w ⟨a, ha⟩ = w ⟨a % d, lt_of_le_of_lt (Nat.mod_le a d) ha⟩ := by
  have hw' : (combR_neckRot n)^[d] w = w := hw
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    by_cases had : a < d
    · exact congrArg w (Fin.ext (Nat.mod_eq_of_lt had).symm)
    · have hb : a - d < n := by omega
      have h1 := congrFun hw' ⟨a - d, hb⟩
      rw [combR_neckRot_iterate_apply] at h1
      have h2 : (a - d + d) % n = a := by
        rw [Nat.sub_add_cancel (by omega)]
        exact Nat.mod_eq_of_lt ha
      calc w ⟨a, ha⟩ = w ⟨a - d, hb⟩ := by
            rw [← h1]
            exact congrArg w (Fin.ext h2.symm)
        _ = w ⟨(a - d) % d, lt_of_le_of_lt (Nat.mod_le _ d) hb⟩ := ih _ (by omega) hb
        _ = w ⟨a % d, lt_of_le_of_lt (Nat.mod_le a d) ha⟩ := by
            refine congrArg w (Fin.ext ?_)
            show (a - d) % d = a % d
            rw [← Nat.add_mod_right (a - d) d, Nat.sub_add_cancel (by omega)]

/-- The periodic extension to length `n` of a word `p` of length `d > 0`: `i ↦ p_{i mod d}`. -/
def combR_neckExt {d : ℕ} (hd : 0 < d) (n : ℕ) (p : Fin d → S) : Fin n → S :=
  fun i ↦ p ⟨i % d, Nat.mod_lt _ hd⟩

/-- The prefix of length `d ≤ n` of a word of length `n`. -/
def combR_neckPrefix {d n : ℕ} (hdn : d ≤ n) (w : Fin n → S) : Fin d → S :=
  fun a ↦ w (Fin.castLE hdn a)

/-- The prefix of length `d` of the periodic extension of `p` is `p`. -/
theorem combR_neckPrefix_ext {d n : ℕ} (hd : 0 < d) (hdn : d ≤ n) (p : Fin d → S) :
    combR_neckPrefix hdn (combR_neckExt hd n p) = p := by
  funext a
  exact congrArg p (Fin.ext (Nat.mod_eq_of_lt a.isLt))

/-- A word fixed by `ρ^d` is the periodic extension of its prefix of length `d`. -/
theorem combR_neckExt_prefix {d n : ℕ} (hd : 0 < d) (hdn : d ≤ n) {w : Fin n → S}
    (hw : Function.IsPeriodicPt (combR_neckRot n) d w) :
    combR_neckExt hd n (combR_neckPrefix hdn w) = w := by
  funext i
  exact (combR_neck_apply_mod hd hw i i.isLt).symm

/-- For `d ∣ n`, the periodic extension of `p` is fixed by `ρ^k` iff `p` is. -/
theorem combR_neckExt_isPeriodicPt_iff {d n : ℕ} (hd : 0 < d) (hdn : d ∣ n) (hdn' : d ≤ n)
    (p : Fin d → S) (k : ℕ) :
    Function.IsPeriodicPt (combR_neckRot n) k (combR_neckExt hd n p) ↔
      Function.IsPeriodicPt (combR_neckRot d) k p := by
  constructor
  · intro h
    have h' : (combR_neckRot n)^[k] (combR_neckExt hd n p) = combR_neckExt hd n p := h
    show (combR_neckRot d)^[k] p = p
    funext a
    have h1 := congrFun h' (Fin.castLE hdn' a)
    rw [combR_neckRot_iterate_apply] at h1
    rw [combR_neckRot_iterate_apply]
    refine (congrArg p (Fin.ext ?_)).trans (h1.trans (congrArg p (Fin.ext ?_)))
    · show (a + k) % d = (a + k) % n % d
      rw [Nat.mod_mod_of_dvd _ hdn]
    · exact Nat.mod_eq_of_lt a.isLt
  · intro h
    have h' : (combR_neckRot d)^[k] p = p := h
    show (combR_neckRot n)^[k] (combR_neckExt hd n p) = combR_neckExt hd n p
    funext i
    have h1 := congrFun h' ⟨i % d, Nat.mod_lt _ hd⟩
    rw [combR_neckRot_iterate_apply] at h1
    rw [combR_neckRot_iterate_apply]
    refine (congrArg p (Fin.ext ?_)).trans h1
    show (i + k) % n % d = (i % d + k) % d
    rw [Nat.mod_mod_of_dvd _ hdn, Nat.mod_add_mod]

/-- For `d ∣ n`, the periodic extension of `p` has the same period as `p`. -/
theorem combR_neckExt_period {d n : ℕ} (hd : 0 < d) (hdn : d ∣ n) (hdn' : d ≤ n)
    (p : Fin d → S) :
    Function.minimalPeriod (combR_neckRot n) (combR_neckExt hd n p) =
      Function.minimalPeriod (combR_neckRot d) p :=
  Function.minimalPeriod_eq_minimalPeriod_iff.2 (combR_neckExt_isPeriodicPt_iff hd hdn hdn' p)

/-- For `d ∣ n`, a word fixed by `ρ^d` has the same period as its prefix of length `d`. -/
theorem combR_neckPrefix_period {d n : ℕ} (hd : 0 < d) (hdn : d ∣ n) (hdn' : d ≤ n)
    {w : Fin n → S} (hw : Function.IsPeriodicPt (combR_neckRot n) d w) :
    Function.minimalPeriod (combR_neckRot d) (combR_neckPrefix hdn' w) =
      Function.minimalPeriod (combR_neckRot n) w := by
  conv_rhs => rw [← combR_neckExt_prefix hd hdn' hw]
  exact (combR_neckExt_period hd hdn hdn' _).symm

/-- For `g : ℕ → G` with `g (a mod d) = g a`: `∑_{a < d q} g a = q • ∑_{a < d} g a`. -/
theorem combR_neck_sum_range_mod {G : Type*} [AddCommMonoid G] (g : ℕ → G) (d q : ℕ)
    (hg : ∀ a, g (a % d) = g a) :
    ∑ a ∈ Finset.range (d * q), g a = q • ∑ a ∈ Finset.range d, g a := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, succ_nsmul]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← hg (d * q + a), Nat.mul_add_mod, hg a]

/-- For `d ∣ n`, the total weight of the periodic extension of `p` to length `n` is `n / d`
times the total weight of `p`. -/
theorem combR_neckExt_sum {G : Type*} [AddCommMonoid G] (σ : S → G) {d n : ℕ} (hd : 0 < d)
    (hdn : d ∣ n) (p : Fin d → S) :
    ∑ i, σ (combR_neckExt hd n p i) = (n / d) • ∑ a, σ (p a) := by
  obtain ⟨q, rfl⟩ := hdn
  rw [Nat.mul_div_cancel_left _ hd]
  set g : ℕ → G := fun a ↦ σ (p ⟨a % d, Nat.mod_lt _ hd⟩) with hgdef
  have hg : ∀ a, g (a % d) = g a := fun a ↦
    congrArg σ (congrArg p (Fin.ext (Nat.mod_mod a d)))
  have h1 : ∑ i, σ (combR_neckExt hd (d * q) p i) = ∑ a ∈ Finset.range (d * q), g a :=
    Fin.sum_univ_eq_sum_range g (d * q)
  have h2 : ∑ a, σ (p a) = ∑ a ∈ Finset.range d, g a := by
    rw [← Fin.sum_univ_eq_sum_range g d]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    exact congrArg σ (congrArg p (Fin.ext (Nat.mod_eq_of_lt a.isLt).symm))
  rw [h1, h2, combR_neck_sum_range_mod g d q hg]

end

section

variable {S : Type*} [DecidableEq S]

/-- The rotation class `{ρ^k w : k < n}` of a word `w` of length `n`. -/
def combR_neckOrbit (n : ℕ) (w : Fin n → S) : Finset (Fin n → S) :=
  (Finset.range n).image fun k ↦ (combR_neckRot n)^[k] w

/-- A word of positive length lies in its rotation class. -/
theorem combR_neckOrbit_self {n : ℕ} (hn : 0 < n) (w : Fin n → S) :
    w ∈ combR_neckOrbit n w :=
  Finset.mem_image.2 ⟨0, Finset.mem_range.2 hn, rfl⟩

/-- The rotation class of a member of the rotation class of `w` is contained in that of `w`. -/
theorem combR_neckOrbit_subset {n : ℕ} {v w : Fin n → S} (hv : v ∈ combR_neckOrbit n w) :
    combR_neckOrbit n v ⊆ combR_neckOrbit n w := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le a) (Finset.mem_range.1 ha)
  intro x hx
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
  refine Finset.mem_image.2 ⟨(k + a) % n, Finset.mem_range.2 (Nat.mod_lt _ hn), ?_⟩
  rw [(combR_neckRot_isPeriodicPt n w).iterate_mod_apply, Function.iterate_add_apply]

/-- Membership in rotation classes is symmetric. -/
theorem combR_neckOrbit_symm {n : ℕ} {v w : Fin n → S} (hv : v ∈ combR_neckOrbit n w) :
    w ∈ combR_neckOrbit n v := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
  rw [Finset.mem_range] at ha
  refine Finset.mem_image.2 ⟨(n - a) % n, Finset.mem_range.2 (Nat.mod_lt _ (by omega)), ?_⟩
  rw [(combR_neckRot_isPeriodicPt n _).iterate_mod_apply, ← Function.iterate_add_apply,
    Nat.sub_add_cancel ha.le]
  exact combR_neckRot_isPeriodicPt n w

/-- Two words in the same rotation class have the same rotation class. -/
theorem combR_neckOrbit_eq {n : ℕ} {v w : Fin n → S} (hv : v ∈ combR_neckOrbit n w) :
    combR_neckOrbit n v = combR_neckOrbit n w :=
  (combR_neckOrbit_subset hv).antisymm (combR_neckOrbit_subset (combR_neckOrbit_symm hv))

/-- The rotation class of a word of length `n` and period `n` has exactly `n` elements. -/
theorem combR_neckOrbit_card {n : ℕ} {w : Fin n → S}
    (hw : Function.minimalPeriod (combR_neckRot n) w = n) : (combR_neckOrbit n w).card = n := by
  rw [combR_neckOrbit, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  refine Function.iterate_injOn_Iio_minimalPeriod ?_ ?_ hab
  · rw [Set.mem_Iio, hw]
    exact Finset.mem_range.1 ha
  · rw [Set.mem_Iio, hw]
    exact Finset.mem_range.1 hb

/-- **Primitive words come in rotation classes of size `n`**: for a condition `P` on words of
length `n > 0` that is preserved by the rotation, `n` divides the number of words of period
`n` satisfying `P`. -/
theorem combR_neck_card_dvd [Fintype S] {n : ℕ} (hn : 0 < n) (P : (Fin n → S) → Prop)
    [DecidablePred P] (hP : ∀ w, P w → P (combR_neckRot n w)) :
    n ∣ (Finset.univ.filter fun w : Fin n → S ↦
      P w ∧ Function.minimalPeriod (combR_neckRot n) w = n).card := by
  set A := Finset.univ.filter fun w : Fin n → S ↦
    P w ∧ Function.minimalPeriod (combR_neckRot n) w = n with hA
  have hPit : ∀ k w, P w → P ((combR_neckRot n)^[k] w) := by
    intro k
    induction k with
    | zero => exact fun w h ↦ h
    | succ k ih =>
      intro w h
      rw [Function.iterate_succ_apply']
      exact hP _ (ih w h)
  rw [Finset.card_eq_sum_card_image (combR_neckOrbit n) A]
  refine Finset.dvd_sum fun s hs ↦ ?_
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hs
  rw [hA, Finset.mem_filter] at hw
  have hfib : A.filter (fun v ↦ combR_neckOrbit n v = combR_neckOrbit n w) =
      combR_neckOrbit n w := by
    ext v
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨-, hv⟩
      rw [← hv]
      exact combR_neckOrbit_self hn v
    · intro hv
      refine ⟨?_, combR_neckOrbit_eq hv⟩
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hv
      rw [hA, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hPit a w hw.2.1, ?_⟩
      rw [Function.minimalPeriod_apply_iterate ⟨n, hn, combR_neckRot_isPeriodicPt n w⟩, hw.2.2]
  rw [hfib, combR_neckOrbit_card hw.2.2]

end

section

variable {S : Type*}

/-- In `ℤ³`, `q • x = 0` with `q > 0` forces `x = 0`. -/
theorem combR_neck_nsmul_eq_zero {q : ℕ} (hq : 0 < q) {x : Site} (h : q • x = 0) : x = 0 := by
  funext i
  have h1 := congrFun h i
  simp only [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply] at h1 ⊢
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact absurd h2 (by exact_mod_cast hq.ne')
  · exact h2

/-- **Balanced words and their primitive roots**: for a weight `σ : S → ℤ³` and `n > 0`, the
number of words of length `n` with total weight zero is the sum over `d ∣ n` of the number of
words of length `d` and period `d` with total weight zero. -/
theorem combR_neck_card_balanced [Fintype S] (σ : S → Site) {n : ℕ} (hn : 0 < n) :
    (Finset.univ.filter fun w : Fin n → S ↦ ∑ i, σ (w i) = 0).card =
      ∑ d ∈ n.divisors, (Finset.univ.filter fun p : Fin d → S ↦
        ∑ i, σ (p i) = 0 ∧ Function.minimalPeriod (combR_neckRot d) p = d).card := by
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun w : Fin n → S ↦ Function.minimalPeriod (combR_neckRot n) w) (t := n.divisors)]
  · refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hdn' : d ≤ n := Nat.le_of_dvd hn hdn
    rw [Finset.filter_filter]
    refine Finset.card_nbij' (combR_neckPrefix hdn') (combR_neckExt hd0 n) ?_ ?_ ?_ ?_
    · intro w hw
      obtain ⟨-, hsum, hper⟩ := Finset.mem_filter.1 hw
      have hwp : Function.IsPeriodicPt (combR_neckRot n) d w :=
        hper ▸ Function.isPeriodicPt_minimalPeriod _ w
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
      · have h := combR_neckExt_sum σ hd0 hdn (combR_neckPrefix hdn' w)
        rw [combR_neckExt_prefix hd0 hdn' hwp, hsum] at h
        exact combR_neck_nsmul_eq_zero (Nat.div_pos hdn' hd0) h.symm
      · rw [combR_neckPrefix_period hd0 hdn hdn' hwp, hper]
    · intro p hp
      obtain ⟨-, hsum, hper⟩ := Finset.mem_filter.1 hp
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [combR_neckExt_sum σ hd0 hdn, hsum, smul_zero]
      · rw [combR_neckExt_period hd0 hdn hdn', hper]
    · intro w hw
      obtain ⟨-, -, hper⟩ := Finset.mem_filter.1 hw
      exact combR_neckExt_prefix hd0 hdn' (hper ▸ Function.isPeriodicPt_minimalPeriod _ w)
    · intro p _
      exact combR_neckPrefix_ext hd0 hdn' p
  · intro w _
    rw [Finset.mem_coe, Nat.mem_divisors]
    exact ⟨combR_neck_period_dvd n w, hn.ne'⟩

end

end Ising3D
