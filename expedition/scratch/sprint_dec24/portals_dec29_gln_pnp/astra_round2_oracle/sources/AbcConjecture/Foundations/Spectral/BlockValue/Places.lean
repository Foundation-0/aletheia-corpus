module

public import AbcConjecture.Foundations.Spectral.ArrayDefs
public import AbcConjecture.Foundations.Spectral.CrossingIdentity

@[expose] public section

open Finset

namespace AbcFoundations

namespace SpectralArray.Block
variable {g m : ℕ}

theorem dist_le_axes (a b : E2) : dist a b ≤ |a 0 - b 0| + |a 1 - b 1| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [mul_nonneg (abs_nonneg (a 0 - b 0)) (abs_nonneg (a 1 - b 1))]

private theorem abs_frac_le {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 2 * g) : |-1 + x / g| ≤ 2 := by
  have h1 : 0 ≤ x / g := by positivity
  have h2 : x / g ≤ 2 := div_le_of_le_mul₀ (Nat.cast_nonneg g) zero_le_two h
  rw [abs_le]
  constructor <;> linarith

private theorem odd_le (j : Fin g) : 2 * (j : ℝ) + 1 ≤ 2 * g := by
  have : (j : ℝ) + 1 ≤ g := by exact_mod_cast j.2
  linarith

theorem abs_sitePos_le (s : Site g) (i : Fin 2) : |sitePos s i| ≤ 2 :=
  abs_frac_le (by positivity) (odd_le (s i))

theorem abs_jointPos_le (e : Joint g) (i : Fin 2) : |jointPos e i| ≤ 2 := by
  have h : (e.2.1 : ℝ) ≤ g := by exact_mod_cast e.2.1.is_le
  simp only [jointPos]
  split_ifs
  · exact abs_frac_le (by positivity) (by linarith)
  · exact abs_frac_le (by positivity) (odd_le e.2.2)

theorem arm_l1_length_eq (s : Site g) (l : Leg) :
    |sitePos s 0 - jointPos (arm s l) 0| + |sitePos s 1 - jointPos (arm s l) 1| = 1 / g := by
  have hg : (0 : ℝ) ≤ 1 / g := by positivity
  have fwd : ∀ x : ℝ, |(2 * x + 1) / g - 2 * (x + 1) / g| = 1 / g := fun x => by
    rw [abs_sub_comm, ← abs_of_nonneg hg]; congr 1; ring
  have bwd : ∀ x : ℝ, |(2 * x + 1) / g - 2 * x / g| = 1 / g := fun x => by
    rw [← abs_of_nonneg hg]; congr 1; ring
  obtain ⟨i, b⟩ := l
  fin_cases i <;> cases b <;> simp [sitePos, jointPos, arm, -one_div, fwd, bwd]

theorem abs_gridPos_le (p : Grid m) (i : Fin 2) : |gridPos p i| ≤ 2 := by
  have h : (p i : ℝ) ≤ 4 * m := by exact_mod_cast (p i).is_le
  have h1 : 0 ≤ (p i : ℝ) / m := by positivity
  have h2 : (p i : ℝ) / m ≤ 4 := div_le_of_le_mul₀ (Nat.cast_nonneg m) zero_le_four h
  simp only [gridPos]
  rw [abs_le]
  constructor <;> linarith

theorem gridPos_corner (hm : 0 < m) (a b : Bool) :
    gridPos (corner m a b) = !₂[if a then 2 else -2, if b then 2 else -2] := by
  have : (m : ℝ) ≠ 0 := by positivity
  ext i
  fin_cases i <;> cases a <;> cases b <;> simp [gridPos, corner, this] <;> norm_num

def centre (m : ℕ) : Grid m := fun _ => ⟨2 * m, by omega⟩

theorem centre_le (hm : 0 < m) {d : Grid m → Grid m → ℝ} (hd : OffDiag d) (p : Grid m) : d (centre m) p ≤ 4 := by
  have h0 : ∀ i, gridPos (centre m) i = 0 := fun i => by
    have : (m : ℝ) ≠ 0 := by positivity
    simp [gridPos, centre, this]
  refine (hd _ _ fun a b h => ?_).trans ((dist_le_axes _ _).trans ?_)
  · have := congrArg (fun pq => (pq.1 0 : ℕ)) h
    cases a <;> simp [centre, corner] at this <;> omega
  · rw [h0, h0, zero_sub, zero_sub, abs_neg, abs_neg]
    linarith [abs_gridPos_le p 0, abs_gridPos_le p 1]

private theorem corner_inj (hm : 0 < m) {a b a' b' : Bool} (h : corner m a b = corner m a' b') : a = a' ∧ b = b' := by
  have h0 := congrArg (fun p => (p 0 : ℕ)) h
  have h1 := congrArg (fun p => (p 1 : ℕ)) h
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp [corner] at h0 h1 ⊢ <;> omega

private theorem side_le (hm : 0 < m) {d : Grid m → Grid m → ℝ} (hd : OffDiag d) {a b a' b' : Bool}
    (h : a = a' ∨ b = b') : d (corner m a b) (corner m a' b') ≤ 4 := by
  refine (hd _ _ fun a₀ b₀ h₀ => ?_).trans ((dist_le_axes _ _).trans ?_)
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h₀
    obtain ⟨rfl, rfl⟩ := corner_inj hm h1
    obtain ⟨rfl, rfl⟩ := corner_inj hm h2
    simp at h
  · rw [gridPos_corner hm, gridPos_corner hm]
    cases a <;> cases b <;> cases a' <;> cases b' <;> simp at h ⊢ <;> norm_num

theorem diagSum_le (hm : 0 < m) (F : PFun (Grid m)) (hd : OffDiag F.d) : diagSum F.d ≤ 8 * √2 := by
  have sq : ∀ {a b a' b' : Bool}, a = a' ∨ b = b' → F.d (corner m a b) (corner m a' b') ^ 2 ≤ 4 ^ 2 := fun h =>
    pow_le_pow_left₀ (F.d_nonneg ..) (side_le hm hd h) 2
  have hq := F.quad (corner m true true) (corner m true false) (corner m false false) (corner m false true)
  have h1 := sq (a := true) (b := true) (a' := true) (b' := false) (.inl rfl)
  have h2 := sq (a := true) (b := false) (a' := false) (b' := false) (.inr rfl)
  have h3 := sq (a := false) (b := false) (a' := false) (b' := true) (.inl rfl)
  have h4 := sq (a := false) (b := true) (a' := true) (b' := true) (.inr rfl)
  unfold diagSum
  generalize F.d (corner m true true) (corner m false false) = x at hq ⊢
  generalize F.d (corner m true false) (corner m false true) = y at hq ⊢
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt zero_le_two]
  nlinarith [sq_nonneg (x - y)]

end SpectralArray.Block

end AbcFoundations
