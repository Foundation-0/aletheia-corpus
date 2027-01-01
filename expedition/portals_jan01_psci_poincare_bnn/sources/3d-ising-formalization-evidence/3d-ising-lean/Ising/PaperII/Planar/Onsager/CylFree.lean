import Ising.PaperII.Planar.Onsager.Definitions
import Ising.Shared.Foundations.BoxSplit

set_option autoImplicit false

/-!
# Onsager's formula: the cylinder and the free box (stage P2U)

The zero-field partition function of the free box `[0, n) × [0, m + 1)` of the library is written
as a sum over row configurations `Fin (m + 1) → Finset (Fin n)` (`p2U_ZF_eq_rows`): a subset `T` of
the box is given by its rows `p2U_rows n m T y = {j | (j, y) ∈ T}`, the bonds in direction `0` give
the open rows `p2U_rowOpen`, and the bonds in direction `1` the links `p2U_link`. A periodic row
has one bond more than an open one, so the energies differ by at most `|K₁|` per row
(`p2U_abs_row_sub`), which gives `p2U_cyl_free_aux`.
-/

open Finset

namespace Ising3D

noncomputable section

/-! ### The box -/

/-- The site in the column `j` and the row `y`. -/
def p2U_site (n k : ℕ) (j : Fin n) (y : Fin k) : Fin 2 → ℤ := ![(j : ℤ), (y : ℤ)]

/-- The points of the box `[0, n) × [0, k)` are the sites `(j, y)`. -/
theorem p2U_mem_box (n k : ℕ) (x : Fin 2 → ℤ) :
    x ∈ p2N_box ![n, k] ↔ ∃ (y : Fin k) (j : Fin n), p2U_site n k j y = x := by
  rw [p2N_box, Fintype.mem_piFinset, Fin.forall_fin_two]
  simp only [Finset.mem_Ico, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨(x 1).toNat, by omega⟩, ⟨(x 0).toNat, by omega⟩, ?_⟩
    funext i
    fin_cases i
    · simp [p2U_site, h1]
    · simp [p2U_site, h3]
  · rintro ⟨y, j, rfl⟩
    have hy := y.isLt
    have hj := j.isLt
    simp only [p2U_site, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega

/-- The sites `(j, y)` are distinct. -/
theorem p2U_site_inj (n k : ℕ) {j j' : Fin n} {y y' : Fin k}
    (h : p2U_site n k j y = p2U_site n k j' y') : j = j' ∧ y = y' := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [p2U_site, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

/-- A sum over the box is a sum over the rows and the columns. -/
theorem p2U_sum_box (n k : ℕ) (f : (Fin 2 → ℤ) → ℝ) :
    ∑ x ∈ p2N_box ![n, k], f x = ∑ y : Fin k, ∑ j : Fin n, f (p2U_site n k j y) := by
  rw [← Fintype.sum_prod_type']
  symm
  refine Finset.sum_bij (fun p _ ↦ p2U_site n k p.2 p.1) ?_ ?_ ?_ ?_
  · exact fun p _ ↦ (p2U_mem_box n k _).2 ⟨p.1, p.2, rfl⟩
  · intro p _ q _ h
    obtain ⟨h1, h2⟩ := p2U_site_inj n k h
    exact Prod.ext h2 h1
  · intro x hx
    obtain ⟨y, j, h⟩ := (p2U_mem_box n k x).1 hx
    exact ⟨(y, j), Finset.mem_univ _, h⟩
  · exact fun _ _ ↦ rfl

/-! ### The rows of a configuration -/

/-- The rows of a configuration `T` of the box: the row `y` is `{j | (j, y) ∈ T}`. -/
def p2U_rows (n k : ℕ) (T : Finset (Fin 2 → ℤ)) (y : Fin k) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ p2U_site n k j y ∈ T

/-- The spins of a configuration of the box are the spins of its rows. -/
theorem p2U_spin_rows (n k : ℕ) (T : Finset (Fin 2 → ℤ)) (j : Fin n) (y : Fin k) :
    spin (p2U_rows n k T y) j = spin T (p2U_site n k j y) := by
  simp [spin, p2U_rows]

/-- A sum over the configurations of the box is a sum over the configurations of the rows. -/
theorem p2U_sum_rows_box (n k : ℕ) (g : (Fin k → Finset (Fin n)) → ℝ) :
    ∑ T ∈ (p2N_box ![n, k]).powerset, g (p2U_rows n k T) = ∑ S, g S := by
  classical
  refine Finset.sum_bij (fun T _ ↦ p2U_rows n k T) ?_ ?_ ?_ ?_
  · exact fun _ _ ↦ Finset.mem_univ _
  · intro T hT T' hT' h
    have key : ∀ y j, p2U_site n k j y ∈ T ↔ p2U_site n k j y ∈ T' := by
      intro y j
      have := Finset.ext_iff.1 (congrFun h y) j
      simpa only [p2U_rows, Finset.mem_filter, Finset.mem_univ, true_and] using this
    ext x
    constructor
    · intro hx
      obtain ⟨y, j, rfl⟩ := (p2U_mem_box n k x).1 (Finset.mem_powerset.1 hT hx)
      exact (key y j).1 hx
    · intro hx
      obtain ⟨y, j, rfl⟩ := (p2U_mem_box n k x).1 (Finset.mem_powerset.1 hT' hx)
      exact (key y j).2 hx
  · intro S _
    refine ⟨(p2N_box ![n, k]).filter fun x ↦ ∃ (y : Fin k) (j : Fin n),
      p2U_site n k j y = x ∧ j ∈ S y, Finset.mem_powerset.2 (Finset.filter_subset _ _), ?_⟩
    funext y
    ext j
    simp only [p2U_rows, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, y', j', h, hj⟩
      obtain ⟨rfl, rfl⟩ := p2U_site_inj n k h
      exact hj
    · exact fun hj ↦ ⟨(p2U_mem_box n k _).2 ⟨y, j, rfl⟩, y, j, rfl, hj⟩
  · exact fun _ _ ↦ rfl

/-! ### The bonds -/

/-- `Σ_{j + 1 < n} σ_j σ_{j+1}` along an open row of length `n`. -/
def p2U_rowOpen (n : ℕ) [NeZero n] (S : Finset (Fin n)) : ℝ :=
  ∑ j : Fin n, if (j : ℕ) + 1 < n then spin S j * spin S (j + 1) else 0

/-- The value of `j + 1` in `Fin n` if `j + 1 < n`. -/
theorem p2U_val_add_one (n : ℕ) [NeZero n] (j : Fin n) (h : (j : ℕ) + 1 < n) :
    ((j + 1 : Fin n) : ℕ) = (j : ℕ) + 1 := by
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt h]

/-- A periodic row has one bond more than an open one. -/
theorem p2U_abs_row_sub (n : ℕ) [NeZero n] (S : Finset (Fin n)) :
    |p2U_row n S - p2U_rowOpen n S| ≤ 1 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [p2U_row, p2U_rowOpen, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem (⟨n - 1, by omega⟩ : Fin n) (Finset.mem_univ _)]
  · have h : ¬ n - 1 + 1 < n := by omega
    simp only [h, ↓reduceIte, sub_zero]
    rcases spin_mul_spin_eq_one_or_neg_one S (⟨n - 1, by omega⟩ : Fin n)
      (⟨n - 1, by omega⟩ + 1) with h | h <;> rw [h] <;> norm_num
  · intro j _ hj
    have h : (j : ℕ) + 1 < n := by
      have h1 := j.isLt
      have h2 : (j : ℕ) ≠ n - 1 := fun e ↦ hj (Fin.ext e)
      omega
    simp only [h, ↓reduceIte, sub_self]

/-- The energy of the bonds of the free box in terms of the rows. -/
theorem p2U_bonds_eq (n m : ℕ) [NeZero n] (K₁ K₂ : ℝ) (T : Finset (Fin 2 → ℤ)) :
    ∑ b ∈ p2A_latBonds (p2N_box ![n, m + 1]),
        ![K₁, K₂] b.2 * (spin T b.1 * spin T (b.1 + p2N_lu 2 b.2)) =
      K₁ * ∑ y, p2U_rowOpen n (p2U_rows n (m + 1) T y) +
        K₂ * ∑ y : Fin m, p2U_link n (p2U_rows n (m + 1) T y.castSucc)
          (p2U_rows n (m + 1) T y.succ) := by
  rw [p2A_latBonds, Finset.sum_filter, Finset.sum_product, p2U_sum_box]
  simp only [Fin.sum_univ_two, Finset.sum_add_distrib, Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [p2U_rowOpen, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : (j : ℕ) + 1 < n
    · have e : p2U_site n (m + 1) j y + Pi.single 0 1 = p2U_site n (m + 1) (j + 1) y := by
        funext i
        fin_cases i
        · simp [p2U_site, p2U_val_add_one n j h]
        · simp [p2U_site]
      have hmem : p2U_site n (m + 1) (j + 1) y ∈ p2N_box ![n, m + 1] :=
        (p2U_mem_box n (m + 1) _).2 ⟨y, j + 1, rfl⟩
      simp only [p2N_lu, e, hmem, h, ↓reduceIte, p2U_spin_rows]
    · have hmem : p2U_site n (m + 1) j y + Pi.single 0 1 ∉ p2N_box ![n, m + 1] := by
        intro hx
        obtain ⟨y', j', e⟩ := (p2U_mem_box n (m + 1) _).1 hx
        have e0 := congrFun e 0
        simp only [p2U_site, Matrix.cons_val_zero, Pi.add_apply, Pi.single_eq_same] at e0
        have := j'.isLt
        omega
      simp only [hmem, h, ↓reduceIte, mul_zero]
  · rw [Fin.sum_univ_castSucc]
    have h0 : ∑ j : Fin n, (if p2U_site n (m + 1) j (Fin.last m) + Pi.single 1 1 ∈
        p2N_box ![n, m + 1] then K₂ * (spin T (p2U_site n (m + 1) j (Fin.last m)) *
          spin T (p2U_site n (m + 1) j (Fin.last m) + p2N_lu 2 1)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hmem : p2U_site n (m + 1) j (Fin.last m) + Pi.single 1 1 ∉ p2N_box ![n, m + 1] := by
        intro hx
        obtain ⟨y', j', e⟩ := (p2U_mem_box n (m + 1) _).1 hx
        have e0 := congrFun e 1
        simp only [p2U_site, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply,
          Pi.single_eq_same, Fin.val_last] at e0
        have := y'.isLt
        omega
      simp only [hmem, ↓reduceIte]
    rw [h0, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [p2U_link, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have e : p2U_site n (m + 1) j y.castSucc + Pi.single 1 1 = p2U_site n (m + 1) j y.succ := by
      funext i
      fin_cases i
      · simp [p2U_site]
      · simp [p2U_site]
    have hmem : p2U_site n (m + 1) j y.succ ∈ p2N_box ![n, m + 1] :=
      (p2U_mem_box n (m + 1) _).2 ⟨y.succ, j, rfl⟩
    simp only [p2N_lu, e, hmem, ↓reduceIte, p2U_spin_rows]

/-- The zero-field partition function of the free box `n × (m + 1)` as a sum over the
configurations of its rows. -/
theorem p2U_ZF_eq_rows (n m : ℕ) [NeZero n] (K₁ K₂ : ℝ) :
    p2N_ZF (p2N_box ![n, m + 1]) ![K₁, K₂] 0 = ∑ S : Fin (m + 1) → Finset (Fin n),
      Real.exp (K₁ * ∑ y, p2U_rowOpen n (S y) +
        K₂ * ∑ y : Fin m, p2U_link n (S y.castSucc) (S y.succ)) := by
  rw [p2N_ZF, ← p2U_sum_rows_box n (m + 1)]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [zero_mul, add_zero, p2U_bonds_eq]

/-- The partition functions of the cylinder and of the free box `n × (m + 1)` differ by the bonds
that close the rows: `|log Z_cyl - log Z_free| ≤ |K₁| (m + 1)`. -/
theorem p2U_cyl_free_aux (n m : ℕ) [NeZero n] (K₁ K₂ : ℝ) :
    |Real.log (p2U_Zcyl n m K₁ K₂) - Real.log (p2N_ZF (p2N_box ![n, m + 1]) ![K₁, K₂] 0)| ≤
      |K₁| * (m + 1) := by
  rw [p2U_ZF_eq_rows, p2U_Zcyl]
  refine abs_log_sum_exp_sub_log_sum_exp_le Finset.univ_nonempty fun S _ ↦ ?_
  rw [add_sub_add_right_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun y _ ↦ p2U_abs_row_sub n (S y)).trans ?_
  simp

end

end Ising3D
