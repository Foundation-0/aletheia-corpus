import Erdos1183.TreePotential

/-! Integer grid origins. A period-D boundary through any one specified
integer has probability at most 1/D, including for partial tiles near the ends. -/

namespace Erdos1183.Tree
open Finset
open scoped Classical BigOperators

variable {u v d L D t A B i o : ℕ} {T U : Tile}

def Tile.Aligned (o : ℕ) (T : Tile) : Prop := T.D ∣ T.b + o

theorem Tile.Aligned.next (h : T.Aligned o) : T.D ∣ T.c+1+o := by
  rw [T.width,Nat.add_right_comm]
  exact dvd_add h (dvd_refl _)

theorem periods_gap (hu : D ∣ u) (hv : D ∣ v) (h : u < v) : u + D ≤ v := by
  have := Nat.le_of_dvd (show 0 < v-u by omega) (Nat.dvd_sub hv hu)
  omega

theorem Tile.Aligned.gap (h : T.Aligned o) (h' : U.Aligned o) (hd : T.D ∣ U.D)
    (hb : T.b < U.b) : T.c < U.b := by
  have h1 := periods_gap h (hd.trans h') (show T.b+o < U.b+o by omega)
  have := T.width
  omega

theorem Tile.Aligned.nested (h : T.Aligned o) (h' : U.Aligned o) (hd : T.D ∣ U.D)
    (hn : ¬ T.Separated U) : U.b ≤ T.b ∧ T.c ≤ U.c := by
  have h1 := T.width
  unfold Tile.Separated at hn
  constructor
  · by_contra! hb
    exact hn (.inl (h.gap h' hd hb))
  · by_contra! hc
    have := periods_gap (hd.trans h'.next) h.next (show U.c+1+o < T.c+1+o by omega)
    omega

theorem Tile.Aligned.unique (h : T.Aligned o) (h' : U.Aligned o) (hd : T.D = U.D)
    (hn : ¬ T.Separated U) : T = U := by
  have h1 := h.nested h' (dvd_of_eq hd) hn
  have h2 := T.width
  have h3 := U.width
  have hb : T.b = U.b := by omega
  cases T
  cases U
  congr

noncomputable def boundary (D y o : ℕ) : ℝ := if D ∣ y+o then 1 else 0

theorem boundary_nonneg (D y o : ℕ) : 0 ≤ boundary D y o := by
  unfold boundary
  split <;> simp

theorem boundary_block (D y b : ℕ) : (∑ i ∈ range D, boundary D y (b+i)) ≤ 1 := by
  have hs : ((range D).filter fun i => D ∣ y+(b+i)).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro i j hi hj
    obtain ⟨hi,hu⟩ := mem_filter.mp hi
    obtain ⟨hj,hv⟩ := mem_filter.mp hj
    rw [mem_range] at hi hj
    rcases lt_trichotomy i j with h|h|h
    · have := periods_gap hu hv (by omega)
      omega
    · exact h
    · have := periods_gap hv hu (by omega)
      omega
  unfold boundary
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hs

theorem boundary_many (D y k : ℕ) : (∑ o ∈ range (D*k), boundary D y o) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,sum_range_add,Nat.cast_succ]
    exact add_le_add ih (boundary_block D y _)

theorem boundary_mean (h : D ∣ L) (y : ℕ) :
    (𝔼 o ∈ range L, boundary D y o) ≤ 1 / D := by
  obtain ⟨k,rfl⟩ := h
  rw [expect_eq_sum_div_card,card_range]
  refine le_trans (div_le_div_of_nonneg_right (boundary_many _ _ _) (Nat.cast_nonneg _)) ?_
  rw [Nat.cast_mul,div_mul_eq_div_div_swap]
  exact div_le_div_of_nonneg_right (div_self_le_one _) (Nat.cast_nonneg _)

theorem boundary_window (h : D ∣ L) (b w : ℕ) :
    (𝔼 o ∈ range L, ∑ j ∈ range w, boundary D (b+j) o) ≤ w / (D : ℝ) := by
  rw [expect_sum_comm]
  calc
    _ ≤ ∑ _j ∈ range w, (1 / (D : ℝ)) := sum_le_sum fun _ _ => boundary_mean h _
    _ = _ := by simp [div_eq_mul_inv]

theorem Tile.Aligned.near (h : T.Aligned o) (hn : ¬ T.Far t A d) :
    ∃ j ∈ range (2*d+2*A+1), T.D ∣ (t+1-d+j)+o := by
  unfold Tile.Far at hn
  by_cases he : T.c < t
  · have := T.ordered
    refine ⟨T.c+1-(t+1-d),mem_range.mpr (by omega),?_⟩
    rw [show t+1-d+(T.c+1-(t+1-d)) = T.c+1 by omega]
    exact h.next
  · refine ⟨T.b-(t+1-d),mem_range.mpr (by omega),?_⟩
    rw [show t+1-d+(T.b-(t+1-d)) = T.b by omega]
    exact h



namespace Grid

variable {α : Type*} [PartialOrder α] [Fintype α] {g : Grid α}

/-- An aligned integer grid. The chosen tiles may be an arbitrary subset of
the complete period grids provided they still form a schedule. -/
structure Periodic (g : Grid α) : Prop where
  range_eq : g.origins = range (g.D 0)
  period : ∀ i < g.n, g.D i ∣ g.D 0
  aligned : ∀ o ∈ g.origins, ∀ T ∈ g.tiles o, T.Aligned o

theorem Periodic.bad_le (h : Periodic g) (ho : o ∈ g.origins) (t A B i : ℕ) :
    bad (g.tiles o) (g.level o) g.D t A B i ≤
      ∑ j ∈ range (2*g.D (i+B)+2*A+1), boundary (g.D i) (t+1-g.D (i+B)+j) o := by
  unfold bad
  split
  · exact sum_nonneg fun _ _ => boundary_nonneg _ _ _
  · rename_i hn
    unfold Safe at hn
    push Not at hn
    obtain ⟨T,ht,hi,hfar⟩ := hn
    obtain ⟨j,hj,hj'⟩ := (h.aligned _ ho T ht).near hfar
    rw [(g.schedule _ ho).scale T ht,hi] at hj'
    have he : boundary (g.D i) (t+1-g.D (i+B)+j) o = 1 := ite_eq_left hj'
    exact he.ge.trans (single_le_sum (f := fun j =>
      boundary (g.D i) (t+1-g.D (i+B)+j) o) (fun _ _ => boundary_nonneg _ _ _) hj)

theorem Periodic.regular (h : Periodic g) {ε : ℝ}
    (hδ : ∀ i < g.n, ((2*g.D (i+B)+2*A+1 : ℕ) : ℝ) / g.D i ≤ ε) :
    g.Regular A B ε := by
  intro t _ i hi
  refine (expect_le_expect fun o ho => h.bad_le ho t A B i).trans ?_
  rw [h.range_eq]
  exact (boundary_window (h.period i hi) _ _).trans (hδ i hi)

theorem Periodic.product [DecidableEq α] (h : Periodic g)
    {ε : ℝ} {wt : α → ℕ} {f : ℕ → ℝ} {I : Type*}
    (ha : Cap α A) (hwt : ∀ x, 0 < wt x) (hD : ∀ i < g.n, 2*A+1 ≤ g.D i)
    (hδ : ∀ i < g.n, ((2*g.D (i+B)+2*A+1 : ℕ) : ℝ) / g.D i ≤ ε)
    (hf : ∀ j, 0 ≤ f j) (s : Finset I) (b : I → ℕ) :
    g.mean (advance s b wt f) ≤ (1 + g.rate B ε) * potential s b f (weight wt univ) :=
  g.product_potential ha hwt hD (h.regular hδ) hf s b

end Grid
end Erdos1183.Tree


