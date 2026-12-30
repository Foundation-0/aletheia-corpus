module

public import AbcConjecture.Foundations.Tiling.TwoSidedRank
public import AbcConjecture.Foundations.Tiling.Words
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLength

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace AbcFoundations.Tiling.ProductColumnRowCalculus
open PP.Sub

section subs
variable {M : PP.{0} ℚ} {ι ι' κ κ' μ μ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  [Fintype μ] [Fintype μ']

theorem col_le_cols (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) (i : ι) : col (fun m => q m i) (U i) ≤ cols q U :=
  Finset.le_sup (f := fun i => col (fun m => q m i) (U i)) (mem_univ i)

theorem cols_le {q : Matrix μ ι ℚ} {U : ι → M.Sub Unit} {B : M.Sub μ}
    (h : ∀ i, col (fun m => q m i) (U i) ≤ B) : cols q U ≤ B := Finset.sup_le fun i _ => h i

theorem mem_col {v : μ → ℚ} {U : M.Sub Unit} {x} :
    x ∈ (col v U).1 ↔ ∃ y, (fun _ => y) ∈ U.1 ∧ x = fun m => v m • y := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y (), hy, funext fun m => Fintype.sum_unique fun i => v m • y i⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, hy, funext fun m => Fintype.sum_unique fun _ : Unit => v m • y⟩

theorem mem_cols {q : Matrix μ ι ℚ} {U : ι → M.Sub Unit} {x} :
    x ∈ (cols q U).1 ↔ ∃ y : ι → M.W, (∀ i, (fun _ => y i) ∈ (U i).1) ∧ x = act M.W q y := by
  classical
  constructor
  · have h : cols q U ≤ (univ.inf fun i => (U i).comap (selectionMatrix₂ ℚ fun _ : Unit => i)).map q := by
      refine cols_le fun i x hx => ?_
      obtain ⟨y, hy, rfl⟩ := mem_col.1 hx
      refine ⟨Pi.single i y, mem_finset_inf.2 fun j _ => ?_, ?_⟩
      · rw [mem_comap, act_selectionMatrix]
        by_cases hj : j = i
        · subst hj; simpa using hy
        · rw [Pi.single_eq_of_ne hj]; exact (U j).1.zero_mem
      · funext m
        simp [act_apply, Pi.single_apply]
    intro hx
    obtain ⟨y, hy, rfl⟩ := h hx
    refine ⟨y, fun i => ?_, rfl⟩
    have := mem_finset_inf.1 hy i (mem_univ i)
    rwa [mem_comap, act_selectionMatrix] at this
  · rintro ⟨y, hy, rfl⟩
    have : act M.W q y = ∑ i, fun m => q m i • y i := by funext m; simp [act_apply]
    rw [this]
    exact (cols q U).1.sum_mem fun i _ => col_le_cols q U i (mem_col.2 ⟨_, hy i, rfl⟩)

theorem mem_rows {p : Matrix κ μ ℚ} {K : κ → M.Sub Unit} {x} :
    x ∈ (rows p K).1 ↔ ∀ k, (fun _ => act M.W p x k) ∈ (K k).1 := by
  simp only [rows, mem_finset_inf, mem_univ, forall_true_left]
  rfl

theorem rows_one [DecidableEq μ] (K : M.Sub Unit) : rows (1 : Matrix μ μ ℚ) (fun _ => K) = pow μ K :=
  ext_mem fun x => by simp only [mem_rows, act_one, mem_pow]

theorem cols_one [DecidableEq μ] (U : μ → M.Sub Unit) : cols (1 : Matrix μ μ ℚ) U = rows 1 U :=
  ext_mem fun x => by
    simp only [mem_rows, mem_cols, act_one]
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun h => ⟨x, h, rfl⟩⟩

theorem pow_top : pow μ (⊤ : M.Sub Unit) = ⊤ := ext_mem fun x => by simp only [mem_pow, mem_top, implies_true]

theorem pow_mono {U V : M.Sub Unit} (h : U ≤ V) : pow μ U ≤ pow μ V :=
  fun _ hx => mem_pow.2 fun i => h (mem_pow.1 hx i)

theorem col_le_pow (v : μ → ℚ) (U : M.Sub Unit) : col v U ≤ pow μ U := by
  have h := map_pow_le (fun i (_ : Unit) => v i) U
  rwa [pow_unit] at h

theorem col_sup (v : μ → ℚ) (U V : M.Sub Unit) : col v (U ⊔ V) = col v U ⊔ col v V := PP.Sub.map_sup _ U V

theorem cols_le_pow (q : Matrix μ ι ℚ) {U : ι → M.Sub Unit} {A : M.Sub Unit} (h : ∀ i, U i ≤ A) :
    cols q U ≤ pow μ A := cols_le fun i => (col_le_pow _ _).trans (pow_mono (h i))

theorem cols_fromCols (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    cols (Matrix.fromCols q q') (Sum.elim U U') = cols q U ⊔ cols q' U' := by
  refine le_antisymm (cols_le ?_) (sup_le (cols_le fun i => ?_) (cols_le fun i => ?_))
  · rintro (i | i)
    exacts [(col_le_cols q U i).trans le_sup_left, (col_le_cols q' U' i).trans le_sup_right]
  · exact col_le_cols (Matrix.fromCols q q') (Sum.elim U U') (.inl i)
  · exact col_le_cols (Matrix.fromCols q q') (Sum.elim U U') (.inr i)

theorem rows_fromRows (p : Matrix κ μ ℚ) (p' : Matrix κ' μ ℚ) (K : κ → M.Sub Unit) (K' : κ' → M.Sub Unit) :
    rows (Matrix.fromRows p p') (Sum.elim K K') = rows p K ⊓ rows p' K' :=
  ext_mem fun x => by simp only [mem_rows, mem_inf, act_fromRows, Sum.forall, Sum.elim_inl, Sum.elim_inr]

theorem rows_isEmpty [IsEmpty κ] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) : rows p K = ⊤ :=
  ext_mem fun x => by simp only [mem_rows, mem_top, IsEmpty.forall_iff]

theorem cols_le_cols_sup (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) {U : ι → M.Sub Unit} {U' : ι' → M.Sub Unit}
    {K : M.Sub Unit} (h : ∀ i, ∃ (c : ι' → ℚ), (∀ m, q m i = ∑ j, q' m j * c j) ∧ ∀ j, c j ≠ 0 → U i ≤ U' j ⊔ K) :
    cols q U ≤ cols q' U' ⊔ pow μ K := by
  classical
  refine cols_le fun i x hx => ?_
  obtain ⟨c, hc, hU⟩ := h i
  obtain ⟨y, hy, rfl⟩ := mem_col.1 hx
  have : (fun m => q m i • y) = ∑ j, c j • fun m => q' m j • y := by
    funext m; simp [hc, Finset.sum_smul, smul_smul, mul_comm]
  rw [this]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : c j = 0
  · rw [hj, zero_smul]; exact Submodule.zero_mem _
  refine Submodule.smul_mem _ _ ?_
  have h₁ : col (fun m => q' m j) (U i) ≤ cols q' U' ⊔ pow μ K :=
    (map_mono _ (hU j hj)).trans ((PP.Sub.map_sup _ _ _).le.trans (sup_le_sup (col_le_cols q' U' j) (col_le_pow _ K)))
  exact h₁ (mem_col.2 ⟨y, hy, rfl⟩)

def left (κ : Type) [Fintype κ] (S : M.Sub ι) : M.Sub (ι × κ) :=
  univ.inf fun k : κ => S.comap (selectionMatrix₂ ℚ fun i => (i, k))
def right (ι : Type) [Fintype ι] (T : M.Sub κ) : M.Sub (ι × κ) :=
  univ.inf fun i : ι => T.comap (selectionMatrix₂ ℚ fun k => (i, k))

theorem mem_left {S : M.Sub ι} {x} : x ∈ (left κ S).1 ↔ ∀ k, (fun i => x (i, k)) ∈ S.1 := by
  simp only [left, mem_finset_inf, mem_univ, forall_true_left, mem_comap, act_selectionMatrix]
theorem mem_right {T : M.Sub κ} {x} : x ∈ (right ι T).1 ↔ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  simp only [right, mem_finset_inf, mem_univ, forall_true_left, mem_comap, act_selectionMatrix]

theorem tens_eq (S : M.Sub ι) (T : M.Sub κ) : S.tens T = left κ S ⊓ right ι T := by
  refine ext_mem fun x => ?_
  rw [mem_inf, mem_left, mem_right]
  refine and_congr mem_pi (mem_comap.trans (mem_pi.trans (forall_congr' fun i => Iff.of_eq ?_)))
  congr 1
  funext k
  exact congrFun (act_pick Prod.swap _ (by simp) (fun p q h => ite_eq_right fun e => h (by rw [e]; rfl)) x) (k, i)

omit [Fintype μ] in
theorem act_kron_one [DecidableEq κ] (t : Matrix μ ι ℚ) (x : ι × κ → M.W) (p : μ × κ) :
    act M.W (t ⊗ₖ (1 : Matrix κ κ ℚ)) x p = act M.W t (fun i => x (i, p.2)) p.1 := by
  simp [act_apply, Fintype.sum_prod_type, Matrix.one_apply]

omit [Fintype μ] in
theorem act_one_kron [DecidableEq ι] (t : Matrix μ κ ℚ) (x : ι × κ → M.W) (p : ι × μ) :
    act M.W ((1 : Matrix ι ι ℚ) ⊗ₖ t) x p = act M.W t (fun k => x (p.1, k)) p.2 := by
  simp [act_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem left_rows [DecidableEq μ'] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) :
    left μ' (rows p K) = rows (p ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun k => K k.1 :=
  ext_mem fun x => by simp only [mem_left, mem_rows, act_kron_one, Prod.forall]; exact forall_comm

theorem right_rows [DecidableEq μ] (p : Matrix κ μ' ℚ) (K : κ → M.Sub Unit) :
    right μ (rows p K) = rows ((1 : Matrix μ μ ℚ) ⊗ₖ p) fun k => K k.2 :=
  ext_mem fun x => by simp only [mem_right, mem_rows, act_one_kron, Prod.forall]

theorem left_cols [DecidableEq μ'] (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    left μ' (cols q U) = cols (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun i => U i.1 := by
  refine ext_mem fun x => ?_
  simp only [mem_left, mem_cols]
  constructor
  · intro h
    choose y hy e using h
    exact ⟨fun i => y i.2 i.1, fun i => hy i.2 i.1, funext fun p => by rw [act_kron_one, ← e]⟩
  · rintro ⟨y, hy, rfl⟩ k
    exact ⟨fun i => y (i, k), fun i => hy (i, k), funext fun i => act_kron_one q y (i, k)⟩

theorem right_cols [DecidableEq μ] (q : Matrix μ' ι ℚ) (U : ι → M.Sub Unit) :
    right μ (cols q U) = cols ((1 : Matrix μ μ ℚ) ⊗ₖ q) fun i => U i.2 := by
  refine ext_mem fun x => ?_
  simp only [mem_right, mem_cols]
  constructor
  · intro h
    choose y hy e using h
    exact ⟨fun i => y i.1 i.2, fun i => hy i.1 i.2, funext fun p => by rw [act_one_kron, ← e]⟩
  · rintro ⟨y, hy, rfl⟩ k
    exact ⟨fun i => y (k, i), fun i => hy (k, i), funext fun i => act_one_kron q y (k, i)⟩
end subs

theorem basic_normal {M : FiniteLengthSystem.{0} ℚ} {B : Set (M.Sub Unit)} {ι : Type} [Fintype ι] {S : M.Sub ι}
    (h : Basic B ι S) : ∃ (κ : Type) (_ : Fintype κ) (U : κ → M.Sub Unit), (∀ k, U k ∈ B ∨ U k = ⊤ ∨ U k = ⊥) ∧
      ((∃ q, S = cols q U) ∨ ∃ p, S = rows p U) := by
  induction h with
  | @sum κ _ _ v U hU =>
    exact ⟨κ, inferInstance, U, fun k => (hU k).imp_right .inl, .inl ⟨v, (Finset.sup_univ_eq_iSup _).symm⟩⟩
  | @ker κ _ _ _ v U hU =>
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim U fun _ => ⊥, ?_, .inr ⟨Matrix.fromRows 1 v, ?_⟩⟩
    · rintro (i | k)
      exacts [(hU i).imp_right .inl, .inr (.inr rfl)]
    · rw [rows_fromRows, ← cols_one]
      congr 1
      · rw [← Finset.sup_univ_eq_iSup, cols]
        congr 1
        funext i
        congr 1
        funext m
        simp [Matrix.one_apply, Pi.single_apply]
      · exact ext_mem fun x => by simp only [mem_rows, mem_comap, mem_bot, funext_iff, Pi.zero_apply, forall_const]

end AbcFoundations.Tiling.ProductColumnRowCalculus
