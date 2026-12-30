module

public import AbcConjecture.Foundations.Places.JoinDegree.Defs
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Calculus
public import AbcConjecture.Foundations.Preliminaries.Filtrations.Finite

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations.JoinSpan
open PP.Sub FiniteLengthSystem
universe u

variable {K : Type} [Field K] {M : FiniteLengthSystem.{u} K} {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']

theorem length_nonneg₄ (A : M.Sub ρ) : 0 ≤ lg A := RkLat.val_nonneg A
theorem length_mono₃ {A B : M.Sub ρ} (h : A ≤ B) : lg A ≤ lg B := length_strictMono.monotone h

theorem length_map_sub_le (t : Matrix ρ' ρ K) {A B : M.Sub ρ} (h : B ≤ A) :
    lg (M := M) (A.map t) - lg (M := M) (B.map t) ≤ lg A - lg B := by
  have := length_mono₃ (inf_le_inf_right (comap t ⊥) h)
  linarith [length_eq_map_add_ker t A, length_eq_map_add_ker t B]

theorem length_map_le₅ (t : Matrix ρ' ρ K) (A : M.Sub ρ) : lg (M := M) (A.map t) ≤ lg A := by
  simpa only [PP.Sub.map_bot, length_bot₂, sub_zero] using length_map_sub_le t (bot_le : ⊥ ≤ A)

theorem length_map_of_leftInverse₂ [DecidableEq ρ] {t : Matrix ρ' ρ K} {s : Matrix ρ ρ' K} (h : s * t = 1) (A : M.Sub ρ) :
    lg (M := M) (A.map t) = lg A := by
  rw [length_eq_map_add_ker t A, ker_eq_bot h, inf_bot_eq, length_bot₂, add_zero]

theorem rel_map_le (t : Matrix ρ' ρ K) (A B : M.Sub ρ) :
    ValLat.rel (L := M.Sub ρ') (A.map t) (B.map t) ≤ ValLat.rel A B :=
  (sub_le_sub_left (length_mono₃ (map_inf_le t A B)) _).trans (length_map_sub_le t inf_le_left)

section
omit [Fintype κ] [Fintype κ']
theorem col_le_colSpan (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) (i : κ) :
    col (fun j => (v j i : K)) (U i) ≤ colSpan v U := le_iSup (fun i => col (fun j => (v j i : K)) (U i)) i

theorem colSpan_le {v : Matrix ρ κ ℤ} {U : κ → M.Sub Unit} {S : M.Sub ρ}
    (h : ∀ i, col (fun j => (v j i : K)) (U i) ≤ S) : colSpan v U ≤ S := iSup_le h

theorem colSpan_mono (v : Matrix ρ κ ℤ) : Monotone (colSpan (M := M) v) :=
  fun _ _ h => iSup_mono fun i => col_mono _ (h i)

theorem colSpan_bot (v : Matrix ρ κ ℤ) : colSpan (M := M) v ⊥ = ⊥ :=
  le_bot_iff.1 (colSpan_le fun _ => (PP.Sub.map_bot _).le)

theorem colSpan_eq_top [DecidableEq ρ] {v : Matrix ρ κ ℤ} {U : κ → M.Sub Unit}
    (h : ∀ j, ∃ i, U i = ⊤ ∧ ∀ j', v j' i = if j' = j then 1 else 0) : colSpan v U = ⊤ := by
  refine top_le_iff.1 fun x _ => ?_
  rw [← Finset.univ_sum_single x]
  refine Submodule.sum_mem _ fun j _ => ?_
  obtain ⟨i, hU, hv⟩ := h j
  refine col_le_colSpan v U i (mem_col.2 ⟨x j, hU ▸ mem_top _, funext fun j' => ?_⟩)
  by_cases e : j' = j <;> simp [hv, e]

theorem colSpan_top [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hv : HasUnits v) : colSpan (M := M) v ⊤ = ⊤ :=
  colSpan_eq_top fun j => (hv j).imp fun _ h => ⟨rfl, h⟩

theorem colSpan_map (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    (colSpan v U).map (intCastMatrix₂ K p) = colSpan (p * v) U := by
  refine ((gc_map_comap (intCastMatrix₂ K p)).l_iSup (f := fun i => col (fun j => (v j i : K)) (U i))).trans
    (iSup_congr fun i => ?_)
  rw [col_map]
  congr 1
  funext j
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem colSpan_fromCols (v : Matrix ρ κ ℤ) (v' : Matrix ρ κ' ℤ) (U : κ ⊕ κ' → M.Sub Unit) :
    colSpan (Matrix.fromCols v v') U = colSpan v (fun i => U (.inl i)) ⊔ colSpan v' fun i => U (.inr i) :=
  iSup_sum

theorem colSpan_zero (U : κ → M.Sub Unit) : colSpan (0 : Matrix ρ κ ℤ) U = ⊥ :=
  le_bot_iff.1 (colSpan_le fun i => by
    rintro x hx
    obtain ⟨w, -, rfl⟩ := mem_col.1 hx
    exact mem_bot.2 (by funext j; simp))

theorem col_mul {q : K} (hq : q ≠ 0) (w : ρ → K) (U : M.Sub Unit) : col (fun j => q * w j) U = col w U :=
  map_smul_of_isUnit hq.isUnit (Matrix.of fun j (_ : Unit) => w j) U
end

theorem rel_colSpan_le (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) :
    ValLat.rel (colSpan v U) (colSpan v V) ≤ ∑ i, ValLat.rel (U i) (V i) := by
  rw [colSpan, ← Finset.sup_univ_eq_iSup]
  exact (ValLat.rel_finsetSup_le _ _ _).trans (Finset.sum_le_sum fun i _ =>
    (ValLat.rel_anti_right _ (col_le_colSpan v V i)).trans (rel_map_le _ _ _))

theorem length_colSpan_sub_le_rel (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) :
    lg (colSpan v U) - lg (colSpan v V) ≤ ∑ i, ValLat.rel (U i) (V i) :=
  (sub_le_sub_left (length_mono₃ inf_le_right) _).trans (rel_colSpan_le v U V)

theorem length_colSpan_sub_le (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) (h : V ≤ U) :
    lg (colSpan v U) - lg (colSpan v V) ≤ ∑ i, (lg (U i) - lg (V i)) := by
  refine (length_colSpan_sub_le_rel v U V).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [ValLat.rel, inf_eq_right.2 (h i)]
  rfl

theorem length_colSpan_one [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    lg (colSpan (1 : Matrix ρ ρ ℤ) U) = ∑ j, lg (U j) := by
  have up := length_colSpan_sub_le (1 : Matrix ρ ρ ℤ) U ⊥ bot_le
  have low := length_colSpan_sub_le (1 : Matrix ρ ρ ℤ) ⊤ U le_top
  rw [colSpan_top fun j => ⟨j, fun j' => Matrix.one_apply⟩, length_top_eq] at low
  simp only [colSpan_bot, Pi.bot_apply, length_bot₂, sub_zero] at up
  simp only [Pi.top_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at low
  rw [FiniteLengthSystem.mass] at low
  linarith

omit [Fintype κ'] in
theorem colSpan_mul_le (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ) {U : κ → M.Sub Unit} {U' : κ' → M.Sub Unit}
    (h : ∀ i i', q i i' ≠ 0 → U' i' ≤ U i) : colSpan (v * q) U' ≤ colSpan v U := by
  refine colSpan_le fun i' x hx => ?_
  obtain ⟨w, hw, rfl⟩ := mem_col.1 hx
  have e : (fun j => (((v * q) j i' : ℤ) : K) • w) = ∑ i, (q i i' : K) • fun j => (v j i : K) • w := by
    funext j
    simp [Matrix.mul_apply, Finset.sum_smul, smul_smul, mul_comm]
  rw [e]
  refine Submodule.sum_mem _ fun i _ => ?_
  rcases eq_or_ne (q i i') 0 with h₀ | h₀
  · simp [h₀]
  · exact Submodule.smul_mem _ _ (col_le_colSpan v U i (mem_col.2 ⟨w, h i i' h₀ hw, rfl⟩))

section Blocks
omit [Fintype κ] [Fintype κ']
variable [DecidableEq ρ] [DecidableEq ρ'] (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ)
  (U : κ ⊕ κ' → M.Sub Unit)

omit [DecidableEq ρ'] in
private theorem length_colSpan_fromRows_zero (V : κ → M.Sub Unit) :
    lg (colSpan (Matrix.fromRows v (0 : Matrix ρ' κ ℤ)) V) = lg (colSpan v V) := by
  have e : Matrix.fromRows v (0 : Matrix ρ' κ ℤ) = Matrix.fromRows (1 : Matrix ρ ρ ℤ) (0 : Matrix ρ' ρ ℤ) * v := by
    simp [Matrix.fromRows_mul]
  rw [e, ← colSpan_map]
  refine length_map_of_leftInverse₂ (s := Matrix.fromCols 1 0) ?_ _
  ext j j'
  simp [Matrix.mul_apply, Matrix.one_apply]

theorem add_le_length_colSpan_fromBlocks : lg (colSpan v fun i => U (.inl i)) + lg (colSpan v' fun i => U (.inr i)) ≤
    lg (colSpan (Matrix.fromBlocks v w 0 v') U) := by
  let p : Matrix ρ' (ρ ⊕ ρ') ℤ := Matrix.fromCols 0 1
  have image : (colSpan (Matrix.fromBlocks v w 0 v') U).map (intCastMatrix₂ K p) = colSpan v' fun i => U (.inr i) := by
    rw [colSpan_map, Matrix.fromCols_mul_fromBlocks, colSpan_fromCols]
    simp [colSpan_zero]
  have ker : colSpan (Matrix.fromRows v (0 : Matrix ρ' κ ℤ)) (fun i => U (.inl i)) ≤
      colSpan (Matrix.fromBlocks v w 0 v') U ⊓ comap (intCastMatrix₂ K p) ⊥ := by
    refine le_inf ?_ (map_le_iff.1 ?_)
    · rw [← Matrix.fromCols_fromRows_eq_fromBlocks, colSpan_fromCols]
      exact le_sup_left
    · rw [colSpan_map, Matrix.fromCols_mul_fromRows]
      simp [colSpan_zero]
  rw [length_eq_map_add_ker (intCastMatrix₂ K p) (colSpan (Matrix.fromBlocks v w 0 v') U), image, add_comm,
    ← length_colSpan_fromRows_zero (ρ' := ρ') v]
  exact add_le_add le_rfl (length_mono₃ ker)

theorem length_colSpan_blockDiagonal : lg (colSpan (Matrix.fromBlocks v 0 0 v') U) =
    lg (colSpan v fun i => U (.inl i)) + lg (colSpan v' fun i => U (.inr i)) := by
  refine le_antisymm ?_ (add_le_length_colSpan_fromBlocks v 0 v' U)
  have e : Matrix.fromRows v (0 : Matrix ρ' κ ℤ) = Matrix.fromRows (1 : Matrix ρ ρ ℤ) (0 : Matrix ρ' ρ ℤ) * v := by
    simp [Matrix.fromRows_mul]
  have e' : Matrix.fromRows (0 : Matrix ρ κ' ℤ) v' =
      Matrix.fromRows (0 : Matrix ρ ρ' ℤ) (1 : Matrix ρ' ρ' ℤ) * v' := by simp [Matrix.fromRows_mul]
  rw [← Matrix.fromCols_fromRows_eq_fromBlocks, colSpan_fromCols, e, e', ← colSpan_map, ← colSpan_map]
  refine le_trans (le_add_of_nonneg_right (length_nonneg₄ _)) ((length_modular₂ _ _).trans_le ?_)
  exact add_le_add (length_map_le₅ _ _) (length_map_le₅ _ _)
end Blocks

end AbcFoundations.JoinSpan
