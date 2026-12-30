module

public import AbcConjecture.Foundations.Places.DegreeExistence.Nesting.Basic

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
namespace Nest
open Arith
variable {A : Arith} {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

theorem exists_pivot {n : ℕ} (h : Fintype.card ι = n + 1) : Nonempty (Option (Fin n) ≃ ι) :=
  ⟨Fintype.equivOfCardEq (by rw [Fintype.card_option, Fintype.card_fin, h])⟩

theorem closes_by_unit_columns_of_card (α : ℝ) (n : ℕ) : ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ S : A.M.Sub ι,
    ∃ X, A.Closes ι S (fun _ => α) 0 X (α * FiniteLengthSystem.lg S) := by
  induction n with
  | zero =>
    intro ι _ hι S
    have := Fintype.card_eq_zero_iff.1 hι
    refine ⟨0, ?_⟩
    rw [eq_bot_of_isEmpty S, FiniteLengthSystem.length_bot₂, mul_zero]
    exact Closes.nil ι _ _ _
  | succ n ih =>
    intro ι _ hι S
    obtain ⟨e⟩ := exists_pivot hι
    obtain ⟨X, hX⟩ := ih (Fin n) (Fintype.card_fin n) (img (stepMat e 0) S)
    have hstep := Closes.step e 0 S (fun _ => α) 0 X _ (fun j hj => absurd rfl hj) hX
    refine ⟨A.eTotalTorsion (stepMat e 0) S + X, ?_⟩
    convert hstep using 1
    simp
    ring

def rowCount (g : Matrix κ ι ℤ) (k : κ) : ℕ := ∑ i, if g k i = 0 then 0 else 1

open Classical in
def gateMatrix {ι κ : Type} (g : Matrix κ ι ℤ) : Matrix κ (ι ⊕ κ) ℤ := Matrix.fromCols g (1 : Matrix κ κ ℤ)

def gateRowEquiv {ι ι' : Type} (e : Option ι' ≃ ι) (κ : Type) : Option (ι' ⊕ κ) ≃ ι ⊕ κ where
  toFun o := o.elim (.inl (e none)) (Sum.map (fun i => e (some i)) id)
  invFun := Sum.elim (fun i => (e.symm i).map .inl) fun k => some (.inr k)
  left_inv o := by rcases o with _ | i | k <;> simp
  right_inv j := by
    rcases j with i | k
    · obtain ⟨o, rfl⟩ := e.surjective i
      cases o <;> simp
    · simp

omit [Fintype ι] in
theorem gateMatrix_mul_columnStep (e : Option ι' ≃ ι) (g : Matrix κ ι ℤ) :
    gateMatrix (g.submatrix id fun i => e (some i)) *
      stepMat (gateRowEquiv e κ) (Sum.elim 0 fun k => -g k (e none)) = gateMatrix g := by
  classical
  ext k j
  rcases j with i | k'
  · obtain ⟨o, rfl⟩ := e.surjective i
    cases o <;> simp [Matrix.mul_apply, gateMatrix, stepMat, gateRowEquiv, Matrix.one_apply]
  · simp [Matrix.mul_apply, gateMatrix, stepMat, gateRowEquiv, Matrix.one_apply]

omit [Fintype κ] in
theorem rowCount_step (e : Option ι' ≃ ι) (g : Matrix κ ι ℤ) (k : κ) :
    rowCount g k = (if g k (e none) = 0 then 0 else 1) + rowCount (g.submatrix id fun i => e (some i)) k := by
  rw [rowCount, ← e.sum_comp, Fintype.sum_option]
  rfl

theorem exists_closes_of_gateMatrix {b : κ → ℝ} {X : ℝ≥0∞} {y : ℝ} (n : ℕ) :
    ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ (g : Matrix κ ι ℤ) (S : A.M.Sub (ι ⊕ κ)) (a : ι → ℝ)
      (c : κ → ℕ), (∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) →
      FiniteLengthSystem.lg (img (gateMatrix g) S) = FiniteLengthSystem.lg S →
      A.Closes κ (img (gateMatrix g) S) b (fun k => c k + rowCount g k) X y →
      ∃ X', X + A.eTotalTorsion (gateMatrix g) S ≤ X' ∧ A.Closes (ι ⊕ κ) S (Sum.elim a b) (Sum.elim 0 c) X' y := by
  induction n with
  | zero =>
    intro ι _ hι g S a c _ _ h
    have := Fintype.card_eq_zero_iff.1 hι
    have ht : gateMatrix g = bijectionMatrix ℤ (Equiv.emptySum ι κ).symm.symm := by
      ext k j
      rcases j with i | k'
      · exact isEmptyElim i
      · by_cases hk : k = k' <;> simp [gateMatrix, bijectionMatrix, hk, eq_comm]
    obtain ⟨h0, hrun⟩ := closes_of_renaming (Equiv.emptySum ι κ).symm ht h
    refine ⟨X, by simp [h0], ?_⟩
    convert hrun using 1 <;> funext j <;> rcases j with i | k
    exacts [isEmptyElim i, rfl, isEmptyElim i, by simp [rowCount]]
  | succ n ih =>
    intro ι _ hι g S a c hab hlg h
    obtain ⟨e⟩ := exists_pivot hι
    set p := stepMat (gateRowEquiv e κ) (Sum.elim 0 fun k => -g k (e none)) with hp
    set g' := g.submatrix id fun i => e (some i) with hg'
    have hmul : gateMatrix g' * p = gateMatrix g := gateMatrix_mul_columnStep e g
    have himg : img (gateMatrix g') (img p S) = img (gateMatrix g) S := by rw [img_img, hmul]
    have hshare : FiniteLengthSystem.lg (img p S) = FiniteLengthSystem.lg S := by
      refine le_antisymm (length_map_le₄ _ S) ?_
      rw [← hlg, ← himg]
      exact length_map_le₄ _ _
    obtain ⟨X₁, hX, hrun⟩ := ih (Fin n) (Fintype.card_fin n) g' (img p S) (fun i => a (e (some i)))
      (fun k => c k + if g k (e none) = 0 then 0 else 1) (fun k i => hab k _) (by rw [himg, hlg, hshare])
      (by
        rw [himg]
        convert h using 2 with k
        rw [rowCount_step e g k, add_assoc])
    have hstep := Closes.step (gateRowEquiv e κ) (Sum.elim 0 fun k => -g k (e none)) S (Sum.elim a b)
      (Sum.elim 0 c) X₁ y
      (by rintro (i | k) hj
          · exact absurd rfl hj
          · simpa [gateRowEquiv] using hab k (e none) (by simpa using hj))
      (by convert hrun using 1 <;> funext j <;> cases j <;> simp [gateRowEquiv])
    refine ⟨A.eTotalTorsion p S + X₁, ?_, ?_⟩
    · calc X + A.eTotalTorsion (gateMatrix g) S
          ≤ X + (A.eTotalTorsion (gateMatrix g') (img p S) + A.eTotalTorsion p S) := by
            rw [← hmul]
            exact add_le_add_right (eTotalTorsion_mul_le _ _ S) _
        _ = A.eTotalTorsion p S + (X + A.eTotalTorsion (gateMatrix g') (img p S)) := by ring
        _ ≤ _ := add_le_add_right hX _
    · rw [← hp, hshare] at hstep
      simpa [gateRowEquiv] using hstep

open Classical in
def skipMat (ι κ μ : Type) : Matrix (ι ⊕ (κ ⊕ μ)) (ι ⊕ μ) ℤ := Matrix.fromBlocks 1 0 0 (inrMatrix κ μ)

omit [Fintype κ] in
theorem act_skipMat (x : ι ⊕ μ → A.M.W) : act A.M.W (intCastMatrix₂ ℚ (skipMat ι κ μ)) x =
    Sum.elim (fun i => x (.inl i)) (Sum.elim (fun _ => 0) fun m => x (.inr m)) := by
  classical
  funext j
  rcases j with i | k | m <;> simp [act_apply, skipMat, inrMatrix, Matrix.one_apply]

theorem skipMat_split [DecidableEq ι] [DecidableEq μ] : (skipMat ι κ μ).transpose * skipMat ι κ μ = 1 := by
  classical
  ext j j'
  rcases j with i | m <;> rcases j' with i' | m' <;>
    simp [Matrix.mul_apply, skipMat, inrMatrix, Matrix.one_apply, eq_comm]

theorem gateMatrix_fromRows_mul_skipMat [DecidableEq μ] (g : Matrix κ ι ℤ) :
    gateMatrix (Matrix.fromRows g (0 : Matrix μ ι ℤ)) * skipMat ι κ μ = Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ) := by
  classical
  ext j j'
  rcases j with k | m <;> rcases j' with i' | m' <;>
    simp [Matrix.mul_apply, gateMatrix, skipMat, inrMatrix, Matrix.one_apply, eq_comm]

theorem img_skipMat (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    img (skipMat ι κ μ) (subDirectSum S S') = subDirectSum S (subDirectSum (⊥ : A.M.Sub κ) S') := by
  refine sub_ext fun z => ?_
  simp only [mem_map, mem_oplus, mem_bot, act_skipMat]
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨hx, rfl, hx'⟩
  · rintro ⟨hz, h0, hz'⟩
    refine ⟨Sum.elim (fun i => z (.inl i)) fun m => z (.inr (.inr m)), ⟨hz, hz'⟩, funext fun j => ?_⟩
    rcases j with i | k | m
    exacts [rfl, (congrFun h0 k).symm, rfl]

theorem img_fromBlocks [DecidableEq μ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    img (Matrix.fromBlocks g 0 0 1) (subDirectSum S S') = subDirectSum (img g S) S' := by
  have hact : ∀ x : ι ⊕ μ → A.M.W, act A.M.W (intCastMatrix₂ ℚ (Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ))) x =
      Sum.elim (act A.M.W (intCastMatrix₂ ℚ g) fun i => x (.inl i)) fun m => x (.inr m) := by
    intro x
    funext j
    cases j <;> simp [act_apply, Matrix.one_apply]
  refine sub_ext fun z => ?_
  simp only [mem_map, mem_oplus, hact]
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨⟨_, hx, rfl⟩, hx'⟩
  · rintro ⟨⟨x, hx, e⟩, hz'⟩
    refine ⟨Sum.elim x fun m => z (.inr m), ⟨hx, hz'⟩, funext fun j => ?_⟩
    rcases j with k | m
    exacts [congrFun e k, rfl]

theorem perm_assoc (S : A.M.Sub ι) (T : A.M.Sub κ) (S' : A.M.Sub μ) :
    perm (Equiv.sumAssoc ι κ μ).symm (subDirectSum S (subDirectSum T S')) = subDirectSum (subDirectSum S T) S' := by
  have hact : ∀ x : ι ⊕ (κ ⊕ μ) → A.M.W, act A.M.W (bijectionMatrix ℚ (Equiv.sumAssoc ι κ μ).symm) x =
      fun j => x (Equiv.sumAssoc ι κ μ j) := by
    classical
    intro x
    funext j
    simp only [act_apply, bijectionMatrix, Equiv.symm_apply_eq, ite_smul, one_smul, zero_smul]
    simp
  refine sub_ext fun z => ?_
  simp only [mem_map, mem_oplus, hact]
  constructor
  · rintro ⟨x, ⟨h₁, h₂, h₃⟩, rfl⟩
    exact ⟨⟨h₁, h₂⟩, h₃⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    exact ⟨fun j => z ((Equiv.sumAssoc ι κ μ).symm j), ⟨h₁, h₂, h₃⟩, funext fun j => by simp⟩

theorem sum_log_rowCount (g : Matrix κ ι ℤ) :
    ∑ j : κ ⊕ μ, Real.log (1 + rowCount (Matrix.fromRows g (0 : Matrix μ ι ℤ)) j) = sumLogRowSupport g := by
  simp [sumLogRowSupport, rowCount, Fintype.sum_sum_type, Finset.card_filter, ite_not]
  congr!

theorem gate {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} {S' : A.M.Sub μ}
    {a : ι → ℝ} {b : κ → ℝ} {a' : μ → ℝ} (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) {X y}
    (h : A.Closes (κ ⊕ μ) (subDirectSum (img g S) S') (Sum.elim b a') 0 X y) :
    ∃ X' y', X + A.eTotalTorsion g S ≤ X' ∧ y - sumLogRowSupport g ≤ y' ∧
      A.Closes ((ι ⊕ κ) ⊕ μ) (subDirectSum (subDirectSum S ⊥) S') (Sum.elim (Sum.elim a b) a') 0 X' y' := by
  classical
  set t : Matrix (κ ⊕ μ) (ι ⊕ (κ ⊕ μ)) ℤ := gateMatrix (Matrix.fromRows g 0) with ht
  have hnew : img t (subDirectSum S (subDirectSum ⊥ S')) = subDirectSum (img g S) S' := by
    rw [← img_skipMat, img_img, gateMatrix_fromRows_mul_skipMat, img_fromBlocks]
  have hlg : FiniteLengthSystem.lg (img t (subDirectSum S (subDirectSum ⊥ S'))) = FiniteLengthSystem.lg (subDirectSum S (subDirectSum (⊥ : A.M.Sub κ) S')) := by
    rw [hnew, FiniteLengthSystem.length_oplus, FiniteLengthSystem.length_oplus, FiniteLengthSystem.length_oplus, FiniteLengthSystem.length_bot₂, zero_add, length_img_of_injective hg]
  have htau : A.eTotalTorsion g S ≤ A.eTotalTorsion t (subDirectSum S (subDirectSum ⊥ S')) := by
    calc A.eTotalTorsion g S = A.eTotalTorsion (t * skipMat ι κ μ) (subDirectSum S S') := by
          simp [ht, gateMatrix_fromRows_mul_skipMat, eTotalTorsion, tauAtE_fromBlocks_osum, tauAtE_split _ (Matrix.one_mul 1)]
      _ ≤ _ := eTotalTorsion_mul_le _ _ _
      _ = _ := by rw [eTotalTorsion_eq_zero_of_split skipMat_split, add_zero, img_skipMat]
  obtain ⟨y', hy, hcount⟩ := h.count (rowCount (Matrix.fromRows g 0))
  rw [sum_log_rowCount] at hy
  rw [← hnew] at hcount
  obtain ⟨X', hX, hrun⟩ := exists_closes_of_gateMatrix _ ι rfl (Matrix.fromRows g 0) _ a 0
    (by rintro (k | m) i hi
        exacts [hab k i hi, absurd rfl hi]) hlg hcount
  refine ⟨X', y', (add_le_add_right htau _).trans hX, hy, ?_⟩
  have := hrun.perm (Equiv.sumAssoc ι κ μ).symm
  rw [perm_assoc] at this
  convert this using 1 <;> funext j <;> rcases j with (i | k) | m <;> rfl

end Nest
end AbcFoundations
