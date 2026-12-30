import AbcConjecture.NumberFields.RootDiscriminantBound.Degree

open scoped ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations NumberField Module

variable {A : Arith} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : ArithOver A F}
namespace ArithOver

private theorem op_mono (B : ArithOver A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) {S S' : (B.pl ℓ).T.toPP.Sub ι} (h : S ≤ S') : B.op ℓ t S ≤ B.op ℓ t S' := by
  have := B.op_sup ℓ t S S'
  rw [sup_eq_right.2 h] at this
  rw [this]
  exact le_sup_left

private theorem op_zero (B : ArithOver A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : (B.pl ℓ).T.toPP.Sub ι) : B.op ℓ (0 : Matrix κ ι (𝓞 F)) S = ⊥ := by
  have h := B.op_int ℓ (0 : Matrix κ ι ℤ) S
  rw [PP.Sub.map_zero_matrix] at h
  simpa [intCastMatrix₂] using h

private theorem op_sum_le (B : ArithOver A F) (ℓ : Nat.Primes) {ι κ α : Type} [Fintype ι] [Fintype κ]
    (s : Finset α) (f : α → Matrix κ ι (𝓞 F)) (S : (B.pl ℓ).T.toPP.Sub ι) :
    B.op ℓ (∑ x ∈ s, f x) S ≤ s.sup fun x => B.op ℓ (f x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [op_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (B.op_add ℓ _ _ S).trans (sup_le_sup_left ih _)

omit [NumberField F] in
private theorem single_eq {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (k : κ) (i : ι) (a : 𝓞 F) :
    Matrix.single k i a = intCastMatrix₂ (𝓞 F) (selectionMatrix₂ ℤ fun _ : Unit => k).transpose *
      ((Matrix.of fun _ _ : Unit => a) * intCastMatrix₂ (𝓞 F) (selectionMatrix₂ ℤ fun _ : Unit => i)) := by
  ext k' i'
  by_cases hk : k' = k <;> by_cases hi : i' = i <;>
    simp [Matrix.mul_apply, selectionMatrix₂, intCastMatrix₂, hk, hi, @eq_comm _ k k', @eq_comm _ i i']

theorem op_pow_le (B : ArithOver A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F))
    (n : B.X ℓ) (hn : B.IsStable ℓ n) : B.op ℓ t (n.pt.1.pow ι) ≤ n.pt.1.pow κ := by
  classical
  rw [Matrix.matrix_eq_sum_single t]
  refine (op_sum_le B ℓ _ _ _).trans (Finset.sup_le fun k _ => ?_)
  refine (op_sum_le B ℓ _ _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [single_eq, B.op_mul, B.op_mul, B.op_int, B.op_int]
  have hrow : (n.pt.1.pow ι).map (selectionMatrix₂ ℤ fun _ : Unit => i) ≤ n.pt.1 := by
    simpa [PP.Sub.pow_unit] using PP.Sub.map_pow_le (selectionMatrix₂ ℤ fun _ : Unit => i) n.pt.1
  have hsc := (op_mono B ℓ _ hrow).trans (hn (t k i))
  refine (PP.Sub.map_mono _ hsc).trans ?_
  simpa [PP.Sub.pow_unit] using PP.Sub.map_pow_le (selectionMatrix₂ ℤ fun _ : Unit => k).transpose (n.pt.1.pow Unit)

end ArithOver

end AbcNumberFields.DegreeFree
