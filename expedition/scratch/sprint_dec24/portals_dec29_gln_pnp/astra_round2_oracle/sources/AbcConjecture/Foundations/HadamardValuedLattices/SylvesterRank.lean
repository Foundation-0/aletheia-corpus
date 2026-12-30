module

public import AbcConjecture.Foundations.HadamardValuedLattices.GeneratedSystems
public import AbcConjecture.Foundations.HadamardValuedLattices.Ultraproduct
import AbcConjecture.Foundations.HadamardValuedLattices.GenericModule.Main

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

structure Sylvester (R : Type) [CommRing R] (T : Type) [Preorder T] where
  rk : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], (κ → T) → (ι → T) → Matrix κ ι R → ℝ≥0
  rk_zero : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → T) (a : ι → T), rk b a 0 = 0
  rk_mul : ∀ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] (c : μ → T) (b : κ → T) (a : ι → T)
    (s : Matrix μ κ R) (t : Matrix κ ι R), (∀ m k, s m k ≠ 0 → b k ≤ c m) → (∀ k i, t k i ≠ 0 → a i ≤ b k) →
    rk c a (s * t) ≤ rk c b s ∧ rk c a (s * t) ≤ rk b a t
  rk_block : ∀ {ι ι' κ κ'} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (b : κ → T) (b' : κ' → T)
    (a : ι → T) (a' : ι' → T) (t : Matrix κ ι R) (t' : Matrix κ' ι' R) (w : Matrix κ ι' R),
    (∀ k i, t k i ≠ 0 → a i ≤ b k) → (∀ k i, t' k i ≠ 0 → a' i ≤ b' k) → (∀ k i, w k i ≠ 0 → a' i ≤ b k) →
    rk (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t 0 0 t') = rk b a t + rk b' a' t' ∧
    rk b a t + rk b' a' t' ≤ rk (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t w 0 t')
private def Sylvester.topRank {R T : Type} [CommRing R] [Preorder T] [OrderTop T] (r : Sylvester R T) :
    GenericModule.TopRank R T where
  N a t := r.rk (fun _ => ⊤) a t
  zero a := by rw [r.rk_zero, NNReal.coe_zero]
  row a s t := (r.rk_mul _ (fun _ => ⊤) a s t (fun _ _ _ => le_top) fun _ _ _ => le_top).2
  col b a s t h := (r.rk_mul _ b a s t (fun _ _ _ => le_top) h).1
  diag a a' t t' := by
    have h := (r.rk_block (fun _ => ⊤) (fun _ => ⊤) a a' t t' 0 (fun _ _ _ => le_top) (fun _ _ _ => le_top)
      fun _ _ _ => le_top).1
    rw [Sum.elim_lam_const_lam_const] at h
    exact_mod_cast h.le
  tri a a' t t' w := by
    have h := (r.rk_block (fun _ => ⊤) (fun _ => ⊤) a a' t t' w (fun _ _ _ => le_top) (fun _ _ _ => le_top)
      fun _ _ _ => le_top).2
    rw [Sum.elim_lam_const_lam_const] at h
    exact_mod_cast h
theorem Sylvester.exists_len {R T : Type} [CommRing R] [Preorder T] [OrderTop T] (r : Sylvester R T) :
    ∃ (M : FiniteLengthSystem.{0} R) (U : T → M.Sub Unit), Monotone U ∧ U ⊤ = ⊤ ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → T) (t : Matrix κ ι R),
        FiniteLengthSystem.lg (M := M) (⨆ i, PP.Sub.col (fun k => t k i) (U (a i))) = r.rk (fun _ => ⊤) a t :=
  r.topRank.exists_len

end AbcFoundations
