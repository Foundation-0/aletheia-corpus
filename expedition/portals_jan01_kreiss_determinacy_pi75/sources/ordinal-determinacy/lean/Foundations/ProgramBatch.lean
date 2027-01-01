import Foundations.ProgramPick

/-! Return several witnesses to the same query, with all resulting
coordinate tables still internal to the enclosing model. -/
namespace UniversalDet.Foundations.Program
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}
variable {α' β' : Type}

abbrev Batch (α : Type) (n : ℕ) := Z → (α → Z) → (Fin n → Z) → Prop

def rest (T : Batch ι (n+1)) : Batch (Option ι) n :=
  fun W v u => T W (v ∘ some) (Fin.cases (v none) u)

theorem rest_code {T : Batch ι (n+1)} (c : Block.Code T) : Block.Code (rest T) := by
  intro β f g
  refine Block.change (c (f ∘ some) (Fin.cases (f none) g)) ?_
  intro W v
  have e : v ∘ (Fin.cases (f none) g : Fin (n+1) → β) =
      Fin.cases (v (f none)) (v ∘ g) := by funext i; cases i using Fin.cases <;> rfl
  rw [e]
  rfl

def first (T : Batch ι (n+1)) : Copy.One ι := fun W v x =>
  ∃ B ∈ W, ∃ u, InModel B u ∧ rest T W (bindVar x v) u

theorem first_code {T : Batch ι (n+1)} (c : Block.Code T) : Copy.Coded (first T) := by
  intro β f x
  unfold first
  apply Expressible.bound
  apply Block.exists_tuple (R := fun W r u =>
    rest T W (bindVar (r (some x)) (r ∘ some ∘ f)) u)
  intro γ h g
  let a : Option ι → γ := fun i => Option.elim i (h (some x)) (h ∘ some ∘ f)
  refine Block.change (rest_code c a g) ?_
  intro W v
  rw [show v ∘ a = bindVar (v (h (some x))) (v ∘ h ∘ some ∘ f) by
    funext i; cases i <;> rfl]
  rfl

theorem batch [Fintype ι] (b' : Base M P) (v : ι → Op M P)
    {T : Batch ι n} (c : Block.Code T) :
    ∃ u : Fin n → Op M P, ∀ x ∈ P, (∃ w, InModel P w ∧ T P (inputs v x) w) →
      T P (inputs v x) (inputs u x) := by
  induction n generalizing ι with
  | zero =>
    refine ⟨Fin.elim0,?_⟩
    rintro x _ ⟨w,_,h⟩
    rwa [show inputs (Fin.elim0 : Fin 0 → Op M P) x = w from funext fun i => i.elim0]
  | succ n ih =>
    obtain ⟨f,a⟩ := single b' v (first_code c)
    let r : Option ι → Op M P := fun i => Option.elim i f v
    obtain ⟨u,g⟩ := ih r (rest_code c)
    refine ⟨Fin.cases f u,?_⟩
    rintro x i ⟨w,k,h⟩
    obtain ⟨_,b,l⟩ := bounded_tuple b'.inner.1 (v := w ∘ Fin.succ) (fun i => k _)
    obtain ⟨_,o,t,l',q⟩ := a _ i ⟨_,k 0,_,b,_,l,by
      change T P (inputs v x) (Fin.cases (w 0) (w ∘ Fin.succ))
      rwa [show (Fin.cases (w 0) (w ∘ Fin.succ) : Fin (n+1) → Z) = w by
        funext i; cases i using Fin.cases <;> rfl]⟩
    have y := g _ i ⟨t,fun n => b'.inner.1.trans _ o (l' n),q⟩
    rw [show inputs (Fin.cases f u : Fin (n+1) → Op M P) x =
        Fin.cases (f x) (inputs u x) by funext i; cases i using Fin.cases <;> rfl]
    exact y

end
end UniversalDet.Foundations.Program
