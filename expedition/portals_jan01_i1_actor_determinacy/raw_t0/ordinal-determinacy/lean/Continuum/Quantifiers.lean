import Continuum.DoubleStage
namespace CanonicalContinuum.Definition
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Rebuild
noncomputable section
variable {M V B C A X Y K G P R I x y z t p q : Z}
variable {α β : Type} {T : Z → Prop} {Q : Env α → Prop}

theorem Pred.inClass (f : Class V T M) (i : α) : Pred V T (fun v : Env α => v i ∈ M) :=
  f.relabel (fun _ => i)

theorem Pred.groundExists {S : Env (Option α) → Prop} (h : Pred V T S)
    (f : Class V T M) (u : M ⊆ V) : Pred V T (fun v => ∃ x ∈ M, S (bindVar x v)) := by
  apply ((Pred.inClass f none).conj h).bind.change
  intro v _
  exact ⟨fun ⟨x,_,a,w⟩ => ⟨x,a,w⟩,fun ⟨x,a,w⟩ => ⟨x,u a,a,w⟩⟩

theorem Pred.params [Finite β] {S : Env (α ⊕ β) → Prop} (h : Pred V T S)
    (f : Class V T M) (u : M ⊆ V) :
    Pred V T (fun v => ∃ w, InModel M w ∧ S (Sum.elim v w)) := by
  induction β using Finite.induction_empty_option with
  | of_equiv e ih =>
    apply (ih (h.relabel (Sum.map id e.symm))).change
    intro v _
    constructor
    · rintro ⟨w,a,b⟩
      refine ⟨w ∘ e.symm,fun _ => a _,?_⟩
      have l : Sum.elim v w ∘ Sum.map id e.symm = Sum.elim v (w ∘ e.symm) := by
        funext i; cases i <;> rfl
      exact l ▸ b
    rintro ⟨w,a,b⟩
    refine ⟨w ∘ e,fun _ => a _,?_⟩
    have l : Sum.elim v (w ∘ e) ∘ Sum.map id e.symm = Sum.elim v w := by
      funext i; rcases i with _|i
      · rfl
      exact congrArg w (e.apply_symm_apply i)
    exact (congrArg S l).symm ▸ b
  | h_empty =>
    apply (h.relabel (Sum.elim id PEmpty.elim)).change
    intro v _
    have l (w : Env PEmpty) : v ∘ Sum.elim id PEmpty.elim = Sum.elim v w := by
      funext i; rcases i with _|i; rfl; exact i.elim
    exact ⟨fun a => ⟨PEmpty.elim,fun i => i.elim,(l _) ▸ a⟩,
      fun ⟨w,_,a⟩ => (congrArg S (l w)).symm ▸ a⟩
  | @h_option β _ ih =>
    let r : α ⊕ Option β → Option (α ⊕ β) := Sum.elim (some ∘ Sum.inl) (Option.map Sum.inr)
    apply (ih ((h.relabel r).groundExists f u)).change
    intro v _
    have k (w : Env (Option β)) :
        bindVar (w none) (Sum.elim v (w ∘ some)) ∘ r = Sum.elim v w := by
      funext i; rcases i with _|(_|_) <;> rfl
    constructor
    · rintro ⟨w,a,x,b,c⟩
      have l : bindVar x (Sum.elim v w) ∘ r = Sum.elim v (bindVar x w) := by
        funext i; rcases i with _|(_|_) <;> rfl
      exact ⟨_,a.cons b,l ▸ c⟩
    rintro ⟨w,a,b⟩
    exact ⟨w ∘ some,fun _ => a _,w none,a none,(congrArg S (k w)).symm ▸ b⟩
end
end CanonicalContinuum.Definition
