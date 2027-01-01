import Continuum.Language
namespace CanonicalContinuum.Definition
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Comparison.Hull
open CanonicalContinuum.Matrix CanonicalContinuum.Cone
noncomputable section
variable {M V B C A X Y K G P R I t x y z : Z}
variable {α β γ : Type} {T U : Z → Prop} {Q : Env α → Prop}

theorem parameter (a : x ∈ M) (b : T x) : Def M T x :=
  ⟨a,Unit,inferInstance,(fun _ => x),.eq (.inl ()) (.inr ()),fun _ => a,
    fun _ => b,fun _ _ => Iff.rfl⟩

theorem Def.intro (a : x ∈ M) (φ : Form (Option α)) [Fintype α] (v : Env α)
    (u : InModel M v) (t : ∀ i, T (v i))
    (h : ∀ y ∈ M, Holds M φ (bindVar y v) ↔ y = x) : Def M T x := by
  let f : Option α → Unit ⊕ α := fun i => i.elim (.inl ()) Sum.inr
  refine ⟨a,α,inferInstance,v,rename f φ,u,t,?_⟩
  intro w hw
  have e : Sum.elim w v ∘ f = bindVar (w ()) v := by funext i; cases i <;> rfl
  unfold Holds
  rw [sat_rename,e]
  exact h _ (hw ())

theorem Pred.unpack {S : Z → Prop} (h : Pred M T (fun v : Env Unit => S (v ()))) :
    ∃ (n : ℕ) (φ : Form (Option (Fin n))) (v : Env (Fin n)),
      InModel M v ∧ (∀ i, T (v i)) ∧ ∀ x ∈ M, Holds M φ (bindVar x v) ↔ S x := by
  obtain ⟨α,c,v,φ,a,b,k⟩ := h
  let e := Fintype.equivFin α
  let f : Unit ⊕ α → Option (Fin (Fintype.card α)) := Sum.elim (fun _ => none) (some ∘ e)
  refine ⟨_,rename f φ,v ∘ e.symm,fun _ => a _,fun _ => b _,?_⟩
  intro x hx
  have u : bindVar x (v ∘ e.symm) ∘ f = Sum.elim (fun _ => x) v := by
    funext i
    rcases i with _|i
    · rfl
    exact congrArg v (e.symm_apply_apply i)
  unfold Holds
  rw [sat_rename,u]
  exact k _ (fun _ => hx)

theorem def_iff : Def M T x ↔ x ∈ M ∧ ∃ (n : ℕ) (φ : Form (Option (Fin n))) (v : Env (Fin n)),
    InModel M v ∧ (∀ i, T (v i)) ∧ ∀ y ∈ M, Holds M φ (bindVar y v) ↔ y = x := by
  refine ⟨fun h => ⟨h.1,Pred.unpack (S := fun y => y = x) h.2⟩,?_⟩
  rintro ⟨a,_,φ,v,b,c,d⟩
  exact Def.intro a φ v b c d

theorem od_iff : OD M x ↔ Def M ZFSet.IsOrdinal x := def_iff.symm

theorem Pred.fixMany [Finite β] {S : Env (α ⊕ β) → Prop} (h : Pred M T S)
    {f : Env β} (a : ∀ i, Def M T (f i)) : Pred M T (fun v => S (Sum.elim v f)) := by
  induction β using Finite.induction_empty_option with
  | of_equiv e ih =>
    have w := ih (h.relabel (Sum.map id e.symm)) (f := f ∘ e) (fun i => a (e i))
    apply w.change
    intro v _
    have k : Sum.elim v (f ∘ e) ∘ Sum.map id e.symm = Sum.elim v f := by
      funext i
      rcases i with _|i
      · rfl
      exact congrArg f (e.apply_symm_apply i)
    exact iff_of_eq (congrArg S k)
  | h_empty =>
    apply (h.relabel (Sum.elim id PEmpty.elim)).change
    intro v _
    have k : v ∘ Sum.elim id PEmpty.elim = Sum.elim v f := by
      funext i; rcases i with _|i; rfl; exact i.elim
    exact iff_of_eq (congrArg S k)
  | @h_option β _ ih =>
    let r : α ⊕ Option β → Option (α ⊕ β) := Sum.elim (some ∘ Sum.inl) (Option.map Sum.inr)
    have w := ih ((h.relabel r).fix (a none)) (f := f ∘ some) (fun i => a (some i))
    apply w.change
    intro v _
    have k : bindVar (f none) (Sum.elim v (f ∘ some)) ∘ r = Sum.elim v f := by
      funext i; rcases i with _|(_|_) <;> rfl
    exact iff_of_eq (congrArg S k)

theorem Pred.constants [Finite β] {S : Env (Option β) → Prop} (h : Pred M T S)
    {f : Env β} (a : ∀ i, Def M T (f i)) :
    Pred M T (fun v : Env Unit => S (bindVar (v ()) f)) := by
  let r : Option β → Unit ⊕ β := fun i => i.elim (.inl ()) Sum.inr
  apply ((h.relabel r).fixMany a).change
  intro v _
  have e : Sum.elim v f ∘ r = bindVar (v ()) f := by funext i; cases i <;> rfl
  exact iff_of_eq (congrArg S e)

theorem Def.compose (h : Def M T x) (u : ∀ y ∈ M, T y → Def M U y) : Def M U x := by
  obtain ⟨a,_,φ,v,q,w,k⟩ := def_iff.mp h
  refine ⟨a,((Pred.pure (M := M) φ).constants (fun i => u _ (q i) (w i))).change ?_⟩
  exact fun _ b => k _ (b ())

end
end CanonicalContinuum.Definition
