import Foundations.TowerTuple

/-! A Skolem witness on a set domain for a formula with finitely
many parameters. Collection bounds the required values before choice. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
variable {α : Type} {R : Forcing.Binary α} {v : α → Z}

def relation (R : Forcing.Binary α) (M : Z) (v : α → Z) (A B : Z) :=
  (prod A B).sep fun p => ∃ a ∈ A, ∃ b ∈ B, p = pair a b ∧ R M v a b

theorem relation_mem [Fintype α] (m : ModelsZF M) (c : Definable R)
    (hv : InModel M v) (ha : A ∈ M) (hb : B ∈ M) : relation R M v A B ∈ M := by
  have k : Expressible (fun W (w : Option (Option (Option α)) → Z) =>
      ∃ x ∈ w (some none), ∃ y ∈ w (some (some none)), w none = pair x y ∧
        R W (w ∘ some ∘ some ∘ some) x y) := by
    apply Expressible.bounded
    apply Expressible.bounded
    apply Expressible.conj (by firstOrder)
    exact c (some ∘ some ∘ some ∘ some ∘ some) (some none) none
  exact AtSeed.sep k m (m.product ha hb) ((hv.cons hb).cons ha)

theorem relation_iff : pair x y ∈ relation R M v A B ↔ x ∈ A ∧ y ∈ B ∧ R M v x y := by
  constructor
  · intro h
    obtain ⟨a,ha,b,hb,e,t⟩ := (mem_sep.mp h).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨ha,hb,t⟩
  exact fun ⟨ha,hb,t⟩ => mem_sep.mpr ⟨pair_mem_prod.mpr ⟨ha,hb⟩,_,ha,_,hb,rfl,t⟩

def Solve (R : Forcing.Binary α) : Forcing.Binary α :=
  fun M v x y => (∃ z ∈ M, R M v x z) → R M v x y

theorem solve_code (c : Definable R) : Definable (Solve R) := by
  intro β f x y
  unfold Solve
  apply Expressible.impl
  · apply Expressible.bound
    exact c (some ∘ f) (some x) none
  exact c f x y

theorem select_on [Fintype α] (m : ModelsZFC M) (c : Definable R)
    (hv : InModel M v) (ha : A ∈ M) :
    ∃ B ∈ M, ∃ F ∈ M, IsFunc A B F ∧
      ∀ x y, pair x y ∈ F → ((∃ z ∈ M, R M v x z) → R M v x y) := by
  obtain ⟨B,hb,k⟩ := Forcing.collection m.1 ha (solve_code c) hv
  obtain ⟨F,hf,f,l⟩ := Omega.select m ha hb (relation_mem m.1 (solve_code c) hv ha hb) (by
    intro x hx
    have t : ∃ y ∈ M, Solve R M v x y := by
      by_cases e : ∃ z ∈ M, R M v x z
      · obtain ⟨z,hz,w⟩ := e
        exact ⟨_,hz,fun _ => w⟩
      exact ⟨_,m.1.empty,fun r => (e r).elim⟩
    obtain ⟨y,hy,w⟩ := k _ hx t
    exact ⟨_,hy,relation_iff.mpr ⟨hx,hy,w⟩⟩)
  exact ⟨_,hb,_,hf,f,fun _ _ e => (relation_iff.mp (l e)).2.2⟩

theorem representative [Fintype α] (m : ModelsZFC M) (c : Definable R)
    (hv : InModel M v) (hx : X ∈ rankIn M κ) :
    ∃ f : Rep M κ, f.X = X ∧ ∀ a ∈ CountableIn M X, (∃ z ∈ M, R M v a z) → R M v a (f.get a) := by
  obtain ⟨B,_,F,hf,u,k⟩ := select_on m c hv (countable_in m.1 (low hx))
  let f : Rep M κ := ⟨X,F,hx,hf,isFunc_unique u,fun _ h =>
    let ⟨x,w,_⟩ := u.2 _ h
    ⟨_,w⟩⟩
  refine ⟨f,rfl,?_⟩
  intro a ha
  have e := f.entry m.1 ha
  rw [trace_self (show a ⊆ f.X from (countable_parts ha).2)] at e
  exact k _ _ e

end
end UniversalDet.Foundations.Tower
