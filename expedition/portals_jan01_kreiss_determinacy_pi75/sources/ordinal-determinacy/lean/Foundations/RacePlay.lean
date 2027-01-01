import Foundations.RaceTables

/-! Every internal play following the strategy has coherent witnesses
for all rounds. The coded path is itself in the original model. -/
namespace UniversalDet.Foundations.Race
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M P X Y Z' : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}
variable {α' β' : Type}
open Program Auxiliary
variable {Λ Γ : Type 1}

structure Execution (M P : Z) (s : State) {X : Z} (x : Play (Letter X))
    (r : Play (Letter P)) (c : ℕ → State) (t : ℕ → Round) : Prop where
  start : c 0 = s
  inside : playZ r ∈ M
  trace : ∀ n, (r n).val = (c n).pack
  length : ∀ n, (c n).n = n
  next : ∀ n, ∃ q b, Advance M P X (c n) (t n) (x n).val q b ∧
    c (n+1) = (c n).append (t n) (x n).val q b

def Runs (M P : Z) (s : State) {X : Z} (x : Play (Letter X)) :=
  ∃ r c t, Execution M P s x r c t

theorem strategy (d : Base M P) (u : X ∈ P) (e : Letter X)
    {s : State} (w : s.pack ∈ P) (v : Sound M P X s) (z : s.n = 0) :
    ∃ f : Strategy (Letter X), strategyZ f ∈ M ∧
      ∀ x, playZ x ∈ M → Follows .second f x → Runs M P s x := by
  obtain ⟨o,b,h⟩ := tables d u
  obtain ⟨f,g,y⟩ := machine d u e w o b
  refine ⟨f,g,?_⟩
  intro x i l
  obtain ⟨r,p,a,k,j⟩ := y x i l
  let A := fun n => {c : State // (r n).val = c.pack ∧ c.n = n ∧ Sound M P X c}
  have advance (n) (c : A n) :
      ∃ c' : A (n+1), ∃ t q b, Advance M P X c.val t (x n).val q b ∧
        c'.val = c.val.append t (x n).val q b := by
    have q := c.property
    have m : c.val.pack ∈ P := q.1 ▸ (r n).property
    obtain ⟨a',g'⟩ := h _ m q.2.2
    obtain ⟨t,q',b',h',e'⟩ := g' _ (x n).property (by
      intro b
      rw [q.2.1] at b
      rw [← q.1]
      exact j _ b (q.1.symm ▸ a'))
    have f' := k n
    rw [q.1,e'] at f'
    exact ⟨⟨_,f',congrArg Nat.succ q.2.1,h'.sound⟩,t,q',b',h',rfl⟩
  choose next t q b' ok eq using advance
  let c : ∀ n, A n := Nat.rec (motive := A) ⟨s,a,z,v⟩ next
  exact ⟨r,fun n => (c n).val,fun n => t n (c n),rfl,p,
    fun n => (c n).property.1,fun n => (c n).property.2.1,
    fun n => ⟨q n (c n),b' n (c n),ok n (c n),eq n (c n)⟩⟩

namespace Execution
variable {s : State} {x : Play (Letter X)} {r : Play (Letter P)}
  {c : ℕ → State} {t : ℕ → Round} (h : Execution M P s x r c t)
include h

theorem pre (n : ℕ) : Prepared M P X (c n) (t n) := by
  obtain ⟨_,_,a,_⟩ := h.next n
  exact a.pre

theorem previous {i n : ℕ} (a : i < n) :
    (c n).past i = (t i).past (c i) (x i).val := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨_,_,_,e⟩ := h.next n
    rw [e]
    rcases (Nat.lt_succ_iff.mp a).eq_or_lt with rfl|g
    · simpa only [h.length] using State.last (c i) (t i) (x i).val _ _
    rw [State.old _ _ _ _ (by rwa [h.length]),ih g]

end Execution
end
end UniversalDet.Foundations.Race
