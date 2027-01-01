import Foundations.RaceBranch

/-! Choose odd marks coherently by recursion on rounds. A root is
below the current even mark. A child is below the image of the
earlier odd mark it actually refers to. -/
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
open Band
variable {C Q R S T E K U V G F A B I J L H D a w : Z}

def Drops (M : Z) (x : Play (Letter X)) (c : ℕ → State) (t : ℕ → Round)
    (n : ℕ) (a : Z) (f : ∀ l, l < n → Z) (b : Z) :=
  ((t n).r.d.Q = (c n).s.d.Q ∧ b ∈ a) ∨
    ∃ l, ∃ p : l < n, ∃ j, Link M x (c n) (t l) (t n) j ∧ b ∈ j (f l p)

namespace Execution
variable {s : State} {x : Play (Letter X)} {r : Play (Letter P)}
  {c : ℕ → State} {t : ℕ → Round}
variable (h : Execution M P s x r c t)
include h

theorem select (v : playZ x ∈ M) (k : Supply C) (g : playZ r ∈ C)
    (u : High C x (c n).s A) (f : ∀ l, l < n → Z)
    (p : ∀ l, ∀ e : l < n, Low C x (t l).r.d (t l).r.t (t l).b.i (f l e)) :
    ∃ B, Low C x (t n).r.d (t n).r.t (t n).b.i B ∧ Drops M x c t n A f B := by
  have a := h.pre n
  have w := h.logged k g n
  rcases h.branch n with ⟨i,e,o⟩|⟨l,b,j,y⟩
  · obtain ⟨S,U,F,G,V,d,r',_⟩ := u
    have m := a.src.on
    have z := w.node
    rw [o] at z
    obtain ⟨B,t',h'⟩ := d.scale.start k m.start m.ready.board.tree z
    refine ⟨B,?_,.inl ⟨congrArg Deck.Q e,r'.deep.model.1.trans _ r'.base h'⟩⟩
    rwa [i,e,o]
  have l' := h.pre l
  obtain ⟨B,z,d⟩ := y.drop l'.landed.ready l'.label l'.landed.node a.landed.node v k w (p l b)
  exact ⟨B,z,.inr ⟨l,b,j,y,d⟩⟩

theorem low {a : ℕ → Z} (v : playZ x ∈ M) (k : Supply C) (g : playZ r ∈ C)
    (u : ∀ n, High C x (c n).s (a n)) :
    ∃ b : ℕ → Z, (∀ n, Low C x (t n).r.d (t n).r.t (t n).b.i (b n)) ∧
      ∀ n, Drops M x c t n (a n) (fun l _ => b l) (b n) := by
  let W := fun n => {B // Low C x (t n).r.d (t n).r.t (t n).b.i B}
  have step (n) (f : ∀ l, l < n → W l) :
      ∃ z : W n, Drops M x c t n (a n) (fun l e => (f l e).val) z.val := by
    obtain ⟨B,p,d⟩ := h.select v k g (u n) (fun l e => (f l e).val)
      (fun l e => (f l e).property)
    exact ⟨⟨B,p⟩,d⟩
  choose b r' using step
  let w : ∀ n, W n := fun n => Nat.strongRecOn (motive := W) n b
  refine ⟨fun n => (w n).val,fun n => (w n).property,?_⟩
  intro n
  have e : w n = b n (fun l _ => w l) := by
    unfold w
    rw [Nat.strongRecOn_eq]
  change Drops M x c t n (a n) (fun l _ => (w l).val) (w n).val
  rw [e]
  exact r' n (fun l _ => w l)

end Execution
end
end UniversalDet.Foundations.Race
