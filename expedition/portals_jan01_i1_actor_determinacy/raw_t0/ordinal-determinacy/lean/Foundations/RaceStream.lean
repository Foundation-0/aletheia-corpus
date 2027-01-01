import Foundations.RaceInitial

/-! A uniform computation may be proved correct on a family of
states with arbitrary extra proof data. Its table only sees the
encoded input. This lets different components share witnesses. -/
namespace UniversalDet.Foundations.Race
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}
variable {α' β' : Type}
open Program Auxiliary
variable {Λ Γ : Type 1}

structure Stream (M P : Z) (Λ : Type 1) where
  base : Base M P
  key : Λ → Z
  mem : ∀ l, key l ∈ P

def Can (d : Stream M P Λ) (f : Λ → Z) :=
  ∃ o : Op M P, ∀ l, o (d.key l) = f l

namespace Stream
variable (d : Stream M P Λ)

def sub (g : Γ → Λ) : Stream M P Γ := ⟨d.base,d.key ∘ g,fun i => d.mem (g i)⟩

theorem self : Can d d.key := ⟨d.base.arg,fun _ => rfl⟩

theorem lit (i : a ∈ P) : Can d (fun _ => a) := ⟨d.base.lit i,fun _ => rfl⟩

theorem num (n : ℕ) : Can d (fun _ => natZ n) := d.lit (natZ_mem d.base.inner.1 n)

end Stream

namespace Can
variable {d : Stream M P Λ} {f g h : Λ → Z}

theorem at_mem (i : Can d f) (l : Λ) : f l ∈ P := by
  obtain ⟨o,e⟩ := i
  rw [← e]
  exact o.maps _ (d.mem l)

theorem change (i : Can d f) (e : ∀ l, f l = g l) : Can d g := (funext e : f = g) ▸ i

theorem sub (i : Can d f) (g : Γ → Λ) : Can (d.sub g) (fun l => f (g l)) := by
  obtain ⟨o,e⟩ := i
  exact ⟨o,fun l => e (g l)⟩

theorem fromKey {b : Stream M P Γ} (i : Can d f) (g : Γ → Λ)
    (x : Can b (fun l => d.key (g l))) : Can b (fun l => f (g l)) := by
  obtain ⟨o,e⟩ := i
  obtain ⟨p,r⟩ := x
  exact ⟨b.base.after o p,fun l => (congrArg o.run (r l)).trans (e (g l))⟩

theorem pair (i : Can d f) (k : Can d g) : Can d (fun l => ZFSet.pair (f l) (g l)) := by
  obtain ⟨o,e⟩ := i
  obtain ⟨p,r⟩ := k
  exact ⟨d.base.both o p,fun l => (d.base.both_at o p (d.mem l)).trans (congrArg₂ _ (e l) (r l))⟩

theorem left (i : Can d (fun l => ZFSet.pair (f l) (g l))) : Can d f := by
  obtain ⟨o,e⟩ := i
  exact ⟨d.base.left o,fun l => d.base.left_at o (d.mem l) (e l)⟩

theorem right (i : Can d (fun l => ZFSet.pair (f l) (g l))) : Can d g := by
  obtain ⟨o,e⟩ := i
  exact ⟨d.base.right o,fun l => d.base.right_at o (d.mem l) (e l)⟩

theorem read (i : Can d f) (k : Can d g) (u : ∀ l, UniqueValues (f l))
    (a : ∀ l, ZFSet.pair (g l) (h l) ∈ f l) : Can d h := by
  obtain ⟨o,e⟩ := i
  obtain ⟨p,r⟩ := k
  exact ⟨d.base.read o p,fun l => d.base.read_at o p (d.mem l)
    (by rw [e]; exact u l) (by rw [e,r]; exact a l)⟩

theorem image {Q : Λ → Z} {j : Λ → Z → Z}
    (i : Can d (fun l => graphOn (Q l) (j l))) (k : Can d g) (a : ∀ l, g l ∈ Q l) :
    Can d (fun l => j l (g l)) := by
  obtain ⟨o,e⟩ := i
  obtain ⟨p,r⟩ := k
  exact ⟨d.base.read o p,fun l => (d.base.apply_at o p (d.mem l) (e l)
    (by rw [r]; exact a l)).trans (congrArg (j l) (r l))⟩

theorem glue (i : Can d f) (k : Can d g)
    (a : Can (d.sub (@Subtype.val Λ (fun l => f l = g l))) (fun l => h l.val))
    (b : Can (d.sub (@Subtype.val Λ (fun l => f l ≠ g l))) (fun l => h l.val)) : Can d h := by
  obtain ⟨o,e⟩ := i
  obtain ⟨p,r⟩ := k
  obtain ⟨u,t⟩ := a
  obtain ⟨v,w⟩ := b
  refine ⟨d.base.branch o p u v,?_⟩
  intro l
  by_cases q : f l = g l
  · exact (d.base.yes o p u v (d.mem l) (by rw [e,r,q])).trans (t ⟨l,q⟩)
  exact (d.base.no o p u v (d.mem l) (by rw [e,r]; exact q)).trans (w ⟨l,q⟩)

end Can
end
end UniversalDet.Foundations.Race
