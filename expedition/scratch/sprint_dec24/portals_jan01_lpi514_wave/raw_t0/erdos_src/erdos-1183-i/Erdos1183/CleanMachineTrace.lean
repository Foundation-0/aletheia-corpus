import Erdos1183.CleanMachine

/-!
The prefix law at a later step may discard and reweight old samples.
Induction is on reachable laws. Uniform successful extension of each
earlier sample is never assumed.
-/
namespace Erdos1183.Near.Schedule.Machine
open Finset Law
open scoped Classical
noncomputable section

variable {α τ : Type*} {κ : ℕ → ℕ → Type*} {U : Finset Slot}
  [Fintype α] [Fintype τ] [∀ t h, Fintype (κ t h)]

inductive Trace (M : Machine α τ κ U) (base : Law (Store α κ U)) :
    List Slot → Law (Store α κ U) → Prop
  | start : Trace M base [] base
  | next {P g μ ν} (old : Trace M base P μ) (hg : g ∈ U)
      (ok : M.ok g) (cap : M.cap μ g) (hd : M.draws g μ ν) :
      Trace M base (P ++ [g]) ν

variable {M : Machine α τ κ U} {base μ ν : Law (Store α κ U)}
  {P L S : List Slot} {x : Store α κ U}

def Ready (M : Machine α τ κ U) (base : Law (Store α κ U)) (L : List Slot) :=
  ∀ (P : List Slot) g S, L = P ++ g::S →
    g ∈ U ∧ M.ok g ∧ ∀ μ, M.Trace base P μ → M.cap μ g

theorem Ready.extend (h : M.Ready base L) (hs : L = P ++ S) (tr : M.Trace base P μ) :
    ∃ ν, M.Trace base L ν := by
  induction S generalizing μ P with
  | nil =>
    rw [List.append_nil] at hs
    exact ⟨μ,hs.symm ▸ tr⟩
  | cons g S ih =>
    obtain ⟨hg,hok,hc⟩ := h P g S hs
    obtain ⟨ν,hn⟩ := M.draw hok (hc μ tr)
    exact ih (P := P ++ [g]) (by simpa using hs)
      (.next tr hg hok (hc μ tr) hn)

theorem Ready.execute (h : M.Ready base L) : ∃ ν, M.Trace base L ν :=
  h.extend (P := []) (S := L) rfl .start

theorem Trace.passed (tr : M.Trace base L μ) (ho : L.Pairwise Before)
    (hx : 0 < μ.mass x) :
    (∃ y, 0 < base.mass y ∧ y.1 = x.1) ∧ ∀ g ∈ L, M.safe g x := by
  induction tr generalizing x with
  | start => exact ⟨⟨x,hx,rfl⟩,fun _ he => False.elim (List.not_mem_nil he)⟩
  | @next P g μ ν tr hg hok hc hd ih =>
    obtain ⟨y,v,hy,_,hv,rfl⟩ := hd.1 x hx
    have hp := List.pairwise_append.mp ho
    obtain ⟨hs,hold⟩ := ih hp.1 hy
    refine ⟨hs,?_⟩
    intro a ha j
    rcases List.mem_append.mp ha with ha|ha
    · have hb : Before a g := hp.2.2 a ha g (List.mem_singleton_self _)
      rw [M.stable a g (Or.inr hb),preserved hb.ne.symm]
      exact hold a ha j
    · obtain rfl := List.mem_singleton.mp ha
      rw [M.stable _ _ (Or.inl rfl),recorded hg]
      exact hv j

theorem Ready.all_pass (h : M.Ready base L) (ho : L.Pairwise Before) :
    ∃ μ, M.Trace base L μ ∧
      ∀ x, 0 < μ.mass x → (∃ y, 0 < base.mass y ∧ y.1 = x.1) ∧
        ∀ g ∈ L, M.safe g x := by
  obtain ⟨μ,ht⟩ := h.execute
  exact ⟨μ,ht,fun _ => ht.passed ho⟩

end
end Erdos1183.Near.Schedule.Machine
