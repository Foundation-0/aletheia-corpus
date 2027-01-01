import Comparison.Measure

/-! Countability inside the ground and reflection of failures.
A captured point itself does not have to belong to the hull. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

theorem Hull.nat (h : Hull H Y) (w : omegaZ ∈ H) (n : ℕ) : natZ n ∈ H := by
  have bound (k : ℕ) := h.trans _ (h.sub w) (natZ_in_omega k)
  induction n with
  | zero =>
    have p : Expressible (fun _ (v : Option (Fin 1) → Z) => ¬ ∃ x ∈ v none, x = x) := by
      firstOrder
    apply h.unique p ![omegaZ] (by intro j; fin_cases j; exact w) (bound 0)
    change ∀ x ∈ Y, (¬ ∃ y ∈ x, y = y) ↔ x = natZ 0
    simp [natZ,ZFSet.ext_iff]
  | succ n ih =>
    have p : Expressible (fun _ (v : Option (Fin 1) → Z) =>
        Search.Code.Succ (v (some 0)) (v none)) := by unfold Search.Code.Succ; firstOrder
    exact h.unique p ![natZ n] (by intro j; fin_cases j; exact ih) (bound _)
      (fun x _ => (succ_iff n x).trans eq_comm)

theorem Hull.countable_subset (h : Hull H Y) (w : omegaZ ∈ H)
    (room : powers D (prod omegaZ X) ∈ Y) (hs : s ∈ H) (small : s ∈ CountableIn D X) :
    s ⊆ H := by
  intro x hx
  obtain ⟨f,hf,fn,onto⟩ := (mem_sep.mp small).2.resolve_left (fun e => e ⟨x,hx,rfl⟩)
  have fY : f ∈ Y := by
    apply h.trans _ room
    refine mem_powers.mpr ⟨hf,?_⟩
    intro z hz
    obtain ⟨i,hi,b,hb,rfl⟩ := mem_prod.mp (fn.1 hz)
    exact pair_mem_prod.mpr ⟨hi,(countable_parts small).2 hb⟩
  have p : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    IsFunc (v (some 0)) (v (some 1)) (v none) ∧
      ∀ a ∈ v (some 1), ∃ i ∈ v (some 0), pair i a ∈ v none) := by firstOrder
  have k : ∃ g ∈ H, IsFunc omegaZ s g ∧ ∀ a ∈ s, ∃ i ∈ omegaZ, pair i a ∈ g :=
    h.reflect p ![omegaZ,s] (by intro j; fin_cases j; exact w; exact hs) ⟨_,fY,fn,onto⟩
  obtain ⟨g,hg,u,t⟩ := k
  obtain ⟨i,hi,e⟩ := t x hx
  obtain ⟨n,rfl⟩ := omegaZ_cases hi
  exact h.entry hg (h.nat w n) (isFunc_iff.mp u).2.1 e

structure CaptureSpace (D I Y H : Z) : Prop where
  zf : ModelsZF D
  sub : Y ⊆ D
  hull : Hull H Y
  dom : I ∈ H
  omega : omegaZ ∈ H
  alg : powers D I ∈ H
  small : traces D I ∈ H
  lists : powers D (prod omegaZ (powers D I)) ∈ Y

namespace CaptureSpace
variable (c : CaptureSpace D I Y H)
include c

theorem old (hx : A ∈ H) : A ∈ D := c.sub (c.hull.sub hx)

theorem total (ht : T ∈ H) (r : Realizes I H T a) : Total D I T := by
  rw [← decides_iff]
  intro A ha
  by_contra no
  have p : Expressible (fun _ (v : Option (Fin 3) → Z) =>
    v none ∈ v (some 0) ∧ ¬ (v none ∈ v (some 1) ∨
      ∃ B ∈ v (some 1), Opposite (v (some 2)) (v none) B)) := by
    unfold Opposite
    firstOrder
  have env : InModel H ![powers D I,T,I] := by
    intro j; fin_cases j; exact c.alg; exact ht; exact c.dom
  obtain ⟨B,hb,k,t⟩ := c.hull.reflect p _ env
    ⟨_,c.hull.trans _ (c.hull.sub c.alg) ha,ha,no⟩
  apply t
  by_cases yes : a ∈ B
  · exact .inl ((r.2 B hb (mem_powers.mp k).2).mp yes)
  have sub : I \ B ⊆ I := fun _ e => (mem_sdiff.mp e).1
  have elem : I \ B ∈ powers D I :=
    mem_powers.mpr ⟨c.zf.difference (c.old c.dom) (c.old hb),sub⟩
  have inH := c.hull.diff c.dom hb (c.hull.trans _ (c.hull.sub c.alg) elem)
  exact .inr ⟨_,(r.2 _ inH sub).mp (mem_sdiff.mpr ⟨r.1,yes⟩),opposite_iff.mpr rfl⟩

theorem meets (ht : T ∈ H) (r : Realizes I H T a) : Meets I (traces D I) T := by
  intro s hs
  by_contra no
  have p : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      v none ∈ v (some 0) ∧ ¬ ∃ b ∈ v (some 1), Hits (v (some 2)) (v none) b) := by
    unfold Hits
    firstOrder
  have env : InModel H ![traces D I,I,T] := by
    intro j; fin_cases j; exact c.small; exact c.dom; exact ht
  obtain ⟨S,hS,k,t⟩ := c.hull.reflect p _ env
    ⟨s,c.hull.trans _ (c.hull.sub c.small) hs,hs,no⟩
  have inc := c.hull.countable_subset c.omega c.lists hS k
  apply t
  exact ⟨a,r.1,fun A hA u => (r.2 A (inc hA)
    (mem_powers.mp ((countable_parts k).2 hA)).2).mpr u⟩

theorem measure (ht : T ∈ H) (sub : T ⊆ powers D I) (r : Realizes I H T a) :
    IsMeasure D I T :=
  from_tests c.zf (c.old c.dom) (c.old ht) sub (c.total ht r) (c.meets ht r)

end CaptureSpace

end
end UniversalDet.TA
