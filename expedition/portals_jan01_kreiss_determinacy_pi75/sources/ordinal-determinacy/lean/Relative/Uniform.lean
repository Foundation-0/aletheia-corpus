import Relative.Transport

namespace VerificationMaster.Relative
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Foundations Foundations.Construct Literature Literature.Pullback
variable {W D N I K U V P Q G H x y : Z} {j : Z → Z}
set_option maxHeartbeats 1300000

variable {C A : Z}

def positive (C U P A : Z) :=
  (∀ a ∈ A, a ∈ C) ∧ ∃ Y ∈ U,
    (∀ i ∈ Y, ∃ a ∈ A, pair a i ∈ P) ∧ ∀ a ∈ A, ∃ i ∈ Y, pair a i ∈ P

theorem pos_iff (f : IsFunc (Cantor D) I P) :
    A ∈ pos D U P ↔ A ∈ D ∧ positive (Cantor D) U P A := by
  rw [pos,mem_sep,mem_powers]
  have k := (isFunc_iff.mp f).2.1
  constructor
  · rintro ⟨⟨a,s⟩,e⟩
    refine ⟨a,fun _ r => s r,_,e,?_,?_⟩
    · intro i hi
      obtain ⟨b,t,rfl⟩ := im_iff.mp hi
      obtain ⟨c,g,_⟩ := f.2 b (s t)
      exact ⟨b,t,(ev_eq k g).symm ▸ g⟩
    intro b t
    obtain ⟨c,g,_⟩ := f.2 b (s t)
    exact ⟨_,im_iff.mpr ⟨_,t,ev_eq k g⟩,g⟩
  rintro ⟨a,s,Y,e,h,l⟩
  refine ⟨⟨a,fun {_} r => s _ r⟩,?_⟩
  have c : Y = im A (ev P) := by
    ext i
    constructor
    · intro r
      obtain ⟨b,t,g⟩ := h _ r
      exact im_iff.mpr ⟨_,t,ev_eq k g⟩
    intro r
    obtain ⟨b,t,rfl⟩ := im_iff.mp r
    obtain ⟨z,w,g⟩ := l _ t
    exact (ev_eq k g).symm ▸ w
  exact c ▸ e

def picks (D C U P : Z) :=
  ∀ A ∈ D, positive C U P A → ∀ R ∈ D,
    (∀ x ∈ A, ∃ y ∈ C, pair x y ∈ R) →
    ∃ B ∈ D, positive C U P B ∧ (∀ b ∈ B, b ∈ A) ∧ ∃ F ∈ D,
      IsFunc B C F ∧ ∀ x ∈ B, ∀ y ∈ C, pair x y ∈ F → pair x y ∈ R

theorem picks_code : Expressible (fun M (v : Fin 3 → Z) => picks M (v 0) (v 1) (v 2)) := by
  unfold picks positive
  firstOrder

theorem picks_iff (m : ModelsZF D) (f : IsFunc (Cantor D) I P) :
    picks D (Cantor D) U P ↔ Uniform D U P := by
  constructor
  · intro k A a R r _ d
    obtain ⟨i,p⟩ := (pos_iff f).mp a
    obtain ⟨B,b,q,s,F,h,g,w⟩ := k A i p R r d
    refine ⟨B,(pos_iff f).mpr ⟨b,q⟩,fun {_} e => s _ e,F,h,g,?_⟩
    intro x e
    obtain ⟨y,z,_⟩ := g.2 x e
    rw [ev_eq (isFunc_iff.mp g).2.1 z]
    exact w _ e _ (pair_mem_prod.mp (g.1 z)).2 z
  intro k A i p R r d
  obtain ⟨B,b,q,F,h,g,w⟩ := k A ((pos_iff f).mpr ⟨i,p⟩) _
    (m.intersection r (m.product i (cantor_mem m))) (fun {_} u => (mem_inter.mp u).2)
    (fun x e => by
      obtain ⟨y,c,t⟩ := d x e
      exact ⟨_,c,mem_inter.mpr ⟨t,pair_mem_prod.mpr ⟨e,c⟩⟩⟩)
  obtain ⟨t,l⟩ := (pos_iff f).mp b
  refine ⟨B,t,l,fun _ e => q e,F,h,g,?_⟩
  intro x e y _ z
  have a := (mem_inter.mp (w x e)).1
  rwa [ev_eq (isFunc_iff.mp g).2.1 z] at a

theorem uniform_iff (m : ModelsZF N) (h : Hit D N I U P G j x) :
    Uniform D U P ↔ Uniform N (j U) (j P) := by
  have c := cantor_mem h.zf
  have hc : j (Cantor D) = Cantor N := by
    change j (powers D omegaZ) = powers N omegaZ
    rw [h.power h.zf.omega_mem,Copy.omega h.elem h.zf h.trans]
  have p : picks D (Cantor D) U P ↔ picks N (j (Cantor D)) (j U) (j P) :=
    picks_code.transfer h.elem h.zf.trans h.trans ![Cantor D,U,P]
      (by intro i; fin_cases i; exact c; exact h.base.internal; exact h.old)
  have q : IsFunc (j (Cantor D)) (j I) (j P) :=
    ((Expressible.mapping (0 : Fin 3) 1 2).transfer h.elem h.zf.trans h.trans ![Cantor D,I,P]
      (by intro i; fin_cases i; exact c; exact dom h.base; exact h.old)).mp h.fn
  rw [hc] at p q
  exact (picks_iff h.zf h.fn).symm.trans (p.trans (picks_iff m q))

end
end VerificationMaster.Relative
