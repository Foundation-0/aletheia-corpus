import UniversalDet.SearchChain
import UniversalDet.ForcingRegular

/-! Countable distributivity over a transitive model. Closure is used
only on lists that are sets in the ground. -/
namespace UniversalDet.Forcing
noncomputable section
open ZFSet Search.Code

def DC (M : Z) :=
  ∀ B ∈ M, ∀ E ∈ M, (∀ x ∈ B, ∃ y ∈ B, pair x y ∈ E) →
    ∀ a : Letter B, ∃ f : Play (Letter B), playZ f ∈ M ∧ f 0 = a ∧
      ∀ i, pair (f i).val (f (i+1)).val ∈ E

theorem dc_zfc {M : Z} (h : ModelsZFC M) : DC M :=
  fun _ hb _ he => Foundation.dependent_choice h.1 h.2 hb he

def LiteralClosed (M P R : Z) :=
  ∀ f : Play (Letter P), playZ f ∈ M →
    (∀ n, relates R (f (n+1)).val (f n).val) →
    ∃ r ∈ P, ∀ n, relates R r (f n).val

variable {M P R D E g : Z}

def walk (P R D : Z) :=
  let S := prod P omegaZ
  (prod S S).sep fun z =>
    ∃ a ∈ S, ∃ b ∈ S, z = pair a b ∧ ∃ x ∈ P, ∃ y ∈ P, ∃ n ∈ omegaZ, ∃ k ∈ omegaZ,
      a = pair x n ∧ b = pair y k ∧ Succ n k ∧ relates R y x ∧ pair n y ∈ D

theorem walk_mem (b : Base M P R) (hd : D ∈ M) : walk P R D ∈ M := by
  let S := prod P omegaZ
  have hs := b.model.product b.order.conditions b.model.omega_mem
  let v : Fin 5 → Z := ![S,P,omegaZ,R,D]
  have hv : InModel M v := by
    intro i; fin_cases i
    · exact hs
    · exact b.order.conditions
    · exact b.model.omega_mem
    · exact b.order.order
    · exact hd
  have h : Expressible (fun _ (w : Option (Fin 5) → Z) =>
      ∃ a ∈ w (some 0), ∃ b ∈ w (some 0), w none = pair a b ∧
      ∃ x ∈ w (some 1), ∃ y ∈ w (some 1), ∃ n ∈ w (some 2), ∃ k ∈ w (some 2),
      a = pair x n ∧ b = pair y k ∧ Succ n k ∧ relates (w (some 3)) y x ∧
      pair n y ∈ w (some 4)) := by
    unfold Succ relates; firstOrder
  exact h.sep b.model (b.model.product hs hs) _ hv

theorem walk_total
    (dense : ∀ n ∈ omegaZ, ∀ x ∈ P, ∃ y ∈ P, relates R y x ∧ pair n y ∈ D) :
    ∀ a ∈ prod P omegaZ, ∃ b ∈ prod P omegaZ, pair a b ∈ walk P R D := by
  intro a ha
  obtain ⟨x,hx,n,hn,rfl⟩ := mem_prod.mp ha
  obtain ⟨i,rfl⟩ := omegaZ_cases hn
  obtain ⟨y,hy,h,k⟩ := dense _ hn _ hx
  have hb := pair_mem_prod.mpr ⟨hy,natZ_in_omega (i+1)⟩
  refine ⟨_,hb,?_⟩
  simp only [walk,mem_sep]
  exact ⟨pair_mem_prod.mpr ⟨ha,hb⟩,_,ha,_,hb,rfl,
    x,hx,y,hy,_,hn,_,natZ_in_omega (i+1),rfl,rfl,(succ_iff _ _).mpr rfl,h,k⟩

theorem walk_unpair (m : ModelsZF M) (hp : P ∈ M)
    (f : Play (Letter (prod P omegaZ))) (hf : playZ f ∈ M) :
    ∃ (p : Play (Letter P)) (n : ℕ → Z), playZ p ∈ M ∧ ∀ i, (f i).val = pair (p i).val (n i) := by
  choose a ha n hn eq using fun i => mem_prod.mp (f i).property
  let p : Play (Letter P) := fun i => ⟨a i,ha i⟩
  let v : Fin 4 → Z := ![omegaZ,P,prod P omegaZ,playZ f]
  have hv : InModel M v := by
    intro i; fin_cases i
    · exact m.omega_mem
    · exact hp
    · exact m.product hp m.omega_mem
    · exact hf
  let test (w : Option (Fin 4) → Z) :=
    ∃ i ∈ w (some 0), ∃ x ∈ w (some 1), w none = pair i x ∧ ∃ a ∈ w (some 2),
      pair i a ∈ w (some 3) ∧ ∃ k ∈ w (some 0), a = pair x k
  have h : Expressible (fun _ w => test w) := by unfold test; firstOrder
  have e : playZ p = (prod omegaZ P).sep (fun z => test (bindVar z v)) := by
    ext z
    rw [mem_sep]
    constructor
    · intro hz
      obtain ⟨i,rfl⟩ := mem_range.mp hz
      exact ⟨(play_isFunc p).1 hz,_,natZ_in_omega i,_,ha i,rfl,_,(f i).property,
        mem_range.mpr ⟨i,rfl⟩,_,hn i,eq i⟩
    · rintro ⟨_,j,hj,x,_,rfl,u,_,k,t,_,l⟩
      obtain ⟨i,rfl⟩ := omegaZ_cases hj
      have e := (seqZ_apply (fun i => (f i).val) i u).mp k
      exact (seqZ_apply _ _ _).mpr (pair_inj.mp ((eq i).symm.trans (e.trans l))).1
  refine ⟨p,n,?_,eq⟩
  rw [e]
  exact h.sep m (m.product m.omega_mem hp) v hv
end
end UniversalDet.Forcing
