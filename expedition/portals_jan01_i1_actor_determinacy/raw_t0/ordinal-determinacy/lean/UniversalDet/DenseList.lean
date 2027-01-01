import UniversalDet.ClosedOrder

/-! Meeting a countable ground list of dense sets at once. The individual
dense sets need not be open. -/
namespace UniversalDet.Forcing
noncomputable section
open ZFSet Search.Code

variable {M P R D g : Z}

def ListDense (P R D : Z) :=
  ∀ n ∈ omegaZ, ∀ x ∈ P, ∃ y ∈ P, relates R y x ∧ pair n y ∈ D

def MeetsList (P R D p : Z) :=
  ∀ n ∈ omegaZ, ∃ q ∈ P, relates R p q ∧ pair n q ∈ D

theorem dense_list (b : Base M P R) (dc : DC M) (closed : LiteralClosed M P R)
    (hd : D ∈ M) (dense : ListDense P R D) :
    Dense (fun p => p ∈ P) (relates R) (P.sep (MeetsList P R D)) := by
  refine ⟨fun _ h => (mem_sep.mp h).1,?_,?_⟩
  · intro q hq
    let a : Letter (prod P omegaZ) := ⟨_,pair_mem_prod.mpr ⟨hq,natZ_in_omega 0⟩⟩
    obtain ⟨f,hf,h0,step⟩ := dc _ (b.model.product b.order.conditions b.model.omega_mem)
      _ (walk_mem b hd) (walk_total dense) a
    obtain ⟨p,n,mem,eq⟩ := walk_unpair b.model b.order.conditions f hf
    have first := (eq 0).symm.trans (congrArg Subtype.val h0)
    have h0' : (p 0).val = q ∧ n 0 = natZ 0 := pair_inj.mp first
    have iter (i) : Succ (n i) (n (i+1)) ∧ relates R (p (i+1)).val (p i).val ∧
        pair (n i) (p (i+1)).val ∈ D := by
      have h := step i
      simp only [walk,mem_sep] at h
      obtain ⟨_,x,_,y,_,e,_,_,_,_,_,_,_,_,hx,hy,k⟩ := h
      obtain ⟨rfl,rfl⟩ := pair_inj.mp e
      rw [eq] at hx hy
      obtain ⟨rfl,rfl⟩ := pair_inj.mp hx
      obtain ⟨rfl,rfl⟩ := pair_inj.mp hy
      exact k
    have index (i) : natZ i = n i := by
      induction i with
      | zero => exact h0'.2.symm
      | succ i ih =>
        exact (succ_iff i _).mp (by rw [ih]; exact (iter i).1)
    obtain ⟨r,hr,lower⟩ := closed p mem (fun i => (iter i).2.1)
    refine ⟨r,mem_sep.mpr ⟨hr,?_⟩,by rw [← h0'.1]; exact lower 0⟩
    intro t ht
    obtain ⟨i,rfl⟩ := omegaZ_cases ht
    rw [index i]
    exact ⟨_,(p (i+1)).property,lower _,(iter i).2.2⟩
  · intro q hq p hp l
    refine mem_sep.mpr ⟨hp,?_⟩
    intro n hn
    obtain ⟨r,hr,k,e⟩ := (mem_sep.mp hq).2 n hn
    exact ⟨r,hr,b.chain l k,e⟩

theorem meet_list (b : Base M P R) (dc : DC M) (closed : LiteralClosed M P R)
    (gen : Generic M P R g) (hd : D ∈ M) (dense : ListDense P R D) :
    ∃ r ∈ g, MeetsList P R D r := by
  let v := ![omegaZ,P,R,D]
  have hv : InModel M v := by
    intro i; fin_cases i
    · exact b.model.omega_mem
    · exact b.order.conditions
    · exact b.order.order
    · exact hd
  have e : Expressible (fun _ (w : Option (Fin 4) → Z) =>
      ∀ n ∈ w (some 0), ∃ q ∈ w (some 1), relates (w (some 2)) (w none) q ∧
      pair n q ∈ w (some 3)) := by unfold relates; firstOrder
  have h : P.sep (MeetsList P R D) ∈ M := e.sep b.model b.order.conditions v hv
  obtain ⟨r,hr,k⟩ := gen.meet _ h (dense_list b dc closed hd dense)
  exact ⟨_,hr,(mem_sep.mp k).2⟩
end
end UniversalDet.Forcing
