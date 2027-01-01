import Foundations.ProgramUnique

/-! Build names for the constants, literals and applications. Only
the names need fixed tower images. Evaluation records can vary. -/
namespace UniversalDet.Foundations.Names
noncomputable section
open ZFSet Search.Code Search.Code.Small OrdinalDefinition Join
variable {M J C F T x a b c d : Z} {δ : Ord} {s : OrdinaryTower M δ}

def Named (J C F : Z) (s : OrdinaryTower M δ) (x : Z) :=
  ∃ T, Good J s T ∧ Eval J C F T x

theorem Named.mem (e : Named J C F s x) (j : ModelsZF J) : x ∈ J := by
  obtain ⟨_,_,_,h,_,k⟩ := e
  exact snd_in j.trans (j.trans _ h k)

variable (j : ModelsZF J) (basic : Basic J s) (merge : Pairs J s)
include j basic merge

theorem leaf (n : ℕ) (t : Good J s T) (hx : x ∈ J)
    (k : (Numeral 0 (natZ n) ∧ x = T) ∨ (Numeral 1 (natZ n) ∧ x = C) ∨
      (Numeral 2 (natZ n) ∧ x = F)) : Named J C F s x := by
  obtain ⟨r,h,u⟩ := merge (basic_nat j basic n) t
  have v : Valid J C F ∅ := fun _ _ _ _ a => (notMem_empty _ a).elim
  refine ⟨_,h,_,j.adjoin (j.ordered h.1.1 hx) j.empty,v.add ?_,mem_insert _ _⟩
  exact ⟨_,natZ_mem j n,_,t.1.1,u,k.imp_right (Or.imp_right Or.inl)⟩

theorem literal (e : Good J s x) : Named J C F s x :=
  leaf j basic merge 0 e e.1.1 (.inl ⟨numeral_iff.mpr rfl,rfl⟩)

theorem numeral (n : ℕ) : Named J C F s (natZ n) :=
  literal j basic merge (basic_nat j basic n)

theorem constant_left (hc : C ∈ J) : Named J C F s C :=
  leaf j basic merge 1 (basic_nat j basic 0) hc (.inr (.inl ⟨numeral_iff.mpr rfl,rfl⟩))

theorem constant_right (hf : F ∈ J) : Named J C F s F :=
  leaf j basic merge 2 (basic_nat j basic 0) hf (.inr (.inr ⟨numeral_iff.mpr rfl,rfl⟩))

omit basic in
theorem bundle (u : Named J C F s a) (v : Named J C F s b) :
    ∃ T, Good J s T ∧ ∃ H ∈ J, Valid J C F H ∧ Args J H T a b := by
  obtain ⟨A,ha,H,h,w,e⟩ := u
  obtain ⟨B,hb,G,k,z,f⟩ := v
  obtain ⟨T,ht,r⟩ := merge ha hb
  exact ⟨_,ht,_,j.un h k,w.union z,_,ha.1.1,_,hb.1.1,r,mem_union.mpr (.inl e),
    mem_union.mpr (.inr f)⟩

theorem operate {op : Operation} {n : ℕ} (rule : action (natZ n) = op)
    (u : Named J C F s a) (v : Named J C F s b) (w : Named J C F s c) (z : Named J C F s d)
    (hx : x ∈ J) (ok : only op J a b c d x) : Named J C F s x := by
  obtain ⟨r,hr,H,h,l,f⟩ := bundle j merge u v
  obtain ⟨q,hq,G,k,t,g⟩ := bundle j merge w z
  obtain ⟨p,hp,e⟩ := merge hr hq
  obtain ⟨S,hs,dig⟩ := merge (basic_nat j basic n) hp
  obtain ⟨R,hR,split⟩ := merge (basic_nat j basic 3) hs
  refine ⟨R,hR,_,j.adjoin (j.ordered hR.1.1 hx) (j.un h k),(l.union t).add ?_,mem_insert _ _⟩
  refine ⟨_,natZ_mem j 3,_,hs.1.1,split,.inr (.inr (.inr ⟨numeral_iff.mpr rfl,?_⟩))⟩
  exact ⟨_,natZ_mem j n,_,hp.1.1,dig,_,hr.1.1,_,hq.1.1,e,
    _,u.mem j,_,v.mem j,_,w.mem j,_,z.mem j,
    f.mono (fun _ m => mem_union.mpr (.inl m)),
    g.mono (fun _ m => mem_union.mpr (.inr m)),rule.symm ▸ ok⟩

end
end UniversalDet.Foundations.Names
