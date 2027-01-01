import Literature.Club
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1200000
open Classical
namespace Coding

theorem represented (m : ModelsZF D) (ha : a ∈ D) (hf : F ∈ D) (l : Boundary.Injects a omegaZ F) :
    ∃ z ∈ Cantor D, Presents D z a F := by
  let z := omegaZ.sep fun n =>
    ∃ x ∈ a, ∃ y ∈ a, num D (ev F x) (ev F y) = n ∧ (x ∈ y ∨ x = y)
  have t := table_mem m
  have hz : z ∈ D := by apply Rel.sep m m.omega_mem; unfold num; model
  refine ⟨_,mem_powers.mpr ⟨hz,sep_subset⟩,l,?_⟩
  intro i b j c
  rw [mem_sep,and_iff_right (num_mem m b c)]
  constructor
  · rintro ⟨x,r,y,s,k,e⟩
    obtain ⟨u,v⟩ := (num_inj m (l.1 _ r) (l.1 _ s) b c).mp k
    exact ⟨_,r,_,s,u,v,e⟩
  · rintro ⟨x,r,y,s,rfl,rfl,e⟩
    exact ⟨_,r,_,s,rfl,e⟩

theorem cut_bits (h : Presents D z a F) (g : Presents D y b F)
    (o : a.IsOrdinal) (l : b ∈ a) (u : i ∈ omegaZ) (v : j ∈ omegaZ) :
    num D i j ∈ y ↔ num D i j ∈ z ∧ num D j (ev F b) ∈ z ∧ j ≠ ev F b := by
  rw [g.2 _ u _ v,h.2 _ u _ v,h.2 _ v _ (h.1.1 _ l)]
  constructor
  · rintro ⟨r,d,s,e,rfl,rfl,t⟩
    have p := o.mem_trans d l
    have q := o.mem_trans e l
    exact ⟨⟨_,p,_,q,rfl,rfl,t⟩,⟨_,q,_,l,rfl,rfl,.inl e⟩,
      fun x => mem_irrefl b ((h.1.2 _ q _ l x) ▸ e)⟩
  rintro ⟨⟨r,d,s,e,rfl,rfl,t⟩,⟨p,k,q,j,f,g,w⟩,ne⟩
  obtain rfl := h.1.2 _ k _ e f
  obtain rfl := h.1.2 _ j _ l g
  have sb := w.resolve_right (fun a => ne (congrArg (ev F) a))
  exact ⟨_,t.elim (fun a => (o.mem l).mem_trans a sb) (fun a => a.symm ▸ sb),_,sb,rfl,rfl,t⟩

theorem cut_computes (m : ModelsZF D) (h : Presents D z a F) (g : Presents D y b F)
    (o : a.IsOrdinal) (l : b ∈ a) : Computes z y := by
  obtain ⟨k,eq⟩ := omegaZ_cases (h.1.1 _ l)
  let f := fun n : ℕ => if n.unpair.1 = k then 0 else n.unpair.2.unpair.1 * n.unpair.2.unpair.2
  have t : Nat.Primrec f :=
    Primrec.nat_iff.mp (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec.const k)) (Primrec.const 0) (Primrec.nat_mul.comp
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))))
  have c : Nat.RecursiveIn {oracle z} (oracle z) := .oracle _ rfl
  apply RecursiveIn.iff_nat.mpr
  apply (t.recursiveIn.comp (Nat.RecursiveIn.right.pair
    (c.pair (c.comp ((Nat.Primrec.right.pair (Nat.Primrec.const k)).recursiveIn))))).of_eq
  intro n
  obtain ⟨i,j,rfl⟩ : ∃ i j, n = Nat.pair i j := ⟨_,_,(Nat.pair_unpair n).symm⟩
  have yb := cut_bits h g o l (natZ_in_omega i) (natZ_in_omega j)
  simp only [← eq,num_eq m,ne_eq,natZ_inj] at yb
  simp [Seq.seq,oracle,f,bit,yb]
  split_ifs <;> first | rfl | tauto

theorem cut (m : ModelsZF D) (k : OmegaOne D K) (ha : a ∈ K) (h : Codes D z a)
    (l : b ∈ a) : ∃ y ∈ Cantor D, Codes D y b ∧ Computes z y := by
  obtain ⟨o,F,hf,p⟩ := h
  have s := o.subset_of_mem l
  obtain ⟨y,hy,g⟩ := represented m (m.trans _ k.old (k.ord.mem_trans l ha)) hf
    ⟨fun _ d => p.1.1 _ (s d),fun _ d _ e => p.1.2 _ (s d) _ (s e)⟩
  exact ⟨_,hy,⟨o.mem l,_,hf,g⟩,cut_computes m p g o l⟩

end Coding

end
end UniversalDet.Literature
