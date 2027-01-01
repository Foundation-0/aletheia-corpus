import Literature.Top
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1200000
open Classical
namespace Coding


theorem next_computes (m : ModelsZF D) (p : Presents D z a F)
    (q : Presents D y (insert a a) (raised a F)) : Computes z y := by
  let tip := fun n : ℕ => if n.unpair.1.unpair.1 = 0 then
      if n.unpair.1.unpair.2 = 0 then 1 else 0 else n.unpair.2
  let col := fun n : ℕ => if n.unpair.2 = 0 then n.unpair.1 - 1 else n.unpair.2 - 1
  have r : Nat.Primrec tip :=
    Primrec.nat_iff.mp (Primrec.ite (Primrec.eq.comp
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))) (Primrec.const 0))
      (Primrec.ite (Primrec.eq.comp
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))) (Primrec.const 0))
        (Primrec.const 1) (Primrec.const 0)) (Primrec.snd.comp Primrec.unpair))
  have pred : Nat.Primrec (fun n => n.unpair.1 - 1) :=
    Primrec.nat_iff.mp (Primrec.nat_sub.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 1))
  have c : Nat.Primrec col :=
    Primrec.nat_iff.mp (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.unpair)
      (Primrec.const 0)) (Primrec.nat_iff.mpr pred)
      (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const 1)))
  have o : Nat.RecursiveIn {oracle z} (oracle z) := .oracle _ rfl
  apply RecursiveIn.iff_nat.mpr
  apply (r.recursiveIn.comp (Nat.Primrec.id.recursiveIn.pair
    (o.comp (pred.pair c).recursiveIn))).of_eq
  intro n
  obtain ⟨i,j,rfl⟩ : ∃ i j, n = Nat.pair i j := ⟨_,_,(Nat.pair_unpair n).symm⟩
  cases i with
  | zero => simp [Seq.seq,oracle,tip,bit,final_row m p q]
  | succ i =>
    cases j with
    | zero => simp [Seq.seq,oracle,tip,col,bit,final_col m p q]
    | succ j => simp [Seq.seq,oracle,tip,col,bit,larger m p q]

theorem successor (m : ModelsZF D) (k : OmegaOne D K) (ha : a ∈ K) (h : Codes D z a) :
    ∃ y ∈ Cantor D, Codes D y (insert a a) ∧ Computes z y := by
  obtain ⟨o,F,hf,p⟩ := h
  have t := old m k ha hf
  obtain ⟨y,hy,g⟩ := represented m (m.trans _ k.old (k.next m ha)) t (raised_inj p)
  exact ⟨_,hy,⟨isOrdinal_succ o,_,t,g⟩,next_computes m p g⟩

end Coding

theorem realized_iff (m : ModelsZF D) (k : OmegaOne D K) (h : s ∈ degrees D)
    (b : i ∈ K) : i ∈ ck D K s ↔ ∃ z ∈ s, Codes D z i := by
  obtain ⟨x,_,rfl⟩ := im_iff.mp h
  rw [ck_iff m k]
  constructor
  · rintro ⟨a,ha,l,z,hz,c⟩
    obtain ⟨y,hy,p,q⟩ := Coding.cut m k ha c l
    exact ⟨_,mem_sep.mpr ⟨hy,TuringReducible.trans q (mem_sep.mp hz).2⟩,p⟩
  rintro ⟨z,hz,c⟩
  obtain ⟨y,hy,p,q⟩ := Coding.successor m k b c
  exact ⟨_,k.next m b,mem_insert _ _,_,mem_sep.mpr ⟨hy,TuringReducible.trans q (mem_sep.mp hz).2⟩,p⟩

theorem least_uncoded (m : ModelsZF D) (ad : AD D) (k : OmegaOne D K) (h : s ∈ degrees D) :
    ck D K s ∈ K ∧ ¬(∃ z ∈ s, Codes D z (ck D K s)) ∧
    ∀ i ∈ ck D K s, ∃ z ∈ s, Codes D z i := by
  have a := ck_total m ad k h
  exact ⟨a,fun c => mem_irrefl _ ((realized_iff m k h a).mpr c),fun _ e =>
    (realized_iff m k h (k.ord.mem_trans e a)).mp e⟩

theorem sacks : Boundary.Sacks := by
  intro D m ad K k x h
  obtain ⟨B,u,v,l⟩ := cone_club m ad k h
  refine ⟨_,u,v,?_⟩
  intro a e
  obtain ⟨d,t,p,rfl⟩ := l a e
  refine ⟨?_,?_⟩
  · intro i b
    obtain ⟨z,r,g⟩ := (least_uncoded m ad k t).2.2 i b
    have p := k.ord.mem_trans b (v.1 e)
    obtain ⟨w,hw,r',g'⟩ := Coding.successor m k p g
    have y : w ∈ d := by
      obtain ⟨x',_,rfl⟩ := im_iff.mp t
      exact mem_sep.mpr ⟨hw,TuringReducible.trans g' (mem_sep.mp r).2⟩
    exact ⟨_,(realized_iff m k t (k.next m p)).mpr ⟨_,y,r'⟩,mem_insert _ _⟩
  obtain ⟨y,b,rfl⟩ := im_iff.mp t
  exact ⟨_,b,(mem_sep.mp p).2,fun _ r => realized_iff m k t r⟩

end
end UniversalDet.Literature
