import SupportBase.OpClosure

namespace VerificationMaster.Support
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Foundations Foundations.Construct Literature Literature.Reduction
variable {W D H X I K L F U A B C i j x y z f g : Z} {α β : Ord}
set_option maxHeartbeats 1300000

namespace Names
open OrdinalDefinition
variable {R : Z → Prop} {a b c d n : Z} {N : ℕ}
variable {t u v w p q r s e h k l M G : Z} {ι : Type}

def Admits (H x : Z) := x.IsOrdinal ∨ x ∈ H
abbrev Local (D H x : Z) := Named D (Admits H) x

theorem Base.params_in (f : Base D H) (p : x ∈ D) (q : Admits H x) : x ∈ H :=
  q.elim (f.ord x p) id

theorem Base.atom (f : Base D H) (p : x ∈ H) : Local D H x :=
  Names.atom (f.sub p) (.inr p)

theorem params (z : Base D H) (v : Fin N → Z) (hv : InModel X v) (ho : InModel H v) :
    ∃ p ∈ D, Enc D H p ∧ IsFunc (natZ N) X p ∧ Fits Fin.val v p := by
  have m := z.m
  induction N with
  | zero =>
    refine ⟨_,m.empty,.input m z.h z.sub z.h.empty,?_,fun i => i.elim0⟩
    rw [show natZ 0 = ∅ by simp [natZ]]
    exact ⟨fun _ k => (notMem_empty _ k).elim,fun _ k => (notMem_empty _ k).elim⟩
  | succ n ih =>
    obtain ⟨p,hp,a,u,e⟩ := ih (v ∘ Fin.castSucc) (fun i => hv _) (fun i => ho _)
    let x := v (Fin.last n)
    have h := hv (Fin.last n)
    have ne := OrdinalDefinition.extend u h
    have c := m.adjoin (m.ordered (natZ_mem m n) (z.sub (ho (Fin.last n)))) hp
    refine ⟨_,c,connect m z.h z.sub (.input m z.h z.sub (natZ_mem z.h n))
      (.input m z.h z.sub (ho (Fin.last n))) a a c
      (.inl (.inl (.inr ⟨fun _ _ => mem_insert_iff,?_⟩))),ne,?_⟩
    · intro y hy e
      ext b
      exact ⟨fun l => mem_insert_iff.mpr ((e _ (m.trans _ hy l)).mp l),
        fun l => (e _ (m.trans _ c l)).mpr (mem_insert_iff.mp l)⟩
    intro i
    induction i using Fin.lastCases with
    | last => exact mem_insert _ _
    | cast j => exact mem_insert_of_mem _ (e j)

theorem decodes (z : Base D H) (hx : Generated D X) (v : Fin N → Z)
    (hv : InModel X v) (ho : InModel H v) (xv : x ∈ X)
    (φ : Form (Option (Fin N))) (uniq : ∀ y ∈ X, Holds X φ (bindVar y v) ↔ y = x) :
    Enc D H x := by
  have m := z.m
  have sub := m.trans _ (hx.mem m)
  obtain ⟨t,_,ht,k,fit⟩ := params z v hv ho
  let f := fun i => Option.elim i N (Fin.val : Fin N → ℕ)
  obtain ⟨A,ha,fn,h⟩ := interpret m hx φ f (N+1) (by
    rintro (_|i)
    · exact Nat.lt_succ_self _
    exact Nat.lt_succ_of_lt i.isLt)
  have hq := m.adjoin (m.ordered (natZ_mem m N) (sub xv)) (ht.mem m)
  have e : Fits f (bindVar x v) (insert (pair (natZ N) x) t) := by
    rintro (_|i)
    · exact mem_insert _ _
    exact mem_insert_of_mem _ (fit i)
  have hit := (h _ hq (OrdinalDefinition.extend k xv) _ e).mpr ((uniq x xv).mpr rfl)
  refine connect m z.h z.sub (z.transfer ha) ht (.input m z.h z.sub (natZ_mem z.h N)) ht (sub xv)
    (.inr (.inr (.inr ⟨⟨_,hit,fun _ l => mem_insert_of_mem _ l,mem_insert _ _⟩,?_⟩)))
  rintro y _ ⟨p,hp,u,hy⟩
  have py := (pair_mem_prod.mp ((fn _ hp).1 hy)).2
  have ey : Fits f (bindVar y v) p := by
    rintro (_|i)
    · exact hy
    exact u _ (fit i)
  exact (uniq _ py).mp ((h _ (m.trans _ (ha.mem m) hp) (fn _ hp) _ ey).mp hp)

theorem Base.complete (f : Base D H) (p : Local D H x) : Enc D H x := by
  obtain ⟨hx,n,φ,v,hv,h,u⟩ := p
  have m := f.m
  have a := m.pair _ hx _ (tuple_mem m hv)
  obtain ⟨η,lt,b,_,el⟩ := (Levy.reflects m φ).above m (m.rankOrdinal a)
  have tr := rankIn_trans m.trans η
  have hh := rankIn_iff.mpr ⟨a,lt⟩
  have rankX := tr _ hh (show x ∈ ({x,ZFSet.range v} : Z) by simp)
  have rankV := tr _ hh (show ZFSet.range v ∈ ({x,ZFSet.range v} : Z) by simp)
  have env : InModel (rankIn D η) v := fun i => tr _ rankV (mem_range.mpr ⟨i,rfl⟩)
  apply decodes f (OrdinalDefinition.rank m b) v env (fun i => f.params_in (hv i) (h i)) rankX φ
  exact fun _ hy => (el _ (env.cons hy)).trans (u _ (rankIn_iff.mp hy).1)

def evalOp : Operation := fun M e _ _ _ x => Eval M e x

theorem Base.sound (f : Base D H) (e : Enc D H x) : Local D H x := by
  have hx := e.mem f.m
  obtain ⟨i,h,p⟩ := e
  have q := f.atom h
  exact Names.apply_four (F := evalOp) f.m (fun i _ _ _ x => eval_code i x)
    q q q q hx fun _ hy => ⟨deterministic f.m p,fun k => k.symm ▸ p⟩

end Names
end
end VerificationMaster.Support
