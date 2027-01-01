import UniversalDet.SuccessorTransfer

/-!
# Symmetry of two set generics over a transitive ZF ground

For a name n of a dense set of P, tabulate the conditions of Q
forcing each checked point of P to belong to n. The table is in the
old ground and can be read in either order.
-/
namespace UniversalDet.Successor
noncomputable section
open ZFSet Search.Code Forcing Iteration
variable {D W P R Q S g h t u p q n : Z}
local notation "P₂" => ZFSet.pair

theorem generic_restrict {V : Z} (sub : V ⊆ W) (gen : Generic W P R g) :
    Generic V P R g :=
  ⟨gen.nonempty,gen.cond,gen.upward,gen.directed,fun _ hd => gen.meet _ (sub hd)⟩

theorem base_up (a : Base D P R) (m : ModelsZF W) (sub : D ⊆ W) : Base W P R :=
  ⟨m,sub a.order.conditions,sub a.order.order,a.order.domain,a.order.refl,a.order.trans⟩

def Rows (D Q S t P n : Z) :=
  (prod Q P).sep (fun z => ∃ q ∈ Q, ∃ p ∈ P, z = P₂ q p ∧ Intersection.test D Q S t q n p)

theorem rows_mem (b : Base D Q S) (ht : IsTop Q S t)
    (hp : P ∈ D) (hn : n ∈ D) : Rows D Q S t P n ∈ D := by
  have code : Expressible (fun M (v : Option (Fin 5) → Z) =>
      ∃ q ∈ v (some 0), ∃ p ∈ v (some 3), v none = P₂ q p ∧
        Intersection.test M (v (some 0)) (v (some 1)) (v (some 2)) q (v (some 4)) p) := by
    apply Expressible.bounded
    apply Expressible.bounded
    apply Expressible.conj
    · firstOrder
    apply Intersection.test_code
  exact code.sep b.model (b.model.product b.order.conditions hp) ![Q,S,t,P,n] (by
    intro i; fin_cases i
    · exact b.order.conditions
    · exact b.order.order
    · exact b.point ht.1
    · exact hp
    · exact hn)

theorem row_iff (b : Base D Q S) (ht : IsTop Q S t) (hp : P ∈ D)
    (hq : q ∈ Q) (h : p ∈ P) :
    P₂ q p ∈ Rows D Q S t P n ↔
      forces D Q S q (Form.mem (0 : Fin 2) 1) ![check t p,n] := by
  rw [← Intersection.test_iff b.model (b.point ht.1) (b.model.trans _ hp h)]
  constructor
  · intro e
    obtain ⟨_,_,_,_,eq,k⟩ := (mem_sep.mp e).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    exact k
  exact fun e => mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hq,h⟩,_,hq,_,h,rfl,e⟩

theorem read_rows (b : Base D Q S) (ht : IsTop Q S t) (hp : P ∈ D) (hn : n ∈ D)
    (gen : Generic D Q S h) (k : p ∈ P) :
    p ∈ val h n ↔ ∃ q ∈ h, P₂ q p ∈ Rows D Q S t P n := by
  let v := ![check t p,n]
  have hv : InModel D v := by
    intro i; fin_cases i
    · exact check_mem b.model (b.point ht.1) (b.model.trans _ hp k)
    · exact hn
  have eq : p ∈ val h n ↔ Holds (extension D h) (Form.mem (0 : Fin 2) 1) (val h ∘ v) := by
    change p ∈ val h n ↔ val h (check t p) ∈ val h n
    rw [val_check (ht.member gen)]
  rw [eq,b.truth gen _ _ hv]
  exact exists_congr fun a => and_congr_right fun ha => (row_iff b ht hp (gen.cond _ ha) k).symm

def Predense (P R E : Z) :=
  ∀ p ∈ P, ∃ r ∈ P, relates R r p ∧ r ∈ E

theorem forced_predense (b : Base D Q S) (ht : IsTop Q S t) (hp : P ∈ D) (hr : R ∈ D)
    (hn : n ∈ D) (gen : Generic D Q S h) (d : Predense P R (val h n)) :
    ∃ q ∈ h, ∀ k, Generic D Q S k → q ∈ k → Predense P R (val k n) := by
  have e : Expressible (fun _ (v : Fin 3 → Z) => Predense (v 0) (v 1) (v 2)) := by
    unfold Predense relates
    firstOrder
  obtain ⟨φ,he⟩ := e
  let v := ![check t P,check t R,n]
  have hv : InModel D v := by
    intro i; fin_cases i
    · exact check_mem b.model (b.point ht.1) hp
    · exact check_mem b.model (b.point ht.1) hr
    · exact hn
  have sat (k) (hg : Generic D Q S k) :
      Holds (extension D k) φ (val k ∘ v) ↔ Predense P R (val k n) := by
    have hm : InModel (extension D k) (val k ∘ v) :=
      fun i => (eval_extension _ _ _).mpr ⟨_,hv i,rfl⟩
    refine (he _ (b.zf hg).trans (fun _ => False) _ hm).trans ?_
    change Predense (val k (check t P)) (val k (check t R)) (val k n) ↔ _
    rw [val_check (ht.member hg),val_check (ht.member hg)]
  obtain ⟨q,hh,f⟩ := (b.truth gen _ _ hv).mp ((sat _ gen).mpr d)
  exact ⟨q,hh,fun k hg hq => (sat k hg).mp (b.sound hg hq _ _ hv f)⟩

theorem swap (a : Base D P R) (b : Base D Q S) (ht : IsTop Q S t)
    (count : (D : Set Z).Countable) (pg : Generic D P R g)
    (qh : Generic (extension D g) Q S h) : Generic (extension D h) P R g := by
  refine ⟨pg.nonempty,pg.cond,pg.upward,pg.directed,?_⟩
  intro E he d
  obtain ⟨n,hn,rfl⟩ := (eval_extension _ _ _).mp he
  have sub := a.ground pg
  have gen := generic_restrict sub qh
  have pred : Predense P R (val h n) := by
    intro p hp
    obtain ⟨r,k,l⟩ := d.2.1 _ hp
    exact ⟨r,d.1 _ k,l,k⟩
  have hp := a.order.conditions
  obtain ⟨q,hq,force⟩ := forced_predense b ht hp a.order.order hn gen pred
  have m := a.zf pg
  have ag := base_up b m sub
  let T := Rows D Q S t P n
  have hm : T ∈ D := rows_mem b ht hp hn
  let Y := Q.sep (fun y => ∃ x ∈ g, P₂ y x ∈ T)
  have hy : Y ∈ extension D g := by
    have c : Expressible (fun _ (v : Option (Fin 2) → Z) =>
        ∃ x ∈ v (some 0), P₂ (v none) x ∈ v (some 1)) := by firstOrder
    exact c.sep m (sub b.order.conditions) ![g,T]
      (by intro i; fin_cases i; exact a.generic_mem pg; exact sub hm)
  have dense (s) (hs : s ∈ Q) (sq : relates S s q) : ∃ y ∈ Y, relates S y s := by
    let X := P.sep (fun x => ∃ y ∈ Q, relates S y s ∧ P₂ y x ∈ T)
    have hx : X ∈ D := by
      have c : Expressible (fun _ (v : Option (Fin 4) → Z) =>
          ∃ y ∈ v (some 0), P₂ y (v (some 1)) ∈ v (some 2) ∧
            P₂ y (v none) ∈ v (some 3)) := by firstOrder
      exact c.sep b.model hp ![Q,s,S,T] (by
        intro i; fin_cases i
        · exact b.order.conditions
        · exact b.point hs
        · exact b.order.order
        · exact hm)
    obtain ⟨k,gk,sk⟩ := b.through count hs
    have dt := force k gk (gk.upward _ sk _ (gen.cond _ hq) sq)
    have hit (p) (ph : p ∈ g) : ∃ r ∈ X, relates R r p := by
      obtain ⟨r,hr,le,re⟩ := dt p (pg.cond _ ph)
      obtain ⟨w,wk,row⟩ := (read_rows b ht hp hn gk hr).mp re
      obtain ⟨y,yk,ys,yw⟩ := gk.directed _ sk _ wk
      have fy := b.monotone yw ((row_iff b ht hp (gk.cond _ wk) hr).mp row)
      exact ⟨r,mem_sep.mpr ⟨hr,_,gk.cond _ yk,ys,
        (row_iff b ht hp (gk.cond _ yk) hr).mpr fy⟩,le⟩
    obtain ⟨x,hx',entry⟩ := a.meet pg hx hit
    obtain ⟨y,k,ys,row⟩ := (mem_sep.mp entry).2
    exact ⟨y,mem_sep.mpr ⟨k,x,hx',row⟩,ys⟩
  obtain ⟨y,yh,entry⟩ := ag.below qh hy hq dense
  obtain ⟨x,xg,row⟩ := (mem_sep.mp entry).2
  exact ⟨x,xg,(read_rows b ht hp hn gen (pg.cond _ xg)).mpr ⟨y,yh,row⟩⟩

end
end UniversalDet.Successor
