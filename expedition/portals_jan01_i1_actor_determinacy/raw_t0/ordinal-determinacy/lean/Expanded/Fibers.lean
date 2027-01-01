import Expanded.Patterns
import Expanded.Strict.Result

/-! The full trace/rank fibers, quantified after a single list of tests.
The relation, labels, lower bound and evaluation graph all live in W. -/
namespace UniversalDet.Expanded
noncomputable section
open ZFSet Forcing Iteration Search.Code Search.Code.Small TA Boundary MitchellChoice
open Measure MitchellChoice.Descent
variable {D K W G I A M B U V T α : Z} {Ω : Cardinal.{0}} {κ : Ord}

def Realized (D W I T α : Z) :=
  ∃ U, OrdNormal W I U ∧ U ∩ powers D I = T ∧ AtRank W I U α

def Trace (D I T : Z) :=
  T ∈ D ∧ OrdNormal D I T ∧ CompleteBelow D I T ∧ ∀ i ∈ I, ({i} : Z) ∉ T

def Fiber (D W I A T α : Z) :=
  let B := family W I (powers D I) T α
  Trace D I T ∧ α ∈ D ∧ α.IsOrdinal ∧
  Named.Defines D W B ∧ B.Nonempty ∧
  (∀ V, V ∈ B ↔ OrdNormal W I V ∧ V ∩ powers D I = T ∧ AtRank W I V α) ∧
  (∀ V ∈ B, ∀ X ∈ B, ¬ Mitchell W I V X ∧ (V ≠ X → ¬ Square W I I V X)) ∧
  Patterns W I A B ∧ Named.Sectioned W I A B ∧
  (∀ L R, Blocks.Split W I L R → Blocks.Prescribed W I L A B) ∧
  ∃ V ∈ B, ∃ X ∈ B, V ≠ X

def Full (D W I A : Z) :=
  (∀ T α, Realized D W I T α → Fiber D W I A T α) ∧
  ∀ U, OrdNormal W I U → Conclusion D W I A U ∧ Mate D W I U ∧
    ∃ V, OrdNormal W I V ∧ U ≠ V ∧ U ∩ powers D I = V ∩ powers D I ∧
      (∃ α ∈ W, AtRank W I U α ∧ AtRank W I V α) ∧ ¬ Square W I I U V

theorem ranks (w : ModelsZFC W) (hi : I ∈ W) (o : I.IsOrdinal) :
    ∃ Y ∈ W, ∃ R ∈ W, Y.IsOrdinal ∧ IsFunc (normals W I) Y R ∧ StrictLabels W I R ∧
      ∀ V, OrdNormal W I V → ∀ b,
        (pair V b ∈ R ↔ AtRank W I V b) ∧
        (pair V b ∈ R → (∀ x, x ∈ b ↔ ∃ U, OrdNormal W I U ∧ Mitchell W I U V ∧
          ∃ a, pair U a ∈ R ∧ (x = a ∨ x ∈ a)) ∧
          (b = ∅ ↔ ¬ ∃ U, OrdNormal W I U ∧ Mitchell W I U V)) := by
  obtain ⟨Y,y,R,r,n,f,s,t⟩ := full_graph w hi o
  refine ⟨Y,y,R,r,n,f,s,fun V v b => ⟨t V v b,fun e => ?_⟩⟩
  have a := (t V v b).mp e
  refine ⟨fun x => ?_,?_⟩
  · rw [recursion w.1 hi o v a]
    exact exists_congr fun U => and_congr_right fun u => and_congr_right fun _ =>
      exists_congr fun k => and_congr (t U u k).symm Iff.rfl
  constructor
  · rintro rfl ⟨U,u,k⟩
    obtain ⟨x,_,_,p⟩ := existence w hi o u
    exact notMem_empty x (increase w.1 hi o u v p a k)
  intro h
  ext x
  rw [recursion w.1 hi o v a]
  exact iff_of_false (fun ⟨U,u,k,_⟩ => h ⟨U,u,k⟩) (notMem_empty x)

theorem fiber (j : Integration.Joint Ω D K W) (a : Actual D W G)
    (c : CardinalIn W κ) (big : Ordinal.omega0 < κ) (reg : RegularBound W κ)
    (ha : A ∈ W) (seq : IsFunc κ.toZFSet (powers W κ.toZFSet) A)
    (app : Named.Applies D W κ.toZFSet A) (real : Realized D W κ.toZFSet T α) :
    Fiber D W κ.toZFSet A T α := by
  obtain ⟨U,u,rfl,r⟩ := real
  have w := j.zfc
  have o := isOrdinal_toZFSet κ
  have k := a.ords _ c.1
  obtain ⟨t,d,e,q⟩ := traceLaws j c.1 u
  obtain ⟨b,hb,l,y⟩ := existence w c.1 o u
  obtain rfl := Descent.unique w.1 c.1 u y r
  have bd : b ∈ D := l.toZFSet_rank_eq ▸ a.ords _ (l.toZFSet_rank_eq.symm ▸ hb)
  obtain ⟨m,n⟩ := Descent.named j.zf w.1 a.sub k (j.zf.power _ k) t bd
  have present := fun {X : Z} => member (U := X) (A := powers D κ.toZFSet)
    (T := U ∩ powers D κ.toZFSet) w.1 c.1 hb
  have hu := present.mpr ⟨u,rfl,y⟩
  have named := Named.defined w.1 m n
  have all := app _ ⟨U,hu⟩ named ((Named.family_iff w.1 c big.le reg m).mpr
    fun _ h => ⟨ordinary (present.mp h).1.toIsMeasure.toUltra,(present.mp h).1.tails⟩)
  refine ⟨⟨t,d,e,q⟩,bd,l,named,⟨U,hu⟩,fun _ => present,?_,all,
    Named.sectioned w.1 c.1 ha seq m all,fun _ _ s => Blocks.many w.1 s all,?_⟩
  · intro X x Y z
    obtain ⟨v,_,rX⟩ := present.mp x
    obtain ⟨v',_,rY⟩ := present.mp z
    have no := fun p => mem_irrefl _ (increase w.1 c.1 o v v' rX rY p)
    exact ⟨no,fun ne h => (Strict.direction w.1 o v v' ne h).elim no
      fun p => mem_irrefl _ (increase w.1 c.1 o v' v rY rX p)⟩
  have i := Ordinal.toZFSet_mem_toZFSet_iff.mpr big
  obtain ⟨X,x,hx⟩ := all.1 ∅ (mem_powers.mpr ⟨w.1.empty,fun _ h => (notMem_empty _ h).elim⟩)
  obtain ⟨Y,z,hy⟩ := all.1 _ (mem_powers.mpr ⟨c.1,fun _ h => h⟩)
  exact ⟨X,x,Y,z,fun eq => notMem_empty _ ((hx _ i).mpr (eq.symm ▸ (hy _ i).mp i))⟩

theorem full (j : Integration.Joint Ω D K W) (a : Actual D W G)
    (c : CardinalIn W κ) (big : Ordinal.omega0 < κ) (reg : RegularBound W κ)
    (ha : A ∈ W) (seq : IsFunc κ.toZFSet (powers W κ.toZFSet) A)
    (app : Named.Applies D W κ.toZFSet A) : Full D W κ.toZFSet A := by
  have f := fun T α => fiber (T := T) (α := α) j a c big reg ha seq app
  refine ⟨f,?_⟩
  intro U u
  have w := j.zfc
  have o := isOrdinal_toZFSet κ
  obtain ⟨b,hb,_,y⟩ := existence w c.1 o u
  obtain ⟨⟨t,d,e,q⟩,_,_,n,_,m,anti,p,_⟩ := f _ _ ⟨U,u,rfl,y⟩
  have hu := (m U).mpr ⟨u,rfl,y⟩
  have h : Conclusion D W κ.toZFSet A U :=
    ⟨t,d,e,q,b,hb,y,_,n.1,hu,m,fun _ x _ z => (anti _ x _ z).1,p⟩
  have l := incomparable w.1 c big h
  refine ⟨h,l,?_⟩
  obtain ⟨V,v,k,r,z,s,l⟩ := l
  exact ⟨V,v,k,r,z,fun x => (Strict.direction w.1 o u v k x).elim s l⟩

def Common (a : Actual D W G) (κ : Ord) :=
  let I := κ.toZFSet
  WellOrdered (OrdNormal D I) (Mitchell D I) ∧
  ∃ i ≤ κ, ∃ M g, ∃ A ∈ W, IsFunc I (powers W I) A ∧
    Tests a κ i M g A ∧ Named.OneSequence W I A ∧ AllFamilies D M W I A ∧ Full D W I A

theorem common (j : Integration.Joint Ω D K W) (a : Actual D W G)
    (c : CardinalIn W κ) (big : Ordinal.omega0 < κ) (reg : RegularBound W κ) : Common a κ := by
  obtain ⟨i,l,M,g,A,ha,seq,t,x,h⟩ := patterns j a c big reg
  exact ⟨mitchell_order j.zf j.dc j.ta (a.ords _ c.1) (isOrdinal_toZFSet _),
    i,l,M,g,A,ha,seq,t,x,h,full j a c big reg ha seq h.1.2.1⟩

end
end UniversalDet.Expanded
