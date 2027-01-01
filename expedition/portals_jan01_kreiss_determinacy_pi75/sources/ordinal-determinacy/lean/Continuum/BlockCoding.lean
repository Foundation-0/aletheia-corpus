import Continuum.BlockFlat
import UniversalDet.StageSupport

/- Adapted from UniversalDet.StageCoding for mixed row types. -/
namespace CanonicalContinuum.Flat.Block.Layer
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Forcing UniversalDet.Search.Code ZFSet
open UniversalDet.Stages (Series Data Table Background Fits Cut Tidy Over over_iff Limits
  limits_code limits_iff line in_line line_mem Fiber fiber_iff tidy_code tidy_take line_take
  twice terms terms_mem entries entries_mem take_sub joinAt join_low join_high join_take)
local notation "Ord" => UniversalDet.Ord
variable {M H P R x y : Z} {S : Series} {i j : Ord}
    {d : Layer M S i H P R} {v : d.Labels} {a : d.Point}

theorem Point.uses (a : d.Point) (hj : j < i) :
    Uses a.code j ↔ (d.frame.read a j).Nonempty := by
  constructor
  · rintro ⟨w,e⟩
    obtain ⟨p,hp,x,_,y,_,rfl⟩ := Row.Typed.parts (a.cond.rows _ hj).1 (in_line.mpr e)
    exact ⟨(⟨p,d.ident.sub d.toPrior hj hp⟩,x,y),in_line.mpr e⟩
  · rintro ⟨⟨b,x,y⟩,h⟩
    exact ⟨Row.triple b.code x y,in_line.mp h⟩

def coding (d : Layer M S i H P R) : Frame.Coding M d.frame where
  code p := p.code
  poset := P
  known := d.carrier
  range := fun p h => ⟨⟨p,h⟩,rfl⟩
  supports := fun a _ hj => a.uses hj
  cuts := {h | h ≤ i ∧ Cut M S h}
  cutLe := fun _ h => h.1
  direct := fun _ h => h.2.1
  bounded := by
    rintro h ⟨le,cut⟩ p
    obtain ⟨a,l,u⟩ := p.cond.fits h le cut
    exact ⟨a,l,fun j hj e => u j hj ((p.uses (hj.trans_le le)).mpr e)⟩
  ground := d.Ground
  formation := by
    intro v g t f j hj
    change d.Ground v at g
    obtain ⟨p,r⟩ := g.formation t (fun b le k => f b ⟨le,k⟩)
    exact ⟨_,r.take hj le_rfl⟩

def Links (P I t w : Z) := ∃ p ∈ P, ∃ j ∈ I, t = pair p j ∧ pair j w ∈ p

def matrix (M H I P : Z) := filterPairs (prod (prod P I) (entries M H)) (Links P I)

def fixed (I P : Z) := filterPairs (prod I P) Tidy

theorem matrix_mem (d : Layer M S i H P R) : matrix M H i.toZFSet P ∈ M := by
  let v := ![P,i.toZFSet]
  have hv : InModel M v := by intro a; fin_cases a; exact d.carrier; exact d.height
  let u := fun j : Fin 2 => some (some (some j))
  have e : Expressible (fun _ (v : Option (Option (Option (Fin 2))) → Z) =>
      Links (v (u 0)) (v (u 1)) (v (some none)) (v none)) := by
    unfold Links; firstOrder
  obtain ⟨φ,f⟩ := e
  have h := d.model.product (d.model.product d.carrier d.height) (entries_mem d.model d.tab)
  apply d.model.filter h _ v hv φ
  intro a ha b hb z hz
  exact f M d.model.trans _ _ (((hv.cons (d.model.trans _ h hz)).cons ha).cons hb)

theorem fixed_mem (d : Layer M S i H P R) : fixed i.toZFSet P ∈ M := by
  let v : Fin 0 → Z := Fin.elim0
  have hv : InModel M v := fun j => Fin.elim0 j
  obtain ⟨φ,f⟩ := tidy_code (some none : Option (Option (Option (Fin 0)))) none
  have h := d.model.product d.height d.carrier
  apply d.model.filter h _ v hv φ
  intro a ha b hb z hz
  exact f M d.model.trans _ _ (((hv.cons (d.model.trans _ h hz)).cons ha).cons hb)

theorem Point.tidy (a : d.Point) (hj : j < i) :
    Tidy j.toZFSet a.code ↔ a.code ∈ (S j).P := by
  constructor
  · intro f
    have h := d.projects a.cond hj
    rwa [f.fixed] at h
  · exact fun h => (((d.prev _ hj).carrier _).mp h).tidy

theorem fixed_iff (a : d.Point) (hj : j < i) :
    pair j.toZFSet a.code ∈ fixed i.toZFSet P ↔ d.frame.proj j a = a := by
  rw [fixed,pair_filterPairs,pair_mem_prod,and_iff_right
    (show j.toZFSet ∈ i.toZFSet ∧ a.code ∈ P from
      ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hj,a.mem⟩)]
  exact (a.tidy hj).trans (a.earlier hj).symm

theorem matrix_iff (p a : d.Point) (hj : j < i) :
    pair (pair p.code j.toZFSet) (Row.triple a.code x y) ∈ matrix M H i.toZFSet P ↔
      (a,x,y) ∈ d.frame.read p j := by
  have u := Ordinal.toZFSet_mem_toZFSet_iff.mpr hj
  rw [matrix,pair_filterPairs,pair_mem_prod]
  constructor
  · rintro ⟨_,b,_,k,_,e,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact in_line.mpr h
  · intro h
    have z := d.tab.contains d.model hj (p.cond.rows _ hj).1
      (show Row.triple a.code x y ∈ line j.toZFSet p.code from h)
    exact ⟨⟨pair_mem_prod.mpr ⟨p.mem,u⟩,z⟩,p.code,p.mem,_,u,rfl,in_line.mp h⟩

def alphabet (d : Layer M S i H P R) : Frame.Alphabet d.coding where
  E := matrix M H i.toZFSet P
  O := R
  H := fixed i.toZFSet P
  U := terms M H
  entries := d.matrix_mem
  order := d.relation
  fixed := d.fixed_mem
  terms := terms_mem d.model d.tab
  height := d.height
  contains := fun p => p.mem
  token := by
    intro p j hj a x y h
    have z := Row.Typed.types (p.cond.rows _ hj).1
      (show Row.triple a.code x y ∈ line j.toZFSet p.code from h)
    exact d.tab.token d.model hj z.2.1 z.2.2
  matrix := fun p _ hj a _ _ => matrix_iff p a hj
  le := fun _ _ => Iff.rfl
  self := fun _ hj a => fixed_iff a hj
  decode := fun _ h => h

end
end CanonicalContinuum.Flat.Block.Layer
