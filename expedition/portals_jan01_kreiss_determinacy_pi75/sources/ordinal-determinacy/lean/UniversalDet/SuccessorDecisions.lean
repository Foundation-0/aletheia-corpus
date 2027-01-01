import UniversalDet.SuccessorBox

/-!
# Decision pairs below a condition forcing a club

The pairs are (q, a) with q below p and q forcing checked a into
the club. Externally chosen generics are used only to read the forcing
relation or the promised closure statement at an individual condition.
-/
namespace UniversalDet.Successor
noncomputable section
open ZFSet Search.Code Search.Code.Small Forcing Iteration
variable {M P R X A p t n : Z}

structure Deciding (M P R X A p t n : Z) : Prop where
  count : (M : Set Z).Countable
  base : Base M P R
  top : IsTop P R t
  closed : LiteralClosed M P R
  letters : X ∈ M
  inside : A ∈ M
  condition : p ∈ P
  name : n ∈ M
  promise : ∀ k, Generic M P R k → p ∈ k →
    Promise (extension M k) omegaZ (CountableIn M X) (val k n) A

def decisions (M P R X p t n : Z) :=
  (Rows M P R t (CountableIn M X) n).sep fun z =>
    ∃ q ∈ P, ∃ a ∈ CountableIn M X, z = pair q a ∧ relates R q p

namespace Deciding
variable (d : Deciding M P R X A p t n)
include d

local notation "Y" => CountableIn M X
local notation "B" => decisions M P R X p t n

theorem box : Box M P R X Y B := by
  have hy := countable_in d.base.model d.letters
  have code : Expressible (fun _ (v : Option (Fin 4) → Z) =>
      ∃ q ∈ v (some 0), ∃ a ∈ v (some 1), v none = pair q a ∧
        relates (v (some 2)) q (v (some 3))) := by unfold relates; firstOrder
  refine ⟨d.base,d.letters,hy,?_,fun _ k => sep_subset (sep_subset k)⟩
  exact code.sep d.base.model (rows_mem d.base d.top hy d.name) ![P,Y,R,p] (by
    intro i; fin_cases i
    · exact d.base.order.conditions
    · exact hy
    · exact d.base.order.order
    · exact d.base.point d.condition)

theorem below (u : Letter B) : relates R (d.box.first u).val p := by
  obtain ⟨q,_,a,_,e,h⟩ := (mem_sep.mp u.property).2
  obtain ⟨rfl,rfl⟩ := pair_inj.mp ((d.box.parts u).symm.trans e)
  exact h

theorem accepted {k : Z} (gen : Generic M P R k)
    (u : Letter B) (h : (d.box.first u).val ∈ k) : (d.box.second u).val ∈ val k n :=
  (read_rows d.base d.top d.box.small d.name gen (d.box.second u).property).mpr
    ⟨_,h,d.box.parts u ▸ (mem_sep.mp u.property).1⟩

theorem extend {q a : Z} (hq : q ∈ P) (qp : relates R q p) (ha : a ∈ Y) :
    ∃ u : Letter B, relates R (d.box.first u).val q ∧ a ⊆ (d.box.second u).val := by
  obtain ⟨k,gen,hk⟩ := d.base.through d.count hq
  have h := d.promise k gen (gen.upward _ hk _ d.condition qp)
  obtain ⟨b,hb,sub⟩ := h.2.1 a ha
  have hy := h.1 _ hb
  obtain ⟨r,hr,row⟩ := (read_rows d.base d.top d.box.small d.name gen hy).mp hb
  obtain ⟨s,hs,sq,sr⟩ := gen.directed _ hk _ hr
  have force := d.base.monotone sr ((row_iff d.base d.top d.box.small (gen.cond _ hr) hy).mp row)
  have h' := (row_iff d.base d.top d.box.small (gen.cond _ hs) hy).mpr force
  have mem : pair s b ∈ B := mem_sep.mpr ⟨h',_,gen.cond _ hs,_,hy,rfl,d.base.chain sq qp⟩
  let u : Letter B := ⟨_,mem⟩
  have e : pair s b = pair (d.box.first u).val (d.box.second u).val := d.box.parts u
  obtain ⟨e₁,e₂⟩ := pair_inj.mp e
  exact ⟨u,e₁ ▸ sq,e₂ ▸ (show a ⊆ b from fun _ j => sub _ j)⟩

theorem inhabited : ZFSet.Nonempty B := by
  have e : ∅ ∈ Y :=
    mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr (fun _ k => (notMem_empty _ k).elim),
      d.base.model.empty⟩,.inl (fun ⟨_,k,_⟩ => notMem_empty _ k)⟩
  obtain ⟨u,_,_⟩ := d.extend d.condition (d.base.reflexive d.condition) e
  exact ⟨u.val,u.property⟩

theorem cofinal : ∀ z ∈ B, ∀ x ∈ X, ∃ w ∈ B,
    relates (pairOrder P R Y B) w z ∧ pair w x ∈ outputs P X Y B := by
  intro z hz x hx
  let v : Letter B := ⟨z,hz⟩
  have ad := adjoin_countable d.base.model d.letters (d.box.second v).property hx
  obtain ⟨u,l,sub⟩ := d.extend (d.box.first v).property (d.below v) ad
  exact ⟨u.val,u.property,(d.box.relation u v).mpr ⟨l,fun _ k => sub (mem_insert_of_mem _ k)⟩,
    (d.box.listed u hx).mpr (sub (mem_insert _ _))⟩

theorem reads : Reads M omegaZ B (pairOrder P R Y B) (outputs P X Y B) A X := by
  apply reads_iff.mpr
  intro f hf desc z _ sub eq
  let u := d.box
  have step (i) := (u.relation (f (i+1)) (f i)).mp (desc i)
  have m := d.base.model
  have o₁ := compose_play m m.omega_mem u.points d.base.order.conditions u.first u.first_in f hf
  have o₂ := compose_play m m.omega_mem u.points u.small u.second u.second_in f hf
  obtain ⟨r,hr,l⟩ := d.closed _ o₁ (fun i => (step i).1)
  obtain ⟨k,gen,hk⟩ := d.base.through d.count hr
  have kp := gen.upward _ hk _ d.condition (d.base.chain (l 0) (d.below (f 0)))
  have promise := d.promise _ gen kp
  have inC (i) := d.accepted gen (f i) (gen.upward _ hk _ (u.first (f i)).property (l i))
  let w : Play (Letter (val k n)) := fun i => ⟨_,inC i⟩
  have result := promise.close (d.base.zf gen) (d.base.ground gen d.inside)
    ((eval_extension _ _ _).mpr ⟨_,d.name,rfl⟩) w (d.base.ground gen o₂) (fun i => (step i).2)
  have same : z = ⋃₀ (ZFSet.range fun i => (w i).val) := by
    ext x
    rw [mem_sUnion]
    constructor
    · intro hx
      obtain ⟨i,h⟩ := (eq x (sub hx)).mp hx
      exact ⟨_,mem_range.mpr ⟨i,rfl⟩,(u.listed (f i) (sub hx)).mp h⟩
    rintro ⟨a,ha,h⟩
    obtain ⟨i,rfl⟩ := mem_range.mp ha
    have hx := (countable_parts (u.second (f i)).property).2 h
    exact (eq x hx).mpr ⟨i,(u.listed (f i) hx).mpr h⟩
  exact same ▸ result

end Deciding
end
end UniversalDet.Successor
