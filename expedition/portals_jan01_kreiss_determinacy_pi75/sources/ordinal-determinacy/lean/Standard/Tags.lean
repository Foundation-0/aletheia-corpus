import Standard.Initial
import Standard.Bounds
import Standard.Colour

namespace UniversalDet.Standard
noncomputable section
open ZFSet Limit Order

variable {Ω : Cardinal.{0}} {a b c η ζ i κ : Ord} {j : Z → Z}
    {S : Z → Prop} {F : Ord → Ord}

def slot (S : Z → Prop) (F : Ord → Ord) (a : Ord) : ℕ → Z → Prop
  | 0, x => x = a.toZFSet
  | 1, x => ∃ i : Ord, x = pair i.toZFSet (F i).toZFSet
  | 2, x => ∃ i : Ord, x = pair i.toZFSet (actual (vonNeumann i) S).code
  | 3, x => ∃ f : ℕ → Ord, x = stream f ∧ colour f
  | _, _ => False

def tag (S : Z → Prop) (F : Ord → Ord) (a : Ord) (z : Z) :=
  ∃ (n : ℕ) (x : Z), z = pair (natZ n) x ∧ slot S F a n x

theorem tag_pair {n : ℕ} {x : Z} :
    tag S F a (pair (natZ n) x) ↔ slot S F a n x := by
  refine ⟨?_,fun h => ⟨n,x,rfl,h⟩⟩
  rintro ⟨k,y,h,t⟩
  obtain ⟨rfl,rfl⟩ := (and_congr natZ_inj Iff.rfl).mp (pair_inj.mp h)
  exact t

def entry (S : Z → Prop) (F : Ord → Ord) (a η : Ord) :=
  actual (vonNeumann η) (tag S F a)

theorem stream_colour {f : ℕ → Ord} : slot S F a 3 (stream f) ↔ colour f := by
  refine ⟨?_,fun h => ⟨f,rfl,h⟩⟩
  rintro ⟨g,t,h⟩
  have eq : f = g := funext fun n => Ordinal.toZFSet_injective (congrFun (seqZ_ext t) n)
  rwa [eq]

namespace Space
variable (r : Space Ω F a b η)
include r

theorem valid (S : Z → Prop) : (entry S F a η).Valid :=
  actual_valid ⟨_,ord_mem (r.index.trans r.room)⟩

theorem read (e : Embeds (entry S F a η) (entry S F c ζ) j) (n : ℕ)
    {x : Z} (hx : x ∈ vonNeumann η) :
    slot S F a n x ↔ slot S F c n (j x) := by
  have w := r.high.trans r.room
  have t : natZ n ∈ vonNeumann η := ord_mem ((Ordinal.natCast_lt_omega0 n).trans w)
  have h := full_pair r.lim t hx
  have k := unary_map e h
  have p : RankMap η ζ j := pure_map e
  rwa [p.ordered (isTransitive_vonNeumann _) (isTransitive_vonNeumann _) t hx h,
    p.number w n,tag_pair,tag_pair] at k

theorem identify (e : Embeds (entry S F a η) (entry S F c ζ) j) :
    j a.toZFSet = c.toZFSet :=
  (r.read e 0 (ord_mem (r.index.trans r.room))).mp rfl

theorem transport (e : Embeds (entry S F a η) (entry S F c ζ) j)
    (ib : i < b) : up j (F i) = F (up j i) := by
  have p : RankMap η ζ j := pure_map e
  have h := ib.trans r.room
  have k := (r.closed i ib).trans r.room
  have u := full_pair r.lim (ord_mem h) (ord_mem k)
  obtain ⟨d,t⟩ := (r.read e 1 u).mp (show slot S F a 1 _ from ⟨i,rfl⟩)
  rw [p.ordered (isTransitive_vonNeumann _) (isTransitive_vonNeumann _)
    (ord_mem h) (ord_mem k) u,p.image h,p.image k] at t
  obtain ⟨l,v⟩ := pair_inj.mp t
  rw [Ordinal.toZFSet_injective l]
  exact Ordinal.toZFSet_injective v

theorem cut (e : Embeds (entry S F a η) (entry S F c ζ) j)
    (ib : i < b) : Elementary S (vonNeumann i) (vonNeumann (up j i)) j := by
  have p : RankMap η ζ j := pure_map e
  have h := ib.trans r.room
  have k := actual_mem (S := S) r.lim h
  have u := full_pair r.lim (ord_mem h) k
  obtain ⟨d,t⟩ := (r.read e 2 u).mp (show slot S F a 2 _ from ⟨i,rfl⟩)
  rw [p.ordered (isTransitive_vonNeumann _) (isTransitive_vonNeumann _)
    (ord_mem h) k u,p.image h] at t
  obtain ⟨l,v⟩ := pair_inj.mp t
  rw [Ordinal.toZFSet_injective l]
  exact actual_embedding.mp (restriction p (isTransitive_vonNeumann _) (isTransitive_vonNeumann _) k v)

end Space
end
end UniversalDet.Standard
