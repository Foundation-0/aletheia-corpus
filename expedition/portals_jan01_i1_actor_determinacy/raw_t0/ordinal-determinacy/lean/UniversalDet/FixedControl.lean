import UniversalDet.FixedJoin
import UniversalDet.FixedOld

/-!
# Testing each trace in the first restoration

The club name k belongs to M. The name n for the second answer belongs
to D. Only the second name is used to form the ground test.
-/
namespace UniversalDet.Fixed
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration
variable {M D P R q t U V A B C E F L w z a X Y : Z}

variable {n k g : Z}

structure Control (D M P R t q U V X A n k : Z) : Prop where
  base : Base D P R
  dc : DC D
  closed : LiteralClosed D P R
  count : (M : Set Z).Countable
  model : ModelsZF M
  sub : D ⊆ M
  old : OldPlays D M
  top : IsTop P R t
  condition : q ∈ P
  small : V ∈ D
  letters : X ∈ D
  answer : n ∈ D
  name : k ∈ M
  promise : ∀ g, Generic M P R g → q ∈ g →
    Rule U V (CountableIn D X) ∅ A (val g n) (val g k)

namespace Control
variable (c : Control D M P R t q U V X A n k)
include c
local notation "L₀" => CountableIn D X
local notation "E₀" => Rows M P R t V k
local notation "B₀" => Rows D P R t (CountableIn D X) n
local notation "T₀" => found D P R q V (CountableIn D X) (Rows D P R t (CountableIn D X) n)

theorem up : Base M P R := base_up c.base c.model c.sub

theorem table : E₀ ∈ M := rows_mem c.up c.top (c.sub c.small) c.name

theorem tests : T₀ ∈ D :=
  have l := countable_in c.base.model c.letters
  found_in c.base c.condition c.small l (rows_mem c.base c.top l c.answer)

theorem full (a) (ha : a ∈ V) (s) (hs : s ∈ P) (sq : relates R s q) :
    ∃ r ∈ P, relates R r s ∧ ∃ b ∈ V, Included a b ∧ pair r b ∈ E₀ := by
  obtain ⟨g,gen,hg⟩ := c.up.through c.count hs
  obtain ⟨b,hb,l,kb⟩ := (c.promise _ gen (gen.upward _ hg _ c.condition sq)).1 _ ha
  obtain ⟨u,hu,row⟩ := (read_rows c.up c.top (c.sub c.small) c.name gen hb).mp kb
  obtain ⟨r,hr,rs,ru⟩ := gen.directed _ hg _ hu
  have w := c.up.monotone ru ((row_iff c.up c.top (c.sub c.small) (gen.cond _ hu) hb).mp row)
  exact ⟨r,gen.cond _ hr,rs,b,hb,l,
    (row_iff c.up c.top (c.sub c.small) (gen.cond _ hr) hb).mpr w⟩

theorem reaches (gen : Generic M P R g) {s : Z} (us : s ∈ g)
    (cov : Covers P R V z (E₀ ∩ z) s) : Reaches V z (val g k) := by
  intro a hz ha
  obtain ⟨r,hr,sr,b,zb,hb,l,e⟩ := cov a hz ha
  have h := gen.upward _ us _ hr sr
  exact ⟨b,zb,hb,l,(read_rows c.up c.top (c.sub c.small) c.name gen hb).mpr
    ⟨_,h,(mem_inter.mp e).1⟩⟩

theorem agreement_at (hz : z ∈ L₀) (ok : Suitable U V ∅ z) (zq : q ∈ z)
    (loc : Local P R q V z (E₀ ∩ z)) : z ∈ T₀ ↔ z ∈ A := by
  have e := old_part c.base.model c.model c.sub c.old c.letters hz c.table
  have read (g) (gen : Generic M P R g) := read_rows c.base c.top
    (countable_in c.base.model c.letters) c.answer (generic_restrict c.sub gen) hz
  constructor
  · intro pos
    obtain ⟨F,hf,l,h⟩ := (mem_sep.mp pos).2
    obtain ⟨s,hs,sq,ls,rs⟩ := join c.base c.dc c.closed c.condition c.small hz zq e hf loc l
    obtain ⟨r,hr,rs',row⟩ := h s hs sq rs
    obtain ⟨g,gen,gr⟩ := c.up.through c.count hr
    have gs := gen.upward _ gr _ hs rs'
    have h' := c.promise _ gen (gen.upward _ gs _ c.condition sq)
    exact (h'.2 _ hz ok (c.reaches gen gs ls)).mpr ((read _ gen).mpr ⟨_,gr,row⟩)
  intro pos
  refine mem_sep.mpr ⟨hz,_,e,loc,?_⟩
  intro s hs sq cov
  obtain ⟨g,gen,gs⟩ := c.up.through c.count hs
  have h' := c.promise _ gen (gen.upward _ gs _ c.condition sq)
  have mem := (h'.2 _ hz ok (c.reaches gen gs cov)).mp pos
  obtain ⟨u,hu,row⟩ := (read _ gen).mp mem
  obtain ⟨r,hr,rs,ru⟩ := gen.directed _ gs _ hu
  have hm := countable_in c.base.model c.letters
  have w := c.base.monotone ru ((row_iff c.base c.top hm (gen.cond _ hu) hz).mp row)
  exact ⟨r,gen.cond _ hr,rs,(row_iff c.base c.top hm (gen.cond _ hr) hz).mpr w⟩

end Control
end
end UniversalDet.Fixed
