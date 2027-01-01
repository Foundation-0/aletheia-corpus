import Continuum.BlockStem
import UniversalDet.StageSupport

/- Adapted from UniversalDet.StageFrame for mixed row types. -/
namespace CanonicalContinuum.Flat.Block.Layer
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Forcing UniversalDet.Search.Code ZFSet
open UniversalDet.Stages (Series Data Table Background Fits Cut Tidy Over over_iff Limits
  limits_code limits_iff line in_line line_mem Fiber fiber_iff tidy_code tidy_take line_take
  twice terms entries entries_mem take_sub joinAt join_low join_high join_take)
local notation "Ord" => UniversalDet.Ord
variable {M H P R p G F x y : Z} {S : Series} {i j k : Ord}
    {d : Layer M S i H P R} {v : d.Labels} {a : d.Point}

def visible (d : Layer M S i H P R) (G : Z) : Set d.Point := {a | a.code ∈ G}

def recover (d : Layer M S i H P R) (g : Set d.Point) : Z :=
  P.sep fun x => ∃ a ∈ g, a.code = x

def atRow (d : Layer M S i H P R) (j : Ord) (g : Set d.Point) :=
  d.recover g ∩ (S j).P

def frame (d : Layer M S i H P R) : Frame Ord d.Point Z Z where
  endPt := i
  worlds := {g | ∃ G, Generic M P R G ∧ g = d.visible G}
  read a := d.decode a.code
  stem := d.stem
  value j g := val (d.atRow j g)
  tokens j := {e | e.1 ∈ Row.slot (S j).γ (S j).δ ∧ e.2 ∈ (S j).U}
  allowed j g := Label.allowed (extension M (d.atRow j g)) (S j).γ (S j).δ
  small j g := {X | SmallDomain (extension M (d.atRow j g)) (S j).γ X}
  native := d.Native

theorem recover_eq (d : Layer M S i H P R) (gen : Generic M P R G) :
    d.recover (d.visible G) = G := by
  ext x
  rw [recover,mem_sep]
  constructor
  · rintro ⟨_,a,h,rfl⟩; exact h
  · intro h
    exact ⟨gen.cond _ h,⟨x,gen.cond _ h⟩,h,rfl⟩

theorem atRow_eq (d : Layer M S i H P R) (gen : Generic M P R G) (j : Ord) :
    d.atRow j (d.visible G) = G ∩ (S j).P := by rw [atRow,d.recover_eq gen]

theorem projected (d : Layer M S i H P R) (gen : Generic M P R G) (hj : j < i) :
    Generic M (S j).P (S j).R (G ∩ (S j).P) :=
  (d.ident.projection d.toPrior hj).restrict_generic d.base gen

theorem continue_from (d : Layer M S i H P R) (hj : j < i)
    (gen : Generic M (S j).P (S j).R F) (hp : p ∈ F) :
    ∃ G, Generic M P R G ∧ p ∈ G ∧ G ∩ (S j).P = F := by
  have h := gen.cond _ hp
  exact (d.ident.projection d.toPrior hj).through d.base (d.ctx _ hj).base d.count gen
    (d.ident.sub d.toPrior hj h) hp (fun _ hq => (d.ident.restrict d.toPrior hj h hq).mpr)

theorem Represents.entry (r : d.Represents k p v) (hj : j < k) :
    (a,x,y) ∈ v j ↔ Row.triple a.code x y ∈ line j.toZFSet p := by
  rw [← r.2 _ hj]; rfl

theorem Represents.typed (r : d.Represents k p v) (hi : k ≤ i) (hj : j < k)
    (h : (a,x,y) ∈ v j) : d.frame.proj j a = a ∧ (x,y) ∈ d.frame.tokens j := by
  obtain ⟨u,z⟩ := Row.Typed.types (r.1.rows _ hj) ((r.entry hj).mp h)
  exact ⟨(a.earlier (hj.trans_le hi)).mpr u,z⟩

theorem Represents.eval_eq (r : d.Represents k p v) (hi : k ≤ i) (hj : j < k)
    (gen : Generic M P R G) :
    eval (v j) (d.visible G) (d.frame.value j (d.visible G)) =
      Row.active (line j.toZFSet p) (G ∩ (S j).P) := by
  change eval (v j) (d.visible G) (val (d.atRow j (d.visible G))) = _
  rw [d.atRow_eq gen]
  ext ⟨x,y⟩
  constructor
  · rintro ⟨a,ha,u,h,e⟩
    have t := (r.entry hj).mp h
    have m := Row.Typed.types (r.1.rows _ hj) t
    exact ⟨a.code,mem_inter.mpr ⟨ha,m.1⟩,u,t,e⟩
  · rintro ⟨a,ha,u,h,e⟩
    obtain ⟨hg,hp⟩ := mem_inter.mp ha
    let b : d.Point := ⟨a,d.ident.sub d.toPrior (hj.trans_le hi) hp⟩
    exact ⟨b,hg,u,(r.entry hj).mpr h,e⟩

theorem Represents.ok (r : d.Represents k p v) (hi : k ≤ i) (hj : j < k)
    (gen : Generic M P R G) :
    d.frame.ok j (d.visible G) (eval (v j) (d.visible G) (d.frame.value j (d.visible G))) ↔
      Label.Valid M (S j).γ (S j).δ (line j.toZFSet p) (G ∩ (S j).P) := by
  rw [r.eval_eq hi hj gen]
  unfold Frame.ok
  simp only [frame,atRow_eq d gen,Set.mem_ofPred_eq]
  rfl

end
end CanonicalContinuum.Flat.Block.Layer
