import Continuum.Align
namespace CanonicalContinuum.Coding
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Matrix
noncomputable section
variable {M I R K C D B E F G J H U V X A L x y z t u i j a b c : Z}

variable {κ : UniversalDet.Ord} {p q r s T : Z}
local notation "λ₀" => κ.toZFSet
local notation "P₀" => poset M I R λ₀ I
local notation "S₀" => inclusion P₀

def intermediateModel (M I R K J G : Z) :=
  extension M (project (poset M I R K J) (inclusion (poset M I R K J)) G (cut M I K J))

/-- No primeness, properness, minimal generator or closure under infinite meets. -/
structure FilterOn (M I R : Z) (f : Z → Prop) : Prop where
  top : f I
  up : ∀ {J H}, Region M I R J → Region M I R H → J ⊆ H → f J → f H
  meet : ∀ {J H}, Region M I R J → Region M I R H → f J → f H → f (J ∩ H)

namespace Arena
variable (d : Arena M I R κ)
include d

theorem greatest : IsTop P₀ S₀ (space M (prod I λ₀)) := by
  have f := d.frame
  have h : Omega.Closed λ₀ λ₀ := by
    refine ⟨fun _ i => i,?_,fun _ i _ _ => i⟩
    intro x hx
    obtain ⟨y,hy,a⟩ := ((Limit.noLast_iff κ).mpr (d.big.limit d.base.model)).2 _ hx
    exact ⟨y,hy,a,hy⟩
  have a : space M (prod I λ₀) ∈ P₀ :=
    whole_iff.mpr ⟨_,d.levels,h,f,f.cells,fun _ i => i,f.matrices,fun _ i => i,
      fun x hx => ⟨x,hx,fun _ _ => Iff.rfl⟩,fun _ i n => (n i).elim⟩
  exact ⟨a,fun _ hp => below_iff.mpr ⟨hp,a,pos_space hp⟩⟩

theorem null_model (g : Generic M P₀ S₀ G) :
    intermediateModel M I R λ₀ ∅ G = M := by
  have m := d.base.model
  have j : Region M I R ∅ := ⟨m.empty,fun _ i => (notMem_empty _ i).elim,
    fun i _ => (notMem_empty _ i).elim⟩
  have e := d.restricts j
  have eq : project (poset M I R λ₀ ∅) (inclusion (poset M I R λ₀ ∅)) G (cut M I λ₀ ∅)
      = {space M (prod I λ₀)} := by
    ext q
    constructor
    · intro h
      obtain ⟨hq,p,hp,k⟩ := mem_sep.mp h
      obtain ⟨_,_,_,b⟩ := whole_iff.mp (g.cond _ hp)
      have w := (below_iff.mp k).2.2
      rw [trivial_cut b (fun ⟨_,i⟩ => notMem_empty _ i)] at w
      exact mem_singleton.mpr (ZFSet.ext fun _ => ⟨fun i => pos_space hq i,fun i => w i⟩)
    intro h
    obtain ⟨p,hp⟩ := g.nonempty
    obtain ⟨_,_,_,b⟩ := whole_iff.mp (g.cond _ hp)
    rw [mem_singleton.mp h,← trivial_cut b (J := ∅) (fun ⟨_,i⟩ => notMem_empty _ i)]
    exact e.image g hp
  have sub := (e.intermediate g d.zfc.2).2.1
  have rev := (e.intermediate g d.zfc.2).2.2.2 _ m (fun _ i => i) (eq.symm ▸ m.sing d.frame.matrices)
  exact ZFSet.ext fun _ => ⟨fun i => rev i,fun i => sub i⟩

theorem filter_at (a : p ∈ P₀) (v : Down X S₀ T) :
    FilterOn M I R (fun J => ConsistentAt P₀ S₀ X T p (cut M I λ₀ J)) := by
  constructor
  · apply increase _ (full (d.forcing d.toBoard.all.1) p)
    intro r s l k eq
    exact (cut_full (pos_space (below_iff.mp l).1)).symm.trans
      (eq.trans (cut_full (pos_space (below_iff.mp k).1)))
  · intro J H _ _ sub b
    refine increase ?_ b
    intro r s l k eq
    exact (cut_cut (pos_space (below_iff.mp l).1) sub).symm.trans
      ((congrArg (cut M I λ₀ J) eq).trans (cut_cut (pos_space (below_iff.mp k).1) sub))
  intro J H j h
  exact CanonicalContinuum.meet (d.restricts j) (d.restricts h) (d.assemble j h a) v

theorem filter_generic (g : Generic M P₀ S₀ G) (a : X ∈ M) (h : x ⊆ X)
    (w : x ∈ extension M G) :
    FilterOn M I R (fun J => x ∈ intermediateModel M I R λ₀ J G) := by
  have b := d.forcing d.toBoard.all.1
  obtain ⟨T,k,v,rfl⟩ := (nice_iff b g a h).mp w
  have t := (mem_inter.mp k).2
  constructor
  · obtain ⟨p,hp⟩ := g.nonempty
    exact ((d.restricts d.toBoard.all).membership g a t v).mpr
      ⟨p,hp,(d.filter_at (g.cond _ hp) v).top⟩
  · intro J H j l sub y
    obtain ⟨p,hp,c⟩ := ((d.restricts j).membership g a t v).mp y
    exact ((d.restricts l).membership g a t v).mpr
      ⟨p,hp,(d.filter_at (g.cond _ hp) v).up j l sub c⟩
  intro J H j l
  exact meet_extension (d.restricts j) (d.restricts l) (d.restricts (j.inter l d.base.model)) g
    (fun _ i => d.assemble j l i) a t v

end Arena

end
end CanonicalContinuum.Coding
