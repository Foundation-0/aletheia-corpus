import Continuum.Supports
namespace CanonicalContinuum.Coding
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Matrix
noncomputable section
variable {M I R K C D B E F G J H U V X A L x y z t u i j a b c : Z}

variable {κ : UniversalDet.Ord} {p q r s T : Z}
local notation "λ₀" => κ.toZFSet
local notation "P₀" => poset M I R λ₀ I
local notation "S₀" => inclusion P₀

local notation "A₀" => prod I λ₀
local notation "L₀" => order I R λ₀
local notation "F₀" => space M A₀

def FilterCode (M I R H : Z) :=
  H ⊆ lattice M I R ∧ FilterOn M I R (fun J => J ∈ H)

def Settled (M I R K X T p : Z) :=
  ∀ J, Region M I R J → J ∉ support M I R K X T p →
    ∀ r, relates (inclusion (poset M I R K I)) r p →
      ¬ ConsistentAt (poset M I R K I) (inclusion (poset M I R K I)) X T r (cut M I K J)

namespace Arena
variable (d : Arena M I R κ)
include d

theorem filter_code (a : p ∈ P₀) (v : Down X S₀ T) :
    FilterCode M I R (support M I R λ₀ X T p) := by
  have f := d.filter_at a v
  refine ⟨sep_subset,(d.support_iff a).mpr ⟨d.toBoard.all,f.top⟩,?_,?_⟩
  · intro J H j h s k
    exact (d.support_iff a).mpr ⟨h,f.up j h s ((d.support_iff a).mp k).2⟩
  intro J H j h l k
  exact (d.support_iff a).mpr ⟨j.inter h d.base.model,
    f.meet j h ((d.support_iff a).mp l).2 ((d.support_iff a).mp k).2⟩

theorem settle (g : Generic M P₀ S₀ G) (a : X ∈ M) (h : T ∈ M)
    (s : Short M κ (lattice M I R)) : ∃ p ∈ G, Settled M I R λ₀ X T p := by
  have m := d.forcing d.toBoard.all.1
  have l : Down (lattice M I R) S₀ (approvals M I R λ₀ X T) := by
    intro J p q j k i
    exact d.approved.mpr ⟨j,m.left k,(d.approved.mp i).2.2.mono m k⟩
  obtain ⟨p,hp,w⟩ := d.simultaneous g d.lattice_mem s (d.approvals_mem a h) l
  refine ⟨p,hp,?_⟩
  intro J j n r k c
  have u := d.lattice_iff.mpr j
  have t : pair J p ∉ approvals M I R λ₀ X T := fun z => n (mem_sep.mpr ⟨u,z⟩)
  exact (w _ u).resolve_left t _ k (d.approved.mpr ⟨u,m.left k,c⟩)

theorem stable (c : Settled M I R λ₀ X T p) (l : relates S₀ r p) :
    support M I R λ₀ X T r = support M I R λ₀ X T p := by
  have b := d.forcing d.toBoard.all.1
  ext J
  constructor
  · intro v
    obtain ⟨j,t⟩ := (d.support_iff (b.left l)).mp v
    exact Classical.byContradiction fun n => c J j n r l t
  intro v
  obtain ⟨j,t⟩ := (d.support_iff (b.right l)).mp v
  exact (d.support_iff (b.left l)).mpr ⟨j,t.mono b l⟩

theorem profile (a : X ∈ M) (h : T ∈ M) (v : Down X S₀ T)
    (c : Settled M I R λ₀ X T p) (j : Region M I R J)
    (g : Generic M P₀ S₀ G) (hp : p ∈ G) :
    readBits X G T ∈ intermediateModel M I R λ₀ J G ↔ J ∈ support M I R λ₀ X T p := by
  have e := d.restricts j
  exact ⟨fun w => Classical.byContradiction fun n => e.avoids g hp a h v (c _ j n) w,
    fun w => (e.membership g a h v).mpr ⟨_,hp,((d.support_iff (g.cond _ hp)).mp w).2⟩⟩

theorem fixed_name (a : X ∈ M) (h : T ∈ M) (v : Down X S₀ T) (w : p ∈ P₀)
    (u : J ∈ support M I R λ₀ X T p) :
    ∃ U ∈ M, ∀ G, Generic M P₀ S₀ G → p ∈ G →
      readBits X G T = readBits X
        (project (poset M I R λ₀ J) (inclusion (poset M I R λ₀ J)) G (cut M I λ₀ J)) U := by
  obtain ⟨j,k⟩ := (d.support_iff w).mp u
  have e := d.restricts j
  exact ⟨_,e.shadow_mem w a h,fun _ g hp => e.shadow_read g hp v a h k⟩

theorem classify_support (s : Short M κ (lattice M I R)) (g : Generic M P₀ S₀ G)
    (a : X ∈ M) (sub : x ⊆ X) (w : x ∈ extension M G) :
    ∃ H ∈ M, FilterCode M I R H ∧
      ∀ J, Region M I R J → (x ∈ intermediateModel M I R λ₀ J G ↔ J ∈ H) := by
  obtain ⟨T,k,v,rfl⟩ := (nice_iff (d.forcing d.toBoard.all.1) g a sub).mp w
  have h := (mem_inter.mp k).2
  obtain ⟨p,hp,c⟩ := d.settle g a h s
  have y := g.cond _ hp
  exact ⟨_,d.support_mem a h y,d.filter_code y v,fun _ j => d.profile a h v c j g hp⟩

end Arena

end
end CanonicalContinuum.Coding
