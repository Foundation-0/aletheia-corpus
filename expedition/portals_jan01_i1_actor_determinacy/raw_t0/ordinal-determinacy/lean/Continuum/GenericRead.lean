import Continuum.AllFronts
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

variable {W Y : Z}
local notation "Q₀" => preserving M I R λ₀ C B H
local notation "U₀" => assignments M I H

local notation "Z₀" => marks M I R λ₀
local notation "Y₀" => space M λ₀
local notation "W₀" => support M I R λ₀ λ₀ T p
local notation "D₀" => milestones M I R λ₀ T W₀

namespace Arena
variable (d : Arena M I R κ)
include d

theorem remains (a : Settled M I R λ₀ X T p) (l : relates S₀ r p) :
    Settled M I R λ₀ X T r := by
  intro J j v s k
  rw [d.stable a l] at v
  exact a _ j v s ((d.forcing d.toBoard.all.1).chain k l)

theorem milestone_all (b : Stage M I R κ D E) :
    (∀ i ∈ λ₀, pair i E ∈ milestones M I R λ₀ T W) ↔ Reads M I R λ₀ T W D E :=
  forall_congr' fun _ => forall_congr' fun h => d.milestone_iff h b

end Arena

namespace Setting
variable (d : Setting M I R κ)
include d

theorem reaches (g : Generic M P₀ S₀ G) (hp : p ∈ G) (v : Down λ₀ S₀ T) (t : T ∈ M)
    (w : Settled M I R λ₀ λ₀ T p) :
    ∃ D E, E ∈ G ∧ Stage M I R κ D E ∧ relates S₀ E p ∧ Reads M I R λ₀ T W₀ D E := by
  have b := d.forcing d.toBoard.all.1
  have h := g.cond _ hp
  let Y := (P₀).sep fun E => relates S₀ E p ∧ ∀ i ∈ λ₀, pair i E ∈ D₀
  have c : Expressible (fun _ (v : Option (Fin 4) → Z) =>
      relates (v (some 0)) (v none) (v (some 1)) ∧
        ∀ i ∈ v (some 2), pair i (v none) ∈ v (some 3)) := by
    unfold relates
    firstOrder
  have m : Y ∈ M := c.sep d.base.model b.order.conditions ![S₀,p,λ₀,D₀] (by
    intro i; fin_cases i
    · exact b.order.order
    · exact b.point h
    · exact d.levels
    · exact d.milestones_mem t (d.support_mem d.levels t h))
  have dense : ∀ r ∈ G, ∃ q ∈ Y, relates S₀ q r := by
    intro r hr
    obtain ⟨q,hq,l,k⟩ := g.directed _ hp _ hr
    obtain ⟨D,E,e,a,s⟩ := d.all_fronts (g.cond _ hq) v t (d.remains w l)
    rw [d.stable w l] at s
    exact ⟨E,mem_sep.mpr ⟨e.cond,b.chain a l,(d.milestone_all e).mpr s⟩,b.chain a k⟩
  obtain ⟨E,f,a⟩ := b.meet g m dense
  obtain ⟨z,l,r⟩ := mem_sep.mp a
  obtain ⟨D,i,s⟩ := club_iff.mp z
  have e : Stage M I R κ D E := ⟨i,s⟩
  exact ⟨D,E,f,e,l,(d.milestone_all e).mp r⟩

theorem read_generic (g : Generic M P₀ S₀ G) (sub : x ⊆ λ₀) (a : x ∈ extension M G) :
    ∃ T ∈ M, Down λ₀ S₀ T ∧ x = readBits λ₀ G T ∧
      ∃ W ∈ M, FilterCode M I R W ∧
        (∀ J, Region M I R J → (x ∈ intermediateModel M I R λ₀ J G ↔ J ∈ W)) ∧
        ∃ D E, E ∈ G ∧ Stage M I R κ D E ∧ Reads M I R λ₀ T W D E ∧
          W = support M I R λ₀ λ₀ T E ∧ Settled M I R λ₀ λ₀ T E := by
  obtain ⟨T,m,v,rfl⟩ := (nice_iff (d.forcing d.toBoard.all.1) g d.levels sub).mp a
  have t := (mem_inter.mp m).2
  obtain ⟨p,hp,w⟩ := d.settle g d.levels t d.lattice_short
  have k := g.cond _ hp
  obtain ⟨D,E,f,b,l,q⟩ := d.reaches g hp v t w
  exact ⟨T,t,v,rfl,_,d.support_mem d.levels t k,d.filter_code k v,
    fun _ j => d.profile d.levels t v w j g hp,D,E,f,b,q,(d.stable w l).symm,d.remains w l⟩

end Setting

end
end CanonicalContinuum.Coding
