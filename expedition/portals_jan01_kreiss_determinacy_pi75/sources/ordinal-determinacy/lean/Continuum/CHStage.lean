import Continuum.ContinuumSize
namespace CanonicalContinuum.Collapse
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Collapse UniversalDet.Limit.Packing
open CanonicalContinuum.Definition CanonicalContinuum.Matrix
noncomputable section
variable {B M V P R G D I X Y H L F W A S T K p q r x y z i j a b : Z}
variable {ι δ α κ : UniversalDet.Ord}
local notation "L₁" => ι.toZFSet
local notation "D₁" => δ.toZFSet

local notation "P₀" => conditions B L₁ D₁
local notation "R₀" => reverse P₀

open CanonicalContinuum.Coding
variable {β : UniversalDet.Ord}
local notation "A₁" => extension B G
local notation "C₁" => extension A₁ H
local notation "I₁" => Tag.vertices B β
local notation "R₁" => Tag.relation B β
local notation "P₁" => poset A₁ I₁ R₁ κ.toZFSet I₁
local notation "S₁" => inclusion P₁


structure StageOne (B : Z) (ι δ : UniversalDet.Ord) (G : Z) : Prop where
  ground : ModelsZFC B
  count : (B : Set Z).Countable
  source : Next B Ordinal.omega0 ι
  target : Size B (reals B) δ
  generic : Generic B (conditions B ι.toZFSet δ.toZFSet)
    (reverse (conditions B ι.toZFSet δ.toZFSet)) G

theorem context (m : ModelsZFC B) (b : Next B Ordinal.omega0 ι) (d : Size B (reals B) δ) :
    Context B ι δ :=
  ⟨m,first_big m b,d.mem,Ordinal.omega0_pos.trans (size_pos m.1 d)⟩

theorem choose_first (m : ModelsZFC B) (n : (B : Set Z).Countable) :
    ∃ ι δ G, StageOne B ι δ G := by
  obtain ⟨ι,a⟩ := next_exists m.1 m.1.omega_mem
  obtain ⟨δ,d⟩ := size_exists m (reals_mem m.1) (reals_nonempty m.1)
  obtain ⟨G,g⟩ := (context m a d).start n
  exact ⟨ι,δ,G,m,n,a,d,g.generic⟩

namespace StageOne
variable (u : StageOne B ι δ G)
include u

theorem ready : Context B ι δ := context u.ground u.source u.target

theorem first : First B P₀ R₀ ∅ G := u.ready.first u.count u.generic

theorem ch : CH A₁ := by
  have s := u.first.shared
  obtain ⟨h,f⟩ := u.ready.union_generic u.generic
  have p : Lists A₁ L₁ D₁ := ⟨_,h,isFunc_unique f.1,f.2⟩
  exact ch_of_list s.model (old_first u.ground.1 s u.source)
    (p.chain (list_forward s u.ground.1 u.target.cover) s.model.1 (s.ground u.source.mem)
      (s.ground u.target.mem) (reals_mem s.model.1))

theorem target_bijection :
    CardinalIn B δ ∧ ∃ F ∈ B, Approx.Surjects D₁ (reals B) F ∧ One D₁ F :=
  ⟨u.target.cardinal u.ground.1 (reals_mem u.ground.1),
    u.target.bijection u.ground (reals_mem u.ground.1) (reals_nonempty u.ground.1)⟩

theorem ch_second (k : Omega.Big A₁ κ) (l : PowerBound A₁ κ)
    (h : β + Ordinal.omega0 < κ) (g : Generic A₁ P₁ S₁ H) : CH C₁ := by
  have s := u.first.shared
  have a := u.first.setting k l h
  have v := step s.model s.count (a.forcing a.toBoard.all.1).order a.greatest a.countably_closed g
  exact ch_forward v s.model.1 u.ch

theorem two_generics (k : Omega.Big A₁ κ) (l : PowerBound A₁ κ)
    (h : β + Ordinal.omega0 < κ) :
    ∃ H, Generic A₁ P₁ S₁ H ∧ CH (extension A₁ H) ∧ Transfer B (extension A₁ H) ∧
      space (extension A₁ H) β.toZFSet = space A₁ β.toZFSet ∧
      (∀ X, Tag.Reads A₁ (extension A₁ H) κ.toZFSet β.toZFSet X ↔ X ⊆ β.toZFSet ∧ X ∈ B) ∧
      (UniversalOD B → UniversalOD (extension A₁ H)) := by
  obtain ⟨H,g,w,p,r⟩ := u.first.through k l h
  exact ⟨H,g,u.ch_second k l h g,w,p,r,w.determined⟩

end StageOne

theorem collapse_CH (m : ModelsZFC B) (n : (B : Set Z).Countable) :
    ∃ ι δ G, StageOne B ι δ G ∧ CH (extension B G) ∧ Shared B (extension B G) ∧
      Next (extension B G) Ordinal.omega0 ι ∧ reals (extension B G) = reals B ∧
      ∀ β κ : UniversalDet.Ord, Omega.Big (extension B G) κ → PowerBound (extension B G) κ →
        β + Ordinal.omega0 < κ →
        ∃ H, Generic (extension B G)
          (poset (extension B G) (Tag.vertices B β) (Tag.relation B β) κ.toZFSet (Tag.vertices B β))
          (inclusion (poset (extension B G) (Tag.vertices B β) (Tag.relation B β) κ.toZFSet
            (Tag.vertices B β))) H ∧ CH (extension (extension B G) H) ∧
            Transfer B (extension (extension B G) H) := by
  obtain ⟨ι,δ,G,u⟩ := choose_first m n
  have s := u.first.shared
  refine ⟨ι,δ,G,u,u.ch,s,old_first m.1 s u.source,reals_eq m.1 s.model.1 s.ground s.plays,?_⟩
  intro β κ k l h
  obtain ⟨H,g,c,d,_⟩ := u.two_generics k l h
  exact ⟨H,g,c,d⟩

end
end CanonicalContinuum.Collapse
