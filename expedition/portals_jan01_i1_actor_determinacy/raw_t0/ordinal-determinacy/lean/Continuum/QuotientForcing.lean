import Continuum.QuotientOrder
namespace CanonicalContinuum.Intermediate
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

variable {π : Z → Z}
local notation "N₁" => extension M H
local notation "V₁" => extension M G
local notation "P₁" => readBits P H (graphOn P π)
local notation "R₁" => restricted R P₁

namespace QuotientData
variable (d : QuotientData M P R G Q S H π)
include d

theorem generic : Generic N₁ P₁ R₁ G := by
  refine ⟨d.full.nonempty,fun _ => d.cond,?_,?_,fun _ => d.dense⟩
  · intro p i' q j' h
    exact d.full.upward _ i' _ (live.mp j').1 (mem_inter.mp h).1
  intro p i' q j'
  obtain ⟨r,k',l,t'⟩ := d.full.directed _ i' _ j'
  exact ⟨r,k',mem_inter.mpr ⟨l,pair_mem_prod.mpr ⟨d.cond k',d.cond i'⟩⟩,
    mem_inter.mpr ⟨t',pair_mem_prod.mpr ⟨d.cond k',d.cond j'⟩⟩⟩

theorem equation : V₁ = extension N₁ G := by
  have m := d.source.zf d.full
  have u := evaluations_subset (eval_extension M H) m (d.source.ground d.full) d.inside
  have a' := d.base
  have v := a'.ground d.generic
  have s' : M ⊆ extension N₁ G := fun _ i' => v (d.target.ground d.part i')
  exact ZFSet.ext fun _ =>
    ⟨fun i' => evaluations_subset (eval_extension M G) (a'.zf d.generic) s' (a'.generic_mem d.generic) i',
      fun j' => evaluations_subset (eval_extension N₁ G) m u (d.source.generic_mem d.full) j'⟩

theorem ground (m : ModelsZFC M) : Ground N₁ V₁ :=
  ⟨d.target.zfc d.part m.2,_,_,G,d.base,d.generic,d.equation⟩
end QuotientData

theorem project_factor (e : Exact M P R Q S π) (g : Generic M P R G) (m : ModelsZFC M) :
    Ground M (extension M (project Q S G π)) ∧
    Ground (extension M (project Q S G π)) V₁ :=
  ⟨⟨m,Q,S,_,e.target,e.generic g,rfl⟩,(exact_data e g).ground m⟩
end
end CanonicalContinuum.Intermediate
