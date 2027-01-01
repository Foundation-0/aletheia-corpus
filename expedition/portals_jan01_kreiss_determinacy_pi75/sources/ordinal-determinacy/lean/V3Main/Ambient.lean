import V3Main.Arrows
import V3Reflection.World
import Continuum.BranchCountable

namespace V3Main
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Limit.Packing UniversalDet.MitchellChoice UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Collapse CanonicalContinuum.Definition
variable {D W G M P R B C X A I J F S H K p q r x y z i j t k a b : Z}
variable {α β γ δ κ ε η : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Ω₀" => Ordinal.omega0

open CanonicalContinuum.Arithmetic CanonicalContinuum.Matrix CanonicalContinuum.Labels
open V3Reflection UniversalDet.OrdinalDefinition
variable {T Y c : Z}

theorem ambient (m : ModelsZFC M) (i : x ∈ M) (zsub : rows M z ⊆ rows M x)
    (n : Next (Fixed M x) Ω₀ α)
    (e : EqualSize (Fixed M x) α.toZFSet (space (Fixed M x) omegaZ))
    (n' : Next M Ω₀ β) : Lists M β.toZFSet (rows M z) := by
  have a := fixedZF m.1 i
  have s : Fixed M x ⊆ M := sep_subset
  have l : α ≤ β := by
    by_contra! b
    obtain ⟨F,f,u,h⟩ := n.small _ b
    exact n'.large ⟨F,s f,u,h⟩
  obtain ⟨F,f,⟨g,h⟩,_⟩ := e
  have point : Lists (Fixed M x) α.toZFSet (space (Fixed M x) omegaZ) :=
    ⟨F,f,isFunc_unique g,h⟩
  have sq : Lists (Fixed M x) omegaZ (prod omegaZ omegaZ) :=
    (packing a (Branches.omega_card a) le_rfl).2
  have w := a.omega_mem
  have base := a.product w w
  have p := point.chain (Star.list_power a w base sq) a n.mem (a.power _ w) (a.power _ base)
  obtain ⟨D,d,v,o⟩ := p
  have up : Lists M α.toZFSet (space (Fixed M x) (prod omegaZ omegaZ)) := ⟨D,s d,v,o⟩
  refine up.adjust (sub l) ?_
  intro y hy
  obtain ⟨r,t⟩ := word.mp (zsub hy)
  exact in_space.mpr ⟨t.1,r⟩

end
end V3Main
