import Continuum.LowPreservation
namespace CanonicalContinuum.Low
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Referee
variable {v q l m₁ b₁ p₁ : Z}

open UniversalDet.Columns UniversalDet.Search.Code.Collapse CanonicalContinuum.Matrix
variable {g ε₀ a b c p : Z} {ε τ : UniversalDet.Ord}
local notation "E₀" => ε.toZFSet
local notation "P₀" => conditions M Γ E₀
local notation "R₀" => reverse P₀
variable (w : Ready M γ ε)

open CanonicalContinuum.Coding (Short PowerBound small_ordinal)
open UniversalDet.Search.Code.Small
local notation "HH" => Star.hereditary V₁ Γ
structure Stage (M : Z) (ε : UniversalDet.Ord) (T : Z) : Prop where
  mem : T ∈ M
  trans : T.IsTransitive
  size : Short M ε T

namespace Stage

theorem initial (m : ModelsZF M) (k : E₀ ∈ M) (l : α < ε) : Stage M ε A₀ :=
  ⟨low m k l,(isOrdinal_toZFSet _).isTransitive,small_ordinal m k l⟩

variable (st : Stage M ε T)
include st

theorem grow (m : ModelsZF M) : T ⊆ space M T :=
  fun _ h => in_space.mpr ⟨st.trans _ h,m.trans _ st.mem h⟩

theorem power (m : ModelsZF M) (k : E₀ ∈ M) (r : PowerBound M ε) :
    Stage M ε (space M T) :=
  ⟨m.power _ st.mem,fun _ h _ v => st.grow m ((in_space.mp h).1 v),st.size.power m k r st.mem⟩

theorem pair_in (m : ModelsZF M) (a : x ∈ T) (b : y ∈ T) :
    pair x y ∈ space M (space M T) := by
  have k := m.trans _ st.mem a
  have l := m.trans _ st.mem b
  refine in_space.mpr ⟨?_,m.ordered k l⟩
  intro z h
  rcases mem_pair.mp h with rfl|rfl
  · exact in_space.mpr ⟨fun _ i => (mem_singleton.mp i).symm ▸ a,m.sing k⟩
  exact in_space.mpr ⟨fun _ i => (mem_pair.mp i).elim (fun e => e.symm ▸ a)
    (fun e => e.symm ▸ b),m.pair _ k _ l⟩

theorem rect (m : ModelsZF M) (a : X ⊆ T) (b : Y ⊆ T) :
    prod X Y ⊆ space M (space M T) := by
  intro z h
  obtain ⟨_,i,_,j,rfl⟩ := mem_prod.mp h
  exact st.pair_in m (a i) (b j)

theorem functions (m : ModelsZF M) (a : X ⊆ T) (b : Y ⊆ T) (f : F ∈ M) (p : IsFunc X Y F) :
    F ∈ space M (space M (space M T)) :=
  in_space.mpr ⟨fun _ h => st.rect m a b (p.1 h),f⟩

include w in
theorem list (gen : Forcing.Generic M P₀ R₀ G) : Lists V₁ Γ T := by
  obtain ⟨α,h,F,f,v,c⟩ := st.size
  have b := base w
  have s := b.ground gen
  exact (covers w gen h).chain ⟨F,s f,isFunc_unique v,c⟩ (b.zf gen) (s w.row)
    (s (low w.model w.height h)) (s st.mem)

include w in
theorem contains (gen : Forcing.Generic M P₀ R₀ G) (a : x ∈ V₁) (b : x ⊆ T) :
    x ∈ HH :=
  Star.Iterate.add_point ((base w).zf gen) ((base w).ground gen w.row) w.infinite.le
    ((base w).ground gen st.mem) st.trans (st.list w gen) a b

end Stage

end
end CanonicalContinuum.Low
