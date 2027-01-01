import Continuum.BinaryPower
namespace CanonicalContinuum.Arithmetic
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
local notation "𝟚" => natZ 2

variable {ρ : UniversalDet.Ord}
local notation "Θ" => δ.toZFSet
open CanonicalContinuum.Diagram.Blocks

structure ShortLists (M N : Z) (γ : UniversalDet.Ord) : Prop where
  src : ModelsZF M
  tgt : ModelsZF N
  sub : M ⊆ N
  old : ∀ α < γ, ClosedAt M N α.toZFSet

namespace ShortLists
variable (s₀ : ShortLists M N γ)
include s₀

theorem func (h : α < γ) (x : X ∈ M) (k : F ∈ N) (v : IsFunc A₀ X F) : F ∈ M := by
  refine s₀.old α h _ k ⟨?_,v.2⟩
  intro t r
  obtain ⟨a,b,u,i,rfl⟩ := mem_prod.mp (v.1 r)
  exact pair_mem_prod.mpr ⟨b,s₀.src.trans _ x i⟩

theorem small (k : Γ ∈ M) (l : X ∈ N) (s : X ⊆ M)
    (r : SmallDomain N γ (X : Set Z)) : X ∈ M := by
  by_cases n : X.Nonempty
  · obtain ⟨α,h,F,z,u,c⟩ := r
    have a := s₀.src.trans _ k (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)
    obtain ⟨Y,y,d⟩ := Columns.total s₀.tgt (s₀.sub a) l n z u c
    apply recover_range s₀.src a _ d
    refine s₀.old α h _ y ⟨?_,d.1.2⟩
    intro t g
    obtain ⟨i,j,x,c,rfl⟩ := mem_prod.mp (d.1.1 g)
    exact pair_mem_prod.mpr ⟨j,s c⟩
  have e : X = ∅ := by
    ext x
    exact ⟨fun h => (n ⟨_,h⟩).elim,by simp⟩
  exact e.symm ▸ s₀.src.empty

theorem power (k : Γ ∈ M) (l : α < γ) : Matrix.space N A₀ = Matrix.space M A₀ := by
  have b := s₀.src.trans _ k (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
  ext X
  rw [in_space,in_space]
  refine ⟨fun h => ⟨h.1,s₀.small k h.2 (fun _ i => s₀.src.trans _ b (h.1 i)) ?_⟩,
    fun h => ⟨h.1,s₀.sub h.2⟩⟩
  exact ⟨α,l,(Lists.idle s₀.tgt (s₀.sub b)).adjust (fun _ i => i) h.1⟩

theorem regular (e : α ≤ γ) (k : A₀ ∈ M) : RegularBound M α ↔ RegularBound N α :=
  ⟨fun t β h _ y f => t β h _ (s₀.func (h.trans_le e) k y f) f,
    fun t β h _ y f => t β h _ (s₀.sub y) f⟩

theorem cardinal (e : α ≤ γ) (c : CardinalIn M α) : CardinalIn N α := by
  refine ⟨s₀.sub c.1,?_⟩
  rintro β h ⟨F,y,f,b⟩
  exact c.2 β h ⟨F,s₀.func (h.trans_le e) c.1 y f,f,b⟩

theorem next (i : A₀ ∈ M) (j : Next M α β) (e : β ≤ γ) : Next N α β := by
  have b := s₀.cardinal e (j.initial s₀.src i)
  exact ⟨s₀.sub j.mem,fun t => t.contra s₀.tgt b (j.above s₀.src i),
    fun δ l => Gap.enlarge (j.small δ l) s₀.sub⟩

theorem compose (s₁ : ShortLists N V δ) (h : γ ≤ δ) : ShortLists M V γ := by
  refine ⟨s₀.src,s₁.tgt,fun _ k => s₁.sub (s₀.sub k),?_⟩
  intro α l f y v
  apply s₀.old _ l _ _ v
  refine s₁.old α (l.trans_le h) _ y ⟨?_,v.2⟩
  intro t r
  obtain ⟨a,b,u,i,rfl⟩ := mem_prod.mp (v.1 r)
  exact pair_mem_prod.mpr ⟨b,s₀.sub i⟩

end ShortLists

end
end CanonicalContinuum.Arithmetic
