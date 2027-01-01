import Continuum.ShortLists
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

theorem ShortLists.same_small (v : ShortLists M N γ) (k : Γ ∈ M) (x : X ∈ M) :
    SmallDomain N γ (X : Set Z) ↔ SmallDomain M γ (X : Set Z) := by
  constructor
  · rintro ⟨α,d,F,f,u,c⟩
    have a := v.src.trans _ k (Ordinal.toZFSet_mem_toZFSet_iff.mpr d)
    refine ⟨α,d,?_⟩
    by_cases n : X.Nonempty
    · obtain ⟨Y,y,t⟩ := Columns.total v.tgt (v.sub a) (v.sub x) n f u c
      exact ⟨Y,v.func d x y t.1,isFunc_unique t.1,t.2⟩
    exact (Lists.idle v.src a).adjust (fun _ i => i) (fun _ i => (n ⟨_,i⟩).elim)
  rintro ⟨α,d,F,f,u,c⟩
  exact ⟨α,d,F,v.sub f,u,c⟩

theorem ShortLists.binary (v : ShortLists M N γ) (i : Γ ∈ M) (j : E₀ ∈ M) :
    Binary.conditions N Γ E₀ = Binary.conditions M Γ E₀ := by
  have m := v.src
  have a := m.product (m.product i j) (natZ_mem m 2)
  ext p
  rw [Binary.member,Binary.member]
  constructor
  · rintro ⟨x,b,c,u⟩
    have h := v.small i x (fun _ r => m.trans _ a (b r)) u
    exact ⟨h,b,c,(v.same_small i h).mp u⟩
  rintro ⟨x,b,c,u⟩
  exact ⟨v.sub x,b,c,(v.same_small i x).mpr u⟩

theorem ShortLists.limit (v : ShortLists M N γ) (a : A₀ ∈ M) (b : β ≤ γ)
    (d : Rows.AtLimit M α β) : Rows.AtLimit N α β := by
  have r := v.regular ((d.upper v.src a).trans b) a
  rcases d with ⟨p,e⟩|⟨p,t⟩
  · exact .inl ⟨r.mp p,e⟩
  exact .inr ⟨mt r.mpr p,v.next a t b⟩

def SmallGraphs (M I : Z) := (histories M I I).sep fun F => ∃ i ∈ I, IsFunc i I F

theorem graphs_mem (m : ModelsZF M) (l : I ∈ M) : SmallGraphs M I ∈ M := by
  have d : Expressible (fun _ (v : Option (Fin 1) → Z) =>
      ∃ i ∈ v (some 0), IsFunc i (v (some 0)) (v none)) := by firstOrder
  exact d.sep m (histories_mem m l l) ![I] (by intro k; fin_cases k; exact l)

theorem ShortLists.graphs (v : ShortLists M N γ) (l : α ≤ γ) (a : A₀ ∈ M) :
    SmallGraphs N A₀ = SmallGraphs M A₀ := by
  ext F
  constructor
  · intro k
    obtain ⟨p,i,q,h⟩ := mem_sep.mp k
    obtain ⟨β,r,rfl⟩ := Ordinal.mem_toZFSet_iff.mp q
    have f := v.func (r.trans_le l) a (mem_inter.mp p).2 h
    exact mem_sep.mpr ⟨in_histories (Limit.Packing.sub r.le) f h,_,q,h⟩
  intro k
  obtain ⟨p,t⟩ := mem_sep.mp k
  exact mem_sep.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp p).1,v.sub (mem_inter.mp p).2⟩,t⟩

theorem short_binary (v : Ready M γ ε)
    (g : Forcing.Generic M (Binary.conditions M Γ E₀) (reverse (Binary.conditions M Γ E₀)) G) :
    ShortLists M V₁ γ :=
  ⟨v.model,(Binary.base v).zf g,fun _ a => (Binary.base v).ground g a,
    fun _ l _ k h => Binary.old v g l k h⟩

end
end CanonicalContinuum.Arithmetic
