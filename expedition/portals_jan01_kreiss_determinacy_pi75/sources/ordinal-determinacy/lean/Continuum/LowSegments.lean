import Continuum.LowRepresentatives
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
variable {o : Omega.Big M ε} {r₀ : PowerBound M ε}
local notation "C₀" => ε.toZFSet

def Bounded (M Y q : Z) := ∀ t ∈ q, LowAt M Y t

def Advance (M X Y P E F : Z) :=
  X ∈ Y ∧ ∀ i ∈ E, ∀ p ∈ P, pair i p ∈ F →
    ∃ j ∈ Y, ∃ q ∈ P, pair j q ∈ F ∧ Bounded M Y q ∧ Matches M X p q

theorem advance_code (x y p e f : ι) : Expressible (fun M v =>
    Advance M (v x) (v y) (v p) (v e) (v f)) := by firstOrder

theorem downward (u : X ⊆ I) (o : I.IsOrdinal) (k : X.IsOrdinal) (r : Y.IsOrdinal)
    (a : Advance M I Y P E F) : Advance M X Y P E F := by
  refine ⟨?_,?_⟩
  · rcases (k.subset_iff_eq_or_mem o).mp u with h|h
    · exact h.symm ▸ a.1
    exact r.mem_trans h a.1
  intro i h p v t
  obtain ⟨j,b,q,g,d,l,s⟩ := a.2 i h p v t
  exact ⟨j,b,q,g,d,l,fun x y z => by
    obtain ⟨b,t,r⟩ := z
    exact s x y ⟨b,u t,r⟩⟩

include w

theorem bounds (m : ModelsZFC M) (o : Omega.Big M ε) (f : F ∈ M)
    (d : IsFunc E₀ P₀ F) (k : β < ε) :
    ∃ α < ε, ∀ i ∈ β.toZFSet, ∀ p ∈ P₀, pair i p ∈ F → Bounded M α.toZFSet p := by
  let J := takeBelow β.toZFSet F
  have t : J ∈ M := take_mem m.1 (o.low m.1 k) f
  have v : IsFunc β.toZFSet P₀ J := take_function d (Limit.Packing.sub k.le)
  let X := joint P₀ β.toZFSet J
  have a := (base w).order.conditions
  have x : X ∈ M := joint_in m.1 a (o.low m.1 k) t
  have l : SmallDomain M ε (X : Set Z) := by
    apply small_union m.1 w.height (short_choice m.1 w.height
      (fun _ i => Coding.history m (o.low m.1 i))) o.reg
      (packs m.1 o.card o.uncountable.le) k a t v
    · intro i p s
      obtain ⟨γ',b,h⟩ := (member.mp (pair_mem_prod.mp (v.1 s)).2).2.2.2
      exact ⟨γ',b.trans w.below,h⟩
    intro r h
    obtain ⟨p,_,i,_,g,b⟩ := joint_mem.mp h
    exact ⟨i,p,g,b⟩
  let A := filterPairs (prod X E₀) (RowOf M)
  have e : Expressible (fun M (v : Option (Option (Option (Fin 0))) → Z) =>
      RowOf M (v (some none)) (v none)) := by firstOrder
  have u : A ∈ M := Long.filter_in m.1 (m.1.product x w.height) e
    (i := Fin.elim0) (fun i => i.elim0) (fun _ _ _ => Iff.rfl)
  obtain ⟨α,g,b⟩ := image_bound m.1 o x l u
    (fun _ _ _ h i => row_unique (pair_filterPairs.mp h).2 (pair_filterPairs.mp i).2)
  refine ⟨α,g,?_⟩
  intro i h p q s t r
  have z : t ∈ X := joint_mem.mpr ⟨p,q,i,h,take_pair.mpr ⟨s,h⟩,r⟩
  obtain ⟨a,y,_,j,_,b',_,rfl⟩ := decode ((member.mp q).2.1 r)
  have o := row_of m.1 (member.mp q).1 r
  exact ⟨a,b _ z _ y (pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨z,y⟩,o⟩),o⟩

end
end CanonicalContinuum.Low
