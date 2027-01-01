import Continuum.LowBounds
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

/-- The coordinates occurring below a row bound. -/
def RowOf (M t b : Z) :=
  ∃ i ∈ M, ∃ a ∈ M, ∃ u ∈ M, u = pair b i ∧ t = pair u a

def LowAt (M X t : Z) := ∃ b ∈ X, RowOf M t b

def Restricted (M X p y : Z) :=
  (∀ t ∈ y, t ∈ p ∧ LowAt M X t) ∧ ∀ t ∈ p, LowAt M X t → t ∈ y

def Realizes (M X P F y j : Z) := ∃ q ∈ P, pair j q ∈ F ∧ Restricted M X q y

def Minimum (M X P E F y j : Z) :=
  Realizes M X P F y j ∧ ∀ i ∈ E, Realizes M X P F y i → Limit.Packing.Le j i

theorem minimum_code (x p e f y j : ι) :
    Expressible (fun M v => Minimum M (v x) (v p) (v e) (v f) (v y) (v j)) := by firstOrder

theorem row_unique (a : RowOf M t b) (s : RowOf M t c) : b = c := by
  obtain ⟨_,_,_,_,_,_,rfl,rfl⟩ := a
  obtain ⟨_,_,_,_,_,_,rfl,k⟩ := s
  exact (pair_inj.mp (pair_inj.mp k).1).1

theorem row_of (m : ModelsZF M) (v : p ∈ M) (a : pair (pair b i) x ∈ p) :
    RowOf M (pair (pair b i) x) b := by
  have o := m.trans _ v a
  have u := fst_in m.trans o
  exact ⟨i,snd_in m.trans u,x,snd_in m.trans o,_,u,rfl,rfl⟩

def zone (X I : Z) := prod (prod X I) X

theorem zone_short (m : ModelsZF M) (o : Omega.Big M ε) (r : PowerBound M ε)
    (l : γ < ε) (k : β < ε) : Short M ε (space M (zone β.toZFSet Γ)) := by
  have a := o.low m k
  have b := o.low m l
  have s := small_ordinal m o.card.1 k
  have t := short_product m o r a b s (small_ordinal m o.card.1 l)
  have h := m.product a b
  exact (short_product m o r h a t s).power m o.card.1 r (m.product h a)

include w
theorem below_graph (h : p ∈ P₀) (k : β < ε) :
    ∃ y ∈ space M (zone β.toZFSet Γ), Restricted M β.toZFSet p y := by
  obtain ⟨v,l,_⟩ := member.mp h
  have b := low w.model w.height k
  let y := p.sep (LowAt M β.toZFSet)
  have d : y ∈ M := by
    have e : Expressible (fun M (v : Option (Fin 1) → Z) =>
        LowAt M (v (some 0)) (v none)) := by firstOrder
    exact e.sep w.model v (fun _ => β.toZFSet) (fun _ => b)
  refine ⟨y,in_space.mpr ⟨?_,d⟩,fun _ j => mem_sep.mp j,fun _ i j => mem_sep.mpr ⟨i,j⟩⟩
  intro t i
  obtain ⟨j,b,u,r⟩ := mem_sep.mp i
  obtain ⟨a,_,_,k,g,z,s,rfl⟩ := decode (l j)
  obtain rfl := row_unique r (row_of w.model v j)
  exact pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨u,g⟩,(isOrdinal_toZFSet β).isTransitive _ u s⟩

end
end CanonicalContinuum.Low
