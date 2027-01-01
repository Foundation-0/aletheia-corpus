import Continuum.InjectionH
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


/-- Col(γ,<ε) of 161. A cell at (b,i) has values strictly below b.
The first occupied row is γ. -/
def Cell (I J A z : Z) :=
  ∃ b ∈ J, b ∉ I ∧ ∃ i ∈ I, ∃ a ∈ b, ∃ t ∈ A, t = pair b i ∧ z = pair t a

def Graph (I J : Z) := (prod (prod J I) J).sep (Cell I J (prod J I))

theorem graph_mem (m : ModelsZF M) (i : I ∈ M) (j : J ∈ M) : Graph I J ∈ M := by
  have v := m.product j i
  have c : Expressible (fun _ (u : Option (Fin 3) → Z) =>
      Cell (u (some 0)) (u (some 1)) (u (some 2)) (u none)) := by firstOrder
  exact c.sep m (m.product v j) ![I,J,prod J I] (by
    intro k; fin_cases k; exact i; exact j; exact v)

theorem cell (o : J.IsTransitive) :
    pair (pair b i) a ∈ Graph I J ↔ b ∈ J ∧ b ∉ I ∧ i ∈ I ∧ a ∈ b := by
  constructor
  · intro h
    obtain ⟨_,x,l,p,y,c,z,d,t,_,rfl,e⟩ := mem_sep.mp h
    obtain ⟨f,rfl⟩ := pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp f
    exact ⟨l,p,c,d⟩
  rintro ⟨l,p,c,d⟩
  have u := pair_mem_prod.mpr ⟨l,c⟩
  exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨u,o _ l d⟩,b,l,p,i,c,a,d,_,u,rfl,rfl⟩

theorem decode (h : x ∈ Graph I J) :
    ∃ b ∈ J, b ∉ I ∧ ∃ i ∈ I, ∃ a ∈ b, x = pair (pair b i) a := by
  obtain ⟨_,b,l,p,i,c,a,d,_,_,rfl,rfl⟩ := mem_sep.mp h
  exact ⟨b,l,p,i,c,a,d,rfl⟩


def conditions (M I J : Z) := (Matrix.space M (Graph I J)).sep fun p =>
  UniqueValues p ∧ ∃ i ∈ I, Lists M i p

local notation "A₀₀" => conditions M Γ E₀
local notation "R₀" => reverse A₀₀

theorem member : p ∈ A₀₀ ↔ p ∈ M ∧ p ⊆ Graph Γ E₀ ∧ UniqueValues p ∧
    SmallDomain M γ (p : Set Z) := by
  rw [conditions,mem_sep,in_space]
  constructor
  · rintro ⟨⟨s,o⟩,u,i,t,l⟩
    obtain ⟨α,a,rfl⟩ := Ordinal.mem_toZFSet_iff.mp t
    exact ⟨o,s,u,α,a,l⟩
  rintro ⟨o,s,u,α,a,l⟩
  exact ⟨⟨s,o⟩,u,_,Ordinal.toZFSet_mem_toZFSet_iff.mpr a,l⟩

theorem conditions_mem (m : ModelsZF M) (i : I ∈ M) (j : J ∈ M) : conditions M I J ∈ M := by
  have b := m.power _ (graph_mem m i j)
  have e : Expressible (fun M (v : Option (Fin 1) → Z) =>
      UniqueValues (v none) ∧ ∃ a ∈ v (some 0), Lists M a (v none)) := by
    apply Expressible.conj (unique_expressible _)
    apply Expressible.bounded
    exact Rows.lists_code _ _
  exact e.sep m b ![I] (by intro k; fin_cases k; exact i)

variable (w : Ready M γ ε)
include w

theorem base : Base M A₀₀ R₀ := ⟨w.model,reverse_order w.model
  (conditions_mem w.model w.row w.height)⟩

theorem top : IsTop A₀₀ R₀ ∅ := by
  have h : (∅ : Z) ∈ A₀₀ := by
    apply member.mpr
    refine ⟨w.model.empty,empty_subset _,?_,0,Ordinal.omega0_pos.trans w.infinite,
      _,w.model.empty,?_,?_⟩
    · exact fun {_ _ _} p => (notMem_empty _ p).elim
    · exact fun {_ _ _} p => (notMem_empty _ p).elim
    exact fun _ p => (notMem_empty _ p).elim
  exact ⟨h,fun _ a => reverse_mem.mpr ⟨a,h,empty_subset _⟩⟩

theorem closed (l : τ < γ) : OrdinalClosed M A₀₀ R₀ τ := by
  intro α le f hf func h
  have lt := le.trans_lt l
  have hi := w.model.trans _ w.row (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
  have hu := desc_uv (fun _ k => (member.mp k).2.2.1) func h
  have a := (base w).order.conditions
  have z : joint A₀₀ α.toZFSet f ∈ A₀₀ := by
    apply member.mpr
    refine ⟨joint_in w.model a hi hf,?_,hu,?_⟩
    · intro t k
      obtain ⟨p,b,_,_,_,r⟩ := joint_mem.mp k
      exact (member.mp b).2.1 r
    apply small_union w.model w.row (short_choice w.model w.row w.dc) w.regular
      w.rectangles lt a hf func
    · intro i q e
      exact (member.mp (pair_mem_prod.mp (func.1 e)).2).2.2.2
    intro t k
    obtain ⟨p,_,i,_,e,r⟩ := joint_mem.mp k
    exact ⟨i,p,e,r⟩
  exact ⟨_,z,fun i u p v e => reverse_mem.mpr ⟨z,v,fun _ k => joint_mem.mpr ⟨p,v,i,u,e,k⟩⟩⟩

theorem old (g : Forcing.Generic M A₀₀ R₀ G) (l : τ < γ)
    (a : F ∈ extension M G) (h : IsFunc τ.toZFSet M F) : F ∈ M :=
  no_lists (base w) (w.model.trans _ w.row (Ordinal.toZFSet_mem_toZFSet_iff.mpr l))
    (w.dc τ l) (closed w l) g a h

end
end CanonicalContinuum.Low

