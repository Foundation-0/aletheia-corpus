import Continuum.PositionLists
namespace CanonicalContinuum.Referee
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
variable {C Q Z₁ Z₂ H₁ H₂ c d f g h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Gap CanonicalContinuum.Coding CanonicalContinuum.Matrix
variable {ρ μ : UniversalDet.Ord} {n : ℕ} {s₁ : Strategy (Letter X)}
local notation "Κ" => ρ.toZFSet

/-- List closure always refers to graphs in the specified exterior. -/
def ClosedAt (K V I : Z) := ∀ f ∈ V, IsFunc I K f → f ∈ K

theorem beneath (p : pair i x ∈ F) : x ∈ ⋃₀ ⋃₀ F :=
  mem_sUnion.mpr ⟨{i,x},mem_sUnion.mpr ⟨_,p,by simp [pair]⟩,by simp⟩

theorem recover_range (m : ModelsZF K) (k : I ∈ K) (a : F ∈ K)
    (s : Approx.Surjects I X F) : X ∈ K := by
  have e : X = (⋃₀ ⋃₀ F).sep (fun x => ∃ i ∈ I, pair i x ∈ F) := by
    ext x
    rw [mem_sep]
    constructor
    · intro v
      obtain ⟨i,b,h⟩ := s.2 _ v
      exact ⟨beneath h,i,b,h⟩
    rintro ⟨_,_,_,h⟩
    exact (pair_mem_prod.mp (s.1.1 h)).2
  rw [e]
  have t : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    ∃ i ∈ v (some 0), pair i (v none) ∈ v (some 1)) := by firstOrder
  exact t.sep m (m.union _ (m.union _ a)) ![I,F] (by intro i; fin_cases i; exact k; exact a)

theorem graph_list (m : ModelsZF V) (k : I ∈ V) (a : F ∈ V)
    (s : IsFunc I X F) : Lists V I F := by
  let D := ⋃₀ ⋃₀ F
  let G := (prod I F).sep fun t => ∃ i ∈ I, ∃ q ∈ F, t = pair i q ∧ ∃ x ∈ D, q = pair i x
  have e : Expressible (fun _ (v : Option (Fin 3) → Z) =>
    ∃ i ∈ v (some 0), ∃ q ∈ v (some 1), v none = pair i q ∧ ∃ x ∈ v (some 2), q = pair i x) := by
    firstOrder
  have g : G ∈ V := e.sep m (m.product k a) ![I,F,D] (by
    intro i; fin_cases i; exact k; exact a; exact m.union _ (m.union _ a))
  refine ⟨_,g,?_,?_⟩
  · intro i x y b c
    obtain ⟨_,_,_,_,j,l,_,_,rfl⟩ := mem_sep.mp b
    obtain ⟨_,_,_,_,h,r,_,_,rfl⟩ := mem_sep.mp c
    obtain ⟨rfl,rfl⟩ := pair_inj.mp l
    obtain ⟨rfl,rfl⟩ := pair_inj.mp r
    exact pair_inj.mpr ⟨rfl,isFunc_unique s j h⟩
  intro q h
  obtain ⟨i,b,x,_,rfl⟩ := mem_prod.mp (s.1 h)
  exact ⟨i,b,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨b,h⟩,i,b,_,h,rfl,x,beneath h,rfl⟩⟩

structure ListsFrom (K V : Z) (ρ : UniversalDet.Ord) : Prop where
  ground : ModelsZF K
  outer : ModelsZFC V
  sub : K ⊆ V
  width : ρ.toZFSet ∈ K
  infinite : Ω₀ ≤ ρ
  closed : ClosedAt K V ρ.toZFSet

namespace ListsFrom
variable (t₀ : ListsFrom K V ρ)
include t₀

theorem sets (a : X ∈ V) (p : X ⊆ K) (z : Lists V Κ X) : X ∈ K := by
  by_cases n : X.Nonempty
  · obtain ⟨G,h,b,c⟩ := z
    obtain ⟨H,i,r⟩ := Columns.total t₀.outer.1 (t₀.sub t₀.width) a n h b c
    have f : IsFunc Κ K H := ⟨fun _ w => prod_sub (fun _ j => j) p (r.1.1 w),r.1.2⟩
    exact recover_range t₀.ground t₀.width (t₀.closed _ i f) r
  have e : X = ∅ := by
    ext x
    exact ⟨fun h => (n ⟨_,h⟩).elim,by simp⟩
  exact e.symm ▸ t₀.ground.empty

theorem functions (i : I ∈ K) (a : F ∈ V) (g : IsFunc I K F) (l : Lists V Κ I) : F ∈ K := by
  have u := t₀.sub i
  apply t₀.sets a _ (l.chain (graph_list t₀.outer.1 u a g)
    t₀.outer.1 (t₀.sub t₀.width) u a)
  intro z b
  obtain ⟨x,c,y,d,rfl⟩ := mem_prod.mp (g.1 b)
  exact t₀.ground.ordered (t₀.ground.trans _ i c) d

theorem plays : OldPlays K V := by
  intro X a x h
  apply t₀.functions t₀.ground.omega_mem h _
    ((Lists.idle t₀.outer.1 (t₀.sub t₀.width)).adjust (fun _ i => i) (Limit.Packing.sub t₀.infinite))
  exact ⟨fun _ j => prod_sub (fun _ v => v) (fun _ v => t₀.ground.trans _ a v)
    ((play_isFunc x).1 j),(play_isFunc x).2⟩

theorem strategies (a : X ∈ K) (l : Lists V Κ X) (h : strategyZ s₁ ∈ V) :
    strategyZ s₁ ∈ K := by
  apply t₀.sets h _ (strategy_list t₀.outer (t₀.sub t₀.width) t₀.infinite (t₀.sub a) l s₁)
  intro y i
  obtain ⟨w,rfl⟩ := mem_range.mp i
  exact t₀.ground.ordered (posZ_internal t₀.ground a w)
    (t₀.ground.trans _ a (s₁ w).property)

end ListsFrom
end
end CanonicalContinuum.Referee
