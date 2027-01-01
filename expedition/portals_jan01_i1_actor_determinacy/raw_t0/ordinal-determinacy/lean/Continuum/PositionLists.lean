import Continuum.SmallHistories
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

def lengths (V K X : Z) := filterPairs (prod K (Positions V X)) fun i p =>
  i ∈ omegaZ ∧ IsFunc i X p

theorem lengths_mem (m : ModelsZF V) (k : I ∈ V) (a : X ∈ V) :
    lengths V I X ∈ V := by
  let w := fun i : Fin 2 => some (some (some i))
  have e : Expressible (fun _ (v : Three (Fin 2) → Z) =>
      v (some none) ∈ v (w 0) ∧ IsFunc (v (some none)) (v (w 1)) (v none)) := by firstOrder
  have y := m.product k (positions_in m a)
  have l : InModel V ![omegaZ,X] := by intro i; fin_cases i; exact m.omega_mem; exact a
  obtain ⟨φ,c⟩ := e
  apply m.filter y _ _ l φ
  exact fun _ i _ j _ t => c _ m.trans (fun _ => False) _ (((l.cons (m.trans _ y t)).cons i).cons j)

theorem positions_list (m : ModelsZFC V) (k : Κ ∈ V) (l : Ω₀ ≤ ρ)
    (a : X ∈ V) (x : Lists V Κ X) (ne : X.Nonempty) : Lists V Κ (Positions V X) := by
  have p := positions_in m.1 a
  have y := lengths_mem m.1 k a
  have s : lengths V Κ X ⊆ prod Κ (Positions V X) := by unfold lengths filterPairs; exact sep_subset
  have z : Lists V (lengths V Κ X) (Positions V X) := by
    apply seconds m.1 p k y s
    intro q h
    obtain ⟨n,i,r⟩ := (mem_sep.mp h).2
    exact ⟨_,sub l i,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨sub l i,h⟩,i,r⟩⟩
  refine (enumerate_rows m k p y l s ?_).chain z m.1 k y p
  intro i _
  obtain ⟨n,u⟩ : ∃ n : ℕ, i ∈ omegaZ → i = natZ n := by
    by_cases h : i ∈ omegaZ
    · obtain ⟨n,rfl⟩ := omegaZ_cases h
      exact ⟨n,fun _ => rfl⟩
    exact ⟨0,fun t => (h t).elim⟩
  obtain ⟨d,b⟩ := ne
  let w := List.replicate n (⟨d,b⟩ : Letter X)
  have t : (FixedLength V X (natZ n)).Nonempty := by
    have e := posZ_isFunc w
    rw [show w.length = n by simp [w]] at e
    exact ⟨_,fixed_of m.1 a e⟩
  obtain ⟨F,f,j,r⟩ := fixed_list m.1 k l a x n
  obtain ⟨G,g,c,q⟩ := Columns.total m.1 k (fixed_mem m.1 a (natZ_mem m.1 n)) t f j r
  refine ⟨G,g,⟨?_,c.2⟩,?_⟩
  · intro z v
    obtain ⟨i,o,y,h,rfl⟩ := mem_prod.mp (c.1 v)
    exact pair_mem_prod.mpr ⟨o,(mem_sep.mp h).1⟩
  intro z v j
  obtain ⟨_,h,b⟩ := pair_filterPairs.mp j
  exact q _ (mem_sep.mpr ⟨v,u h ▸ b⟩)

theorem strategy_list (m : ModelsZFC V) (k : Κ ∈ V) (l : Ω₀ ≤ ρ)
    (a : X ∈ V) (x : Lists V Κ X) (s : Strategy (Letter X)) :
    Lists V Κ (strategyZ s) := by
  have h := positions_list m k l a x ⟨_,(s []).property⟩
  apply (list_product m.1 k l (positions_in m.1 a) a h x).adjust (fun _ i => i)
  intro z i
  obtain ⟨w,rfl⟩ := mem_range.mp i
  exact pair_mem_prod.mpr ⟨position m.1 a w,(s w).property⟩

end
end CanonicalContinuum.Referee
