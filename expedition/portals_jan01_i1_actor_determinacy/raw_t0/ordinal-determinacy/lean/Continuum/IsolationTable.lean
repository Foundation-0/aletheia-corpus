import Continuum.IsolationBound
namespace CanonicalContinuum.Isolation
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
open CanonicalContinuum.Arithmetic

variable {o u₁ v₁ r₁ s₁ L₁ : Z}

def trim (M T F : Z) := filterPairs T fun y x => ∃ j ∈ M, ∃ k ∈ M, y = pair j k ∧
  ∃ p ∈ M, pair j p ∈ F ∧ x ∈ p

theorem trim_mem (m : ModelsZF M) (t : T ∈ M) (f : F ∈ M) : trim M T F ∈ M := by
  have e : Expressible (fun M (v : Forcing.Three (Fin 1) → Z) =>
      ∃ j ∈ M, ∃ k ∈ M, v (some none) = pair j k ∧
        ∃ p ∈ M, pair j p ∈ v (some (some (some 0))) ∧ v none ∈ p) := by
    firstOrder
  exact Long.filter_in m t e (i := ![F]) (by intro i; fin_cases i; exact f) (fun _ _ _ => Iff.rfl)

theorem table (m : ModelsZF M) (c : SmallChoice M ε) (l : δ < ε) (d : Θ ∈ M)
    (i : Γ ∈ M) (s : P ∈ M) (f : F ∈ M) (e : IsFunc Θ P F)
    (small : ∀ p ∈ P, SmallDomain M γ (p : Set Z)) :
    ∃ T ∈ M, UniqueValues T ∧ ∀ j p, pair j p ∈ F → ∀ x, Has M Γ T j x ↔ x ∈ p := by
  let U := ⋃₀ P
  let Y := histories M Γ U
  have u := m.union _ s
  have y := histories_mem m i u
  have a := options_total m i s f e (fun _ _ k => small _ (pair_mem_prod.mp (e.1 k)).2)
  obtain ⟨C,h,b,v⟩ := c _ l _ (m.product i y) _ (options_mem m d i y f) options_subset a
  let T := flattened M Θ Γ U C
  have t : T ∈ M := flattened_mem m d i u h
  have z : UniqueValues T :=
    flat_unique (isFunc_unique b) (fun _ _ _ k => by
      obtain ⟨_,_,_,r,_⟩ := option_data v k
      exact r)
  refine ⟨_,trim_mem m t f,fun {_ _ _} a b =>
    z (pair_filterPairs.mp a).1 (pair_filterPairs.mp b).1,?_⟩
  intro j p w x
  constructor
  · rintro ⟨k,_,_,_,rfl,r⟩
    obtain ⟨_,_,_,_,_,eq,q,_,o,l⟩ := pair_filterPairs.mp r
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    exact (isFunc_unique e w o).symm ▸ l
  intro r
  obtain ⟨j',p'⟩ := pair_mem_prod.mp (e.1 w)
  have xm := mem_sUnion_of_mem r p'
  obtain ⟨q,o,_⟩ := b.2 _ j'
  obtain ⟨a,ak,L,s',rfl⟩ := mem_prod.mp (pair_mem_prod.mp (b.1 o)).2
  obtain ⟨q,_,w',_,cov⟩ := option_data v o
  obtain rfl := isFunc_unique e w w'
  obtain ⟨k,g,h'⟩ := cov _ r
  have k' := (isOrdinal_toZFSet _).mem_trans g ak
  have jm := m.trans _ d j'
  have km := m.trans _ i k'
  have u : pair (pair j k) x ∈ T :=
    pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨j',k'⟩,xm⟩,
      j,jm,k,km,rfl,_,snd_in m.trans (m.trans _ h o),o,a,m.trans _ i ak,L,m.trans _ y s',rfl,h'⟩
  exact ⟨k,k',_,m.ordered jm km,rfl,pair_filterPairs.mpr ⟨u,j,jm,k,km,rfl,p,m.trans _ s p',w,r⟩⟩

end
end CanonicalContinuum.Isolation
