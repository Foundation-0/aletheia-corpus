import V3Reflection.DirectResult
namespace V3Reflection
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
open CanonicalContinuum CanonicalContinuum.Labels
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "W₀" => omegaZ
local notation "Ω₀" => Ordinal.omega0
local notation "T₀" => Fixed M x

namespace Direct
open UniversalDet.Stronger.Cone UniversalDet.Boundary
variable {f g h : ℕ → ℕ}

open CanonicalContinuum.Arithmetic CanonicalContinuum.Collapse
variable {x y : Play (Letter K)} (s : W₀ ⊆ K)

open Classical
local notation "O" => natZ 0
local notation "E₂" => rounds Seat.first
local notation "O₂" => rounds Seat.second
variable {F₁ : Strategy (Letter K)}

local notation "I₀" => programs M
local notation "P₀" => Positions M W₀
local notation "B₀" => Book M


/-- Internal equicardinality for a nonempty pair of mutually listable sets. -/
theorem mutual_size (m : ModelsZFC M) (a : A ∈ M) (b : B ∈ M) (na : A.Nonempty)
    (nb : B.Nonempty) (u : Lists M A B) (v : Lists M B A) : EqualSize M A B := by
  obtain ⟨δ,l⟩ := size_exists m a na
  have l' : Size M B δ := by
    refine ⟨l.mem,l.cover.chain u m.1 l.mem a b,?_⟩
    intro γ e r
    have h := m.1.trans _ l.mem (Ordinal.toZFSet_mem_toZFSet_iff.mpr e)
    exact l.least γ e (r.chain v m.1 h b a)
  obtain ⟨U,i,⟨f,c⟩,o⟩ := l.bijection m a na
  obtain ⟨V,j,⟨g,d⟩,p⟩ := l'.bijection m b nb
  let F := filterPairs (prod A B) fun x y => ∃ t ∈ δ.toZFSet, pair t x ∈ U ∧ pair t y ∈ V
  have h : F ∈ M := by
    let P := fun (_ : Z) (r : Forcing.Three (Fin 3) → Z) =>
      ∃ t ∈ r (some (some (some 0))), pair t (r (some none)) ∈ r (some (some (some 1))) ∧
        pair t (r none) ∈ r (some (some (some 2)))
    have e : Expressible P := by unfold P;firstOrder
    exact Long.filter_in m.1 (m.1.product a b) e
      (show InModel M ![δ.toZFSet,U,V] by intro n;fin_cases n;exact l.mem;exact i;exact j)
      (fun _ _ _ => Iff.rfl)
  refine ⟨_,h,⟨isFunc_iff.mpr ⟨sep_subset,?_,?_⟩,?_⟩,?_⟩
  · intro x y z r t
    obtain ⟨_,u₁,u₂,u₃⟩ := (pair_filterPairs.mp r).2
    obtain ⟨_,v₁,v₂,v₃⟩ := (pair_filterPairs.mp t).2
    obtain rfl := o _ u₁ _ v₁ _ u₂ v₂
    exact isFunc_unique g u₃ v₃
  · intro x h
    obtain ⟨t,r,s⟩ := c x h
    obtain ⟨y,u,w⟩ := (isFunc_iff.mp g).2.2 _ r
    exact ⟨y,u,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨h,u⟩,_,r,s,w⟩⟩
  · intro y h
    obtain ⟨t,r,s⟩ := d y h
    obtain ⟨x,u,w⟩ := (isFunc_iff.mp f).2.2 _ r
    exact ⟨x,u,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨u,h⟩,_,r,w,s⟩⟩
  intro x _ y _ z r t
  obtain ⟨_,u₁,u₂,u₃⟩ := (pair_filterPairs.mp r).2
  obtain ⟨_,v₁,v₂,v₃⟩ := (pair_filterPairs.mp t).2
  obtain rfl := p _ u₁ _ v₁ _ u₃ v₃
  exact isFunc_unique f u₂ v₂

theorem constructible_coding (m : ModelsZF M) (k : ν.toZFSet ∈ M) (o : Ω₀ ≤ ν) :
    ∃ F ∈ Construct.sectionL M ∅ ∅, OD M F ∧
      Approx.Surjects ν.toZFSet (prod ν.toZFSet ν.toZFSet) F ∧ One ν.toZFSet F := by
  have a := Construct.model m m.empty m.empty isTransitive_empty
  have i := Construct.ordinal m m.empty m.empty isTransitive_empty k
  have t := fixedZFC a a.empty
  have j := Parameters.ord_mem (T := {∅}) a i (isOrdinal_toZFSet _)
  have u : natZ 0 ∈ ν.toZFSet := (Ordinal.toZFSet_subset_toZFSet_iff.mpr o) (natZ_in_omega 0)
  obtain ⟨F,h,d⟩ := mutual_size t j (t.1.product j j) ⟨_,u⟩ ⟨_,pair_mem_prod.mpr ⟨u,u⟩⟩
    (Limit.Packing.square t.1 j o) (Foundations.Join.diagonal_list t.1 j)
  have b : F ∈ Construct.sectionL M ∅ ∅ := Parameters.sub h
  refine ⟨F,b,unparam m (Parameters.definable m ?_),d⟩
  have z := fixedZF m m.empty
  apply Construct.subset _ ∅ ∅
  obtain ⟨α,r,g⟩ := (Construct.mem_section m m.empty m.empty).mp b
  exact (Construct.mem_section z z.empty z.empty).mpr
    ⟨_,Parameters.ord_mem m r (isOrdinal_toZFSet _),g⟩
end Direct

end
end V3Reflection
