import Continuum.RestoredComparison
import Continuum.OwnInaccessible
import GoldIntegration.Paper
namespace V3Transfer
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Small UniversalDet.Limit.Packing
open UniversalDet.Measure UniversalDet.TA UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Coding CanonicalContinuum.Matrix
open CanonicalContinuum.Collapse
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Λ" => κ.toZFSet
local notation "Ω₀" => Ordinal.omega0

/-- A normal measure makes every matrix of fewer than κ columns constant on
a large set. Both the matrix and the witnessing set are internal. -/
theorem flat (m : ModelsZF M) (b : Omega.Big M κ) (v : OrdNormal M Λ U)
    (a : α < κ) (r : R ∈ M) :
    ∃ S ∈ U, ∀ i ∈ S, ∀ j ∈ S, ∀ x ∈ α.toZFSet, (pair i x ∈ R ↔ pair j x ∈ R) := by
  obtain ⟨A,_,S,h,g⟩ := v.predict m b.card.1 (isOrdinal_toZFSet _) r
  have s := v.toIsMeasure.parts h
  refine ⟨_,v.inter _ h _ (v.tails _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr a)),?_⟩
  intro i hi j hj x hx
  obtain ⟨l,t⟩ := mem_inter.mp hi
  obtain ⟨q,w⟩ := mem_inter.mp hj
  exact (g i l x (((isOrdinal_toZFSet κ).mem (s.2 l)).mem_trans hx (mem_sep.mp t).2)).trans
    (g j q x (((isOrdinal_toZFSet κ).mem (s.2 q)).mem_trans hx (mem_sep.mp w).2)).symm

theorem limit_power (m : ModelsZFC M) (b : Omega.Big M κ) (v : OrdNormal M Λ U) :
    PowerBound M κ := by
  intro α a
  let X := space M α.toZFSet
  have ha := b.low m.1 a
  have k := b.card.1
  have d : X ∈ M := m.1.power _ ha
  have n : X.Nonempty := ⟨_,empty_space m.1 _⟩
  obtain ⟨δ,s⟩ := size_exists m d n
  obtain ⟨F,f,g,t⟩ := s.bijection m d n
  refine ⟨δ,?_,F,f,g⟩
  by_contra! bad
  have sub : Λ ⊆ δ.toZFSet := Ordinal.toZFSet_subset_toZFSet_iff.mpr bad
  let R := filterPairs (prod Λ α.toZFSet) (fun i x => ∃ z ∈ X, pair i z ∈ F ∧ x ∈ z)
  have c : Definable (α := Fin 2) (fun _ w i x => ∃ z ∈ w 0, pair i z ∈ w 1 ∧ x ∈ z) := by
    intro β P i x
    firstOrder
  have r : R ∈ M := internal_pairs m.1 (m.1.product k ha) (@c) (v := ![X,F])
    (by intro h; fin_cases h; exact d; exact f)
  obtain ⟨S,h,p⟩ := flat m.1 b v a r
  obtain ⟨i,hi⟩ := v.toIsMeasure.nonempty h
  have l := (v.toIsMeasure.parts h).2
  obtain ⟨j,hj⟩ := v.toIsMeasure.nonempty (v.inter _ h _ (v.tails _ (l hi)))
  obtain ⟨q,w⟩ := mem_inter.mp hj
  obtain ⟨A,a',p'⟩ := (isFunc_iff.mp g.1).2.2 i (sub (l hi))
  obtain ⟨B,b',q'⟩ := (isFunc_iff.mp g.1).2.2 j (sub (l q))
  have z : A = B := by
    ext x
    constructor
    · intro y
      have e := (in_space.mp a').1 y
      have u : pair i x ∈ R := pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨l hi,e⟩,_,a',p',y⟩
      obtain ⟨_,_,_,o,s⟩ := pair_filterPairs.mp ((p _ hi _ q _ e).mp u)
      exact isFunc_unique g.1 o q' ▸ s
    intro y
    have e := (in_space.mp b').1 y
    have u : pair j x ∈ R := pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨l q,e⟩,_,b',q',y⟩
    obtain ⟨_,_,_,o,s⟩ := pair_filterPairs.mp ((p _ hi _ q _ e).mpr u)
    exact isFunc_unique g.1 o p' ▸ s
  have eq := t _ (sub (l hi)) _ (sub (l q)) _ p' (z.symm ▸ q')
  exact mem_irrefl j (eq ▸ (mem_sep.mp w).2)

theorem measurable_large (m : ModelsZFC M) (h : Cutoffs.Measurable M κ) :
    Omega.Big M κ ∧ PowerBound M κ := by
  have b : Omega.Big M κ := ⟨h.2.1,h.1,Expanded.Normalize.regular m h⟩
  obtain ⟨_,v⟩ := Expanded.Normalize.normal m h
  exact ⟨b,limit_power m b v⟩

end
end V3Transfer
