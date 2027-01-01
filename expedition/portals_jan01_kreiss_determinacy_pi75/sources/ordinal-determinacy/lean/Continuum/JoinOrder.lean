import Continuum.JoinColumns
namespace CanonicalContinuum.Composition
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.OrdinalDefinition UniversalDet.Search.Code.Small
open CanonicalContinuum.Definition CanonicalContinuum.Matrix CanonicalContinuum.Long
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {v w : Z}
local notation "Z₁" => extension M G
local notation "F₀" => prod G H
local notation "C₀" => prod P K
local notation "K₂" => prod K K

def Compares (P R K T p i j : Z) :=
  ∀ x ∈ K, ∀ q ∈ P, pair q p ∈ R → pair (pair x i) q ∈ T →
    ∃ r ∈ P, pair r q ∈ R ∧ pair (pair x j) r ∈ T

def Step (P R K T u v : Z) := ∃ p ∈ P, ∃ i ∈ K, ∃ q ∈ P, ∃ j ∈ K,
  u = pair p i ∧ v = pair q j ∧ pair p q ∈ R ∧ Compares P R K T p i j

def combined (P R K T : Z) := filterPairs (prod (prod P K) (prod P K)) (Step P R K T)
local notation "R₀" => combined P R K T
local notation "V₀" => extension M (prod G H)
local notation "W₀" => extension (extension M G) H

theorem compares_iff (b : Base M P R) :
    Compares P R K T p i j ↔ Covers P R K (col P K T i) (col P K T j) p := by
  constructor
  · intro a x h q l s
    obtain ⟨r,e,f,t⟩ := a x h q (b.left l) l (col_iff.mp s).2.2
    exact ⟨_,e,f,col_iff.mpr ⟨h,e,t⟩⟩
  intro a x h q k l s
  obtain ⟨r,e,f,t⟩ := a x h q l (col_iff.mpr ⟨h,k,s⟩)
  exact ⟨_,e,f,(col_iff.mp t).2.2⟩

theorem step_iff : relates R₀ x y ↔ Step P R K T x y := by
  rw [relates,combined,pair_filterPairs]
  apply and_iff_right_of_imp
  rintro ⟨_,a,_,h,_,c,_,k,rfl,rfl,_⟩
  exact pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨a,h⟩,pair_mem_prod.mpr ⟨c,k⟩⟩

theorem combined_iff (b : Base M P R) :
    relates R₀ (pair p i) (pair q j) ↔ relates R p q ∧ i ∈ K ∧ j ∈ K ∧
      Covers P R K (col P K T i) (col P K T j) p := by
  rw [step_iff]
  constructor
  · rintro ⟨_,_,_,h,_,_,_,k,l,r,f,t⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp l
    obtain ⟨rfl,rfl⟩ := pair_inj.mp r
    exact ⟨f,h,k,(compares_iff b).mp t⟩
  exact fun ⟨l,h,k,t⟩ => ⟨_,b.left l,_,h,_,b.right l,_,k,rfl,rfl,l,(compares_iff b).mpr t⟩

theorem combined_mem (b : Base M P R) (k : K ∈ M) (t : T ∈ M) : R₀ ∈ M := by
  let f := fun i : Fin 4 => some (some (some i))
  have e : Expressible (fun _ (v : Three (Fin 4) → Z) =>
      Step (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) (v (some none)) (v none)) := by
    unfold Step Compares
    firstOrder <;> apply Limit.pair_link
  have a := b.model.product b.order.conditions k
  exact Long.filter_in b.model (b.model.product a a) e (i := ![P,R,K,T])
    (by intro i; fin_cases i; exact b.order.conditions; exact b.order.order; exact k; exact t)
    (fun _ _ _ => Iff.rfl)

theorem join_base (b : Base M P R) (k : K ∈ M) (t : T ∈ M) : Base M C₀ R₀ := by
  refine ⟨b.model,b.model.product b.order.conditions k,combined_mem b k t,
    by unfold combined filterPairs; exact sep_subset,?_,?_⟩
  · intro x h
    obtain ⟨p,l,i,a,rfl⟩ := mem_prod.mp h
    exact (combined_iff b).mpr ⟨b.reflexive l,a,a,
      fun _ _ _ r v => ⟨_,b.left r,b.reflexive (b.left r),v⟩⟩
  intro x y z l r
  obtain ⟨_,_,_,_,_,_,_,_,rfl,rfl,_⟩ := step_iff.mp l
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl,_⟩ := step_iff.mp r
  obtain ⟨d,h,_,u⟩ := (combined_iff b).mp l
  obtain ⟨e,_,j,v⟩ := (combined_iff b).mp r
  exact (combined_iff b).mpr ⟨b.chain d e,h,j,compose b u (v.mono b d)⟩

end
end CanonicalContinuum.Composition
