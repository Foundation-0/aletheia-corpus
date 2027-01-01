import Continuum.JoinDense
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
local notation "R₀" => combined P R K T
local notation "V₀" => extension M (prod G H)
local notation "W₀" => extension (extension M G) H

theorem both (v : ModelsZF V) (p : P ∈ V) (k : K ∈ V) (g : G ⊆ P) (h : H ⊆ K)
    (a : G.Nonempty) (b : H.Nonempty) (j : F₀ ∈ V) : G ∈ V ∧ H ∈ V := by
  obtain ⟨x,l⟩ := a
  obtain ⟨y,r⟩ := b
  have u : G = readBits P K F₀ := by
    ext q
    rw [readBits,mem_sep]
    exact ⟨fun i => ⟨g i,_,h r,pair_mem_prod.mpr ⟨i,r⟩⟩,
      fun ⟨_,_,_,w⟩ => (pair_mem_prod.mp w).1⟩
  have w : H = projected K P F₀ := by
    ext q
    rw [projected,mem_sep]
    exact ⟨fun i => ⟨h i,_,g l,pair_mem_prod.mpr ⟨l,i⟩⟩,
      fun ⟨_,_,_,w⟩ => (pair_mem_prod.mp w).2⟩
  exact ⟨u.symm ▸ read_mem v p k j,w.symm ▸ projected_mem v k p j⟩

theorem Data.same (d : Data M P R G K S T) (h : Generic Z₁ K S H) : W₀ = V₀ := by
  have g := d.product_generic h
  have w := d.order
  have v := w.zf g
  have k := w.ground g
  obtain ⟨a,c⟩ := both v (k d.base.order.conditions) (k d.carrier)
    (fun _ t => d.generic.cond _ t) (fun _ t => h.cond _ t) d.generic.nonempty h.nonempty
    (w.generic_mem g)
  have f := evaluations_subset (eval_extension _ _) v k a
  have j := d.second.ground h
  have l := d.second.zf h
  have u := l.product (j (d.base.generic_mem d.generic)) (d.second.generic_mem h)
  ext x
  exact ⟨fun i => evaluations_subset (eval_extension _ _) v f c i,
    fun i => evaluations_subset (eval_extension _ _) l (fun _ z => j (d.base.ground d.generic z)) u i⟩

theorem fixed_domain (b : Base M P R) (g : Generic M P R G) (k : K ∈ M)
    (a : Base Z₁ K S) (h : Generic Z₁ K S H) :
    ∃ U, Base M C₀ U ∧ Generic M C₀ U F₀ ∧ W₀ = V₀ := by
  obtain ⟨T,t,v,e⟩ := (nice_iff b g (b.model.product k k) a.order.domain).mp a.order.order
  have d : Data M P R G K S T := ⟨b,g,k,(mem_inter.mp t).2,v,e,a⟩
  exact ⟨_,d.order,d.product_generic h,d.same h⟩

end
end CanonicalContinuum.Composition
