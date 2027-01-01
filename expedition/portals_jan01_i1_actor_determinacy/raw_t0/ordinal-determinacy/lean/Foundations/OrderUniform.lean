import Foundations.OrderResolve
import Foundations.OrderCriterion

/-! A countable list of fragments supplies deciding extensions for
all subconditions at once. Keep the output bound explicit so it
can be transported to a pointwise image. -/
namespace UniversalDet.Foundations.OrderTest
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Poveda
variable {Γ Δ σ τ u v : Z}
open Blend
variable {β' ξ : Ord}
open Foundation

def Generated (Γ B p q : Z) :=
  ∀ z ∈ q, ∃ f ∈ Γ, ∃ x ∈ p, ∃ y ∈ B, Tower.Link f x y z

def Uniform (M P R N X S Γ B : Z) :=
  ∀ p ∈ P, (∀ z ∈ p, z ∈ S) → ∃ q ∈ P, Resolves M P R N X p q ∧ Generated Γ B p q

theorem uniform_code (p r n x s g b : ι) :
    Expressible (fun W v => Uniform W (v p) (v r) (v n) (v x) (v s) (v g) (v b)) := by
  unfold Uniform Generated
  apply Expressible.boundedAll
  apply Expressible.impl (by firstOrder)
  apply Expressible.bounded
  apply Expressible.conj (resolves_code _ _ _ _ _ _)
  apply Expressible.boundedAll
  iterate 3 apply Expressible.bounded
  apply Tower.link_code

theorem uniform (m : ModelsZFC M) (sk : SupercompactIn M κ) (cnt : (M : Set Z).Countable)
    (ρ : Rich M κ U Γ J L) (x : X ∈ M) (o : X.IsOrdinal)
    (h : S ∈ M) (l : SmallSet M (rankIn M κ) S) :
    ∃ B ∈ CountableIn M U, Uniform M (conditions M U Γ) (endSteps (rankIn M κ) (conditions M U Γ))
      (filterName (conditions M U Γ)) X S Γ B := by
  have c := ρ.site.club
  have k := m.1.rank_mem sk.2.1.1
  have b := step_base m.1 k c.member
  obtain ⟨T,t,u,r,f⟩ := selection m ρ.low_model cnt b c x o h l
  obtain ⟨σ,i,_,_,_,j⟩ := ρ.uniform t u r
  refine ⟨_,ρ.prepared.cuts.pieces_count m.1 i,?_⟩
  intro p v w
  obtain ⟨_,y,z,d,g⟩ := f _ v (fun _ a => w _ a)
  obtain ⟨q,e,a⟩ := j _ v _ y (fun _ l => (end_step.mp d).2.2.1 _ l) z
  have s := stop_via_bridge m.1 cnt k c.member ρ.amalgamates x o (score_mem b cnt x v) y a g
  refine ⟨Blend.expand U Γ J p σ,q,(resolves_iff b cnt x v).mpr ⟨end_step.mpr ⟨q,v,e⟩,s⟩,?_⟩
  intro _ n
  unfold Blend.expand mix at n
  exact (mem_sep.mp n).2

theorem uniform_map (m : ModelsZF M) (j : Image M) (n : ModelsZF j.target)
    (k : K ∈ M) (i : P ∈ M) (x : X ∈ M) (h : S ∈ M) (u : Γ ∈ M) (l : B ∈ M)
    (f : Uniform M P (endSteps K P) (filterName P) X S Γ B) :
    Uniform j.target (j.map P) (endSteps (j.map K) (j.map P)) (filterName (j.map P))
      (j.map X) (j.map S) (j.map Γ) (j.map B) := by
  have v : InModel M ![P,endSteps K P,filterName P,X,S,Γ,B] := by
    intro z; fin_cases z; exact i; exact (step_base m k i).order.order; exact filterName_mem m i
    exact x; exact h; exact u; exact l
  have d : Uniform j.target (j.map P) (j.map (endSteps K P)) (j.map (filterName P))
      (j.map X) (j.map S) (j.map Γ) (j.map B) :=
    ((uniform_code (0 : Fin 7) 1 2 3 4 5 6).transfer j.elem m.trans n.trans _ v).mp f
  rwa [map_end m j k i,map_filter m j n i] at d

end
end UniversalDet.Foundations.OrderTest
