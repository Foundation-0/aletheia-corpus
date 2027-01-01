import Foundations.OrderUnion

/-! Choose extensions witnessing the first failures, in the ground
model, for all conditions contained in one small support. -/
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

def Resolves (M P R N X p q : Z) :=
  relates R q p ∧ ∃ u ∈ M, Scores M P R N X p u ∧
    ∀ t ∈ P, relates R t q → ¬ States M P R N t u X

theorem resolves_code (p r n x i j : ι) :
    Expressible (fun W v => Resolves W (v p) (v r) (v n) (v x) (v i) (v j)) := by
  unfold Resolves relates
  apply Expressible.conj (by firstOrder)
  apply Expressible.bound
  apply Expressible.conj (scores_code _ _ _ _ _ _)
  apply Expressible.boundedAll
  apply Expressible.impl (by firstOrder)
  apply Expressible.neg
  apply states_code

theorem resolves_iff (b : Base M P R) (cnt : (M : Set Z).Countable) (x : X ∈ M) (i : p ∈ P) :
    Resolves M P R (filterName P) X p q ↔
      relates R q p ∧ Stops M P R q (score M P R X p) X := by
  have h := score_mem b cnt x i
  have k := scores_iff (u := score M P R X p) b cnt x i
  constructor
  · rintro ⟨l,_,_,d,f⟩
    obtain rfl := (scores_iff b cnt x i).mp d
    exact ⟨l,fun _ j a s => f _ j a ((states_iff b cnt j h x).mpr s)⟩
  exact fun ⟨l,f⟩ => ⟨l,_,h,k.mpr rfl,fun _ j a s => f _ j a ((states_iff b cnt j h x).mp s)⟩

def subfamily (P S : Z) := P.sep fun p => ∀ x ∈ p, x ∈ S

theorem selection (m : ModelsZFC M) (k : ModelsZF (rankIn M κ)) (cnt : (M : Set Z).Countable)
    (b : Base M P R) (c : ClosedUnbounded M U P)
    (x : X ∈ M) (o : X.IsOrdinal) (h : S ∈ M) (l : SmallSet M (rankIn M κ) S) :
    ∃ T ∈ M, T ⊆ U ∧ SmallSet M (rankIn M κ) T ∧
      ∀ p ∈ P, p ⊆ S → ∃ q ∈ P, q ⊆ T ∧ relates R q p ∧ Stops M P R q (score M P R X p) X := by
  let A := subfamily P S
  have i := c.member
  have ha : A ∈ M := by
    have e : Expressible (fun _ (v : Option (Fin 1) → Z) =>
        ∀ y ∈ v none, y ∈ v (some 0)) := by firstOrder
    exact e.sep m.1 i (fun _ => S) (fun _ => h)
  have st := small_sub m.1 k ha (Y := ambient M S) (by
    intro p r
    exact mem_inter.mpr ⟨mem_powerset.mpr (fun _ y => (mem_sep.mp r).2 _ y),
      b.point (mem_sep.mp r).1⟩) (small_power m.1 k h l)
  let L : Forcing.Binary (Fin 4) := fun W v p q => Resolves W (v 0) (v 1) (v 2) (v 3) p q
  have e : Definable L := by
    intro β v p q
    exact resolves_code (v 0) (v 1) (v 2) (v 3) p q
  have w : InModel M ![P,R,filterName P,X] := by
    intro z; fin_cases z; exact i; exact b.order.order; exact filterName_mem m.1 i; exact x
  obtain ⟨F,hf,f,d⟩ := Omega.select m ha i (relation_mem m.1 e w ha i) (by
    intro p r
    have j := (mem_sep.mp r).1
    obtain ⟨_,a,g⟩ := cutoff b cnt x o j
    exact ⟨_,a,relation_iff.mpr ⟨r,a,(resolves_iff b cnt x j).mpr g⟩⟩)
  have u := values_mem m.1 ha i hf
  have t := small_values m.1 k ha i hf (isFunc_unique f) st
  have v := small_union m k u t (fun _ z => c.domain (mem_sep.mp z).1)
  refine ⟨_,m.1.union _ u,?_,v,?_⟩
  · intro z hz
    obtain ⟨_,j,q⟩ := mem_sUnion.mp hz
    exact (countable_parts (c.domain (mem_sep.mp j).1)).2 q
  intro p j s
  have r : p ∈ A := mem_sep.mpr ⟨j,fun _ y => s y⟩
  obtain ⟨_,y,_⟩ := f.2 _ r
  have a := (pair_mem_prod.mp (f.1 y)).2
  have z := (relation_iff.mp (d y)).2.2
  exact ⟨_,a,fun _ g => mem_sUnion.mpr ⟨_,mem_sep.mpr ⟨a,_,r,y⟩,g⟩,(resolves_iff b cnt x j).mp z⟩

end
end UniversalDet.Foundations.OrderTest
