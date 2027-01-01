import Foundations.OrderForce
import Foundations.PovedaFilterClub

/-! Berkeley Lemmas 2.21 and 2.22 for any club with the
amalgamation property. The ordinal test needs only the covered part. -/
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

def restricted (P H : Z) := P.sep fun p => ∀ z ∈ p, z ∈ ⋃₀ H

theorem covered_eq (m : ModelsZFC M) (v : ModelsZFC V) (sub : M ⊆ V)
    (old : OldPlays M V) (k : K ∈ M) (u : U ∈ M) (c : ClosedUnbounded M U P)
    (h : Generic M P (endSteps K P) H) (i : H ∈ V) : covered P H = restricted P H := by
  ext p
  constructor
  · intro w
    obtain ⟨a,_,b,l⟩ := covered_iff.mp w
    exact mem_sep.mpr ⟨a,fun _ j => mem_sUnion.mpr ⟨_,b,l j⟩⟩
  intro w
  obtain ⟨a,l⟩ := mem_sep.mp w
  have r : p ∈ CountableIn V U := by rw [same_countable m.1 sub old u]; exact c.domain a
  exact covered_iff.mpr ⟨a,filter_cofinal m v sub old k c h i
    (count_subset v.1 r (countable_parts r).1 (fun _ j => j) (fun _ j => l _ j))⟩

theorem lemma221 (m : ModelsZFC M) (k : K ∈ M) (u : U ∈ M) (c : ClosedUnbounded M U P)
    (a : Amalgamates K P) (h : Generic M P (endSteps K P) H)
    (l : Generic (extension M H) (restricted P H) (endSteps K (restricted P H)) G) :
    Generic M P (endSteps K P) G ∧ ⋃₀ G ⊆ ⋃₀ H := by
  have b := step_base m.1 k c.member
  have old := b.old (dc_zfc m) (end_closed c _) h (eval_extension M H)
  have i := b.generic_mem h
  rw [← covered_eq m (b.zfc h m.2) (b.ground h) old k u c h i] at l
  exact restrict_generic m.1 (b.zf h) (b.ground h) k c.member a h i l

theorem from_covered (m : ModelsZF M) (cnt : (M : Set Z).Countable) (k : K ∈ M)
    (i : P ∈ M) (u : Amalgamates K P) (h : Generic M P (endSteps K P) H)
    (x : X ∈ M) (o : X.IsOrdinal) (l : a ∈ M)
    (w : p ∈ covered P H) (r : Guard M P (endSteps K P) p a X) :
    Event (extension M H) H a X := by
  have b := step_base m k i
  have v := b.zf h
  have s := b.ground h
  have t := b.generic_mem h
  have d := step_base v (s k) (covered_mem v (s i) t)
  obtain ⟨G,f,q⟩ := d.through (extension_countable cnt H) w
  obtain ⟨g,y⟩ := restrict_generic m v s k i u h t f
  exact event_mono (b.zf g) v (b.generic_mem g) t y (b.ground g x) (s x) o (b.ground g l)
    (r _ g q)

theorem lemma222 (m : ModelsZF M) (cnt : (M : Set Z).Countable) (k : K ∈ M)
    (i : P ∈ M) (u : Amalgamates K P) (x : X ∈ M) (o : X.IsOrdinal) (l : a ∈ M)
    (w : p ∈ P) (e : p ⊆ q) (r : Guard M P (endSteps K P) p a X) :
    Guard M P (endSteps K P) q a X :=
  fun _ h j => from_covered m cnt k i u h x o l (covered_iff.mpr ⟨w,_,j,e⟩) r

end
end UniversalDet.Foundations.OrderTest
