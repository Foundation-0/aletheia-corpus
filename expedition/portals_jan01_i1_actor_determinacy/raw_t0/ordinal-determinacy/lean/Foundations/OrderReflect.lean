import Foundations.OrderTransport

/-! Transfer the forcing test at an individual condition, and
reflect the existence of such a condition without choosing it. -/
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

def Possible (M K P a X : Z) := ∃ p ∈ P, Guard M P (endSteps K P) p a X

theorem guard_map (m : ModelsZF M) (cnt : (M : Set Z).Countable) (j : Image M)
    (n : ModelsZF j.target) (cnt' : (j.target : Set Z).Countable)
    (k : K ∈ M) (i : P ∈ M) (l : a ∈ M) (x : X ∈ M) (h : p ∈ P) :
    Guard M P (endSteps K P) p a X ↔
      Guard j.target (j.map P) (endSteps (j.map K) (j.map P)) (j.map p) (j.map a) (j.map X) := by
  have b := step_base m k i
  have d := step_base n (j.elem.maps k) (j.elem.maps i)
  have u := (states_code (0 : Fin 6) 1 2 3 4 5).transfer j.elem m.trans n.trans
    ![P,endSteps K P,filterName P,p,a,X] (by
      intro z; fin_cases z; exact i; exact b.order.order; exact filterName_mem m i
      exact b.point h; exact l; exact x)
  change States M P (endSteps K P) (filterName P) p a X ↔
    States j.target (j.map P) (j.map (endSteps K P)) (j.map (filterName P)) (j.map p)
      (j.map a) (j.map X) at u
  rwa [map_filter m j n i,map_end m j k i,states_iff b cnt h l x,
    states_iff d cnt' ((j.elem.mem (b.point h) i).mp h) (j.elem.maps l) (j.elem.maps x)] at u

def HasState (M P R N a X : Z) := ∃ p ∈ P, States M P R N p a X

theorem has_iff (m : ModelsZF M) (cnt : (M : Set Z).Countable)
    (k : K ∈ M) (i : P ∈ M) (l : a ∈ M) (x : X ∈ M) :
    HasState M P (endSteps K P) (filterName P) a X ↔ Possible M K P a X := by
  have e := fun p (h : p ∈ P) => states_iff (step_base m k i) cnt h l x
  exact ⟨fun ⟨_,h,s⟩ => ⟨_,h,(e _ h).mp s⟩,fun ⟨_,h,s⟩ => ⟨_,h,(e _ h).mpr s⟩⟩

theorem possible_map (m : ModelsZF M) (cnt : (M : Set Z).Countable) (j : Image M)
    (n : ModelsZF j.target) (cnt' : (j.target : Set Z).Countable)
    (k : K ∈ M) (i : P ∈ M) (l : a ∈ M) (x : X ∈ M) :
    Possible M K P a X ↔ Possible j.target (j.map K) (j.map P) (j.map a) (j.map X) := by
  have c : Expressible (fun W (v : Fin 5 → Z) => HasState W (v 0) (v 1) (v 2) (v 3) (v 4)) := by
    unfold HasState
    apply Expressible.bounded
    apply states_code
  have u := c.transfer j.elem m.trans n.trans ![P,endSteps K P,filterName P,a,X] (by
    intro z; fin_cases z; exact i; exact (step_base m k i).order.order; exact filterName_mem m i
    exact l; exact x)
  change HasState M P (endSteps K P) (filterName P) a X ↔
    HasState j.target (j.map P) (j.map (endSteps K P)) (j.map (filterName P)) (j.map a) (j.map X) at u
  rwa [map_filter m j n i,map_end m j k i,has_iff m cnt k i l x,
    has_iff n cnt' (j.elem.maps k) (j.elem.maps i) (j.elem.maps l) (j.elem.maps x)] at u

theorem amalgamates_map (m : ModelsZF M) (j : Image M) (k : K ∈ M) (i : P ∈ M)
    (s : Amalgamates K P) : Amalgamates (j.map K) (j.map P) :=
  ((amalgamates_code (0 : Fin 2) 1).transfer j.elem m.trans j.trans ![K,P]
    (by intro z; fin_cases z; exact k; exact i)).mp s

end
end UniversalDet.Foundations.OrderTest
