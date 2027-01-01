import Foundations.ResidualDecide

/-! Keep only requests whose tower decisions and refinement names
can be reflected into the fixed trace. -/
namespace UniversalDet.Foundations.Residual
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Search.Code.Collapse Limit.Packing
variable {γ μ : Ord}
open Fusion
variable {τ σ ν u v : Z}
open Double
variable {s : Z}

def Decides (Q B R K D t E : Z) :=
  ∀ q ∈ Q, q ∈ E ↔ settled Q B R K D t q

theorem decides_iff (h : E ∈ Subtower.opens M κ) :
    Decides (space M κ) (Tower.order M κ) (steps M κ) (rankIn M κ) D t E ↔
      E = decision M κ D t := by
  constructor
  · intro e
    ext q
    exact ⟨fun i => let j := (openSets_iff.mp h).2.1 _ i; mem_sep.mpr ⟨j,(e _ j).mp i⟩,
      fun i => (e _ (mem_sep.mp i).1).mpr (mem_sep.mp i).2⟩
  rintro rfl
  exact fun _ k => mem_sep.trans (and_iff_right k)

def Reflects (Q B R K P S Y D : Z) :=
  ∀ t ∈ S, t ∈ P →
    (∃ E ∈ Y, Decides Q B R K D t E) ∧
    ∀ q ∈ S, can R K D t q → can R S D t q

def family (M : Z) (κ : Ord) (F S : Z) :=
  (ideals M κ).sep (Reflects (space M κ) (Tower.order M κ) (steps M κ) (rankIn M κ)
    (nodes M κ) S (pool M κ F S))

theorem family_mem (d : Ground M κ) (f : Selector M κ F) (hs : S ∈ M) : family M κ F S ∈ M := by
  have c : Expressible (fun _ (v : Option (Fin 7) → Z) =>
      Reflects (v (some 0)) (v (some 1)) (v (some 2)) (v (some 3)) (v (some 4))
        (v (some 5)) (v (some 6)) (v none)) := by
    unfold Reflects Decides settled can witness relates
    firstOrder
  exact c.sep d.model.1 (ideals_mem d)
    ![space M κ,Tower.order M κ,steps M κ,rankIn M κ,nodes M κ,S,pool M κ F S] (by
      intro i; fin_cases i
      exact d.tower.order.conditions
      exact d.tower.order.order
      exact d.steps_mem
      exact d.cap
      exact d.nodes_mem
      exact hs
      exact pool_mem d f hs)

theorem reflect_decisions (d : Ground M κ) (v : ModelsZFC V) (i : M ⊆ V)
    (hu : U ∈ V) (s : Subtower.opens M κ ⊆ U) :
    HoldsClub V U (fun a => ∀ D ∈ a, D ∈ ideals M κ →
      ∀ t ∈ a, t ∈ nodes M κ → decision M κ D t ∈ a) := by
  let T : Rule3 (Fin 7) := fun _ r x y z =>
    x ∈ r 0 → y ∈ r 1 → z ∈ r 2 ∧ Decides (r 3) (r 4) (r 5) (r 6) x y z
  have c : Described3 T := by
    intro β r x y z
    unfold T Decides settled can witness relates
    firstOrder
  have h : InModel V ![ideals M κ,nodes M κ,Subtower.opens M κ,
      space M κ,Tower.order M κ,steps M κ,rankIn M κ] := by
    intro j; fin_cases j
    exact i (ideals_mem d)
    exact i d.nodes_mem
    exact i (Subtower.opens_mem d.model.1 d.card.2.1.1)
    exact i d.tower.order.conditions
    exact i d.tower.order.order
    exact i d.steps_mem
    exact i d.cap
  have l := answer_club v hu c h (by
    intro x hx y _
    by_cases p : x ∈ ideals M κ ∧ y ∈ nodes M κ
    · have b := decide_open d p.1 p.2
      exact ⟨_,s b,fun _ _ => ⟨b,(decides_iff b).mpr rfl⟩⟩
    exact ⟨_,hx,fun a b => (p ⟨a,b⟩).elim⟩)
  apply l.mono
  intro a _ k D x e t y o
  obtain ⟨_,b,z⟩ := k _ x _ y
  obtain ⟨j,l⟩ := z e o
  exact (decides_iff j).mp l ▸ b

end
end UniversalDet.Foundations.Residual
