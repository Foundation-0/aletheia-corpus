import Continuum.HitFilter
namespace CanonicalContinuum.Intermediate
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}
local notation "X₀" => events M P R
local notation "L₀" => space M X₀

def signs : Z := {∅,omegaZ}

def Acts (P R K T L X Ω W Y B A b : Z) :=
  (∃ i ∈ K, HasCol P T i A ∧ (b = W ↔ i ∈ Y)) ∨
  (∃ D ∈ X, HasOpp P R D A ∧ ∃ a ∈ Ω, pair D a ∈ B ∧ (b = W ↔ a ≠ W)) ∨
  (∃ F ∈ L, HasUnion P F A ∧ (∀ D ∈ F, ∃ a ∈ Ω, pair D a ∈ B) ∧
    (b = W ↔ ∃ D ∈ F, pair D W ∈ B))

def Enters (P R K T L X Ω W Y B z : Z) :=
  ∃ A ∈ X, ∃ b ∈ Ω, z = pair A b ∧ Acts P R K T L X Ω W Y B A b

def rules (N M P R K T Y : Z) :=
  let X := events M P R
  let D := prod X signs
  filterPairs (prod (space N D) D) (Enters P R K T (space M X) X signs omegaZ Y)

local notation "Z₀" => prod X₀ signs

theorem signs_mem (m : ModelsZF M) : signs ∈ M := m.pair _ m.empty _ m.omega_mem

theorem label (h : Prop) : ∃ b ∈ signs, b = omegaZ ↔ h := by
  by_cases k' : h
  · exact ⟨omegaZ,by simp [signs],iff_of_true rfl k'⟩
  have n : (∅ : Z) ≠ omegaZ := by
    intro e
    exact notMem_empty _ (e.symm ▸ natZ_in_omega 0)
  exact ⟨∅,by simp [signs],iff_of_false n k'⟩

set_option maxHeartbeats 1000000 in
theorem rules_mem (m : ModelsZF N) (s' : M ⊆ N) (o : Base M P R)
    (k' : K ∈ M) (t' : T ∈ M) (y' : Y ∈ N) : rules N M P R K T Y ∈ N := by
  have a' := BaseFacts.event_mem o
  have d := m.product (s' a') (signs_mem m)
  have j' := m.product (m.power _ d) d
  have w : InModel N ![P,R,K,T,L₀,X₀,signs,omegaZ,Y] := by
    intro i; fin_cases i
    · exact s' o.order.conditions
    · exact s' o.order.order
    · exact s' k'
    · exact s' t'
    · exact s' (o.model.power _ a')
    · exact s' a'
    · exact signs_mem m
    · exact m.omega_mem
    · exact y'
  have e : Expressible (fun _ (u : Option (Option (Option (Fin 9))) → Z) =>
      Enters (u (some (some (some 0)))) (u (some (some (some 1))))
        (u (some (some (some 2)))) (u (some (some (some 3)))) (u (some (some (some 4))))
        (u (some (some (some 5)))) (u (some (some (some 6)))) (u (some (some (some 7))))
        (u (some (some (some 8)))) (u (some none)) (u none)) := by
    unfold Enters Acts HasCol HasOpp HasUnion; firstOrder
  obtain ⟨φ,h⟩ := e
  apply m.filter j' _ _ w φ
  intro x hx y hy z hz
  exact h _ m.trans (fun _ => False) _ (((w.cons (m.trans _ j' hz)).cons hx).cons hy)

theorem pair_rules (s' : B ∈ space N Z₀) (v : A ∈ X₀) (h : b ∈ signs) :
    pair B (pair A b) ∈ rules N M P R K T Y ↔ Acts P R K T L₀ X₀ signs omegaZ Y B A b := by
  unfold rules
  dsimp only
  rw [pair_filterPairs,and_iff_right (pair_mem_prod.mpr ⟨s',pair_mem_prod.mpr ⟨v,h⟩⟩)]
  refine ⟨?_,fun i' => ⟨_,v,_,h,rfl,i'⟩⟩
  rintro ⟨A',_,b',_,e,i'⟩
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  exact i'

theorem union_hit : Hit G (⋃₀ F) ↔ ∃ D ∈ F, Hit G D := by
  constructor
  · rintro ⟨p,h,u⟩
    obtain ⟨D,l,t'⟩ := mem_sUnion.mp u
    exact ⟨D,l,p,h,t'⟩
  rintro ⟨D,l,p,h,t'⟩
  exact ⟨p,h,mem_sUnion.mpr ⟨D,l,t'⟩⟩
end
end CanonicalContinuum.Intermediate
