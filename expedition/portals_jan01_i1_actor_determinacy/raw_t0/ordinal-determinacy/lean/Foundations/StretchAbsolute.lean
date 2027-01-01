import Foundations.StretchTest

/-! The elementary-map test on a fixed graph has the same truth
value in each sufficiently high ZF rank. -/
namespace UniversalDet.Foundations.Stretch
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower
variable {M I J K L U V W D X Y A B C F G R S T a b x y z : Z}
variable {α β κ δ η ζ : Ord} {j : Z → Z} {ι : Type}
open OrdinalDefinition

section
variable {R' : Simulation.Rule}
theorem step_iff (t : ModelsZF (rankIn M η))
    (g : G ∈ rankIn M η) (x : X ∈ rankIn M η) (y : Y ∈ rankIn M η) :
    Simulation.Step (Simulation.op R') (rankIn M η) omegaZ G X Y ↔
      Simulation.Step (Simulation.op R') M omegaZ G X Y := by
  constructor
  · intro k n hn A _ a _ B _ b _ f h
    have u := t.trans _ g f
    have v := t.trans _ g h
    obtain ⟨i,rfl⟩ := omegaZ_cases hn
    obtain ⟨C,hc,c,hi,d,l,r⟩ := k _ hn _ (fst_in t.trans u) _ (snd_in t.trans u)
      _ (fst_in t.trans v) _ (snd_in t.trans v) f h
    exact ⟨_,low hc,_,low hi,d,Simulation.expand t.trans (Simulation.capacity t x).2.2.1 hc l,
      Simulation.expand t.trans (Simulation.capacity t y).2.2.1 hi r⟩
  intro k n hn A ha a ia B hb b ib f h
  obtain ⟨C,_,c,_,d,l,r⟩ := k _ hn _ (low ha) _ (low ia) _ (low hb) _ (low ib) f h
  have v := t.trans _ g d
  exact ⟨_,fst_in t.trans v,_,snd_in t.trans v,d,fun _ a => l _ (low a),fun _ a => r _ (low a)⟩

theorem relates_iff (t : ModelsZF (rankIn M η)) (g : G ∈ rankIn M η) (x : X ∈ rankIn M η) :
    Simulation.Relates (rankIn M η) omegaZ G X Y ↔ Simulation.Relates M omegaZ G X Y := by
  constructor
  · rintro ⟨a,b,c,d,e⟩
    refine ⟨a,b,c,?_,?_⟩
    · intro p _ q _ A _ B _ f h
      have u := t.trans _ g f
      have v := t.trans _ g h
      exact d _ (fst_in t.trans u) _ (snd_in t.trans u) _ (fst_in t.trans v) _ (snd_in t.trans v) f h
    intro n hn p hp f
    obtain ⟨i,rfl⟩ := omegaZ_cases hn
    obtain ⟨_,h,k⟩ := e _ hn _ (t.trans _ (Simulation.capacity t x).2.2.1 (Simulation.space hp f)) f
    exact ⟨_,low h,k⟩
  rintro ⟨a,b,c,d,e⟩
  refine ⟨a,b,c,fun _ i _ j _ k _ l => d _ (low i) _ (low j) _ (low k) _ (low l),?_⟩
  intro n hn p hp f
  obtain ⟨_,_,h,r⟩ := e _ hn _ (low hp) f
  exact ⟨_,snd_in t.trans (t.trans _ g h),h,r⟩

theorem test_iff (t : ModelsZF (rankIn M η))
    (g : G ∈ rankIn M η) (x : X ∈ rankIn M η) (y : Y ∈ rankIn M η) :
    Simulation.Test (rankIn M η) omegaZ G X Y ↔ Simulation.Test M omegaZ G X Y :=
  and_congr (relates_iff t g x) (and_congr
    (step_iff (R' := fun U i k p => Match U i k p Eq) t g x y) (and_congr
    (step_iff (R' := fun U i k p => Match U i k p (· ∈ ·)) t g x y) (and_congr
    (step_iff (R' := fun _ B _ p => p ∉ B) t g x y) (and_congr
    (step_iff (R' := fun _ B C p => p ∈ B ∧ p ∈ C) t g x y)
    (step_iff (R' := fun _ B _ p => ∃ q ∈ B, ∀ z ∈ p, z ∈ q) t g x y)))))
end

end
end UniversalDet.Foundations.Stretch
