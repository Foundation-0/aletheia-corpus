import Foundations.AmbientTest
import Foundations.PovedaLevels
import Foundations.RangeCriterion

/-! A first-order test for a map of two full internal power sets.
It fixes the elements of the smaller rank and carries the distinguished
subset A to the specified subset B. -/
namespace UniversalDet.Foundations.Stretch
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower
variable {M I J K L U V W D X Y A B C F G R S T a b x y z : Z}
variable {α β κ δ η ζ : Ord} {j : Z → Z} {ι : Type}

def Maps (M w I A K B : Z) :=
  I ∈ K ∧ (∀ x ∈ A, x ∈ I) ∧ (∀ x ∈ B, x ∈ K) ∧
    ∃ X ∈ M, ∃ Y ∈ M, ∃ G ∈ M,
      Poveda.PowerStep M I X ∧ Poveda.PowerStep M K Y ∧
      (∀ x ∈ I, pair x x ∈ G) ∧ pair I K ∈ G ∧ pair A B ∈ G ∧
        Simulation.Test M w G X Y

theorem maps_code (w i a k b : ι) :
    Expressible (fun W v => Maps W (v w) (v i) (v a) (v k) (v b)) := by
  unfold Maps Poveda.PowerStep
  iterate 3 apply Expressible.conj (by firstOrder)
  iterate 3 apply Expressible.bound
  iterate 5 apply Expressible.conj (by firstOrder)
  apply Simulation.test_code

theorem small_mem (h : A ∈ M) (s : A ⊆ I) : A ∈ ambient M I :=
  mem_inter.mpr ⟨mem_powerset.mpr s,h⟩

theorem full (m : ModelsZF M) (i : I ∈ M) (a : A ∈ M) (k : K ∈ M) (b : B ∈ M)
    (t : I.IsTransitive) (u : K.IsTransitive) (h : Maps M omegaZ I A K B) :
    ∃ j : Z → Z, graphOn (ambient M I) j ∈ M ∧
      Elementary (fun _ => False) (ambient M I) (ambient M K) j ∧
      (∀ x ∈ I, j x = x) ∧ j I = K ∧ j A = B := by
  obtain ⟨l,s,r,X,hx,Y,hy,G,hg,d,e,f,g,p,q⟩ := h
  obtain rfl := (Poveda.power_iff m hx).mp d
  obtain rfl := (Poveda.power_iff m hy).mp e
  have c {Z' : Z} (z : Z' ∈ M) : Simulation.Complete M Z' := by
    refine ⟨m.empty,?_⟩
    intro n p hp _ a ha
    exact m.adjoin (m.ordered (natZ_mem m n) (m.trans _ z ha)) hp
  obtain ⟨j,v,elem,read⟩ := Simulation.sound m hx hy hg m.trans m.omega_mem (c hx) (c hy) q
  refine ⟨_,v,elem,?_,read _ (small_mem i (fun _ h => h)) _ (small_mem k (fun _ h => h)) g,
    read _ (small_mem a (fun _ h => s _ h)) _ (small_mem b (fun _ h => r _ h)) p⟩
  exact fun x h => read _ (Tower.lower m i t h) _ (Tower.lower m k u (u _ l h)) (f x h)

theorem trace (m : ModelsZF M) (i : I ∈ M) (a : A ∈ M) (k : K ∈ M) (b : B ∈ M)
    (t : I.IsTransitive) (u : K.IsTransitive) (h : Maps M omegaZ I A K B) : A = B ∩ I := by
  obtain ⟨j,_,e,f,_,r⟩ := full m i a k b t u h
  ext x
  have d (z : x ∈ I) : x ∈ A ↔ x ∈ B := by
    have q := e.mem (Tower.lower m i t z) (small_mem a (fun _ y => h.2.1 _ y))
    rwa [f x z,r] at q
  exact ⟨fun y => ⟨(d (h.2.1 _ y)).mp y,h.2.1 _ y⟩ |> mem_inter.mpr,
    fun y => (d (mem_inter.mp y).2).mpr (mem_inter.mp y).1⟩

end
end UniversalDet.Foundations.Stretch
