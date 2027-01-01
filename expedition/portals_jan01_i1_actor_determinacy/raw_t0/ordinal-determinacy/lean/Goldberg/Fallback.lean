import Goldberg.Recovery

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}
variable {h k : Z → Z}
variable {M N O : Z}
variable {r' s' t' u' : Z → Z}

theorem constant_at (h : a ∈ Cantor D) : ContinuousAt D A₀ (fun _ => a) :=
  ⟨Tm.const (mem_powers.mp h).1,fun _ _ _ => h,fun _ _ _ _ _ _ => Soon.all fun _ => Iff.rfl⟩

theorem DecideOn.choose (m : ModelsZF D) (s : DecideOn D A₀ p₀)
    {r : Z → Prop} (a : DecideOn D A₀ q₀) (b : DecideOn D A₀ r) :
    DecideOn D A₀ fun x => if p₀ x then q₀ x else r x := by
  apply DecideOn.iff ((s.and m a).or m (s.neg.and m b))
  intro x _ _
  split <;> tauto

theorem repair_test (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (q : Decodable D I P Q) (ib : IndexBook D I P G a)
    (t : Positive D A₀) (u : ContinuousAt D A₀ f) {p : Z → Z → Prop}
    (h : ∀ g, ContinuousAt D A₀ g → DecideOn D A₀ fun x => p x (g x)) :
    DecideOn D A₀ fun x => p x (repaired D I G a (f x)) := by
  apply DecideOn.iff ((bottom_test m dc ad q ib.tables t u).choose m (h f u)
    (h _ (constant_at ib.fallback)))
  intro x _ _
  unfold repaired
  split <;> rfl

def FoundTest (op : Z → Z → Z → Z → Z → Z → Prop) (D I P G a : Z) (f g : Z → Z) (x : Z) :=
  op D I (ev G (repaired D I G a (arg D (f x)))) (ev G (repaired D I G a (arg D (g x))))
    (ev P (param D (f x))) (ev P (param D (g x)))

theorem repaired_test (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (q : Decodable D I P Q) (ib : IndexBook D I P G a)
    (t : Positive D A₀) (u : ContinuousAt D A₀ f) (v : ContinuousAt D A₀ g)
    {op : Z → Z → Z → Z → Z → Z → Prop}
    (h : ∀ {f g h k}, ContinuousAt D A₀ f → ContinuousAt D A₀ g →
      ContinuousAt D A₀ h → ContinuousAt D A₀ k → DecideOn D A₀ fun z =>
        op D I (ev G (f z)) (ev G (g z)) (ev P (h z)) (ev P (k z))) :
    DecideOn D A₀ (FoundTest op D I P G a f g) := by
  unfold FoundTest
  apply repair_test m dc ad q ib t (u.col_k m 1)
    (p := fun x z => op D I (ev G z) (ev G (repaired D I G a (arg D (g x))))
      (ev P (param D (f x))) (ev P (param D (g x))))
  intro f' e
  apply repair_test m dc ad q ib t (v.col_k m 1)
    (p := fun x z => op D I (ev G (f' x)) (ev G z)
      (ev P (param D (f x))) (ev P (param D (g x))))
  intro g' b
  exact h e b (u.col_k m 2) (v.col_k m 2)

end
end VerificationMaster.Goldberg
