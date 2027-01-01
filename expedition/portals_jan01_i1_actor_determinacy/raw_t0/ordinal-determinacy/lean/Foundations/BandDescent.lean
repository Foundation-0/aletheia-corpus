import Foundations.BandPool

/-! A descent test on the original full shifts. One may alternate
ordinary shifts, shifts from earlier models and identity steps.
Only the original graphs and the chosen marks must lie in the sample. -/
namespace UniversalDet.Foundations.Band
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}

structure Mark (C Q A : Z) : Prop where
  model : ModelsZFC Q
  base : A ∈ Q
  deep : Deep Q A
  value : A ∈ C

theorem Mark.active (c : Supply C) (u : Mark C Q A) (v : Mark C R B) (z : Mark C D X)
    (h : Copy.Shift Q R D I J j) (g : graphOn Q j ∈ C)
    (i : I ∈ A) (l : J ∈ B) (t : J ∈ X) (x : X ∈ j A) : Copy.Active C A B X I J := by
  have y := trim h u.base u.deep v.base v.deep i l
  have s : A ⊆ Q := fun _ r => u.model.1.trans _ u.base r
  have p : j A ⊆ D := fun _ r => z.model.1.trans _ (h.elem.maps u.base) r
  exact ⟨_,c.graph h.elem g u.base u.value,_,c.restrict g u.value s,y,x,
    (z.deep.restrict p).rich.closed,t⟩

variable {W' L' A' : ℕ → Z}

structure Descent (C : Z) (W L A : ℕ → Z) : Prop where
  marks : ∀ n, Mark C (W n) (A n)
  listed : ∀ n, L n ∈ C
  support : ∀ n, L n ∈ A n
  next : ∀ n, L n ∈ A (n+1)
  rich : ∀ n, Lift.Rich (W n) (L n)
  rises : ∀ i n, i < n → L i ∈ L n
  step : ∀ n, (W (n+1) = W n ∧ A (n+1) ∈ A n) ∨
    ∃ i ≤ n, ∃ I ∈ C, I ∈ A i ∧ (i < n → I ∈ L i) ∧
      ∃ j, graphOn (W i) j ∈ C ∧ Copy.Shift (W i) (W n) (W (n+1)) I (L n) j ∧ A (n+1) ∈ j (A i)

namespace Descent
variable (d : Descent C W' L' A')
include d

theorem recorded (c : Supply C) : Copy.Recorded C A' L' := by
  have s (n) : A' n ⊆ W' n := fun _ t => (d.marks n).model.1.trans _ (d.marks n).base t
  refine ⟨fun n => (d.marks n).value,d.listed,fun n => (d.marks n).deep.model,
    d.support,?_,d.rises,?_⟩
  · intro n
    have r := d.rich n
    exact ⟨r.level,fun _ a => r.closed _ (s n a),fun _ i _ a => r.subsets _ i _ (s n a)⟩
  intro n
  rcases d.step n with ⟨e,t⟩|⟨i,a,I,l,k,b,_,g,h,p⟩
  · have v : A' n ⊆ W' (n+1) := by rw [e]; exact s n
    exact .inl ⟨t,((d.marks (n+1)).deep.restrict v).rich.closed,d.next n⟩
  exact .inr ⟨_,a,_,l,b,(d.marks i).active c (d.marks n) (d.marks (n+1)) h g k
    (d.support n) (d.next n) p⟩

theorem impossible (m : ModelsZFC M) (s : Copy.Sample M C H T ρ) (c : Supply C)
    (x : W' 0 ∈ M) (y : Lift.Closed M (W' 0)) : False := by
  have v := d.marks 0
  exact Copy.Recorded.sampled s m (d.recorded c) (m.1.trans _ x v.base)
    (v.deep.rich.compose v.base v.model.1 y)

end Descent
end
end UniversalDet.Foundations.Band
