import Foundations.CopySample

/-! No continuously descending system whose data have a countable
listing in the enclosing model. The individual models in the system
need not be countable. -/
namespace UniversalDet.Foundations.Copy
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}
open Limit.Packing
variable {W' L' P' : ℕ → Z} {f : ℕ → Z → Z} {m' : ℕ}

structure Recorded (B : Z) (W L : ℕ → Z) : Prop where
  models : ∀ n, W n ∈ B
  levels : ∀ n, L n ∈ B
  model : ∀ n, ModelsZFC (W n)
  support : ∀ n, L n ∈ W n
  rich : ∀ n, Lift.Rich (W n) (L n)
  rises : ∀ i n, i < n → L i ∈ L n
  step : ∀ n, Padding (W n) (W (n+1)) (L n) ∨
    ∃ i ≤ n, ∃ I ∈ B, (i < n → I ∈ L i) ∧ Active B (W i) (W n) (W (n+1)) I (L n)

namespace Recorded
variable (v' : Sample M B H T ρ)
include v'

theorem reflect (m : ModelsZF M) (w : ∀ n, W' n ∈ H) (l : ∀ n, L' n ∈ H)
    (h : Recorded B (ρ ∘ W') (ρ ∘ L')) : Line M W' L' := by
  have p (n) := (v'.elem.mem (l n) (w n)).mpr (h.support n)
  have z (n) := v'.model_of (w n) (h.model n)
  refine ⟨fun n => v'.old m (w n),z,fun n => v'.listed (w n),p,?_,
    fun i n a => (v'.elem.mem (l i) (l n)).mpr (h.rises i n a),?_⟩
  · intro n
    have e := restriction v'.elem v'.model.1.trans v'.trans (w n)
    exact (Copy.rich e (z n).1 (h.model n).1.trans (p n)).mpr (h.rich n)
  intro n
  rcases h.step n with b | ⟨i,a,I,j,k,D,x,ψ,g,f,y⟩
  · exact .inl (v'.padding (w n) (w (n+1)) (l n) (h.model n) b)
  obtain ⟨_,r,rfl⟩ := v'.contains _ j
  exact .inr ⟨i,a,_,fun u => (v'.elem.mem r (l i)).mpr (k u),
    v'.active m (w i) (w n) (w (n+1)) (l n) r x g f y⟩

theorem sampled (m : ModelsZFC M) (h : Recorded B W' L') (x : W' 0 ∈ M)
    (c : Lift.Closed M (W' 0)) : False := by
  choose w t e using fun n => v'.contains _ (h.models n)
  choose l i r using fun n => v'.contains _ (h.levels n)
  have d := h.model 0
  have a : ρ ∘ w = W' := funext e
  have b : ρ ∘ l = L' := funext r
  rw [← a,← b] at h
  rw [← e 0] at d x c
  exact (reflect v' m.1 t i h).impossible m (v'.replica m.1 (t 0) d x c)

omit v' in
theorem impossible (m : ModelsZFC M) (u : UnboundedSupercompacts M) (b : B ∈ M)
    (l : Lists M omegaZ B) (h : Recorded B W' L') (c : Lift.Closed M (W' 0)) : False := by
  obtain ⟨_,_,_,v⟩ := sample m u b l
  exact sampled v m h (m.1.trans _ b (h.models 0)) c

end Recorded
end
end UniversalDet.Foundations.Copy
