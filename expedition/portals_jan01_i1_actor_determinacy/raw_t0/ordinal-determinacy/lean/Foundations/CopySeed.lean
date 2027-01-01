import Foundations.HullShrink

/-! A comparison of two elementary images of Q. Agreement on tests
at single seeds implies agreement for arbitrary formulas at a seed. -/
namespace UniversalDet.Foundations.Copy
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}

theorem transfer [Fintype ι] {T : Z → (ι → Z) → Prop} (c : Expressible T)
    (e : Elementary (fun _ => False) Q D j) (q : Q.IsTransitive) (d : D.IsTransitive)
    {f : ι → Z} (h : InModel Q f) : T Q f ↔ T D (j ∘ f) := by
  obtain ⟨p,b⟩ := c
  exact (b _ q _ f h).symm.trans ((finite_transfer e p h).trans
    (b _ d _ _ (fun i => e.maps (h i))))

structure Frame (Q D Y I J : Z) (j k τ : Z → Z) : Prop where
  src : ModelsZF Q
  left : ModelsZF D
  right : ModelsZF Y
  base : I ∈ Q
  support : j I = J
  level : Level omegaZ J
  first : Elementary (fun _ => False) Q D j
  second : Elementary (fun _ => False) Q Y k
  maps : ∀ a ∈ J, τ a ∈ k I
  pairs : ∀ a ∈ J, ∀ b ∈ J, τ (pair a b) = pair (τ a) (τ b)
  test : ∀ a ∈ J, ∀ A ∈ ambient Q I, a ∈ j A ↔ τ a ∈ k A

abbrev One (ι : Type) := Z → (ι → Z) → Z → Prop

def Coded (T : One ι) :=
  ∀ {α : Type} (f : ι → α) (i : α), Expressible (fun W v => T W (v ∘ f) (v i))

theorem unary [Fintype ι] {T : One ι} (q : ModelsZF Q) (d : ModelsZF D)
    (e : Elementary (fun _ => False) Q D j) (i : I ∈ Q)
    (c : Coded T) {f : ι → Z} (h : InModel Q f) (b : a ∈ j I) :
    a ∈ j (I.sep (T Q f)) ↔ T D (j ∘ f) a := by
  have g : I.sep (T Q f) ∈ Q := AtSeed.sep (c some none) q i h
  have l : Expressible (fun W (v : Option (Option ι) → Z) =>
      ∀ a ∈ v none, a ∈ v (some none) ↔ T W (v ∘ some ∘ some) a) := by
    apply Expressible.boundedAll
    apply Expressible.iff (by firstOrder)
    exact c (some ∘ some ∘ some) none
  exact (transfer l e q.trans d.trans ((h.cons g).cons i)).mp
    (fun _ t => mem_sep.trans (and_iff_right t)) _ b

namespace Frame
variable (d : Frame Q D Y I J j k τ)
include d

theorem seed [Fintype ι] {T : One ι} (c : Coded T) {f : ι → Z} (h : InModel Q f) (b : a ∈ J) :
    T D (j ∘ f) a ↔ T Y (k ∘ f) (τ a) := by
  have i : a ∈ j I := by rwa [d.support]
  have s : I.sep (T Q f) ∈ Q := AtSeed.sep (c some none) d.src d.base h
  exact (unary d.src d.left d.first d.base c h i).symm.trans
    ((d.test _ b _ (small_mem s sep_subset)).trans
      (unary d.src d.right d.second d.base c h (d.maps _ b)))

end Frame
end
end UniversalDet.Foundations.Copy
