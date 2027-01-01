import Foundations.CopySeed

/-! Reduce finite lists of seeds to one seed by ordered pairing.
The original formulas can quantify over the entire model. -/
namespace UniversalDet.Foundations.Copy
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}
variable {β' : Type*} {γ : Type*}

def join (x y : γ) (w : Fin n → γ) : Fin (n+2) → γ := Fin.cases x (Fin.cases y w)

theorem join_comp (f : γ → β') (x y : γ) (w : Fin n → γ) :
    f ∘ join x y w = join (f x) (f y) (f ∘ w) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases <;> rfl

def fuse (T : Z → (ι → Z) → (Fin (n+2) → Z) → Prop)
    (M : Z) (v : ι → Z) (w : Fin (n+1) → Z) :=
  ∃ x ∈ M, ∃ y ∈ M, w 0 = pair x y ∧ T M v (join x y (w ∘ Fin.succ))

theorem fuse_code {T : Z → (ι → Z) → (Fin (n+2) → Z) → Prop}
    (c : Block.Code T) : Block.Code (fuse T) := by
  intro β f g
  unfold fuse
  iterate 2 apply Expressible.bound
  apply Expressible.conj (by firstOrder)
  apply Block.change (c (some ∘ some ∘ f)
    (join (some none) none (some ∘ some ∘ g ∘ Fin.succ)))
  intro W r
  rw [join_comp]
  rfl

def pack (w : Fin (n+2) → Z) : Fin (n+1) → Z :=
  Fin.cases (pair (w 0) (w 1)) (w ∘ Fin.succ ∘ Fin.succ)

theorem fuse_pack (T : Z → (ι → Z) → (Fin (n+2) → Z) → Prop)
    {v : ι → Z} {w : Fin (n+2) → Z} (h : InModel M w) :
    fuse T M v (pack w) ↔ T M v w := by
  have e : join (w 0) (w 1) (pack w ∘ Fin.succ) = w := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases <;> rfl
  constructor
  · rintro ⟨_,_,_,_,t,s⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp t
    rwa [e] at s
  exact fun s => ⟨_,h 0,_,h 1,rfl,by rwa [e]⟩

namespace Frame
variable (d : Frame Q D Y I J j k τ)
include d

theorem target (b : a ∈ J) : τ a ∈ Y :=
  d.right.trans _ (d.second.maps d.base) (d.maps _ b)

theorem source (b : a ∈ J) : a ∈ D :=
  d.left.trans _ (d.support ▸ d.first.maps d.base) b

theorem many [Fintype ι] {T : Z → (ι → Z) → (Fin (n+1) → Z) → Prop}
    (c : Block.Code T) {f : ι → Z} (h : InModel Q f) {w : Fin (n+1) → Z} (g : InModel J w) :
    T D (j ∘ f) w ↔ T Y (k ∘ f) (τ ∘ w) := by
  induction n with
  | zero =>
    let U : One ι := fun W v a => T W v (fun _ => a)
    have u : Coded U := fun f a => c f (fun _ => a)
    have e : (fun _ : Fin 1 => w 0) = w := by funext i; fin_cases i; rfl
    have t : (fun _ : Fin 1 => τ (w 0)) = τ ∘ w := by funext i; fin_cases i; rfl
    have r := d.seed u h (g 0)
    unfold U at r
    rwa [e,t] at r
  | succ n ih =>
    have b : InModel J (pack w) := by
      intro i
      cases i using Fin.cases with
      | zero => exact d.level.2.2 _ (g 0) _ (g 1)
      | succ i => exact g _
    have q : τ ∘ pack w = pack (τ ∘ w) := by
      funext i
      cases i using Fin.cases with
      | zero => exact d.pairs _ (g 0) _ (g 1)
      | succ i => rfl
    have r := ih (fuse_code c) b
    rw [q] at r
    exact (fuse_pack T (fun i => d.source (g i))).symm.trans
      (r.trans (fuse_pack T (fun i => d.target (g i))))

theorem compare [Fintype ι] {T : Z → (ι → Z) → (Fin n → Z) → Prop}
    (c : Block.Code T) {f : ι → Z} (h : InModel Q f) {w : Fin n → Z} (g : InModel J w) :
    T D (j ∘ f) w ↔ T Y (k ∘ f) (τ ∘ w) := by
  let U := fun M v (r : Fin (n+1) → Z) => T M v (r ∘ Fin.succ)
  have u : Block.Code U := fun f r => c f (r ∘ Fin.succ)
  apply d.many u h (w := Fin.cases omegaZ w)
  intro i
  cases i using Fin.cases with
  | zero => exact d.level.1
  | succ i => exact g i

end Frame
end
end UniversalDet.Foundations.Copy
