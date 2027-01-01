import Foundations.CopyValues

/-! The map matching the values of all representatives preserves
arbitrary formulas, with no bound on quantifier complexity. -/
namespace UniversalDet.Foundations.Copy
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}

def Satisfy (p : Form (Fin n)) (M : Z) (v w : Fin n → Z) :=
  ∃ B ∈ M, ∃ u, InModel B u ∧ (∀ i, pair (w i) (u i) ∈ v i) ∧ Holds M p u

theorem satisfy_code (p : Form (Fin n)) : Block.Code (Satisfy p) := by
  intro β f g
  unfold Satisfy
  apply Expressible.bound
  apply Block.exists_tuple (R := fun M r u =>
    (∀ i, pair (r (some (g i))) (u i) ∈ r (some (f i))) ∧ Holds M p u)
  intro γ v u
  apply Expressible.conj
  · apply finite_all
    intro i
    firstOrder
  exact Forcing.pure_expr p u

theorem satisfy_iff (m : ModelsZF M) (p : Form (Fin n))
    {v w u : Fin n → Z} (h : InModel M u)
    (f : ∀ i, UniqueValues (v i)) (g : ∀ i, pair (w i) (u i) ∈ v i) :
    Satisfy p M v w ↔ Holds M p u := by
  constructor
  · rintro ⟨_,_,a,_,b,k⟩
    rwa [show a = u from funext fun i => f i (b i) (g i)] at k
  intro l
  obtain ⟨_,i,r⟩ := bounded_tuple m h
  exact ⟨_,i,_,r,g,l⟩

theorem Frame.elementary (d : Frame Q D Y I J j k τ) (g : Generates Q D J j)
    (h : ∀ x ∈ D, σ x ∈ Y ∧ Matches Q J j k τ x (σ x)) :
    Elementary (fun _ => False) D Y σ := by
  refine ⟨fun _ i => (h _ i).1,?_⟩
  intro n p v r
  choose f a b w c l using fun i => g _ (r i)
  have t := d.compare (satisfy_code p) a c
  have u := satisfy_iff d.left p (v := j ∘ f) (w := w) r
    (fun i => d.first.unique d.src.trans d.left.trans (a i) (b i)) l
  have z := satisfy_iff d.right p (v := k ∘ f) (w := τ ∘ w)
    (u := σ ∘ v) (fun i => (h _ (r i)).1)
    (fun i => d.second.unique d.src.trans d.right.trans (a i) (b i))
    (fun i => (h _ (r i)).2 _ (a i) _ (c i) (l i))
  exact u.symm.trans (t.trans z)

end
end UniversalDet.Foundations.Copy
