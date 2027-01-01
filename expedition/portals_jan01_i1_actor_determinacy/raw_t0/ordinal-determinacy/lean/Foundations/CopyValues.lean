import Foundations.CopyTuple

/-! Each value of the left shift has a representative with an
internal single-valued graph. The right value is independent of the
choice of representative and preserves all such evaluations. -/
namespace UniversalDet.Foundations.Copy
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}

def Generates (Q D J : Z) (j : Z → Z) := ∀ x ∈ D,
  ∃ F ∈ Q, UniqueValues F ∧ ∃ a ∈ J, pair a x ∈ j F

def Matches (Q J : Z) (j k τ : Z → Z) (x y : Z) :=
  ∀ F ∈ Q, ∀ a ∈ J, pair a x ∈ j F → pair (τ a) y ∈ k F

namespace Frame
variable (d : Frame Q D Y I J j k τ)
include d

theorem move (f : F ∈ Q) (i : a ∈ J) (h : pair a x ∈ j F) :
    ∃ y ∈ Y, pair (τ a) y ∈ k F := by
  let T : One (Fin 1) := fun M v a => ∃ z ∈ M, pair a z ∈ v 0
  have c : Coded T := by intro β v a; unfold T; firstOrder
  exact (d.seed c (f := fun _ => F) (fun _ => f) i).mp
    ⟨_,snd_in d.left.trans (d.left.trans _ (d.first.maps f) h),h⟩

theorem match_all (f : F ∈ Q) (u : UniqueValues F) (i : a ∈ J)
    (h : pair a x ∈ j F) (l : pair (τ a) y ∈ k F) : Matches Q J j k τ x y := by
  let T := fun (M : Z) (v w : Fin 2 → Z) =>
    ∃ z ∈ M, pair (w 0) z ∈ v 0 ∧ pair (w 1) z ∈ v 1
  have c : Block.Code T := by intro β v w; unfold T; firstOrder
  intro G g b t p
  have e := d.compare c (f := ![F,G]) (by intro n; fin_cases n; exact f; exact g)
    (w := ![a,b]) (by intro n; fin_cases n; exact i; exact t)
  obtain ⟨_,_,r,s⟩ := e.mp ⟨_,snd_in d.left.trans (d.left.trans _ (d.first.maps f) h),h,p⟩
  obtain rfl := d.second.unique d.src.trans d.right.trans f u l r
  exact s

theorem matching (g : Generates Q D J j) (i : x ∈ D) :
    ∃ y ∈ Y, Matches Q J j k τ x y := by
  obtain ⟨_,f,u,_,b,r⟩ := g _ i
  obtain ⟨_,l,s⟩ := d.move f b r
  exact ⟨_,l,d.match_all f u b r s⟩

theorem unique (g : Generates Q D J j) (i : x ∈ D)
    (h : Matches Q J j k τ x y) (t : Matches Q J j k τ x z) : y = z := by
  obtain ⟨_,f,u,_,b,r⟩ := g _ i
  exact d.second.unique d.src.trans d.right.trans f u (h _ f _ b r) (t _ f _ b r)

theorem same_seed (g : Generates Q D J j) (i : a ∈ J)
    (h : Matches Q J j k τ a y) : y = τ a := by
  apply d.unique g (d.source i) h
  intro F f b l r
  let T := fun (_ : Z) (v : Fin 1 → Z) (w : Fin 2 → Z) => pair (w 0) (w 1) ∈ v 0
  have c : Block.Code T := by intro β v w; unfold T; firstOrder
  exact (d.compare c (f := fun _ => F) (fun _ => f) (w := ![b,a])
    (by intro n; fin_cases n; exact l; exact i)).mp r

theorem commute (g : Generates Q D J j) (i : x ∈ Q)
    (h : Matches Q J j k τ (j x) y) : y = k x := by
  apply d.unique g (d.first.maps i) h
  intro F f a l r
  let T : One (Fin 2) := fun _ v a => pair a (v 0) ∈ v 1
  have c : Coded T := by intro β v a; unfold T; firstOrder
  exact (d.seed c (f := ![x,F]) (by intro n; fin_cases n; exact i; exact f) l).mp r

end Frame
end
end UniversalDet.Foundations.Copy
