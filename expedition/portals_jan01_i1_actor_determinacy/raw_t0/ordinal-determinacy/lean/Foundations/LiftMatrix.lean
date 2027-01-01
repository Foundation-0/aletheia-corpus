import Foundations.LiftSeed

/-! Encode a binary predicate as a subset of I, using closure under
ordered pairs. Transfer elementary implications between such predicates
at two and three different seeds. -/
namespace UniversalDet.Foundations.Lift
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {P₁ P₂ P₃ : Z → Z → Prop}

def matrix (I : Z) (P : Z → Z → Prop) := filterPairs (prod I I) P

theorem matrix_iff (u : a ∈ I) (v : b ∈ I) : pair a b ∈ matrix I P₁ ↔ P₁ a b :=
  pair_filterPairs.trans (and_iff_right (pair_mem_prod.mpr ⟨u,v⟩))

theorem matrix_small (t : Level omegaZ I) (p : matrix I P₁ ∈ Q) :
    matrix I P₁ ∈ ambient Q I := by
  apply small_mem p
  intro z k
  unfold matrix filterPairs at k
  obtain ⟨_,a,_,b,rfl⟩ := mem_prod.mp (mem_sep.mp k).1
  exact t.2.2 _ a _ b

def Test (I : Z) (j : Z → Z) (a b : Z) (P : Z → Z → Prop) :=
  pair a b ∈ j (matrix I P)

namespace Scale
variable (d : Scale Q I R J j)
include d

theorem at_target (i : a ∈ J) : a ∈ j I := by rwa [d.image]

theorem flip (a' : a ∈ J) (b' : b ∈ J)
    (p : matrix I P₁ ∈ Q) (q : matrix I P₂ ∈ Q)
    (f : ∀ x ∈ I, ∀ y ∈ I, P₁ x y → P₂ y x) :
    Test I j a b P₁ → Test I j b a P₂ := by
  have c : Expressible (fun _ (v : Fin 3 → Z) =>
    ∀ x ∈ v 0, ∀ y ∈ v 0, pair x y ∈ v 1 → pair y x ∈ v 2) := by firstOrder
  have e := d.lift (v := ![I,matrix I P₁,matrix I P₂]) c (by
    intro i; fin_cases i; exact d.small; exact matrix_small d.dom p; exact matrix_small d.dom q)
  exact e.mp (fun _ x _ y t => (matrix_iff y x).mpr (f _ x _ y ((matrix_iff x y).mp t)))
    _ (d.at_target a') _ (d.at_target b')

theorem join (a' : a ∈ J) (b' : b ∈ J) (c' : c ∈ J)
    (p : matrix I P₁ ∈ Q) (q : matrix I P₂ ∈ Q) (r : matrix I P₃ ∈ Q)
    (f : ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I, P₁ x y → P₂ y z → P₃ x z) :
    Test I j a b P₁ → Test I j b c P₂ → Test I j a c P₃ := by
  have k : Expressible (fun _ (v : Fin 4 → Z) =>
    ∀ x ∈ v 0, ∀ y ∈ v 0, ∀ z ∈ v 0,
      pair x y ∈ v 1 → pair y z ∈ v 2 → pair x z ∈ v 3) := by firstOrder
  have e := d.lift (v := ![I,matrix I P₁,matrix I P₂,matrix I P₃]) k (by
    intro i; fin_cases i; exact d.small; exact matrix_small d.dom p; exact matrix_small d.dom q
    exact matrix_small d.dom r)
  exact e.mp (fun _ x _ y _ z t u =>
    (matrix_iff x z).mpr (f _ x _ y _ z ((matrix_iff x y).mp t) ((matrix_iff y z).mp u)))
    _ (d.at_target a') _ (d.at_target b') _ (d.at_target c')

theorem diag (a' : a ∈ J) (p : matrix I P₁ ∈ Q) {T : Z → Prop}
    (t : I.sep T ∈ Q) (h : ∀ x ∈ I, P₁ x x ↔ T x) :
    Test I j a a P₁ ↔ Large I j a T := by
  have c : Expressible (fun _ (v : Fin 3 → Z) =>
    ∀ x ∈ v 0, pair x x ∈ v 1 ↔ x ∈ v 2) := by firstOrder
  have e := d.lift (v := ![I,matrix I P₁,I.sep T]) c (by
    intro i; fin_cases i; exact d.small; exact matrix_small d.dom p; exact small_mem t sep_subset)
  exact e.mp (fun _ x => (matrix_iff x x).trans
    ((h _ x).trans (mem_sep.trans (and_iff_right x)).symm)) _ (d.at_target a')

end Scale
end
end UniversalDet.Foundations.Lift
