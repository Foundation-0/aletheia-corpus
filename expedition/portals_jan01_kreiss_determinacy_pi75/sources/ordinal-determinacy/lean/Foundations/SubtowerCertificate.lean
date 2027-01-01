import Foundations.SubtowerReflect

/-! A ground certificate for genericity of a restricted filter. -/
namespace UniversalDet.Foundations.Subtower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Poveda

def Certifies (M P R T Q X A : Z) :=
  Reflects P R Q ∧ (∀ x ∈ T, x ∈ Q) ∧ (∀ y ∈ X, ∀ z ∈ y, z ∈ X) ∧
  ∀ D ∈ M, Dense (fun p => p ∈ Q) (relates R) D →
    D ∈ X ∧ ∀ a ∈ A, D ∈ a → ∃ q ∈ D, Captures M a q

def certified (M P R K T : Z) := P.sep fun p =>
  ∃ X ∈ M, ∃ A ∈ M, p = pair X A ∧ ∃ Q ∈ K, Certifies M P R T Q X A

theorem certified_mem (m : ModelsZF M) (hp : P ∈ M) (hr : R ∈ M) (hk : K ∈ M) (ht : T ∈ M) :
    certified M P R K T ∈ M := by
  have c : Expressible (fun W (v : Option (Fin 4) → Z) =>
      ∃ X ∈ W, ∃ A ∈ W, v none = pair X A ∧ ∃ Q ∈ v (some 0),
        Certifies W (v (some 1)) (v (some 2)) (v (some 3)) Q X A) := by
    unfold Certifies Reflects Limit.OrderTest.Common Dense relates Captures Restricts
    firstOrder
  exact c.sep m hp ![K,P,R,T] (by
    intro i; fin_cases i; exact hk; exact hp; exact hr; exact ht)

theorem dense_restrict (d : D ∈ M) (Q R : Z) :
    Dense (fun p => p ∈ Q) (relates R) D ↔ D ∈ openSets M Q (induced R Q) := by
  rw [openSets_iff,and_iff_right d]
  constructor
  · intro a
    refine ⟨a.1,?_,fun x hx y hy h => a.2.2 x hx y hy (Successor.imposed.mp h).1⟩
    intro x hx
    obtain ⟨y,hy,k⟩ := a.2.1 x hx
    exact ⟨_,hy,Successor.imposed.mpr ⟨k,a.1 _ hy,hx⟩⟩
  intro a
  refine ⟨a.1,?_,fun x hx y hy h => a.2.2 x hx y hy
    (Successor.imposed.mpr ⟨h,hy,a.1 _ hx⟩)⟩
  intro x hx
  obtain ⟨y,hy,k⟩ := a.2.1 x hx
  exact ⟨_,hy,(Successor.imposed.mp k).1⟩

theorem certificate_generic (u : Run M κ g) (h : pair X A ∈ g) (hq : Q ∈ M)
    (t : Certifies M (space M κ) (Tower.order M κ) T Q X A) (n : (g ∩ Q).Nonempty) :
    Generic M Q (induced (Tower.order M κ) Q) (g ∩ Q) := by
  apply restricts_generic u.forcing u.gen hq t.1 n
  intro D hd
  have m := u.model
  have k := (openSets_iff.mp hd).1
  have e := (dense_restrict k _ _).mpr hd
  obtain ⟨d,f⟩ := t.2.2.2 D k e
  have hx := (u.parts h).1
  obtain ⟨C,c,l⟩ := contains_on m (low hx) d
  have z := u.both h (u.club hx c)
  obtain ⟨q,r,v,_⟩ := u.choose_hit z (fun _ a _ => t.2.2.1 _ a _) k
    (fun _ a => t.1.1 _ (e.1 _ a)) (fun _ a =>
      f _ (mem_inter.mp a).1 (l _ (mem_inter.mp a).2))
  exact ⟨_,r,v⟩

end
end UniversalDet.Foundations.Subtower
