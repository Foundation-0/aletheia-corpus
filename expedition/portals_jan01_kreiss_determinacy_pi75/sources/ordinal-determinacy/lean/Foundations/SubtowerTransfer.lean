import Foundations.SubtowerCertificate

/-! Pull the stationary set of self-generic samples back along the
small embedding, and verify its certificate in the ground model. -/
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

theorem capture_up (h : D ⊆ M) (k : Captures D a p) : Captures M a p := by
  obtain ⟨l,X,hx,A,ha,t⟩ := k
  exact ⟨l,_,h hx,_,h ha,t⟩

namespace Slice
variable {w : Focus M κ η ζ} (l : Slice w Q S)
include l

theorem contains (ht : T ∈ rankIn M η) (e : w.j T = T) (s : T ⊆ space M κ) :
    T ⊆ Q := by
  have c : Expressible (fun _ (v : Fin 2 → Z) => ∀ x ∈ v 0, x ∈ v 1) := by firstOrder
  have k : (∀ x ∈ T, x ∈ Q) ↔ (∀ x ∈ w.j T, x ∈ w.j Q) :=
    c.transfer w.e w.d.trans w.v.trans ![T,Q] (by intro i; fin_cases i; exact ht; exact l.carrier)
  rw [e,l.points] at k
  exact fun _ t => k.mpr (fun _ h => s h) _ t

theorem pull (ht : T ∈ rankIn M η) (e : w.j T = T) (s : T ⊆ space M κ)
    (hx : X ∈ rankIn M η) (ha : A ∈ rankIn M η) (t : (w.j X).IsTransitive)
    (z : ∀ D ∈ opens M κ, D ∈ w.j X) (u : ∀ a ∈ w.j A, Meets M (opens M κ) a) :
    Certifies M (space M κ) (Tower.order M κ) T Q X A := by
  refine ⟨l.reflects,fun _ h => l.contains ht e s h,?_,?_⟩
  · intro y hy b hb
    have i := w.d.trans _ hx hy
    have j := w.d.trans _ i hb
    exact (w.e.mem j hx).mpr (t _ ((w.e.mem i hx).mp hy) ((w.e.mem j i).mp hb))
  intro D hd d
  obtain ⟨j,k⟩ := l.opens_image ((dense_restrict hd _ _).mp d)
  refine ⟨(w.e.mem j hx).mpr (z _ k),?_⟩
  intro a h v
  have i := w.d.trans _ ha h
  obtain ⟨q,hq,r⟩ := u _ ((w.e.mem i ha).mp h) _ ((w.e.mem j i).mp v) k
  have c : Expressible (fun W (x : Fin 2 → Z) => ∃ q ∈ x 0, Captures W (x 1) q) := by
    unfold Captures Restricts
    firstOrder
  obtain ⟨p,hp,y⟩ := (c.transfer w.e w.d.trans w.v.trans ![D,a] (by
    intro b; fin_cases b; exact j; exact i)).mpr
      ⟨_,hq,capture_down w.v (w.v.trans _ (w.e.maps j) hq) r⟩
  exact ⟨_,hp,capture_up low y⟩

theorem below (m : ModelsZFC M) (sk : SupercompactIn M κ)
    (hx : X ∈ rankIn M η) (ha : A ∈ rankIn M η) (h : Positive M (w.j X) (w.j A))
    (t : (w.j X).IsTransitive) (hp : p ∈ Q) (v : ∀ a ∈ w.j A, Captures M a p) :
    relates (Tower.order M κ) (pair X A) p := by
  have a := (positive_map w.toReflectionMap hx ha).mpr h
  have x := rankIn_iff.mpr ⟨low hx,(rankIn_iff.mp hx).2.trans w.small⟩
  have q := a.condition m.1 sk x
  have c : Expressible (fun W (u : Fin 2 → Z) => Captures W (u 0) (u 1)) := by
    unfold Captures Restricts
    firstOrder
  have k (y) (hy : y ∈ A) : Captures M y p := by
    have i := w.d.trans _ ha hy
    have j := w.d.trans _ l.carrier hp
    apply capture_up low
    apply (c.transfer w.e w.d.trans w.v.trans ![y,p] (by
      intro z; fin_cases z; exact i; exact j)).mpr
    change Captures _ (w.j y) (w.j p)
    apply capture_down w.v (w.e.maps j)
    rw [(l.point hp).1]
    exact v _ ((w.e.mem i ha).mp hy)
  have i : X.IsTransitive := by
    intro y hy b hb
    have r := w.d.trans _ hx hy
    have j := w.d.trans _ r hb
    exact (w.e.mem j hx).mpr (t _ ((w.e.mem r hx).mp hy) ((w.e.mem j r).mp hb))
  have p' := (l.point hp).2
  obtain ⟨Y,_,B,rfl,_⟩ := unpack m.1 p'
  obtain ⟨y,hy⟩ := a.exists m (low hx)
  have r := fst_in i ((countable_parts (a.domain hy)).2 (k _ hy).1)
  exact (Tower.below m.1 q p').mpr ⟨i _ r,fun _ s => ((captures_iff m.1 p').mp (k _ s)).2⟩

end Slice

end
end UniversalDet.Foundations.Subtower
