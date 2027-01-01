import Continuum.DirectedRows
namespace CanonicalContinuum.Directed
noncomputable section
open ZFSet UniversalDet UniversalDet.Search.Code UniversalDet.Forcing
open UniversalDet.Iteration UniversalDet.Iteration.Frame
variable {P : Type*} [Preorder P] {T : Iteration.Frame UniversalDet.Ord P Z Z}
    {M V W H G F A Q S R : Z} {C : Frame.Coding M T} {a : Alphabet C}
    {i j κ η ρ : UniversalDet.Ord} {g : Set P}
    {t : P} {u : Set.Iio ρ → P}
local notation "I" => ρ.toZFSet

theorem project {L U : Z} (p : Projection L U A S)
    (j : A ⊆ Q) (k : Q ⊆ L)
    (inc : ∀ a ∈ Q, ∀ b ∈ Q, relates R a b → relates U a b)
    (down : ∀ a ∈ Q, ∀ b ∈ Q, relates U a b → relates R a b)
    (c : Closed M Q R ρ) : Closed M A S ρ := by
  intro F h f l
  have e : IsFunc I Q F := ⟨fun _ i => Coding.prod_sub (fun _ a => a) j (f.1 i),f.2⟩
  have d : Linked I Q R F := by
    intro i a n b x x' y y' u v
    have x₁ := (pair_mem_prod.mp (f.1 u)).2
    have y₁ := (pair_mem_prod.mp (f.1 v)).2
    obtain ⟨q,w,z,r,t,k⟩ := l i a n b x x₁ y y₁ u v
    exact ⟨q,w,z,j r,t,down _ (j r) _ x' (p.incl _ r _ x₁ k.1),
      down _ (j r) _ y' (p.incl _ r _ y₁ k.2)⟩
  obtain ⟨z,r,t⟩ := c F h e d
  obtain ⟨b,u,_,l,_⟩ := p.proj _ (k r)
  exact ⟨_,u,fun i a x m y => l x m (inc _ r _ (j m) (t i a x (j m) y))⟩

def Bounded (V A S : Z) (ρ : UniversalDet.Ord) :=
  ∀ X ∈ V, X ⊆ A → Limit.Packing.Lists V ρ.toZFSet X →
    (∀ p ∈ X, ∀ q ∈ X, ∃ r ∈ X, relates S r p ∧ relates S r q) →
    ∃ p ∈ A, ∀ q ∈ X, relates S p q

theorem bounded (m : ModelsZF V) (r : I ∈ V) (a : A.Nonempty) (c : Closed V A S ρ) :
    Bounded V A S ρ := by
  intro X x s h d
  by_cases e : X.Nonempty
  · obtain ⟨u,i,z,v⟩ := h
    obtain ⟨F,hf,f,t⟩ := Columns.total m r x e i z v
    have fn : IsFunc I A F := ⟨fun _ j => Coding.prod_sub (fun _ k => k) s (f.1 j),f.2⟩
    have l : Linked I A S F := by
      intro i _ j _ y _ w _ k q
      obtain ⟨z,l,u,p⟩ := d _ (pair_mem_prod.mp (f.1 k)).2 _ (pair_mem_prod.mp (f.1 q)).2
      obtain ⟨a,b,r⟩ := t _ l
      exact ⟨a,b,z,s l,r,u,p⟩
    obtain ⟨p,hp,b⟩ := c _ hf fn l
    refine ⟨p,hp,?_⟩
    intro y w
    obtain ⟨i,a,k⟩ := t _ w
    exact b _ a _ (s w) k
  obtain ⟨p,hp⟩ := a
  exact ⟨p,hp,fun q w => (e ⟨q,w⟩).elim⟩

end
end CanonicalContinuum.Directed

namespace CanonicalContinuum.Long
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Matrix CanonicalContinuum.Referee
noncomputable section
variable {M N V D K B X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ρ μ : UniversalDet.Ord} {ι : Type}
local notation "Λ" => κ.toZFSet
local notation "Κ" => ρ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {E₀ : Expanded} {L₀ : Language}
local notation "J₀" => E₀.carrier
local notation "K₀" => world V J₀ I
open CanonicalContinuum.Definition
variable {π : Z → Prop} {n : ℕ} {C : Z}
variable {C₁ C₂ D₁ D₂ q₁ q₂ c d e f g h w : Z}
local notation "Y₀" => lists V I X
variable {σ : Z → Z} {Δ : UniversalDet.Ord → Z} {θ : UniversalDet.Ord}
local notation "src" => rankIn V η
local notation "tgt" => rankIn V ν

variable {Ω : Cardinal.{0}}
local notation "V₀" => vonNeumann Ω.ord
open UniversalDet.Limit

variable {A₁ : ℕ → UniversalDet.Ord → Z} {F₁ R₁ : UniversalDet.Ord → UniversalDet.Ord}
local notation "D₀" => Δ 0
local notation "Good₀" => Limit.Good Ω Δ 0 A₁ F₁

variable {A₂ : ℕ → UniversalDet.Ord → Z} {φ ψ : Form (Fin 1)}
variable {S₁ S₂ : Stages.Series}

variable {s₀ s₁ : Presentation} {B₀ : UniversalDet.Ord → Prop}
variable {r₀ r₁ : Recurrence.Rule} {P₁ P₂ R₂ G₁ G₂ U₁ U₂ : Z}
open UniversalDet.Limit.Family

open UniversalDet.Successor
variable {Q T₁ : Z} {a₀ : Set Z}

local notation "S₀" => stages φ M
local notation "Sκ" => stages φ M κ


theorem cut_directed (w : Restores (pres φ) U M G P R)
    (l : ListsFrom M V ρ) (small : ρ < (S₀ 0).γ)
    (c : CutOrder (pres φ) M P R κ A S t) :
    Directed.Closed V A S ρ ∧ Directed.Bounded V A S ρ := by
  have s := (Counted.legal φ w.basis w.count).system
  obtain ⟨rfl,rfl⟩ := s.same w.present.union (Limit.laws w.present.order)
  have k := c.high
  have h : A ⊆ (Sκ).P := fun _ i =>
    s.below k (c.proj.sub i) (rankIn_iff.mp (c.union.small i)).2
  have u := w.present
  have g := (s.projection k).generic u.trans u.sep u.order
    (show M ⊆ U from fun _ j => u.trans _ u.ground j) u.generic
  have e := stage_directed w.basis w.count l.width small k g
  have a := Directed.project c.proj h (s.sub k)
    (fun _ _ _ _ => s.incl k) (fun _ a _ b => s.reflects k a b) e
  have z := Directed.lift l c.base.conditions a
  exact ⟨z,Directed.bounded l.outer.1 (l.sub l.width) ⟨_,c.top.1⟩ z⟩

end
end CanonicalContinuum.Long
