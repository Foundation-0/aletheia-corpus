import Goldberg.ReadingLaws

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Foundations Construct Support.Names
variable {M N O : Z} {α β γ : Type} {n : ℕ} {R₀ R₁ : Z → Prop}
variable {p₀ q₀ : (α → Z) → Prop} {φ : Form (Fin 2)}
open OrdinalDefinition
variable {U₀ : Operation}
variable {ι : Type} {i' j' r' k' s' : ℕ}

open Literature.Game Literature.CodesAD
variable {v₆ : Fin 6 → Z} {p₆ : Form (Option (Fin 6))} {E₀ : Z → Prop}

variable {uₙ vₙ : Fin n → Z} {Fₙ : Fin n → Text}

open SuslinSelect
variable {ψ : Form (Fin 2)} {ε : Bool}

open Companion Stronger.Cone Boundary.ChoiceGame Literature.Propagation
variable {r₀ : Seat} {σ : Strat}

variable {f g : Z → Z}

theorem ReadingLaws.left (d : ReadingLaws D I P f) (a : A ⊆ I) (hs : strategyZ σ ∈ D)
    (win : ∀ q ∈ Game.replies D .first σ, ¬ Advances A (f (Game.side .first q))
      (f (Game.side .second q))) : ∃ x ∈ Cantor D, f x = A := by
  obtain ⟨c,old,k⟩ := d.beginAt σ hs
  have valid (q : Z) (l : q ∈ Game.replies D .first σ) : f (Game.side .first q) ⊆ A := by
    intro i y
    by_contra t
    exact win q l fun h => (t (h i y)).elim
  have s : f c ⊆ A := by
    intro i y
    obtain ⟨q,l,t⟩ := (k _ (d.domain _ old y)).mp y
    exact valid q l t
  refine ⟨_,old,ZFSet.ext fun i => ⟨fun h => s h,?_⟩⟩
  intro hi
  by_contra z
  obtain ⟨b,⟨t,v⟩,min⟩ := ZFSet.mem_wf.has_min {u : Z | u ∈ A ∧ u ∉ f c} ⟨_,hi,z⟩
  obtain ⟨y,r,rfl⟩ := d.onto (a t)
  obtain ⟨x,p,u⟩ := d.adjoin c old y r
  obtain ⟨q,l,h⟩ := against_one d.model p hs
  apply win q l
  rw [h]
  intro _
  constructor
  · intro j e
    exact ((u _ (d.domain _ p e)).mp e).elim (fun g => g.symm ▸ t) (fun g => s g)
  intro j hj w
  apply (u _ (a hj)).mpr
  rcases (d.ordinal.mem (a hj)).mem_trichotomous (d.ordinal.mem (a t)) with e|e|e
  · exact .inr (Classical.byContradiction fun b => min j ⟨hj,b⟩ e)
  · exact .inl e
  exact (v ((k _ (a t)).mpr ⟨_,l,w _ t e⟩)).elim

theorem ReadingLaws.right (d : ReadingLaws D I P f) (a : A ⊆ I) (hs : strategyZ σ ∈ D)
    (win : ∀ q ∈ Game.replies D .second σ, Advances A (f (Game.side .first q))
      (f (Game.side .second q))) : ∃ x ∈ Cantor D, f x = A := by
  obtain ⟨g,c,u,old,e,l⟩ := d.iterate σ hs
  let outcome := fun q => f (Game.side .second q)
  have step (i : Z) (hi : i ∈ I) (x : Z) (hx : x ∈ Cantor D) (eq : ev P x = i)
      (q : Z) (j : q ∈ Game.replies D .second σ) (b : Game.side .first q = g x) :
      outcome q ⊆ A ∧ CoversThrough A (outcome q) i := by
    induction i using ZFSet.mem_wf.induction generalizing x q with
    | h i ih =>
      have p := win q j
      rw [b] at p
      have sub : f (g x) ⊆ A := by
        intro z t
        obtain ⟨y,r,h,w,v,k,b'⟩ := (e _ hx _ (d.domain _ (old _ hx) t)).mp t
        rw [eq] at h
        exact (ih _ h (value d.cover.2.1 r) _ r rfl w v k).1 b'
      obtain ⟨h,r⟩ := p (fun _ y => sub y)
      refine ⟨fun _ y => h _ y,?_⟩
      intro j y le
      apply r j y
      intro v hv t
      have less : v ∈ i := le.elim (fun w => d.ordinal.mem_trans' t w hi) (fun w => w ▸ t)
      obtain ⟨z,m,n⟩ := d.onto (a hv)
      obtain ⟨w,h',k⟩ := against_two d.model (old _ m) hs
      apply (e _ hx _ (a hv)).mpr
      exact ⟨_,m,by rwa [n,eq],_,h',k,(ih _ less (a hv) _ m n _ h' k).2 _ hv (.inr rfl)⟩
  refine ⟨_,u,ZFSet.ext fun i => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨x,t,q,v,b,r⟩ := (l _ (d.domain _ u h)).mp h
    exact (step _ (value d.cover.2.1 t) _ t rfl _ v b).1 r
  intro h
  obtain ⟨x,t,p⟩ := d.onto (a h)
  obtain ⟨q,v,b⟩ := against_two d.model (old _ t) hs
  exact (l _ (a h)).mpr ⟨_,t,_,v,b,(step _ (a h) _ t p _ v b).2 _ h (.inr rfl)⟩

theorem ReadingLaws.complete (d : ReadingLaws D I P f) (ad : AD D)
    (a : A ∈ powers D I) : ∃ x ∈ Cantor D, f x = A := by
  obtain ⟨b,h⟩ := mem_powers.mp a
  rcases determines d.model ad (CodesAD.pred d.model b d.internal) with ⟨_,t,l⟩|⟨_,t,l⟩
  · exact d.left h t l
  exact d.right h t fun _ e => not_not.mp (l _ e)

end
end VerificationMaster.Goldberg
