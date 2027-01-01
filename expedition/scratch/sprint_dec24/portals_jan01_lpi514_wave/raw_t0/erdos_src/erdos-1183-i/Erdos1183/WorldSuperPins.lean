import Erdos1183.PlaneSaved
import Erdos1183.WorldJoin
import Erdos1183.CleanLidStart

/-! At each physical site in the present epoch the old-hit record
and the fresh bits are read at the same time-J slow key. -/
namespace Erdos1183.World.Lid.Setup
open Finset Law Growth Growth.Time Word Near Near.Schedule Near.Remote Near.Remote.Plane
open scoped Classical
noncomputable section

variable {P : World} {S T L : Finset ℕ} {i j k l m n u A B D J x y : ℕ}
    {G Ω Ξ Y ι : Type*} [Fintype G] [DecidableEq G] (v : Setup P S L J n G)

abbrev History := Stack (P.KeysAt S J 0) v.slab
abbrev Extra := Cells (P.KeysAt S J 0) v.slab

def keyAt (P : World) (J : ℕ) (x : S) := P.phase.key S J 0 x

def owner : v.Extra → ℕ
  | .inl w => pickKey w
  | .inr z => pickKey z.2

def injR (ι : Type*) {γ : Type*} : γ ↪ ι ⊕ γ := ⟨Sum.inr,fun _ _ h => Sum.inr.inj h⟩

variable (s : Finset G) (p : World.Pins ι Y)

def add : World.Pins (ι ⊕ v.Extra) (Y × v.History) where
  field := Sum.elim p.field (fun _ => .mask J)
  home := Sum.elim p.home v.owner
  sign i x := .inl (p.sign i x)
  trial u l x := .inl (p.trial u l x)
  bits u x := if J ≤ u then
    if hx : x ∈ S then (v.plane.fresh s (keyAt P J ⟨x,hx⟩)).map (injR ι) else ∅
    else (p.bits u x).map (injL _)
  hit x u := if J ≤ u then
    if hx : x ∈ S then Prod.snd ⁻¹' (v.plane.hit s (keyAt P J ⟨x,hx⟩)) else Set.univ
    else Prod.fst ⁻¹' (p.hit x u)
  cost x u := if J ≤ u then Plane.cost J s else p.cost x u

private theorem unpack {W : Type} {D G : Type*} {Λ : G → Type*} [Fintype G]
    [DecidableEq G] [DecidableEq W] [∀ g, DecidableEq (Λ g)]
    {q : Plane W G Λ D J n} {F : Finset G} {w : W} {c : Cells W Λ}
    (h : c ∈ q.fresh F w) : c = .inl w ∨ ∃ g, c = q.cell w g := by
  rcases mem_insert.mp h with rfl|h
  · exact Or.inl rfl
  obtain ⟨g,_,rfl⟩ := mem_image.mp h
  exact Or.inr ⟨g,rfl⟩

theorem home {w : P.KeysAt S J 0} {c : v.Extra} (hc : c ∈ v.plane.fresh s w) :
    v.owner c = pickKey w := by
  rcases unpack hc with rfl|⟨g,rfl⟩ <;> rfl

theorem valid (h : p.Valid P S A B D J J) :
    (v.add s p).Valid P S A B D J (nextEpoch J) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact fun i hi hu x hx => h.signs.tag _ hi hu _ hx
  · exact fun i hi hu x hx y hy he => congrArg Sum.inl (h.signs.eq i hi hu x hx y hy he)
  · exact fun u hu ht l hl x hx => h.trials.tag _ hu ht _ hl _ hx
  · exact fun u hu ht l hl x hx y hy he => congrArg Sum.inl (h.trials.eq u hu ht l hl x hx y hy he)
  · intro u hu ht x hx b hb
    rcases lt_or_ge u J with hj|hj
    · simp only [add,ite_eq_right hj.not_ge] at hb
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hb
      exact h.masks.tag _ hu hj _ hx _ hz
    simp only [add,ite_eq_left hj,dite_eq_left hx] at hb
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hb
    rw [v.batch.at_epoch hj ht]
    refine ⟨rfl,?_⟩
    change P.phase.name J 0 (v.owner z) = P.phase.name J 0 x
    rw [v.home s hz]
    exact (pick_spec (keyAt P J (⟨x,hx⟩ : S))).2
  intro u hu ht x hx y hy he
  rcases lt_or_ge u J with hj|hj
  · obtain ⟨hb,hh⟩ := h.masks.eq _ hu hj _ hx _ hy he
    simp only [add,ite_eq_right hj.not_ge,hb,hh,and_self]
  have hh : keyAt P J (⟨x,hx⟩ : S) = keyAt P J (⟨y,hy⟩ : S) :=
    Subtype.ext (P.phase.lower hj le_rfl he)
  simp only [add,ite_eq_left hj,dite_eq_left hx,dite_eq_left hy,hh,and_self]

end
end Erdos1183.World.Lid.Setup
