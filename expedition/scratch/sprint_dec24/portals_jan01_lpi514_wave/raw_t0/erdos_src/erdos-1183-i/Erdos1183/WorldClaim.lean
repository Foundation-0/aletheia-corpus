import Erdos1183.WorldStage

/-! Every original site paying for old masks has a unique activation
and a unique underlying slow name within the complete list. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {α : Type*} {R : α → Record} {g : Near.Schedule.Slot}
  {z q : P.Item S L}
variable [Fintype α] {ν : Law α} {K : P.KeysAt S g.1 g.2}
namespace Station
variable (v : Station P J S L R ν g K)
variable {h l₀ m₀ : List (P.Item S L)} {x y : ℕ}

def Claim (h : List (P.Item S L)) (x i : ℕ) : Prop :=
  ∃ l₀ z, Occurs h l₀ z ∧ x ∈ v.plan.sites l₀ z ∧ z.val.1.i = i

def origin (h : List (P.Item S L)) (x : ℕ) : ℕ :=
  if hx : ∃ i, v.Claim h x i then hx.choose else 2

theorem listed_site (hx : x ∈ v.plan.sites l₀ z) :
    ∃ (hz : v.live z) (a : Fin z.val.1.n), z.val.1.point a = x ∧
    a ∉ (v.plan.hits l₀ z hz).main ∧ Function.Injective z.good.path.letters.main := by
  rw [Design.sites] at hx
  split at hx
  · next hz =>
    rw [Hits.sites] at hx
    split at hx
    · next h' =>
      obtain ⟨a,ha,he⟩ := mem_image.mp hx
      exact ⟨hz,a,he,(mem_sdiff.mp ha).2,not_not.mp h'.1.1⟩
    exact False.elim (notMem_empty _ hx)
  exact False.elim (notMem_empty _ hx)

theorem stale {τ M F : Type*} [DecidableEq M] [DecidableEq F]
    (p : Palette τ M F) (r : Symbols n M F) (l : List τ) (i : ℕ) (a : Fin n)
    (hs : r.main a ∈ p.oldSigns i l) : a ∈ (p.hits i l r).main :=
  mem_filter.mpr ⟨mem_univ _,hs⟩

theorem separated (hx : x ∈ v.plan.sites l₀ z) (hy : y ∈ v.plan.sites m₀ q)
    (ho : q ∈ l₀) (he : P.baseName x = P.baseName y) : False := by
  obtain ⟨hz,a,rfl,ha,_⟩ := v.listed_site hx
  obtain ⟨_,b,rfl,_⟩ := v.listed_site hy
  have hm : P.phase.main z.val.1.i (z.val.1.point a) =
      P.phase.main z.val.1.i (q.val.1.point b) :=
    P.phase.main_eq.mpr (Layout.plus_V (Layout.w_plus he _ _))
  apply ha
  apply stale v.plan.palette (v.plan.letters z) l₀ (v.plan.form z hz).i a
  exact named (S := fun q => (P.plot J S L R ν).palette.signs q z.val.1.i)
    (x := P.phase.main z.val.1.i (z.val.1.point a)) ⟨q,ho,(P.plot J S L R ν).member_main
    ((P.plot J S L R ν).contains q b) hm⟩

theorem within_one (hx : x ∈ v.plan.sites l₀ z) (hy : y ∈ v.plan.sites l₀ z)
    (he : P.baseName x = P.baseName y) : x = y := by
  obtain ⟨_,a,rfl,_,hin⟩ := v.listed_site hx
  obtain ⟨_,b,rfl,_⟩ := v.listed_site hy
  exact congrArg (fun k : Fin z.val.1.n => z.val.1.point k)
    (hin (P.phase.main_eq.mpr (Layout.plus_V (Layout.w_plus he _ _))))

end Station
end World
end
end Erdos1183
