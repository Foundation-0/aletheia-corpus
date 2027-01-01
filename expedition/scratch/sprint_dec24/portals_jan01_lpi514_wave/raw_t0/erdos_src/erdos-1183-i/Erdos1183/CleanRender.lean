import Erdos1183.CleanDesign
import Erdos1183.CleanCollision

/-!
A complete list uses only its own rows and tokens. Each active
occurrence gets one literal board with a predetermined shape.
-/
namespace Erdos1183.Near.Schedule
open Finset Law
open scoped Classical
noncomputable section

variable {ι τ M F γ Y : Type*} {κ : ℕ → ℕ → Type*}

structure Render (D : Design τ κ M F γ) (h : List τ) (Y ι : Type*) where
  board : ∀ (_ : Y) l j, Occurs h l j → D.active j → Board (D.size j) ι κ
  shape : ∀ y l j ho hj, (board y l j ho hj).toForm = D.form j hj

theorem along_iff {P : List τ → τ → Prop} {h : List τ} :
    Along P h ↔ ∀ l j, Occurs h l j → P l j := by
  induction h with
  | nil =>
    refine ⟨fun _ l j h => False.elim ?_,fun _ => trivial⟩
    obtain ⟨v,hv⟩ := h
    simp at hv
  | cons k h ih =>
    constructor
    · rintro ⟨h₁,h₂⟩ l j ⟨r,hr⟩
      cases r with
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at hr
        obtain ⟨rfl,rfl⟩ := hr
        exact h₂
      | cons m r =>
        have he : h = r ++ j::l := (List.cons.inj hr).2
        exact ih.mp h₁ l j ⟨r,he⟩
    · intro hp
      refine ⟨ih.mpr ?_,hp h k ⟨[],rfl⟩⟩
      rintro l j ⟨r,rfl⟩
      exact hp _ _ ⟨k::r,rfl⟩

namespace Render
variable {D : Design τ κ M F γ} {h : List τ}

def events (V : Render D h Y ι) (y : Y) (l : List τ) (j : τ) : Set (ι → Bool) :=
  if ho : Occurs h l j ∧ D.active j then (V.board y l j ho.1 ho.2).bad else ∅

variable [Fintype ι]

def scope (V : Render D h Y ι) (y : Y) (l : List τ) (j : τ) : Finset ι :=
  if ho : Occurs h l j ∧ D.active j then (V.board y l j ho.1 ho.2).scope else ∅

variable [DecidableEq M] [DecidableEq F] [DecidableEq ι]

structure Sound (V : Render D h Y ι) (p : Y → Bank ι) (c : Register γ Y) : Prop where
  wired : ∀ y l j ho hj, (V.board y l j ho hj).Wired (p y) c.startOf
  main : ∀ y l j ho hj, ∀ x z, (V.board y l j ho hj).sign x = (V.board y l j ho hj).sign z →
    (D.letters j).main x = (D.letters j).main z
  pair : ∀ y l j ho hj m k, Occurs l m k →
    Reflects (V.board y l j ho hj) (D.letters j) D.palette k (V.scope y m k)
  old : ∀ y l j ho hj, (D.hits l j hj).fresh → (D.form j hj).actual →
    (V.board y l j ho hj).Recorded (p y) c y (D.token j) (D.hits l j hj).main

variable [DecidableEq γ] [∀ u l, Fintype (κ u l)]
  {V : Render D h Y ι} {p : Y → Bank ι} {c : Register γ Y}

theorem Sound.charged (w : V.Sound p c) (y : Y) :
    Along (fun l j =>
      Reads (κ := fun _ => Bool) (V.scope y l j) (ind (V.events y l j)) ∧
      Evidence κ (p y) (priorScope (V.scope y) l) c.fees y
        (V.events y l j) (D.price l j) (D.sites l j)) h := by
  apply along_iff.mpr
  intro l j ho
  by_cases hj : D.active j
  · let a := V.board y l j ho hj
    have he : a.toForm = D.form j hj := V.shape _ _ _ _ _
    have hi : a.i = (D.form j hj).i := congrArg Form.i he
    have hf : a.Compatible (priorScope (V.scope y) l) (D.hits l j hj) := by
      rw [Design.hits,← hi]
      exact Palette.compatible (w.main _ _ _ _ _) (w.pair _ _ _ _ _)
    have hr := (w.wired y l j ho hj).justify (key := D.token j) (y := y)
      (c := c) hf (fun h₁ h₂ => w.old _ _ _ _ _ h₁ (he ▸ h₂))
    rw [scope,events,dite_eq_left ⟨ho,hj⟩,dite_eq_left ⟨ho,hj⟩,Design.price,Design.sites,
      dite_eq_left hj,dite_eq_left hj,← he]
    exact hr
  have hn : ¬ (Occurs h l j ∧ D.active j) := fun he => hj he.2
  rw [scope,events,dite_eq_right hn,dite_eq_right hn,Design.sites,dite_eq_right hj]
  exact ⟨fun x y _ => by simp [ind,cut],.unused _ (D.restored _ _)⟩

end Render
end
end Erdos1183.Near.Schedule
