import Erdos1183.CleanDesign
import Erdos1183.CleanIncidence

/-!
The five scalar estimates correspond to a partition of the active
candidate rows determined entirely by the disclosed positions. An
old row can use the fine estimate only after disclosing five sites
at the tested prefix. A promotion needs them only at its origin.
-/
namespace Erdos1183.Near.Schedule
open Finset
open scoped Classical
noncomputable section

inductive Role
  | fresh | shortage | coarse | current | promoted
deriving DecidableEq

instance : Fintype Role where
  elems := {.fresh,.shortage,.coarse,.current,.promoted}
  complete r := by cases r <;> simp

variable {s n i l : ℕ} {κ : ℕ → ℕ → Type*}
  {τ M F γ : Type*} {P : Palette τ M F} {h : List τ}
  {r : Symbols s M F} {a : Form s κ} {H : Hits s}

def Hits.role (H : Hits s) (a : Form s κ) : Role :=
  if H.fresh then
    if a.actual then .fresh else .shortage
  else if a.i = a.t then .coarse
  else if H.few (group a.i) then .coarse
  else if group a.i < a.h ∧ H.few a.h then .promoted else .current

theorem Hits.paid_fresh (he : H.role a = .fresh) :
    H.price a = .fresh (a.A a.i) s := by
  unfold Hits.role at he
  unfold Hits.price
  split_ifs at he ⊢
  rfl

theorem Hits.paid_short (he : H.role a = .shortage) :
    H.price a = .short (a.A a.i) a.i s := by
  unfold Hits.role at he
  unfold Hits.price
  split_ifs at he ⊢
  rfl

theorem Hits.paid_coarse (he : H.role a = .coarse) :
    ¬H.fresh ∧ (H.price a = .original (a.A a.i) a.i ∨
      H.price a = .now (a.A a.i) a.i a.i) := by
  unfold Hits.role at he
  have hf : ¬H.fresh := fun hh => by rw [ite_eq_left hh] at he; split at he <;> contradiction
  rw [ite_eq_right hf] at he
  refine ⟨hf,?_⟩
  rw [Hits.price,ite_eq_right hf]
  by_cases hi : a.i = a.t
  · rw [ite_eq_left hi,hi]; exact Or.inr rfl
  rw [ite_eq_right hi] at he ⊢
  by_cases hh : H.few (group a.i)
  · rw [ite_eq_left hh]; exact Or.inl rfl
  rw [ite_eq_right hh] at he
  split at he <;> contradiction

theorem Hits.paid_current (he : H.role a = .current) :
    a.i < a.t ∧ 5 ≤ (H.atLevel a.h).card ∧ H.price a = .now (a.A a.i) a.i a.t := by
  unfold Hits.role at he
  unfold Hits.price
  split_ifs at he ⊢
  have hi : a.i < a.t := lt_of_le_of_ne a.lower (by assumption)
  exact ⟨hi,H.fine a hi (by assumption) (by assumption),rfl⟩

theorem Hits.paid_promotion (he : H.role a = .promoted) :
    5 ≤ (H.atLevel (group a.i)).card ∧ H.price a = .raised (a.A a.i) a.i (a.t-a.i) := by
  unfold Hits.role at he
  unfold Hits.price
  split_ifs at he ⊢
  have hn : ¬H.few (group a.i) := by assumption
  exact ⟨Nat.lt_of_not_ge hn,rfl⟩

structure Align (u : Fin s → M) (v : Fin n → M) : Prop where
  matched : ∃ g : Fin s → Fin n, Function.Injective g ∧ ∀ j, v (g j) = u j

theorem Align.count [DecidableEq M] {u : Fin s → M} {v : Fin n → M}
    (hm : Align u v) (Z : Finset M) :
    (univ.filter fun j => u j ∈ Z).card ≤ (univ.filter fun j => v j ∈ Z).card := by
  obtain ⟨g,hg,he⟩ := hm.matched
  rw [← card_image_of_injective _ hg]
  apply card_le_card
  intro j hj
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
  exact mem_filter.mpr ⟨mem_univ _,by rw [he]; exact (mem_filter.mp hk).2⟩

variable [DecidableEq M] [DecidableEq F]

theorem Palette.main_defect {m : Fin n → M} (hm : Align r.main m)
    (hf : ¬ (P.hits i h r).fresh) : mainDefect m (P.oldSigns i h) := by
  rcases (P.hits i h r).main_repeat hf with he|he
  · left
    intro hinj
    obtain ⟨g,hg,hk⟩ := hm.matched
    exact he (fun j k h => hg (hinj (by rw [hk,hk,h])))
  exact Or.inr (he.trans (hm.count _))

theorem Palette.five_old {m : Fin n → F} (hm : Align (r.fast l) m)
    (hf : 5 ≤ ((P.hits i h r).atLevel l).card) : fiveOld m (P.oldLabels i l h) :=
  hf.trans (hm.count _)

end
end Erdos1183.Near.Schedule
