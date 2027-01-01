import Erdos1183.WorldMatch

/-! A single actual gate and name. Positivity of every possible
history is unnecessary, since the retained names use just the
admitted support. -/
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

def plot (P : World) (J : ℕ) (S L : Finset ℕ) (R : α → Record) (ν : Law α) :
    P.phase.Plot S (P.task J S L R) ν where
  path z := z.good.path
  fixed _ _ _ := rfl
  sites z := univ.image z.good.path.token
  contains z j := mem_image_of_mem _ (mem_univ _)
  bound z := by
    refine card_image_le.trans ?_
    rw [card_univ,Fintype.card_fin]
    change z.val.1.n ≤ 2^((z.val.1.i+1)^2)
    have hp := z.good.ipos
    exact (length_bits z.sizes.2).mono (by nlinarith)

structure Station (P : World) (J : ℕ) (S L : Finset ℕ) (R : α → Record)
    (ν : Law α) (g : Near.Schedule.Slot) (K : P.KeysAt S g.1 g.2) : Prop where
  batch : P.Batch J S L
  listed : g ∈ (P.task J S L R).slots
  legal : ∀ x, 0 < ν.mass x → (R x).Legal P S

namespace Station
variable (v : Station P J S L R ν g K)

abbrev plan := (P.plot J S L R ν).atlas.design (v.batch.fit R) v.listed K

def live (v : Station P J S L R ν g K) (z : P.Item S L) := v.plan.active z

theorem via (hz : v.live z) : ∃ j : Fin z.val.1.n, z.good.path.key g.1 g.2 j = K := by
  letI : DecidableEq (P.KeysAt S g.1 g.2) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨j,_,hj⟩ := mem_image.mp hz.2.1
  exact ⟨j,hj⟩

def pivot (z : P.Item S L) : ℕ := if h : v.live z then (v.via h).choose.val else 0

theorem within (hz : v.live z) : v.pivot z < z.val.1.n := by
  rw [pivot,dite_eq_left hz]
  exact (v.via hz).choose.isLt

theorem reading (hz : v.live z) :
    P.phase.name g.1 g.2 (z.val.1.point (v.pivot z)) = K.val := by
  rw [pivot,dite_eq_left hz]
  exact congrArg Subtype.val (v.via hz).choose_spec

theorem basic (hz : v.live z) :
    z.val.1.i ≤ g.1 ∧ (z.val.1.i < g.1 →
      group z.val.1.i ≤ g.2 ∧ g.2 ≤ group z.val.1.i+1) := hz.2.2

theorem identified (hz : v.live z) (hq : v.live q) (hi : z.val.1.i = q.val.1.i)
    (hn : z.val.1.n = q.val.1.n) (hc : z.val.2 = q.val.2)
    (hs : ∀ j < z.val.1.n, P.Sight (exacted J) (group z.val.1.i ⊔ g.2)
      (z.val.1.point j) (q.val.1.point j)) : z = q := by
  apply Machine.unique hz.1 hq.1
  intro x hx
  exact v.batch.same_bad v.listed (v.legal _ hx) hi hn hc (v.basic hz).1
    (fun h => ((v.basic hz).2 h).1) hs
end Station
end World
end
end Erdos1183
