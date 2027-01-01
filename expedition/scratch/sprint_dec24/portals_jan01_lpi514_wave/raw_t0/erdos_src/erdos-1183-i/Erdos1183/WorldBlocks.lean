import Erdos1183.WorldRole

/-! Geometric certificates for all ordinary table tests.
The partition works at any admissible earlier history. -/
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
variable {hist : List (P.Item S L)} {c : Cut} {r : Role} {D : Header}

set_option maxHeartbeats 800000 in
theorem certify (hd : (i,d,(n,c),k,r) ∈ v.classes hist) :
    Block v.plan hist (v.cell hist (i,d,(n,c),k,r)) (moment g.1) i Label := by
  let F := fun z : P.Item S L => z.val
  have hs := v.sectioned hd
  have hp := v.part hd
  have ht := v.tests hd
  obtain ⟨hb,hu⟩ := v.spare hd
  have he : group i ⊔ g.2 ≤ group i+1 := sup_le (Nat.le_succ _) hu
  cases r with
  | coarse =>
    refine .coarse hp ht (hs.coarse he hb) (P.mains F i n) ?_ ?_
    · exact fun x hx => main_align (F := F) (x := x) (hs.height _ hx) (hs.size _ hx)
    exact fun _ _ _ _ _ _ h => main_match h
  | promoted =>
    refine .promoted hp ht (hs.coarse he hb) (P.fasts F (group i) n) ?_ ?_
    · exact fun x hx => fast_align (F := F) (x := x) (hs.size _ hx)
    exact fun _ _ _ _ _ h => fast_match h
  | current =>
    have hl := v.current_prefix hd
    have hy : 0 < inventory i (moment g.1)*1 := by rw [mul_one];exact inventory_pos .. 
    refine .current hp ht (hs.direct (sup_le hl le_rfl) hy) hl hu
      (fun _ _ => rfl) (P.fasts F g.2 n) ?_ ?_
    · exact fun x hx => fast_align (F := F) (x := x) (hs.size _ hx)
    exact fun _ _ _ _ _ h => fast_match h
  | fresh =>
    refine .fresh hp ht (hs.fresh he hb (v.shared hd)) ?_
    intro q x hx
    exact (hs.size x (mem_filter.mp hx).1).trans (hs.in_class hx)
  | shortage =>
    have hl := v.short_prefix hd
    refine .shortage hp ht (hs.direct (sup_le le_rfl hl) (inventory_pos ..)) hs.positive
      hs.tier_step ?_
    intro x hx
    change (_:ℝ) ≤ (2:ℝ)^x.val.1.n * _
    rw [hs.size x hx]
    exact hs.cost

def catalog (hist : List (P.Item S L)) :
    Catalog v.plan hist (moment g.1) g.1 (Levy.net g.1) Header Label where
  classes := v.classes hist
  candidates := v.cell hist
  band := Prod.fst
  cover _ h := v.includes h hist
  bound := v.price hist
  slack _ h := v.slack h
  words := by
    rintro ⟨i,d,⟨n,c⟩,k,r⟩ hd
    exact v.certify hd
end Station
end World
end
end Erdos1183
