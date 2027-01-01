import Erdos1183.CleanLidGuard
import Erdos1183.CleanLidSurvive
import Erdos1183.WorldKeep

/-!
Opening a batch preserves all earlier physical data and gives
the complete entrance condition for the ordinary pass.
-/
namespace Erdos1183.World.Lid.Setup
open Finset Law Near Near.Schedule Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {S L : Finset ℕ} {J n t g : ℕ} {G Ω : Type*}
    [Fintype G] (v : Setup P S L J n G) (r : Record) (y : v.Draws)

theorem write_before (ht : t ≤ J) : (v.write r y).before g t = r.before g t := by
  have he : ((v.write r y).before g t).super = (r.before g t).super := by
    funext u x
    by_cases hu : u < t
    · simp only [Record.before,ite_eq_left hu,v.old _ _ (hu.trans_le ht).ne]
    simp only [Record.before,ite_eq_right hu]
  exact congrArg (fun b => Record.mk r.base (r.before g t).signBit b (r.before g t).trial) he

theorem write_shift (ht : t ≤ J) (x : ℕ) : (v.write r y).shift P g t x = r.shift P g t x := by
  refine congrArg₂ Bool.xor rfl (blend_congr ?_)
  intro u hu
  obtain ⟨hl,hu⟩ := mem_Ico.mp hu
  exact v.prefix_mask _ _ ((epoch_le hl).trans_lt (hu.trans_le ht)) _

theorem write_amount (ht : t ≤ J) (q : Ray) (c : Cut) :
    (v.write r y).amount P q c t = r.amount P q c t := by
  have he : (v.write r y).bandWord P q.i t = r.bandWord P q.i t :=
    funext (v.write_shift r y ht)
  rw [Record.amount,Record.amount,he]

theorem write_seal {q : Ray} (ht : sign P.B q.i ≤ J) (hh : r.Seal P q) :
    (v.write r y).Seal P q :=
  hh.transfer (fun _ _ => v.write_shift r y ht _) (fun _ _ => rfl)

theorem write_holds (z : P.Item S L) (h : r.Holds P z.val J) :
    (v.write r y).Holds P z.val J := by
  have hi : epoch P.B z.val.1.i ≤ J := (epoch_le z.good.active).trans h.later.le
  apply h.keep z.scale (fun _ => v.incoming _ _ hi _)
  intro u hl hu l _ j
  have ht := (epoch_le ((epoch_gt ..).trans_le hl)).trans_lt hu
  rw [Record.gates,Record.gates,v.old _ _ ht.ne]
  rfl

variable [DecidableEq G] [Fintype Ω]
    {v} {R : Ω → Record} {μ : Law Ω} {k : v.First Ω} {ρ : Law (Ω × v.Draws)}

theorem Passed.admitted (h : v.Passed k R μ ρ)
    (hw : ∀ x, 0 < μ.mass x → (R x).Legal P S)
    (ho : ∀ x, 0 < μ.mass x → ∀ z : P.Item S L, z.val.1.i < J → (R x).Holds P z.val J) :
    (P.task J S L (v.next R)).admitted ρ := by
  refine admitted_at (fun _ ha => h.legal hw ha) (v.fresh h hw) ?_
  intro a ha z hz
  have he := Remote.Plane.Kernel.Success.support h (x := a.1) (y := a.2) ha
  exact v.write_holds _ _ z (ho _ he.1 z hz)

end
end Erdos1183.World.Lid.Setup
