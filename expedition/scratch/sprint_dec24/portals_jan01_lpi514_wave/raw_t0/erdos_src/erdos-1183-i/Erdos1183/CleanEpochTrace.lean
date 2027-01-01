import Erdos1183.CleanEpoch

/-!
A deterministic epoch transfer. Every initial row reads its own prior
edits inside Z, followed by the listed prefix tests and concrete
subsequent transitions. The conclusion is for the actual output word.
-/
namespace Erdos1183.Near.Schedule.Epoch
open Finset
open scoped Classical
noncomputable section

variable {J s i n h : ℕ} {R : ℝ} {κ : ℕ → ℕ → Type*} (p : Epoch s κ) {z : Word s}

def admitted (J i : ℕ) (R : ℝ) (z : Word s) :=
  quota J i s R 0 ≤ p.Z.card ∨ excess R i < (errors p.word z \ p.Z).card

def short (J i : ℕ) (R : ℝ) (z : Word s) (h : ℕ) :=
  (p.origin J i R).shortTest z (h+1) (p.key i h)

def finish (J i : ℕ) (R : ℝ) (z : Word s) :=
  (p.origin J i R).finalTest z (quotaErrors R i) (p.key i (group i))

def replay (i : ℕ) (R : ℝ) : Replay s (fun d h => κ (i+(d+1)) h) where
  key d := p.key (i+(d+1))
  x d := p.table (i+(d+1))
  allowance d := allowance (quotaErrors R i) d

def certified (J i : ℕ) (R : ℝ) (z : Word s) (n : ℕ) :=
  p.admitted J i R z ∧
  (∀ h < group i, p.table i h ∉ (p.short J i R z h).bad) ∧
  p.table i (group i) ∉ (p.finish J i R z).bad ∧
  (p.replay i R).checked z 0 (p.origin J i R).initial (p.span i R (i+1) n)

theorem guards (hz : p.admitted J i R z)
    (hs : ∀ h < group i, p.table i h ∉ (p.short J i R z h).bad) :
    (p.origin J i R).guarded z (group i+1) := by
  intro j hj hc
  cases j with
  | zero => exact hz
  | succ j =>
    rw [p.mask_gate]
    exact Test.no_shortage (Test.pass (hs j (by omega)) hc)

theorem certify (v : Scale J i s R) (h : p.certified J i R z n) :
    allowance (quotaErrors R i) n < (errors (p.output J (i-J+1+n)) z).card := by
  obtain ⟨hz,hs,hf,hc⟩ := h
  have hm : (p.replay i R).allowance 0 ≤ (p.origin J i R).large := by
    change allowance (quotaErrors R i) 0 ≤ excess R i
    rw [allowance_zero]
    exact v.error_short
  have ht : (p.origin J i R).masks.trial (p.origin J i R).last =
      draw (p.key i (group i)) (p.table i (group i)) := rfl
  have he : p.table i (group i) ∉ ((p.origin J i R).finalTest z
      ((p.replay i R).allowance 0) (p.key i (group i))).bad := by
    change _ ∉ ((p.origin J i R).finalTest z (allowance (quotaErrors R i) 0) _).bad
    rw [allowance_zero]
    exact hf
  have ho : ordered (p.origin J i R).last (p.span i R (i+1) n) :=
    p.span_order (Nat.succ_pos _) (group_mono v.large.1 (Nat.le_succ _))
  have hh := Replay.entire hm (p.guards hz hs) ht he ho hc
  rw [p.span_size,zero_add,p.actual v.epoch] at hh
  exact hh

theorem retained (v : Scale J i s R) (h : p.certified J i R z n) :
    (quotaErrors R i:ℝ)/2 < ((errors (p.output J (i-J+1+n)) z).card:ℝ) :=
  (allowance_lower v.error_min n).trans (Nat.cast_lt.mpr (p.certify v h))

end
end Erdos1183.Near.Schedule.Epoch
