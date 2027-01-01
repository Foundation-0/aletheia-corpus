import Erdos1183.TerminalRecords

/-! One step of the bounded denominator refinement. -/

namespace Erdos1183.Terminal

open Finset Tree
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {wt : α → ℕ} {S : Finset ℕ}
variable {d Q h g A T a e R j k : ℕ}
variable {B U C V I H W : Finset α} {F : Finset (Finset α)}

/-- The subdivision-independent numerical hypotheses of LOCAL. -/
structure Rules (wt : α → ℕ) (S : Finset ℕ) (d Q h g A T : ℕ) : Prop where
  pos : ∀ x, 0 < wt x
  dpos : 0 < d
  qpos : 0 < Q
  gpos : 0 < g
  hpos : 0 < h
  range : 4*h ≤ A
  qt : Q ≤ T
  big : Fintype.card α * 2 < 2^g
  levels : A+1 ≤ 2^g
  slope : 2*((g+1)*(32*g)*(20*Q*g)) ≤ T
  cap : Caps S d Q A

def Compatible (wt : α → ℕ) (B U : Finset α) (d Q h : ℕ) : Prop :=
  ∀ x ∈ U \ B, d ∣ Q*wt x ∧ Q*(Q*wt x) ≤ h*d

structure Stage (wt : α → ℕ) (S : Finset ℕ) (d Q h T : ℕ)
    (B U : Finset α) (a e R : ℕ) : Prop where
  valid : Valid B U
  compat : Compatible wt B U d Q h
  step : Step d Q e
  anchor : Anchor wt S B U a e R
  width : (Q - d/e + 1) * Q * T ≤ R

def need (h j : ℕ) : ℕ := 2^j * (2*h)

theorem need_mono (h : ℕ) (hjk : j ≤ k) : need h j ≤ need h k :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hjk)

theorem need_two (h j : ℕ) : 2*h ≤ need h j := by
  simpa [need] using need_mono h (Nat.zero_le j)

theorem need_half (h : ℕ) (hj : 0 < j) : 2 * need h (j-1) = need h j := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  simp [need,Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

omit [PartialOrder α] [Fintype α] in
theorem Compatible.sub (hc : Compatible wt B U d Q h) (hl : B ⊆ C) (hu : V ⊆ U) :
    Compatible wt C V d Q h := fun x hx => hc x (varying_sub hl hu hx)

omit [PartialOrder α] [DecidableEq α] in
theorem Rules.universe (hr : Rules wt S d Q h g A T) : Fintype.card α ≤ 2^g := by
  have := hr.big
  omega

omit [PartialOrder α] [DecidableEq α] in
theorem Rules.positive (hr : Rules wt S d Q h g A T) : 0 < T := hr.qpos.trans_le hr.qt

theorem Stage.width_base (s : Stage wt S d Q h T B U a e R) : Q*T ≤ R := by
  have hw := s.width
  rw [Nat.mul_assoc,Nat.succ_mul] at hw
  omega

theorem Stage.width_min (s : Stage wt S d Q h T B U a e R) (hr : Rules wt S d Q h g A T) :
    T ≤ R ∧ Q ≤ R := by
  have h := (Nat.le_mul_of_pos_left T hr.qpos).trans s.width_base
  exact ⟨h,hr.qt.trans h⟩

theorem Stage.small (s : Stage wt S d Q h T B U a e R) (hr : Rules wt S d Q h g A T) :
    Small wt B U e Q h := by
  intro x hx
  obtain ⟨hd,hb⟩ := s.compat x hx
  have hle := Nat.le_of_dvd (Nat.mul_pos hr.qpos s.step.pos) s.step.multiple
  refine ⟨s.step.weight hd,Nat.le_of_mul_le_mul_left ?_ hr.qpos⟩
  rw [Nat.mul_left_comm Q h e]
  exact hb.trans (Nat.mul_le_mul_left h hle)

/-- Data that can free Q equal-residue positions while keeping enough
of the original designated maxima for the next denominator. -/
structure Opening (wt : α → ℕ) (d Q h T e : ℕ) (B U I W : Finset α) : Prop where
  sub : W ⊆ U \ B
  anti : Anti W
  size : W.card = Q
  small : ∀ x ∈ W, wt x ≤ T*e
  residue : ∃ u, d ∣ Q*u ∧ ¬ e ∣ u ∧ ∀ x ∈ W, wt x ≡ u [MOD e]
  cost : (changes B U W I).card ≤ Q*T
  keep : ∃ H, Peaks wt d I H ∧ H ⊆ U \ B ∧
    need h (Q-d/e-1) ≤ H.card ∧ Apart H W

def ClosedAt (wt : α → ℕ) (d Q h T e : ℕ) (B U I : Finset α) : Prop :=
  ∀ W, ¬ Opening wt d Q h T e B U I W

theorem Stage.advance (s : Stage wt S d Q h T B U a e R) (hr : Rules wt S d Q h g A T)
    (hn : F.Nonempty) (ho : ∀ I ∈ F, Opening wt d Q h T e B U I W) :
    ∃ a' e' R', Stage wt S d Q h T (floorBox B W) (ceilBox U W) a' e' R' ∧
      Q-d/e' < Q-d/e ∧ Targets wt d (need h (Q-d/e')) (floorBox B W) (ceilBox U W) F := by
  obtain ⟨I,hi⟩ := hn
  have op := ho I hi
  obtain ⟨u,hu,hne,hres⟩ := op.residue
  have hst := s.step.refine hu
  have hlt := s.step.increase hr.dpos hr.qpos hu hne
  have hle := (hst.ratio hr.dpos hr.qpos).2.1
  have hdec : Q - d / Nat.gcd e u < Q-d/e := by omega
  have hanc := s.anchor.refined op.sub s.step.pos hr.qpos (s.step.weight hu)
    op.size hres op.small s.width_base
  refine ⟨_,_,_,⟨s.valid.free op.anti op.sub,s.compat.sub floor_sub ceil_sub,
    hst,hanc,?_⟩,hdec,?_⟩
  · have hd := Nat.mul_le_mul_right (Q*T)
      (show Q-d/Nat.gcd e u+1 ≤ Q-d/e by omega)
    have hb := s.width
    rw [Nat.mul_assoc,Nat.succ_mul] at hb
    have hv : 0 < e / Nat.gcd e u :=
      Nat.div_pos (Nat.le_of_dvd s.step.pos (Nat.gcd_dvd_left _ _)) hst.pos
    rw [Nat.mul_assoc]
    exact hd.trans ((show (Q-d/e)*(Q*T) ≤ R-Q*T by omega).trans
      (Nat.le_mul_of_pos_right _ hv))
  · intro J hj
    obtain ⟨H,hp,hs,hh,ha⟩ := (ho J hj).keep
    exact ⟨H,hp,ha.stays hs,(need_mono h (by omega)).trans hh⟩

end Erdos1183.Terminal
