import Erdos1183.TerminalGiantAxis
import Erdos1183.TerminalRunBands
import Erdos1183.TerminalGiantRealize

/-! The finite numerical data for one dyadic step range, together
with a local ticket for a measured pair of sites in that range.
The cap K measures the maximal ratio of the giant threshold to the
unexpanded node length. -/

namespace Erdos1183.Terminal.Giant
open Finset Run
open scoped Classical

structure Scope where
  N : ℕ
  q : ℕ
  g : ℕ
  h : ℕ
  p : ℕ
  H : ℕ
  M : ℕ
  L : ℕ
  T : ℕ
  K : ℕ
  node : 0 < N
  width : 0 < M
  light : H ≤ T
  little : 0 < L
  coarse : M ≤ T+1
  factor : T+1 ≤ K*N
  scale : Scale g p q
  pool : q*(2*q)*(2*q) ≤ 2^g
  slots : q*(2*q)*(2*q)*(2*q)*2 < 2^g

namespace Scope

def E (σ : Scope) := σ.q*σ.T
def spread (σ : Scope) (ε : ℕ) :=
  Window.spreadCost σ.g σ.p σ.q σ.T (2*ε) σ.M σ.L
def menus (σ : Scope) :=
  Window.menuCost σ.g σ.p (σ.q*(2*σ.q)*(2*σ.q))
def pad (σ : Scope) := 2 + 2*(σ.q+1)*(2*σ.K)
def area (σ : Scope) :=
  (Nat.log 2 σ.N + 1) * ((2*σ.q+4)*(σ.menus*σ.menus*σ.pad))

theorem positive (σ : Scope) : 0 < σ.K := by
  have h := σ.factor
  by_contra! hn
  rw [Nat.eq_zero_of_le_zero hn,zero_mul] at h
  omega

end Scope

variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {J : Tree.Extension α} {wt : α → ℕ} {cw : β → ℕ} {σ : Scope}
variable {a z w j u v B : ℕ} {I R : Finset (α ⊕ β)}

structure Suitable (σ : Scope) (wt : α → ℕ) (β : Type*) [PartialOrder β] [Fintype β] : Prop where
  clock : (Giant.clock α β).Bound σ.q
  ext : Fintype.card β ≤ σ.q
  len : weight wt univ ≤ σ.N

structure Ticket (σ : Scope) (J : Tree.Extension α) (wt : α → ℕ) (cw : β → ℕ) where
  u : ℕ
  v : ℕ
  stable : Run.Stable J wt σ.H σ.M u v
  I : Finset (α ⊕ β)
  R : Finset (α ⊕ β)
  aligned : Aligned (clock α β) (combined wt cw) σ.T σ.h σ.p u v I R
  j : ℕ
  shift : j ≤ σ.M
  x : α ⊕ β
  hit : x ∈ changes (combined wt cw) σ.T I R
  top : ∀ y ∈ changes (combined wt cw) σ.T I R, combined wt cw y ≤ combined wt cw x

namespace Ticket

variable (e : Ticket σ J wt cw)

def first (a : ℕ) := a + weight (combined wt cw) e.I + e.j
def second (a : ℕ) := a + weight (combined wt cw) e.R + e.j
def X := combined wt cw e.x
def W := weight (combined wt cw) (changes (combined wt cw) σ.T e.I e.R)
def degree := Nat.log 2 (min e.X σ.N)
def Narrow (e : Ticket σ J wt cw) (B : ℕ) :=
  B ≤ min e.X σ.N ∧ min e.X σ.N < 2*B

theorem create (hb : Suitable σ wt β)
    (hs : Run.Stable J wt σ.H σ.M u v)
    (ha : Aligned (clock α β) (combined wt cw) σ.T σ.h σ.p u v I R)
    (hj : j ≤ σ.M)
    (hz : z = a + weight (combined wt cw) I + j)
    (hw : w = a + weight (combined wt cw) R + j)
    (hgap : z + σ.E < w) :
    ∃ e : Ticket σ J wt cw, e.first a = z ∧ e.second a = w := by
  have hn := ha.nonempty hb.clock hz hw hgap
  obtain ⟨x,hx,ht⟩ := exists_max_image _ (combined wt cw) hn
  exact ⟨⟨u,v,hs,I,R,ha,j,hj,x,hx,ht⟩,hz.symm,hw.symm⟩

theorem heavy : σ.T < e.X := (mem_changes.mp e.hit).1
theorem pos : 0 < e.X := (Nat.zero_le _).trans_lt e.heavy
theorem narrow : e.Narrow (2^e.degree) := band_log (lt_min e.pos σ.node)
theorem degree_le : e.degree ≤ Nat.log 2 σ.N := Nat.log_mono_right (min_le_right _ _)

theorem narrow_bound (hn : e.Narrow B) : σ.T+1 ≤ 2*σ.K*B := by
  have hh := hn.2
  have hu : min e.X σ.N ≤ 2*B := hh.le
  rw [show 2*σ.K*B = σ.K*(2*B) by ring]
  apply le_trans _ (Nat.mul_le_mul_left σ.K hu)
  rcases le_total e.X σ.N with h | h
  · rw [min_eq_left h]
    exact e.heavy.trans_le (Nat.le_mul_of_pos_left _ σ.positive)
  · rw [min_eq_right h]
    exact σ.factor

theorem major (hb : Suitable σ wt β) : e.X ≤ e.W ∧ e.W ≤ σ.q*e.X :=
  ⟨single_le_sum (f := combined wt cw) (fun _ _ => Nat.zero_le _) e.hit,
    cap_weight e.top ((card_le_card e.aligned.support).trans (hb.clock _))⟩

theorem close (hb : Suitable σ wt β) (a : ℕ) : Close e.W σ.E (e.first a) (e.second a) :=
  e.aligned.close hb.clock rfl rfl

end Ticket
end Erdos1183.Terminal.Giant
