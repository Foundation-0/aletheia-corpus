import Erdos1183.TreeSubtree
import Erdos1183.TreeStrategy

/-! Each crossing charge is transferred once to the first parent whose
child lies below its threshold. It suffices to check a per-parent budget
on the sum of these transfers. -/

namespace Erdos1183.Tree
open Finset
open scoped Classical BigOperators

variable {V ι : Type*} [Fintype V] {D : Flow V}

namespace Flow

noncomputable def restrict (P : V → Prop) (F : V → ℝ) (v : V) : ℝ := if P v then F v else 0

noncomputable def Acyclic.release (h : D.Acyclic) (P : V → Prop) (charge : V → ℝ) (v : V) :=
  if P v then 0 else D.out (restrict P (h.subtotal charge)) v

variable {P : V → Prop} {charge : V → ℝ}

theorem Acyclic.transfer (h : D.Acyclic) (hp : D.Closed P)
    (hc : ∀ v, ¬P v → charge v = 0) (v : V) :
    charge v + D.out (restrict P (h.subtotal charge)) v =
    restrict P (h.subtotal charge) v + h.release P charge v := by
  by_cases hv : P v
  · have he : D.out (restrict P (h.subtotal charge)) v = D.out (h.subtotal charge) v :=
      D.out_congr fun w hw => ite_eq_left (hp _ _ hv hw)
    rw [he,release,ite_eq_left hv,add_zero,restrict,ite_eq_left hv,← h.subtotal_eq]
  · rw [hc v hv,release,ite_eq_right hv]
    have he : restrict P (h.subtotal charge) v = 0 := ite_eq_right hv
    rw [he]

theorem Acyclic.total_release (h : D.Acyclic) (hp : D.Closed P)
    (hc : ∀ v, ¬P v → charge v = 0) (hr : ¬ P D.root) :
    D.total charge = D.total (h.release P charge) := by
  let F := restrict P (h.subtotal charge)
  have hroot : F D.root = 0 := ite_eq_right hr
  have he := congrArg D.total
    (funext (h.transfer hp hc) :
      (fun v => charge v + D.out F v) = (fun v => F v + h.release P charge v))
  rw [total_add,total_add,D.total_balance F,hroot] at he
  linarith

theorem total_sum (D : Flow V) (I : Finset ι) (f : ι → V → ℝ) :
    D.total (fun v => ∑ i ∈ I, f i v) = ∑ i ∈ I, D.total (f i) := by
  simp only [total,mul_sum]
  rw [sum_comm]

variable {stop : V → Prop} {r n cross : V → ℝ} {K : ℝ}

theorem Acyclic.cross_budget (h : D.Acyclic) (hr : D.Rates r stop)
    (hn : ∀ v, 0 ≤ n v) (hl : ∀ v, D.out n v ≤ (1+r v)*n v)
    (I : Finset ι) (pred : ι → V → Prop) (cost : ι → V → ℝ)
    (hp : ∀ i ∈ I, D.Closed (pred i)) (hc : ∀ i ∈ I, ∀ v, ¬pred i v → cost i v = 0)
    (ht : ∀ i ∈ I, ¬pred i D.root) (hu : ∀ v, cross v ≤ ∑ i ∈ I, cost i v)
    (hK : 0 ≤ K) (hb : ∀ v, (∑ i ∈ I, h.release (pred i) (cost i) v) ≤
      K * price r stop n v) :
    D.total cross ≤ (2*K)*n D.root := by
  have he : D.total (fun v => ∑ i ∈ I, cost i v) =
      D.total (fun v => ∑ i ∈ I, h.release (pred i) (cost i) v) := by
    rw [total_sum,total_sum D I (fun i => h.release (pred i) (cost i))]
    exact sum_congr rfl fun i hi => h.total_release (hp i hi) (hc i hi) (ht i hi)
  refine (D.total_mono hu).trans (he.le.trans ((D.total_mono hb).trans ?_))
  rw [total_const_mul,mul_comm 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hr.budget hn hl) hK

end Flow

variable {α : Type*} [PartialOrder α] [DecidableEq α] {wt : α → ℕ}

theorem Network.acyclic (G : Network wt V) (he : D.edge = G.edge) : D.Acyclic :=
  ⟨G.depth,fun _ _ h => G.step (he ▸ h)⟩

theorem Strategy.small_closed (S : Strategy wt V) (hwt : ∀ x, 0 < wt x)
    (he : D.edge = (S.graph hwt).edge) (T : ℕ) :
    D.Closed (fun v => (S.state v).length wt < T) := by
  intro v w hv hw
  rw [he] at hw
  have h := (S.graph hwt).live hw
  obtain ⟨o,ho,k,hk,U,hu,heq⟩ := (S.graph hwt).witness hw h
  change (S.state w).length wt < T
  rw [← heq]
  change (S.state (S.label v h o k U)).length wt < T
  rw [(S.label_spec h ho hk hu).1]
  exact (Nat.le_self_pow (by decide : 16 ≠ 0) _).trans_lt
    (((S.step v h).contracts hu hwt).trans_lt hv)

end Erdos1183.Tree

