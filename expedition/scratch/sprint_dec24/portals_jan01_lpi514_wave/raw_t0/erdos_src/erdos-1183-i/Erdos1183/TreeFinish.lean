import Erdos1183.TreeLinks
import Erdos1183.TreeWhole

/-! An individual crossed panel is required only at a nonterminal
parent with a short child. Put all other panels at that parent equal
to the empty test. The charge budget is then uniform over all
feasible weighted orders on the word. -/

namespace Erdos1183.Tree.Board
open Finset Address Erdos1183.Tree.Dyadic
open scoped Classical BigOperators

variable {α β κ Ω ι : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {R : Board α β κ Ω ι} {K : ℝ}

structure Settlement (p : R.Policy) (K : ℝ) where
  Index : Type
  I : Finset Index
  level : Index → ℕ
  cost : Index → R.Vertex → ℝ
  allowance : Index → R.Vertex → ℝ
  nonneg : 0 ≤ K
  positive : ∀ i ∈ I, 0 < level i
  small : ∀ i ∈ I, level i ≤ weight R.wt univ + 1
  below : ∀ i ∈ I, ∀ v, ¬p.graph.short (level i) v → cost i v = 0
  pay : ∀ v : R.Vertex, R.cross v.val ≤ ∑ i ∈ I, cost i v
  prices : ∀ i ∈ I, ∀ v, 0 ≤ allowance i v
  bill : ∀ v, (∑ i ∈ I, allowance i v) ≤ K * p.graph.r v
  panels : ∀ D : Flow R.Vertex, D.root = R.root → D.edge = p.graph.edge →
    ∀ i ∈ I, ∀ v, ¬p.graph.short (level i) v → p.crossing D (level i) v →
      ∀ h : D.Acyclic, h.release (p.graph.short (level i)) (cost i) v ≤
        allowance i v * p.graph.n v

namespace Settlement
variable {p : R.Policy} (s : Settlement p K)

include s

theorem budget (D : Flow R.Vertex) (hr : D.root = R.root) (he : D.edge = p.graph.edge) :
    D.total (fun v => R.cross v.val) ≤ 2*K * p.graph.n R.root := by
  rw [← hr]
  let G := p.graph
  have h := G.acyclic he
  refine h.cross_budget (G.rates he) G.n_nn (G.length he R.pos) s.I
    (fun i => G.short (s.level i)) s.cost (fun i _ => p.short_closed he _) s.below ?_
    s.pay s.nonneg ?_
  · intro i hi
    rw [hr]
    exact not_lt_of_ge (s.small i hi)
  intro v
  have h1 : (∑ i ∈ s.I, h.release (G.short (s.level i)) (s.cost i) v) ≤
      (∑ i ∈ s.I, s.allowance i v) * G.n v := by
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    by_cases hv : G.short (s.level i) v
    · rw [Flow.Acyclic.release,ite_eq_left hv]
      exact mul_nonneg (s.prices i hi v) (G.n_nn _)
    by_cases hc : p.crossing D (s.level i) v
    · exact s.panels D hr he i hi v hv hc h
    have hb := (p.empty_panel (s.positive i hi) hc (s.cost i)).bound p.dense he R.pos hv h
    exact hb.trans (mul_le_mul_of_nonneg_right
      (by simpa [Network.factor] using s.prices i hi v) (G.n_nn _))
  refine h1.trans ((mul_le_mul_of_nonneg_right (s.bill v) (G.n_nn _)).trans ?_)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ s.nonneg
  unfold Flow.price
  split
  · exact mul_le_of_le_one_left (G.n_nn _) ((G.high _).trans (by norm_num))
  · exact le_rfl

noncomputable def certificate :
    RootCertificate (Node.root α R.offset) R.wt R.fee (2*K) (R.rate+1) where
  V := R.Vertex
  finite := inferInstance
  graph := p.graph
  root := R.root
  first := rfl
  cross := fun v => R.cross v.val
  paid := p.paid
  budget := s.budget

end Settlement

structure Finish (R : Board α β κ Ω ι) (K : ℝ) where
  policy : R.Policy
  settled : Settlement policy K

theorem Finish.done (s : Finish R K) :
    Nonempty (RootCertificate (Node.root α R.offset) R.wt R.fee (2*K) (R.rate+1)) :=
  ⟨s.settled.certificate⟩

end Erdos1183.Tree.Board



