import Erdos1183.TreeNetwork

/-! The full weighted tree induction with a single nonnegative defect
function, a single global crossing charge, and a fixed local constant. -/

namespace Erdos1183.Tree.Network
open Finset
open scoped Classical BigOperators

variable {α V : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {wt : α → ℕ} (G : Network wt V)

/-- The local commitments. The outside score is charged only on expanded
vertices, a terminal may pay a single local defect or a global charge. -/
structure Paid (f : ℕ → ℝ) (K : ℝ) (cross : V → ℝ) : Prop where
  terminal : ∀ v, G.stop v → G.score v ≤ cross v + K * (G.n v + G.Φ f v)
  branch : ∀ v hv, (G.expand v hv).Paid wt (G.r v) K (cross v)

variable {G} {f : ℕ → ℝ} {K H : ℝ} {cross : V → ℝ} [Fintype V] {D : Flow V}

theorem Paid.node (p : G.Paid f K cross) (he : D.edge = G.edge)
    (hf : ∀ z, 0 ≤ f z) (hK : 0 ≤ K) (v : V) :
    G.score v ≤ cross v + K * (G.W v + Flow.price G.r G.stop G.n v +
      Flow.price G.r G.stop (G.Φ f) v) + D.out G.score v := by
  by_cases hv : G.stop v
  · rw [G.out_zero he hv,add_zero,W,dite_eq_left hv,zero_add,
      Flow.price,ite_eq_left hv,Flow.price,ite_eq_left hv]
    exact p.terminal v hv
  · rw [G.out_eq he hv,W,dite_eq_right hv,Flow.price,ite_eq_right hv,
      Flow.price,ite_eq_right hv]
    refine ((G.fits v hv).score (G.sep v) (p.branch v hv)).trans ?_
    exact add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg (G.low v) ((G.state v).cost_nn wt hf))) hK) _) _

theorem Paid.assembly (p : G.Paid f K cross) (he : D.edge = G.edge)
    (hwt : ∀ x, 0 < wt x) (hf : ∀ z, 0 ≤ f z) (hK : 0 ≤ K) :
    G.score D.root ≤ D.total cross + K * (5*G.n D.root + 2*G.Φ f D.root) :=
  (G.rates he).assembly G.n_nn (fun v => (G.state v).cost_nn wt hf) hK
    (G.length he hwt) (G.cost he hwt hf) (G.ongoing he hwt) (p.node he hf hK)

theorem Paid.deliver (p : G.Paid f K cross) (v : V)
    (hwt : ∀ x, 0 < wt x) (hf : ∀ z, 0 ≤ f z) (hK : 0 ≤ K)
    (hc : ∀ D : Flow V, D.root = v → D.edge = G.edge → D.total cross ≤ H * G.n v) :
    G.score v ≤ (H + 5*K)*G.n v + 2*K*G.Φ f v := by
  obtain ⟨D,hr,he⟩ := G.generate v
  have h := p.assembly he hwt hf hK
  rw [hr] at h
  linarith only [h,hc D hr he]

theorem Paid.ideals (p : G.Paid f K cross) (v : V) {offset : ℕ}
    (hroot : G.state v = Node.root α offset)
    (hwt : ∀ x, 0 < wt x) (hf : ∀ z, 0 ≤ f z) (hK : 0 ≤ K)
    (hc : ∀ D : Flow V, D.root = v → D.edge = G.edge → D.total cross ≤ H * G.n v) :
    ((Erdos1183.ideals α).card : ℝ) ≤ (H + 5*K) * (weight wt univ + 1 : ℕ) +
      2*K*intervalCost f (weight wt univ) offset := by
  have h := p.deliver v hwt hf hK hc
  rw [score,n,Φ,hroot,Node.root_score,Node.root_cost] at h
  exact h

end Erdos1183.Tree.Network
