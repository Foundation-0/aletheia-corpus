import Erdos1183.TreeMeasured

/-! Convert fixed parent-segment menus and their projected source
families to a quantitative crossing charge. -/

namespace Erdos1183.Tree.Network
open Finset Segment
open scoped Classical BigOperators

variable {α V : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    [Fintype V] {wt : α → ℕ} (G : Network wt V)

def short (T : ℕ) (v : V) := (G.state v).length wt < T

/-- The eligible projections must use the same finite list for each
heavy status class. No assumptions are made on the choice of the source
family or its cardinality outside the actual charged states. -/
structure Panel (D : Flow V) (v : V) (charge : V → ℝ) {T : ℕ} (C : Tests T)
    (A : ℕ) (a M ρ : ℝ) : Prop where
  threshold : 0 < T
  cap : Cap ↥(G.state v).active A
  allowance : 0 ≤ a
  count : 0 ≤ M
  sparse : C.Sparse (axis ((G.state v).subwt wt) T) M ρ
  narrow : ∀ w, 0 < D.edge v w → G.short T w →
    ∀ u, 0 < D.edge w u → (G.state u).length wt ≤ C.radius
  direct : ∀ w, 0 < D.edge v w → G.short T w →
    ∀ U : Tile, U.Clean ↥(G.state v).active → U.Whole ↥(G.state v).active →
    G.state w = (G.state v).child wt U →
    (G.state w).Measured wt (charge w) a ((G.state v).Point wt C U.b)
  deep : ∀ w, 0 < D.edge v w → G.short T w →
    ∀ U : Tile, U.Clean ↥(G.state v).active → U.Whole ↥(G.state v).active →
    G.state w = (G.state v).child wt U →
    ∀ u, 0 < D.edge w u → ∀ y, D.Below u y →
    (G.state y).Backed (charge y) a (Flow.price G.r G.stop G.n y)
      ((G.state v).Deep (G.state y) wt C U.b)

variable {G} {D : Flow V} {v : V} {charge : V → ℝ} {T A : ℕ} {C : Tests T} {a M ρ : ℝ}

theorem Panel.marks (h : G.Panel D v charge C A a M ρ)
    (he : D.edge = G.edge) :
    G.Marks D v (G.short T) charge a
      (fun _ _ => C.core (axis ((G.state v).subwt wt) T) (G.state v).base A)
      (C.sites (axis ((G.state v).subwt wt) T) (G.state v).base A) := by
  refine ⟨h.allowance,?_,?_,?_⟩
  · intro w hw hshort
    obtain ⟨U,hc,hu,hstate⟩ := G.edge_tile he hw
    have hp : Parent ((G.state v).child wt U) (G.state w) wt := by
      rw [← hstate]
      exact Parent.refl _ _
    have hlen : ((G.state v).child wt U).length wt < T := by rw [← hstate]; exact hshort
    apply (h.direct w hw hshort U hc hu hstate).average h.allowance
    exact fun _ hV _ hz hd => hp.point hlen h.threshold hc hu h.cap hV hz hd
  · intro w hw hshort u hu
    exact Node.cover_if_small (h.narrow w hw hshort u hu)
      (fun _ hx _ hz hu => Tests.padded hx hz hu)
  · intro w hw hshort u huw y hy
    obtain ⟨U,hc,hu,hstate⟩ := G.edge_tile he hw
    have hp : Parent ((G.state v).child wt U) (G.state y) wt := by
      rw [← hstate]
      exact (G.parent_step he huw).trans (G.parent_below he hy)
    have hlen : ((G.state v).child wt U).length wt < T := by rw [← hstate]; exact hshort
    apply (h.deep w hw hshort U hc hu hstate u huw y hy).touch h.allowance (G.price_nn _)
    exact fun _ hV hd => hp.deep hlen h.threshold hc hu h.cap hV hd

noncomputable def factor (A : ℕ) (a M ρ : ℝ) : ℝ := 990*a*M*ρ*((3*A+10 : ℕ) : ℝ)

theorem Panel.bound (h : G.Panel D v charge C A a M ρ)
    (hd : G.DenseIndices) (he : D.edge = G.edge) (hwt : ∀ x, 0 < wt x)
    (hv : ¬G.short T v) (hD : D.Acyclic) :
    hD.release (G.short T) charge v ≤ factor A a M ρ * G.n v := by
  refine ((h.marks he).release hd he hwt hD).trans ?_
  have ht : T ≤ weight ((G.state v).subwt wt) univ + 1 := by
    rw [(G.state v).subwt_full]
    exact not_lt.mp hv
  have hz := h.sparse.sites_bound h.count (G.state v).base A (count_mul h.threshold ht)
  refine (mul_le_mul_of_nonneg_left hz (mul_nonneg (by norm_num) h.allowance)).trans ?_
  change 990*a*(M*ρ*(((3*A+10)*(weight ((G.state v).subwt wt) univ+1) : ℕ) : ℝ)) ≤ _
  rw [(G.state v).subwt_full,Nat.cast_mul]
  unfold factor n Node.length
  exact le_of_eq (by ring)



variable {ι : Type*}

theorem panel_budget (hd : G.DenseIndices) (he : D.edge = G.edge) (hwt : ∀ x, 0 < wt x)
    (I : Finset ι) (threshold : ι → ℕ) (cost allowance : ι → V → ℝ)
    (hp : ∀ i ∈ I, D.Closed (G.short (threshold i)))
    (hc : ∀ i ∈ I, ∀ v, ¬G.short (threshold i) v → cost i v = 0)
    (ht : ∀ i ∈ I, ¬G.short (threshold i) D.root) {cross : V → ℝ}
    (hu : ∀ v, cross v ≤ ∑ i ∈ I, cost i v)
    (ha : ∀ i ∈ I, ∀ v, 0 ≤ allowance i v)
    (hm : ∀ i ∈ I, ∀ v, ¬G.short (threshold i) v →
      ∃ C : Tests (threshold i), ∃ A a M ρ, G.Panel D v (cost i) C A a M ρ ∧
        factor A a M ρ ≤ allowance i v)
    {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ v, (∑ i ∈ I, allowance i v) ≤ K * G.r v) :
    D.total cross ≤ (2*K)*G.n D.root := by
  have h := G.acyclic he
  refine h.cross_budget (G.rates he) G.n_nn (G.length he hwt) I (fun i => G.short (threshold i))
    cost hp hc ht hu hK ?_
  intro v
  have h1 : (∑ i ∈ I, h.release (G.short (threshold i)) (cost i) v) ≤
      (∑ i ∈ I, allowance i v) * G.n v := by
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    by_cases hv : G.short (threshold i) v
    · rw [Flow.Acyclic.release,ite_eq_left hv]
      exact mul_nonneg (ha i hi v) (G.n_nn _)
    · obtain ⟨C,A,a,M,ρ,hpanel,hl⟩ := hm i hi v hv
      exact (hpanel.bound hd he hwt hv h).trans
        (mul_le_mul_of_nonneg_right hl (G.n_nn _))
  refine h1.trans ((mul_le_mul_of_nonneg_right (hb v) (G.n_nn _)).trans ?_)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hK
  unfold Flow.price
  split
  · exact mul_le_of_le_one_left (G.n_nn _) ((G.high _).trans (by norm_num))
  · exact le_rfl

end Erdos1183.Tree.Network



