import Erdos1183.TreeCorePanel

/-! Measured subsets of projected copies pay at a node's actual rate.
At the first short child this gives a direct site count. Deeper down
it yields a family of touched copies at the smaller base price. -/

namespace Erdos1183.Tree
open Finset Segment
open scoped Classical BigOperators
noncomputable section

variable {α V : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
    {P Q : Node α} {wt : α → ℕ} {Z : Finset ℕ} {I : Finset α}
    {a M ρ b c q r : ℝ} {T A : ℕ} {C : Tests T}
    {R R' : Finset α → ℕ → Prop}

namespace Node

theorem Measured.enlarge (h : Q.Measured wt c a R) (ha : 0 ≤ a)
    (hs : ∀ I ∈ traces Q.carry, ∀ z, Q.Copy wt I z → R I z → R' I z) :
    Q.Measured wt c a R' := by
  refine h.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun I hi => Nat.cast_le.mpr ?_) ha)
  refine card_le_card fun z hz => mem_lit.mpr ?_
  obtain ⟨hx,hr⟩ := mem_lit.mp hz
  exact ⟨hx,hs I hi z hx hr⟩

theorem Measured.deep (h : Q.Measured wt c (a*r) (fun _ z => z ∈ Z))
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hp : r*Q.length wt ≤ q) :
    Q.Backed c a q (Q.Hits wt Z) := by
  let F := (traces Q.carry).filter (Q.Hits wt Z)
  let n := fun I => ((Q.lit wt (fun _ z => z ∈ Z) I).card:ℝ)
  have he : ∑ I ∈ traces Q.carry,n I = ∑ I ∈ F,n I := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro I hi hI
    have hz : Q.lit wt (fun _ z => z ∈ Z) I = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      intro z hz
      obtain ⟨⟨u,hu,rfl⟩,hz⟩ := mem_lit.mp hz
      exact hI (mem_filter.mpr ⟨hi,u,hu,hz⟩)
    simp [n,hz]
  have hh : ∑ I ∈ F,n I ≤ (F.card:ℝ)*Q.length wt := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun I _ => Nat.cast_le.mpr ?_
    rw [← Dyadic.interval_card (Q.start wt I) (Q.length wt)]
    exact card_le_card (fun _ hz => mem_copy.mpr (mem_lit.mp hz).1)
  refine ⟨F,filter_subset _ _,fun _ hi => (mem_filter.mp hi).2,?_⟩
  refine h.trans ((mul_le_mul_of_nonneg_left (he.le.trans hh) (mul_nonneg ha hr)).trans ?_)
  rw [show (a*r)*((F.card:ℝ)*Q.length wt) = a*F.card*(r*Q.length wt) by ring]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

end Node

namespace Network
variable [Fintype V] {G : Network wt V} {D : Flow V} {v : V} {charge : V → ℝ}

structure PartialPanel (G : Network wt V) (D : Flow V) (v : V) (charge : V → ℝ)
    {T : ℕ} (C : Tests T) (A : ℕ) (a M ρ : ℝ) : Prop where
  threshold : 0 < T
  cap : Cap ↥(G.state v).active A
  allowance : 0 ≤ a
  count : 0 ≤ M
  sparse : C.Sparse (axis ((G.state v).subwt wt) T) M ρ
  narrow : ∀ w, 0 < D.edge v w → G.short T w →
    ∀ u, 0 < D.edge w u → (G.state u).length wt ≤ C.radius
  covered : ∀ w, 0 < D.edge v w → G.short T w → ∀ y, D.Below w y →
    ∀ U : Tile, Bridge (G.state v) (G.state y) wt U T A →
    (G.state y).Measured wt (charge y) (a*G.r y)
      (fun _ z => z ∈ C.core (axis ((G.state v).subwt wt) T) (G.state v).base (A+1))

theorem PartialPanel.local_cover (h : G.PartialPanel D v charge C A a M ρ)
    (he : D.edge = G.edge) {w y : V} (hw : 0 < D.edge v w)
    (hs : G.short T w) (hy : D.Below w y) :
    (G.state y).Measured wt (charge y) (a*G.r y)
      (fun _ z => z ∈ C.core (axis ((G.state v).subwt wt) T) (G.state v).base (A+1)) := by
  obtain ⟨U,hc,hu,hstate⟩ := G.edge_tile he hw
  exact h.covered w hw hs y hy U ⟨hstate ▸ G.parent_below he hy,
    by rw [← hstate];exact hs,hc,hu,h.cap⟩

theorem PartialPanel.marks (h : G.PartialPanel D v charge C A a M ρ) (he : D.edge = G.edge) :
    G.Marks D v (G.short T) charge a
      (fun _ _ => C.core (axis ((G.state v).subwt wt) T) (G.state v).base (A+1))
      (C.sites (axis ((G.state v).subwt wt) T) (G.state v).base (A+1)) := by
  refine ⟨h.allowance,?_,?_,?_⟩
  · intro w hw hs
    have hr := mul_le_of_le_one_right h.allowance ((G.high w).trans (by norm_num))
    apply ((h.local_cover he hw hs (D.below_self _)).mono hr).average h.allowance
    exact fun _ _ _ _ hr => (mem_filter.mp hr).1
  · intro w hw hs u hu
    exact Node.cover_if_small (h.narrow w hw hs u hu)
      (fun _ hx _ hz hu => Tests.padded hx hz hu)
  · intro w hw hs u hu y hy
    have hb : D.Below w y := Relation.ReflTransGen.head hu hy
    apply ((h.local_cover he hw hs hb).deep h.allowance (G.low _) ?_).touch
      h.allowance (G.price_nn _) (fun _ _ hr => hr)
    unfold Flow.price
    split
    · exact mul_le_of_le_one_left (G.n_nn _) ((G.high _).trans (by norm_num))
    · exact le_rfl

theorem PartialPanel.bound (h : G.PartialPanel D v charge C A a M ρ)
    (hd : G.DenseIndices) (he : D.edge = G.edge) (hwt : ∀ x, 0 < wt x)
    (hv : ¬G.short T v) (hD : D.Acyclic) :
    hD.release (G.short T) charge v ≤ factor (A+1) a M ρ * G.n v := by
  refine ((h.marks he).release hd he hwt hD).trans ?_
  have ht : T ≤ weight ((G.state v).subwt wt) univ + 1 := by
    rw [(G.state v).subwt_full]
    exact not_lt.mp hv
  have hz := h.sparse.sites_bound h.count (G.state v).base (A+1) (count_mul h.threshold ht)
  refine (mul_le_mul_of_nonneg_left hz (mul_nonneg (by norm_num) h.allowance)).trans ?_
  change 990*a*(M*ρ*(((3*(A+1)+10)*(weight ((G.state v).subwt wt) univ+1) : ℕ) : ℝ)) ≤ _
  rw [(G.state v).subwt_full,Nat.cast_mul]
  unfold factor n Node.length
  exact le_of_eq (by ring)

end Network
end
end Erdos1183.Tree




