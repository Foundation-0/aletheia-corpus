import Erdos1183.TreeFar
import Erdos1183.TreeBins

/-! A common panel covering entire copies. This form accepts labels
rounded to the crossing length. Direct charges use the full copy and
deeper charges only use that it meets the strict core. -/

namespace Erdos1183.Tree
open Finset Segment
open scoped Classical BigOperators

variable {α V : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
    {P Q : Node α} {wt : α → ℕ} {Z : Finset ℕ} {I : Finset α}
    {a M ρ b c q : ℝ} {T A : ℕ} {C : Tests T}

def Node.Throughout (Q : Node α) (wt : α → ℕ) (Z : Finset ℕ) (I : Finset α) :=
  ∀ z, Q.Copy wt I z → z ∈ Z

omit [PartialOrder α] [Fintype α] [DecidableEq α] in
theorem Node.Throughout.hits (h : Q.Throughout wt Z I) : Q.Hits wt Z I :=
  ⟨0,Nat.succ_pos _,h _ ⟨0,Nat.succ_pos _,rfl⟩⟩

theorem Node.Backed.raise {B : Finset α → Prop} (h : Q.Backed c a q B)
    (ha : 0 ≤ a) (hb : q ≤ b) : Q.Backed c a b B := by
  obtain ⟨F,hf,hr,hc⟩ := h
  exact ⟨F,hf,hr,hc.trans (mul_le_mul_of_nonneg_left hb (by positivity))⟩

namespace Network
variable [Fintype V] {G : Network wt V} {D : Flow V} {v : V} {charge : V → ℝ}

omit [Fintype α] [Fintype V] in
theorem price_le (G : Network wt V) (v : V) :
    Flow.price G.r G.stop G.n v ≤ G.n v := by
  unfold Flow.price
  split
  · exact le_rfl
  · exact mul_le_of_le_one_left (G.n_nn _) ((G.high _).trans (by norm_num))

structure FullPanel (G : Network wt V) (D : Flow V) (v : V) (charge : V → ℝ)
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
    (G.state y).Backed (charge y) a (Flow.price G.r G.stop G.n y)
      ((G.state y).Throughout wt (C.core (axis ((G.state v).subwt wt) T) (G.state v).base (A+1)))


theorem FullPanel.local_cover (h : G.FullPanel D v charge C A a M ρ)
    (he : D.edge = G.edge) {w y : V} (hw : 0 < D.edge v w)
    (hs : G.short T w) (hy : D.Below w y) :
    (G.state y).Backed (charge y) a (Flow.price G.r G.stop G.n y)
      ((G.state y).Throughout wt (C.core (axis ((G.state v).subwt wt) T) (G.state v).base (A+1))) := by
  obtain ⟨U,hc,hu,hstate⟩ := G.edge_tile he hw
  exact h.covered w hw hs y hy U ⟨hstate ▸ G.parent_below he hy,
    by rw [← hstate];exact hs,hc,hu,h.cap⟩

theorem FullPanel.marks (h : G.FullPanel D v charge C A a M ρ) (he : D.edge = G.edge) :
    G.Marks D v (G.short T) charge a
      (fun _ _ => C.core (axis ((G.state v).subwt wt) T) (G.state v).base (A+1))
      (C.sites (axis ((G.state v).subwt wt) T) (G.state v).base (A+1)) := by
  refine ⟨h.allowance,?_,?_,?_⟩
  · intro w hw hs
    have ht := (h.local_cover he hw hs (D.below_self _)).raise h.allowance (G.price_le w)
    apply ht.average h.allowance
    exact fun _ _ hr z hz => (mem_filter.mp (hr z hz)).1
  · intro w hw hs u hu
    exact Node.cover_if_small (h.narrow w hw hs u hu)
      (fun _ hx _ hz hu => Tests.padded hx hz hu)
  · intro w hw hs u hu y hy
    have hb : D.Below w y := Relation.ReflTransGen.head hu hy
    exact (h.local_cover he hw hs hb).touch h.allowance (G.price_nn _) (fun _ _ hr => hr.hits)

theorem FullPanel.bound (h : G.FullPanel D v charge C A a M ρ)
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
end Erdos1183.Tree


