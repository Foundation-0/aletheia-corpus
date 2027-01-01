import Erdos1183.TreeExpansion

/-! A finite collection of possible states closed under live children.
States are allowed to repeat the same ambient node with different names.
Strictly increasing rates give an intrinsic acyclic order. -/

namespace Erdos1183.Tree
open Finset
open scoped Classical BigOperators

variable {α V : Type*} [PartialOrder α] [DecidableEq α]

structure Network (wt : α → ℕ) (V : Type*) where
  state : V → Node α
  stop : V → Prop
  r : V → ℝ
  low : ∀ v, 0 ≤ r v
  high : ∀ v, r v ≤ 1/2
  sep : ∀ v, (state v).Separated
  expand : ∀ v, ¬stop v → Expansion (state v) V
  fits : ∀ v hv, (expand v hv).Fits wt state stop
  meets : ∀ v hv, (expand v hv).Meets (r v)
  grows : ∀ v hv, ∀ o ∈ (expand v hv).grid.origins, ∀ k ∈ range (expand v hv).grid.R,
    ∀ T ∈ (expand v hv).grid.chosen o k, 4*r v ≤ r ((expand v hv).label o k T)

namespace Network

variable {wt : α → ℕ} (G : Network wt V) {v w : V}

noncomputable def edge (v w : V) :=
  if h : G.stop v then 0 else (G.expand v h).grid.offspring (G.expand v h).label w

noncomputable def n (v : V) : ℝ := (G.state v).length wt

noncomputable def W (v : V) :=
  if h : G.stop v then 0 else (G.expand v h).expense wt

theorem n_nn (v : V) : 0 ≤ G.n v := Nat.cast_nonneg _

theorem quiet (hv : G.stop v) (w : V) : G.edge v w = 0 := by
  rw [edge,dite_eq_left hv]

theorem active (hv : ¬ G.stop v) :
    G.edge v = (G.expand v hv).grid.offspring (G.expand v hv).label := by
  funext w
  rw [edge,dite_eq_right hv]

theorem edge_nn (v w : V) : 0 ≤ G.edge v w := by
  by_cases hv : G.stop v
  · rw [G.quiet hv w]
  · rw [G.active hv]
    exact Grid.offspring_nn _ _ _

theorem live (he : 0 < G.edge v w) : ¬ G.stop v :=
  fun hv => he.ne' (G.quiet hv w)

theorem witness (he : 0 < G.edge v w) (hv : ¬ G.stop v) :
    ∃ o ∈ (G.expand v hv).grid.origins, ∃ k ∈ range (G.expand v hv).grid.R,
      ∃ T ∈ (G.expand v hv).grid.chosen o k, (G.expand v hv).label o k T = w := by
  rw [G.active hv] at he
  exact Grid.witness _ _ _ he

theorem increase (he : 0 < G.edge v w) : 4*G.r v ≤ G.r w := by
  obtain ⟨o,ho,k,hk,T,ht,hidx⟩ := G.witness he (G.live he)
  rw [← hidx]
  exact G.grows v (G.live he) o ho k hk T ht

theorem strict (he : 0 < G.edge v w) : G.r v < G.r w := by
  have h := (G.meets v (G.live he)).pos
  linarith only [h,G.increase he]

variable [Fintype V]

noncomputable def depth (v : V) :=
  (univ.filter fun w => G.r w < G.r v).card

theorem step (he : 0 < G.edge v w) : G.depth v < G.depth w := by
  have h := G.strict he
  apply card_lt_card
  refine ⟨fun x hx => mem_filter.mpr ⟨mem_univ x,((mem_filter.mp hx).2).trans h⟩,?_⟩
  exact fun hs => (lt_irrefl _) (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ v,h⟩))).2

theorem generate (root : V) : ∃ D : Flow V, D.root = root ∧ D.edge = G.edge :=
  Flow.exists_of_depth root G.edge G.depth G.edge_nn (fun _ _ => G.step)

variable {D : Flow V}

theorem rates (he : D.edge = G.edge) : D.Rates G.r G.stop :=
  ⟨G.low,G.high,fun _ _ h => G.increase (he ▸ h),fun _ hv w => by rw [he,G.quiet hv]⟩

theorem out_zero (he : D.edge = G.edge) (hv : G.stop v) (f : V → ℝ) :
    D.out f v = 0 := by
  simp [Flow.out,he,G.quiet hv]

theorem out_eq (he : D.edge = G.edge) (hv : ¬ G.stop v) (f : V → ℝ) :
    D.out f v = ∑ w, (G.expand v hv).grid.offspring (G.expand v hv).label w * f w := by
  rw [Flow.out,he,G.active hv]

theorem length (he : D.edge = G.edge) (hwt : ∀ x, 0 < wt x) (v : V) :
    D.out G.n v ≤ (1 + G.r v) * G.n v := by
  by_cases hv : G.stop v
  · rw [G.out_zero he hv]
    exact mul_nonneg (add_nonneg zero_le_one (G.low _)) (G.n_nn v)
  · rw [G.out_eq he hv]
    exact (G.fits v hv).length hwt (G.meets v hv)

theorem ongoing (he : D.edge = G.edge) (hwt : ∀ x, 0 < wt x) (v : V) :
    G.W v + D.out (Flow.ongoing G.stop G.n) v ≤
      Flow.ongoing G.stop G.n v + Flow.price G.r G.stop G.n v := by
  by_cases hv : G.stop v
  · rw [G.out_zero he hv,W,dite_eq_left hv,Flow.ongoing,Flow.price,ite_eq_left hv,ite_eq_left hv]
    simpa using G.n_nn v
  · rw [G.out_eq he hv,W,dite_eq_right hv,Flow.price,ite_eq_right hv]
    have hu : Flow.ongoing G.stop G.n v = G.n v := ite_eq_right hv
    rw [hu,← one_add_mul]
    exact (G.fits v hv).ongoing hwt (G.meets v hv)

variable [Fintype α]

noncomputable def Φ (f : ℕ → ℝ) (v : V) := (G.state v).cost wt f
noncomputable def score (v : V) : ℝ := (G.state v).score

theorem cost {f : ℕ → ℝ} (he : D.edge = G.edge) (hwt : ∀ x, 0 < wt x)
    (hf : ∀ z, 0 ≤ f z) (v : V) :
    D.out (G.Φ f) v ≤ (1+G.r v) * G.Φ f v := by
  by_cases hv : G.stop v
  · rw [G.out_zero he hv]
    exact mul_nonneg (add_nonneg zero_le_one (G.low _)) ((G.state v).cost_nn wt hf)
  · rw [G.out_eq he hv]
    exact (G.fits v hv).cost (G.sep v) hwt (G.meets v hv) hf

end Network
end Erdos1183.Tree

