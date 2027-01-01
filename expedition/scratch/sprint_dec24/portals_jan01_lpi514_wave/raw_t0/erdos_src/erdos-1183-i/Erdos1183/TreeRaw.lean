import Erdos1183.TreeStrategy

/-! Unsuppressed trace averages for crossing charges. Averaging over all
clean indices divides the raw incidence bound by R, leaving a constant
per link on the standard band. -/

namespace Erdos1183.Tree

open Finset
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
  {wt : α → ℕ} {T : Tile} {f : ℕ → ℝ} {P : Node α} {A z : ℕ}

namespace Grid
variable (g : Grid α)

theorem mean_raw (ha : Cap α A) (hwt : ∀ x, 0 < wt x)
    (hD : ∀ i < g.n, 2*A+1 ≤ g.D i) (hn : g.n ≤ 7*g.R)
    (hz : z ≤ weight wt univ) : g.mean (raw wt z) ≤ 22 := by
  rw [g.mean_index]
  refine le_trans ?_ (expect_const g.nonempty _).le
  refine expect_le_expect fun o ho => ?_
  rw [div_le_iff₀ (Nat.cast_pos.mpr g.positive)]
  refine ((g.schedule o ho).raw_all ha hwt hD hz).trans ?_
  have h : (g.n : ℝ) ≤ 7*g.R := by exact_mod_cast hn
  linarith

end Grid

noncomputable def sliceMean (a : ℕ) (wt : α → ℕ) (f : ℕ → ℝ) (T : Tile) :=
  𝔼 X ∈ traces (T.fixedPart α),
    intervalCost f (weight wt (T.moving α)) (a + weight wt (T.low X))

theorem Tile.Clean.sliceMean_eq (h : T.Clean α) (a : ℕ) (wt : α → ℕ) (f : ℕ → ℝ) :
    sliceMean a wt f T =
      ∑ z ∈ range (weight wt univ + 1), f (a+z) * raw wt z T := by
  have he := expect_congr (s := traces (T.fixedPart α)) rfl
    (fun _ hx => h.intervalCost wt hx f a)
  rw [sliceMean,he,expect_sum_comm]
  exact sum_congr rfl fun _ _ => (mul_expect _ _ _).symm

theorem Grid.mean_sliceMean (g : Grid α) (ha : Cap α A) (hwt : ∀ x, 0 < wt x)
    (hD : ∀ i < g.n, 2*A+1 ≤ g.D i) (hn : g.n ≤ 7*g.R)
    (hf : ∀ j, 0 ≤ f j) (a : ℕ) :
    g.mean (sliceMean a wt f) ≤ 22 * intervalCost f (weight wt univ) a := by
  let K (z : ℕ) (T : Tile) := f (a+z) * raw wt z T
  have he : g.mean (sliceMean a wt f) = g.mean (fun T =>
      ∑ z ∈ range (weight wt univ+1), K z T) :=
    g.mean_congr fun o ho T ht => ((g.schedule o ho).clean T ht).sliceMean_eq _ _ _
  rw [he,g.mean_sum _ K,intervalCost,mul_sum]
  refine sum_le_sum fun z hz => ?_
  dsimp [K]
  rw [g.mean_const_mul,mul_comm (22 : ℝ)]
  exact mul_le_mul_of_nonneg_left (g.mean_raw ha hwt hD hn
    (Nat.lt_succ_iff.mp (mem_range.mp hz))) (hf _)

namespace Node

noncomputable def average (P : Node α) (wt : α → ℕ) (f : ℕ → ℝ) :=
  𝔼 V ∈ traces P.carry, intervalCost f (weight wt P.active) (P.start wt V)

theorem average_nn (P : Node α) (wt : α → ℕ) (hf : ∀ z, 0 ≤ f z) :
    0 ≤ P.average wt f :=
  expect_nonneg fun _ _ => sum_nonneg fun _ _ => hf _

theorem Separated.child_expect (h : P.Separated) (wt : α → ℕ) (T : Tile)
    (F : Finset α → ℝ) :
    (𝔼 U ∈ traces (P.child wt T).carry, F U) =
    𝔼 V ∈ traces P.carry, 𝔼 X ∈ traces (T.fixedPart ↥P.active), F (V ∪ extend X) := by
  let J (p : Finset α × Finset ↥P.active) := F (p.1 ∪ extend p.2)
  rw [← expect_product (traces P.carry) (traces (T.fixedPart ↥P.active)) J,
    expect_eq_sum_div_card,expect_eq_sum_div_card,card_product]
  change _ / ((P.child wt T).copies : ℝ) = _
  rw [h.child_copies]
  exact congrArg (· / ((P.copies * (traces (T.fixedPart ↥P.active)).card : ℕ) : ℝ))
    (sum_pair_extend (h.fixed T) F)

theorem Separated.child_average (h : P.Separated) (hc : T.Clean ↥P.active)
    (wt : α → ℕ) (f : ℕ → ℝ) :
    (P.child wt T).average wt f =
    𝔼 V ∈ traces P.carry, sliceMean (P.start wt V) (P.subwt wt) f T := by
  have hw : weight wt (P.child wt T).active =
      weight (P.subwt wt) (T.moving ↥P.active) := extend_weight _ _
  rw [average,h.child_expect,hw]
  exact expect_congr rfl fun _ hv => expect_congr rfl fun _ hx =>
    congrArg _ (h.start_child hc hv hx wt)

theorem Separated.mean_average (h : P.Separated) (g : Grid ↥P.active)
    (ha : Cap ↥P.active A) (hwt : ∀ x, 0 < wt x)
    (hD : ∀ i < g.n, 2*A+1 ≤ g.D i) (hn : g.n ≤ 7*g.R)
    (hf : ∀ j, 0 ≤ f j) :
    g.mean (fun T => (P.child wt T).average wt f) ≤ 22 * P.average wt f := by
  let K (V : Finset α) := sliceMean (P.start wt V) (P.subwt wt) f
  have he : g.mean (fun T => (P.child wt T).average wt f) =
      g.mean (fun T => 𝔼 V ∈ traces P.carry, K V T) :=
    g.mean_congr fun o ho T ht => h.child_average ((g.schedule o ho).clean T ht) wt f
  rw [he,g.mean_expect _ K,average,mul_expect,← P.subwt_full wt]
  exact expect_le_expect fun _ _ => g.mean_sliceMean ha (P.subwt_pos hwt) hD hn hf _

end Node

variable {V : Type*}

namespace Network
variable (G : Network wt V)

def DenseIndices : Prop :=
  ∀ v hv, (G.expand v hv).grid.n ≤ 7 * (G.expand v hv).grid.R

noncomputable def average (f : ℕ → ℝ) (v : V) := (G.state v).average wt f

theorem average_nn (hf : ∀ z, 0 ≤ f z) (v : V) : 0 ≤ G.average f v :=
  (G.state v).average_nn wt hf

variable {G} [Fintype V] {D : Flow V}

theorem DenseIndices.average_bound (h : G.DenseIndices) (he : D.edge = G.edge)
    (hwt : ∀ x, 0 < wt x) (hf : ∀ z, 0 ≤ f z) (v : V) :
    D.out (G.average f) v ≤ 22 * G.average f v := by
  by_cases hv : G.stop v
  · rw [G.out_zero he hv]
    exact mul_nonneg (by norm_num) (G.average_nn hf v)
  · rw [G.out_eq he hv]
    unfold average
    rw [(G.fits v hv).mean (fun P => P.average wt f)]
    exact (G.sep v).mean_average _ (G.expand v hv).cap hwt (G.expand v hv).large (h v hv) hf

end Network

omit [Fintype α] in
theorem Strategy.dense (S : Strategy wt V) (hwt : ∀ x, 0 < wt x) :
    (S.graph hwt).DenseIndices := by
  intro v hv
  let s := (S.step v hv).band
  change s.n ≤ 7*(s.n/4)
  have := s.many
  omega

end Erdos1183.Tree

