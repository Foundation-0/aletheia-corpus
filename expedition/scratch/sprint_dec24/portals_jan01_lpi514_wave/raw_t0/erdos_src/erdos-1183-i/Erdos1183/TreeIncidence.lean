import Erdos1183.TreeCharge

/-! Uniform averaging over traces, origins and clean indices.
The rank-independent defect recurrence will follow by linearity. -/

namespace Erdos1183.Tree
open Finset
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α]
variable {wt : α → ℕ} {p : ℕ → Finset α} {t z A n R B i : ℕ} {T : Tile}

/-- All finite data needed by the local product-tree estimate. -/
structure Grid (α : Type*) [PartialOrder α] [Fintype α] where
  D : ℕ → ℕ
  n : ℕ
  R : ℕ
  origins : Finset ℕ
  tiles : ℕ → Finset Tile
  level : ℕ → Tile → ℕ
  index : ℕ → Tile → ℕ
  nonempty : origins.Nonempty
  positive : 0 < R
  decreasing : Antitone D
  schedule : ∀ o ∈ origins, Schedule α D n R (tiles o) (level o) (index o)

namespace Grid

variable (g : Grid α) {Ω : Type*} {ε : ℝ}

noncomputable def chosen (o k : ℕ) := selected (g.tiles o) (g.index o) k

noncomputable def mean (f : Tile → ℝ) : ℝ :=
  𝔼 o ∈ g.origins, 𝔼 k ∈ range g.R, ∑ T ∈ g.chosen o k, f T

theorem mean_congr {f f' : Tile → ℝ}
    (h : ∀ o ∈ g.origins, ∀ T ∈ g.tiles o, f T = f' T) : g.mean f = g.mean f' :=
  expect_congr rfl fun o ho => expect_congr rfl fun _ _ => sum_congr rfl fun T ht =>
    h o ho T (mem_filter.mp ht).1

theorem mean_mono {f f' : Tile → ℝ}
    (h : ∀ o ∈ g.origins, ∀ T ∈ g.tiles o, f T ≤ f' T) : g.mean f ≤ g.mean f' :=
  expect_le_expect fun o ho => expect_le_expect fun _ _ => sum_le_sum fun T ht =>
    h o ho T (mem_filter.mp ht).1

theorem mean_sum (s : Finset Ω) (f : Ω → Tile → ℝ) :
    g.mean (fun T => ∑ ω ∈ s, f ω T) = ∑ ω ∈ s, g.mean (f ω) := by
  unfold mean
  rw [← expect_sum_comm]
  apply expect_congr rfl
  intro o _
  rw [← expect_sum_comm]
  exact expect_congr rfl fun _ _ => sum_comm

theorem mean_expect (s : Finset Ω) (f : Ω → Tile → ℝ) :
    g.mean (fun T => 𝔼 ω ∈ s, f ω T) = 𝔼 ω ∈ s, g.mean (f ω) := by
  unfold mean
  rw [expect_comm s]
  apply expect_congr rfl
  intro o _
  rw [expect_comm s]
  exact expect_congr rfl fun _ _ => (expect_sum_comm _ _ _).symm

theorem mean_const_mul (c : ℝ) (f : Tile → ℝ) :
    g.mean (fun T => c * f T) = c * g.mean f := by
  simp_rw [mean,← mul_sum,← mul_expect]

theorem mean_add (f f' : Tile → ℝ) :
    g.mean (fun T => f T + f' T) = g.mean f + g.mean f' := by
  simp_rw [mean,sum_add_distrib,expect_add_distrib]

theorem mean_index (f : Tile → ℝ) :
    g.mean f = 𝔼 o ∈ g.origins, (∑ T ∈ g.tiles o, f T) / g.R :=
  expect_congr rfl fun o ho => (g.schedule o ho).expect_selected f

/-- The only averaging condition needed on the distribution of origins. -/
def Regular (A B : ℕ) (ε : ℝ) : Prop :=
  ∀ t, t ≤ Fintype.card α → ∀ i < g.n,
    (𝔼 o ∈ g.origins, bad (g.tiles o) (g.level o) g.D t A B i) ≤ ε

noncomputable def rate (B : ℕ) (ε : ℝ) : ℝ := (4*B + 3*g.n*ε) / g.R

theorem mean_incident [DecidableEq α] (hh : Hit wt p z t) (ha : Cap α A) (hwt : ∀ x, 0 < wt x)
    (hD : ∀ i < g.n, 2*A+1 ≤ g.D i) (hr : g.Regular A B ε) :
    g.mean (incident wt p z) ≤ 1 + g.rate B ε := by
  have h1 := expect_le_expect (fun o ho =>
    (g.schedule o ho).expect_incident hh ha hwt g.decreasing hD B)
  rw [expect_add_distrib,expect_const g.nonempty,← expect_div,
      expect_add_distrib,expect_const g.nonempty,← mul_expect,expect_sum_comm] at h1
  refine h1.trans (add_le_add_right (div_le_div_of_nonneg_right
    (add_le_add_right ?_ _) (Nat.cast_nonneg g.R)) _)
  have hb : (∑ i ∈ range g.n, 𝔼 o ∈ g.origins, bad (g.tiles o) (g.level o) g.D t A B i)
      ≤ (g.n : ℝ) * ε := calc
    _ ≤ ∑ _i ∈ range g.n, ε := sum_le_sum fun i hi => hr t hh.time i (mem_range.mp hi)
    _ = _ := by simp
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by norm_num)

end Grid



variable [DecidableEq α] {Ω : Type*} {s : Finset Ω} {f : Ω → ℕ → Finset α}

noncomputable def covers (wt : α → ℕ) (z : ℕ) (T : Tile) (X : Finset α) : ℝ :=
  if weight wt (T.low X) ≤ z ∧ z ≤ weight wt (T.high X) then 1 else 0

noncomputable def raw (wt : α → ℕ) (z : ℕ) (T : Tile) : ℝ :=
  𝔼 X ∈ traces (T.fixedPart α), covers wt z T X

noncomputable def charge (wt : α → ℕ) (z : ℕ) (T : Tile) : ℝ :=
  mass (T.fixedPart α) * raw wt z T

theorem covers_picked (wt : α → ℕ) (z : ℕ) (T : Tile) (p : ℕ → Finset α) :
    covers wt z T (T.picked p) = if T.Pays wt p z then 1 else 0 := by
  by_cases h : T.Pays wt p z
  · rw [ite_eq_left h]
    unfold Tile.Pays at h
    rw [covers, ite_eq_left h]
  · rw [ite_eq_right h]
    unfold Tile.Pays at h
    rw [covers, ite_eq_right h]

theorem PathLaw.raw_eq (hf : PathLaw (required α) (possible α) (Fintype.card α) s f)
    (hw : T.Whole α) (hc : T.Clean α) (wt : α → ℕ) (z : ℕ) :
    raw wt z T = 𝔼 w ∈ s, covers wt z T (T.picked (f w)) :=
  (hf.on_factor (T.ordered.trans hw) (hc.factor_at ⟨le_rfl,T.ordered⟩) (covers wt z T)).symm

theorem PathLaw.charge_eq (hf : PathLaw (required α) (possible α) (Fintype.card α) s f)
    (hw : T.Whole α) (hc : T.Clean α) (wt : α → ℕ) (z : ℕ) :
    charge wt z T = 𝔼 w ∈ s, incident wt (f w) z T := by
  rw [charge,hf.raw_eq hw hc,mul_expect]
  apply expect_congr rfl
  intro w _
  rw [covers_picked,incident]
  split <;> simp

/-- Averaging over traces implements one of the two reciprocals.
The other reciprocal pays for the extra neighbours counted by the telescope. -/
theorem Grid.mean_charge (g : Grid α) {ε : ℝ}
    (ha : Cap α A) (hwt : ∀ x, 0 < wt x)
    (hD : ∀ i < g.n, 2*A+1 ≤ g.D i) (hr : g.Regular A B ε)
    (hz : z ≤ weight wt univ) :
    g.mean (charge wt z) ≤ 1 + g.rate B ε := by
  obtain ⟨Ω,s,f,hf⟩ := clock_paths α (Fintype.card α)
  let J (w : Ω) := incident wt (f w) z
  have he : g.mean (charge wt z) = g.mean (fun T => 𝔼 w ∈ s, J w T) := by
    apply g.mean_congr
    intro o ho T ht
    have h := g.schedule o ho
    exact hf.charge_eq (h.whole T ht) (h.clean T ht) wt z
  rw [he,g.mean_expect s J]
  refine le_trans ?_ (expect_const hf.nonempty _).le
  apply expect_le_expect
  intro w hw
  obtain ⟨t,hh⟩ := (hf.clockPath hw).hit hz
  exact g.mean_incident hh ha hwt hD hr

namespace Schedule

variable {D : ℕ → ℕ} {G : Finset Tile} {level index : Tile → ℕ}
    (h : Schedule α D n R G level index)
include h

theorem picked_all (hh : Hit wt p z t) (ha : Cap α A) (hwt : ∀ x, 0 < wt x)
    (hD : ∀ i < n, 2*A+1 ≤ D i) :
    (∑ T ∈ G, covers wt z T (T.picked p)) ≤ R + (n : ℝ) * 3 := by
  have hs : (∑ T ∈ G, covers wt z T (T.picked p)) =
      (∑ _T ∈ through G wt p z t, (1 : ℝ)) + (∑ _T ∈ extra G wt p z t, (1 : ℝ)) := by
    rw [through,extra,sum_filter,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro T _
    rw [covers_picked]
    by_cases hp : T.Pays wt p z <;> by_cases ht : T.Contains t <;> simp [hp,ht]
  rw [hs]
  have hem : ∀ T ∈ extra G wt p z t, level T ∈ range n :=
    fun T ht => mem_range.mpr (h.levels T (mem_filter.mp ht).1)
  apply add_le_add
  · simpa using (Nat.cast_le (α := ℝ)).mpr (h.through_card wt p z t)
  · rw [← sum_fiberwise_of_maps_to hem]
    calc
      _ ≤ ∑ _i ∈ range n, (3 : ℝ) := by
        apply sum_le_sum
        intro i hi
        simp only [sum_const,nsmul_eq_mul,mul_one]
        exact_mod_cast h.extras_all hh ha hwt (hD i (mem_range.mp hi))
      _ = _ := by simp

/-- Unweighted incidence bound at a fixed grid and fixed clean index if R=1.
No exclusion of boundary origins or positions is required. -/
theorem raw_all (ha : Cap α A) (hwt : ∀ x, 0 < wt x)
    (hD : ∀ i < n, 2*A+1 ≤ D i) (hz : z ≤ weight wt univ) :
    (∑ T ∈ G, raw wt z T) ≤ R + (n : ℝ) * 3 := by
  obtain ⟨Ω,s,f,hf⟩ := clock_paths α (Fintype.card α)
  have he : (∑ T ∈ G, raw wt z T) =
      ∑ T ∈ G, 𝔼 w ∈ s, covers wt z T (T.picked (f w)) :=
    sum_congr rfl fun T ht => hf.raw_eq (h.whole T ht) (h.clean T ht) wt z
  rw [he,← expect_sum_comm]
  refine le_trans ?_ (expect_const hf.nonempty _).le
  apply expect_le_expect
  intro w hw
  obtain ⟨t,hh⟩ := (hf.clockPath hw).hit hz
  exact h.picked_all hh ha hwt hD

end Schedule
end Erdos1183.Tree



