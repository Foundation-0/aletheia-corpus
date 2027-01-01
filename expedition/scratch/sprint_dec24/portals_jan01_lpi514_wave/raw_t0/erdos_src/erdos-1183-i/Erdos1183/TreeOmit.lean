import Erdos1183.TreeBand

/-! Omitted times in a fixed origin and index. The clean and footprint
estimates use two different bands. The inner band generates tiles, the
outer band controls the cost of rejected tiles. -/

namespace Erdos1183.Tree.Band
open Finset Nest Block
open scoped Classical BigOperators

variable (s : Band)
    {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {wt e : α → ℕ} {m M H Q Z A o k : ℕ} {T : Tile}
    {E : Finset ℕ} {fail : ℕ → Tile → Prop}

noncomputable def initial (wt : α → ℕ) (M H : ℕ) :=
  s.scales.grid (fun _ => Eligible wt M H) α

noncomputable def plan (wt : α → ℕ) (M H : ℕ) (fail : ℕ → Tile → Prop) :=
  s.scales.grid (fun o T => Eligible wt M H T ∧ ¬fail o T) α

theorem periodic (wt : α → ℕ) (M H : ℕ) (fail : ℕ → Tile → Prop) :
    (s.plan wt M H fail).Periodic :=
  s.scales.periodic _ _

theorem plan_chosen (wt : α → ℕ) (M H : ℕ) (fail : ℕ → Tile → Prop) (o k : ℕ) :
    (s.plan wt M H fail).chosen o k =
      ((s.initial wt M H).chosen o k).filter (fun T => ¬ fail o T) := by
  ext T
  simp only [plan,initial,Scales.grid,Grid.chosen,Scales.retained,selected,mem_filter]
  tauto

theorem initial_spec (ht : T ∈ (s.initial wt M H).chosen o k) :
    T.Whole α ∧ T.Clean α ∧ T.D ≤ s.period 0 ∧ Eligible wt M H T := by
  obtain ⟨⟨ht,_,hu⟩,_⟩ := mem_filter.mp ht |>.imp_left mem_filter.mp
  obtain ⟨⟨i,_,hd⟩,hw,hc,_⟩ := (s.scales.mem_candidates α).mp ht
  exact ⟨hw,hc,hd.le.trans (s.decreasing (Nat.zero_le i)),hu⟩

theorem accepted (ht : T ∈ (s.plan wt M H fail).chosen o k) :
    T.Whole α ∧ T.Clean α ∧ Eligible wt M H T ∧ ¬fail o T ∧ ∃ i < s.n, T.D = s.period i := by
  rw [s.plan_chosen] at ht
  obtain ⟨ht,hf⟩ := mem_filter.mp ht
  obtain ⟨hw,hc,_,he⟩ := s.initial_spec ht
  obtain ⟨⟨ht,_⟩,_⟩ := mem_filter.mp ht |>.imp_left mem_filter.mp
  exact ⟨hw,hc,he,hf,((s.scales.mem_candidates α).mp ht).1⟩

theorem widths (ht : T ∈ (s.plan wt M H fail).chosen o k) (ha : Cap α A)
    (hwt : ∀ x, 0 < wt x) :
    s.period (s.n-1) ≤ childLength wt T + A ∧
      childLength wt T ≤ (s.period 0 + 2*A)*H+1 := by
  obtain ⟨hw,hc,he,_,i,hi,hd⟩ := s.accepted ht
  obtain ⟨h1,h2⟩ := he.width hc hw ha hwt
  rw [hd] at h1 h2
  exact ⟨(s.decreasing (show i ≤ s.n-1 by omega)).trans h1,
    h2.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _
      (Nat.add_le_add_right (s.decreasing (Nat.zero_le i)) _)) _)⟩

theorem omitted_subset (he : ∀ x, Entry x (e x)) (hk : k < s.n/4)
    (hm : ∀ i < s.n, m ≤ 2*s.rows.cells s.b i)
    (hE : ∀ t ≤ Fintype.card α, t ∉ E → (traces (busy α m t)).card ≤ M)
    (H o : ℕ) (fail : ℕ → Tile → Prop) :
    omitted α ((s.plan wt M H fail).chosen o k) ⊆
      E ∪ edges (Fintype.card α) (s.period 0) ∪ nearHeavy wt e H (s.period 0) ∪
      s.sparse α m M ∪ timesOf (((s.initial wt M H).chosen o k).filter (fail o)) := by
  intro t ht
  obtain ⟨ht,hout⟩ := mem_sdiff.mp ht
  rw [mem_union,mem_union,mem_union,mem_union]
  have hr := Nat.lt_succ_iff.mp (mem_range.mp ht)
  by_cases he' : t ∈ E
  · exact .inl (.inl (.inl (.inl he')))
  by_cases hb : t ∈ edges (Fintype.card α) (s.period 0)
  · exact .inl (.inl (.inl (.inr hb)))
  by_cases hh : t ∈ nearHeavy wt e H (s.period 0)
  · exact .inl (.inl (.inr hh))
  have hu := hE t hr he'
  by_cases hg : (s.scales.goodLevels α t).card < s.scales.R
  · exact .inl (.inr (mem_filter.mpr ⟨ht,hu,hg⟩))
  obtain ⟨hl,hr'⟩ := away_edges hr hb
  have ha : ∀ T ∈ s.scales.candidates α o, T.Contains t → Eligible wt M H T := by
    intro T hT hct
    obtain ⟨⟨i,hi,hd⟩,_,hc,_⟩ := (s.scales.mem_candidates α).mp hT
    have hm' : m ≤ T.D := by
      change i < s.n at hi
      change T.D = s.period i at hd
      rw [hd,s.at_level hi]
      have := hm i hi
      omega
    exact usable he hc hct hm' (hd.le.trans (s.decreasing (Nat.zero_le i))) hh hu
  obtain ⟨T,hT,hct⟩ := s.scales.cover (fun _ => Eligible wt M H)
    hl hr' (not_lt.mp hg) o hk ha
  right
  apply mem_timesOf.mpr
  refine ⟨T,mem_filter.mpr ⟨hT,?_⟩,hct⟩
  by_contra hf
  apply hout
  rw [s.plan_chosen]
  exact mem_timesOf.mpr ⟨T,mem_filter.mpr ⟨hT,hf⟩,hct⟩

theorem omitted_bound (he : ∀ x, Entry x (e x)) (hk : k < s.n/4)
    (hr : Fintype.card α+1 ≤ s.rows.D 0)
    (hm : ∀ i < s.n, m ≤ 2*s.rows.cells s.b i)
    (hE : ∀ t ≤ Fintype.card α, t ∉ E → (traces (busy α m t)).card ≤ M)
    (hM : M^(8*16384) ≤ 2^s.n)
    (hQ : 3*(s.rows.D 0 : ℝ) ≤ Q * gainBase^s.n)
    (hf : (timesOf (((s.initial wt M H).chosen o k).filter (fail o))).card ≤ Z) :
    (omitted α ((s.plan wt M H fail).chosen o k)).card ≤
      E.card + 2*s.period 0 + (heavy wt H).card * (4*s.period 0+1) + Q + Z := by
  refine (card_le_card (s.omitted_subset he hk hm hE H o fail)).trans ?_
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ hf)
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ (s.sparse_card hr hm hM hQ))
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ (nearHeavy_card _ _ _ _))
  exact (card_union_le _ _).trans (Nat.add_le_add_left (edges_card _ _) _)

end Erdos1183.Tree.Band

