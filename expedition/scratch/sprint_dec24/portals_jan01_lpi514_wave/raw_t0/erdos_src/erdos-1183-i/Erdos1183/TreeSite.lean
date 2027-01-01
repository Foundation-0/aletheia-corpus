import Erdos1183.TreeParams

/-! Construct the actual expansion from its one-window tests and
the branch name. The estimates below apply to each origin and
retained-index choice, before taking tile expectations. -/

namespace Erdos1183.Tree.Dyadic
open Finset Nest Terminal
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {P : Node α} {wt : α → ℕ}
    {V β κ Ω γ : Type*} [DecidableEq γ]
    {S : Words.System V β κ Ω} {v : V} {ω : Ω}
    {tag : ℕ → ℕ → γ} {name : ℕ → Tile → V}
    {cover : ℕ → ℕ → Tile → Prop} {fail : ℕ → Tile → Prop}
    {K d o k : ℕ} {T : Tile}

structure Site (P : Node α) (wt : α → ℕ) where
  q : Params (P.length wt)
  sites : Finset ℕ
  win : q.Window sites
  pos : ∀ x, 0 < wt x
  hit : ∀ I, IsIdeal I → P.base + weight (P.subwt wt) I ∈ sites
  carry : P.copies ≤ 2^q.r
  J : Extension ↥P.active

namespace Site
variable (s : Site P wt)

omit [PartialOrder α] [Fintype α] in
theorem sub : weight (P.subwt wt) univ + 1 = P.length wt := by
  rw [P.subwt_full,Node.length]

theorem cap : Cap ↥P.active s.win.g.cap := s.win.optional (P.subwt_pos s.pos) s.hit

noncomputable def step (fail : ℕ → Tile → Prop) (cover : ℕ → ℕ → Tile → Prop) : Step P wt where
  band := s.q.fine
  A := s.win.g.cap
  H := mass s.q.a
  M := 2^s.q.w
  c := s.q.c
  J := s.J
  fail := fail
  cover := cover
  cap := s.cap
  rates := s.q.scales.supports s.win.cap
  shrink := s.q.scales.shrink s.win.cap

noncomputable def proposed := s.q.fine.initial (P.subwt wt) (2^s.q.w) (mass s.q.a)

theorem chosen (ht : T ∈ (s.step fail cover).grid.chosen o k) :
    T ∈ s.proposed.chosen o k ∧ ¬fail o T := by
  unfold proposed
  have h := s.q.fine.plan_chosen (P.subwt wt) (2^s.q.w) (mass s.q.a) fail o k
  unfold step Step.grid at ht
  exact mem_filter.mp (h ▸ ht)

theorem admit_if (ht : T ∈ s.proposed.chosen o k) (hf : ¬ fail o T) :
    T ∈ (s.q.fine.plan (P.subwt wt) (2^s.q.w) (mass s.q.a) fail).chosen o k := by
  rw [s.q.fine.plan_chosen]
  exact mem_filter.mpr ⟨ht,hf⟩

theorem proposed_length (ht : T ∈ s.proposed.chosen o k) :
    volume s.q.a ≤ (P.child wt T).length wt ∧
    (P.child wt T).length wt ≤ 2^(100*s.q.a) := by
  have hc : T ∈ (s.q.fine.plan (P.subwt wt) (2^s.q.w) (mass s.q.a) (fun _ _ => False)).chosen o k :=
      s.admit_if ht (fun h => h)
  obtain ⟨hi,hl⟩ := s.q.fine.widths hc s.cap (P.subwt_pos s.pos)
  rw [P.child_length]
  exact ⟨s.q.scales.child_low s.win.cap hi,hl.trans (s.q.scales.child_high s.win.cap)⟩

theorem proposed_size (ht : T ∈ s.proposed.chosen o k) :
    volume s.q.a ≤ (P.child wt T).active.card+1 := by
  obtain ⟨hw,hc,_,_⟩ := s.q.fine.initial_spec ht
  have he : ∃ i < s.q.fine.n, T.D = s.q.fine.period i := by
    have : T ∈ (s.q.fine.plan (P.subwt wt) (2^s.q.w) (mass s.q.a) (fun _ _ => False)).chosen o k :=
      s.admit_if ht (fun h => h)
    exact (s.q.fine.accepted this).2.2.2.2
  obtain ⟨i,hi,hD⟩ := he
  have hlow := s.q.fine.decreasing (show i ≤ s.q.fine.n-1 by omega)
  rw [← hD] at hlow
  obtain ⟨_,_,_,hm,_⟩ := hc.sizes hw s.cap
  change volume _ ≤ (extend (T.moving ↥P.active)).card+1
  rw [Active.card_extend]
  exact s.q.scales.child_low s.win.cap (hlow.trans hm)



theorem proposed_copies (hp : P.Separated) (ht : T ∈ s.proposed.chosen o k) :
    (P.child wt T).copies ^ s.q.c ≤ (P.child wt T).length wt := by
  have he := (s.q.fine.initial_spec ht).2.2.2.1
  have hs : (traces (T.fixedPart ↥P.active)).card ≤ 2^s.q.w := he
  rw [hp.child_copies]
  refine (Nat.pow_le_pow_left (two_mul s.carry hs) _).trans ?_
  rw [← pow_mul,Nat.mul_comm _ s.q.c,Nat.mul_add]
  refine le_trans (two_mono ?_) (s.proposed_length ht).1
  have := s.q.carry
  have := Nat.mul_le_mul_left s.q.c s.q.small
  omega

structure Projected (S : Words.System V β κ Ω) (v : V) (name : ℕ → Tile → V)
    (tag : ℕ → ℕ → γ) (K : ℕ) : Prop where
  loads : ∀ j ∈ P.shifts wt, ∀ x, ((range (P.length wt)).filter fun z => tag j z = x).card ≤ K
  small : K ≤ 2^s.q.a
  arity : S.arity v ≤ 2^(s.q.b/2)
  kinds : (S.kinds v).card ≤ 2^s.q.a
  branch : ∀ o ∈ s.proposed.origins, ∀ k < s.q.a/4,
    S.Branch v (s.proposed.chosen o k) (name o)
      (project (P.shifts wt) tag (fun T => T.foot (P.subwt wt)))

theorem counts (h : s.Projected S v name tag K) :
    Counts s.q.a s.q.b s.win.g.cap (2^s.q.w)
      (P.shifts wt).card K (S.arity v) (S.kinds v).card :=
  ⟨s.win.cap,two_mono s.q.thin,(P.shift_card wt).trans (s.carry.trans (two_mono s.q.short)),
    h.small,h.arity,h.kinds⟩

theorem skipped (h : s.Projected S v name tag K) (hp : ¬ S.fails (d+1) v ω)
    (ho : o ∈ s.proposed.origins) (hk : k < s.q.a/4) :
    (omitted ↥P.active ((s.step (fun o T => S.fails d (name o T) ω) cover).grid.chosen o k)).card *
      2^s.q.p ≤ 8 * P.length wt :=
  s.q.scales.omitted_count sub (P.subwt_pos s.pos) s.cap s.J (s.counts h)
    (s.win.reg (P.subwt_pos s.pos) s.hit sub) (s.win.reg' (P.subwt_pos s.pos) s.hit sub)
    h.loads hp hk (h.branch o ho k hk)

end Site
end Erdos1183.Tree.Dyadic


