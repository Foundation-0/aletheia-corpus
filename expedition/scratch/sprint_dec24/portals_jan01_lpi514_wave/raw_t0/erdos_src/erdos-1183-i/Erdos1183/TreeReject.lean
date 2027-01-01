import Erdos1183.TreeOmit

/-! Combine two bands with independent active-set exceptions. Failed child
names need only have a common key for each test they share. -/

namespace Erdos1183.Tree.Band
open Finset Nest
open scoped Classical BigOperators

variable (s : Band)
    {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {wt : α → ℕ} {m M H Q A o k : ℕ} {T : Tile}
    {E : Finset ℕ} {J γ : Type*} [DecidableEq γ]
    {tag : J → ℕ → γ} {Y : Finset J}

def siteBudget (A M H Ysize : ℕ) :=
  Ysize * (M * ((s.period 0 + 2*A)*H + 1))

theorem sites (ht : T ∈ (s.initial wt M H).chosen o k)
    (ha : Cap α A) (hwt : ∀ x, 0 < wt x) :
    (project Y tag (fun T => T.foot wt) T).card ≤ s.siteBudget A M H Y.card := by
  obtain ⟨hw,hc,hp,he⟩ := s.initial_spec ht
  exact (project_card _ _ _ _).trans (Nat.mul_le_mul_left _ ((T.foot_card wt).trans
    (Nat.mul_le_mul he.1 ((he.width hc hw ha hwt).2.trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right hp _)) _)))))

theorem busy_mono (α : Type*) [PartialOrder α] [Fintype α] {m m' : ℕ} (hm : m ≤ m') (t : ℕ) :
    busy α m' t ⊆ busy α m t := by
  intro x hx
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hm.trans (mem_filter.mp hx).2⟩,hx'⟩

open Words

variable {Ω V β κ : Type*} {S : System V β κ Ω} {v : V} {ω : Ω}
  {d K : ℕ} {name : ℕ → Tile → V}

def failBudget (A M H Ysize K Esize Q arity kinds : ℕ) :=
   kinds * arity * s.siteBudget A M H Ysize * (Ysize * K * (Esize + Q))

variable {m' Q' : ℕ} {E' : Finset ℕ}

/-- The overlap saving is measured on the larger scales. It is crucial
that neither the exceptional set nor the gain parameter here is the one
used for cleaning the finer band. -/
theorem failed (l : Band)
    (hb : S.Branch v ((s.initial wt M H).chosen o k) (name o)
      (project Y tag (fun T => T.foot wt)))
    (h : ¬ S.fails (d+1) v ω) (hwt : ∀ x, 0 < wt x) (ha : Cap α A)
    (hr : Fintype.card α+1 ≤ l.rows.D 0)
    (hA : A+s.period 0 ≤ m')
    (hm : ∀ i < l.n, m' ≤ 2*l.rows.cells l.b i)
    (hE : ∀ t ≤ Fintype.card α, t ∉ E' → (traces (busy α m' t)).card^(8*16384) ≤ 2^l.n)
    (hQ : 4*(l.rows.D 0 : ℝ) ≤ Q' * gainBase^l.n)
    (hK : ∀ j ∈ Y, ∀ a, ((range (Erdos1183.weight wt univ+1)).filter
        fun z => tag j z = a).card ≤ K) :
    (timesOf (((s.initial wt M H).chosen o k).filter fun T => S.fails d (name o T) ω)).card ≤
      s.failBudget A M H Y.card K E'.card Q' (S.arity v) (S.kinds v).card :=
  hb.bad_tiles h l.rows l.deep l.many hr (fun i hi => hA.trans (hm i hi)) hm hwt ha
    (fun _ ht => (s.initial_spec ht).1) (fun _ ht => (s.initial_spec ht).2.1)
    (fun _ ht => (s.initial_spec ht).2.2.1) ((Nat.le_add_left _ _).trans hA)
    hE hQ hK (fun _ ht => s.sites ht ha hwt)

def waste (A M H Ysize K Esize Q outerE outerQ arity kinds heavyCount : ℕ) :=
  Esize + 2*s.period 0 + heavyCount * (4*s.period 0+1) + Q +
      s.failBudget A M H Ysize K outerE outerQ arity kinds

theorem rejection_bound (l : Band)
    (hb : S.Branch v ((s.initial wt M H).chosen o k) (name o)
      (project Y tag (fun T => T.foot wt)))
    (h : ¬ S.fails (d+1) v ω) (hwt : ∀ x, 0 < wt x) (ha : Cap α A)
    (J₀ : Extension α) (hk : k < s.n/4)
    (hr : Fintype.card α+1 ≤ s.rows.D 0) (hr' : Fintype.card α+1 ≤ l.rows.D 0)
    (hm : ∀ i < s.n, m ≤ 2*s.rows.cells s.b i)
    (hE : ∀ t ≤ Fintype.card α, t ∉ E → (traces (busy α m t)).card ≤ M)
    (hM : M^(8*16384) ≤ 2^s.n)
    (hQ : 3*(s.rows.D 0 : ℝ) ≤ Q * gainBase^s.n)
    (hA : A+s.period 0 ≤ m')
    (hm' : ∀ i < l.n, m' ≤ 2*l.rows.cells l.b i)
    (hE' : ∀ t ≤ Fintype.card α, t ∉ E' → (traces (busy α m' t)).card^(8*16384) ≤ 2^l.n)
    (hQ' : 4*(l.rows.D 0 : ℝ) ≤ Q' * gainBase^l.n)
    (hK : ∀ j ∈ Y, ∀ a, ((range (Erdos1183.weight wt univ+1)).filter
        fun z => tag j z = a).card ≤ K) :
    (omitted α ((s.plan wt M H (fun o T => S.fails d (name o T) ω)).chosen o k)).card ≤
      s.waste A M H Y.card K E.card Q E'.card Q' (S.arity v) (S.kinds v).card (heavy wt H).card :=
  s.omitted_bound J₀.valid hk hr hm hE hM hQ (s.failed l hb h hwt ha hr' hA hm' hE' hQ' hK)

end Erdos1183.Tree.Band
