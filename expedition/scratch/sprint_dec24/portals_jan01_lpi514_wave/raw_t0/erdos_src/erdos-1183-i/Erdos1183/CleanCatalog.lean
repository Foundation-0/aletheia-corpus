import Erdos1183.CleanBlocks
import Erdos1183.CleanObservation

/-!
Per-key check for the entire scheduled comparison. The arithmetic
partition is fixed before prior observations are drawn. Its size is
permitted to be exponential in a fixed power of the gate height.
-/
namespace Erdos1183.Near.Schedule
open Finset Law
open scoped Classical
noncomputable section

variable {ι α β τ M F γ Y Ξ δ B : Type*} {κ : ℕ → ℕ → Type*} {U : Finset Slot}
  [DecidableEq M] [DecidableEq F]
  {D : Design τ κ M F γ} {h : List τ} {u : ℝ} {Q t : ℕ}

structure Catalog (D : Design τ κ M F γ) (h : List τ)
    (Q t : ℕ) (u : ℝ) (δ B : Type*) where
  classes : Finset δ
  candidates : δ → Finset τ
  band : δ → ℕ
  cover : ∀ j, D.active j → ∃ a ∈ classes, j ∈ candidates a
  bound : classes.card ≤ 2^((t+1)^6)
  slack : ∀ a ∈ classes, u + (((t+1)^6:ℕ):ℝ) ≤ saving (band a)
  words : ∀ a ∈ classes, Block D h (candidates a) Q (band a) B

theorem Catalog.paid (d : Catalog D h Q t u δ B) (hq : h.length < Q) :
    ∃ (A : Finset δ) (T : δ → Finset τ) (f : δ → ℝ),
      (∀ j, D.price h j = .zero ∨ ∃ a ∈ A, j ∈ T a) ∧
      (∀ a ∈ A, Paid (D.price h) (T a) (f a)) ∧
      ∑ a ∈ A, Real.exp (-(f a)) ≤ Real.exp (-u) := by
  let v := (((t+1)^6:ℕ):ℝ)
  refine ⟨d.classes,d.candidates,fun a => saving (d.band a),?_,
    fun a ha => (d.words a ha).paid hq,?_⟩
  · intro j
    by_cases hj : D.active j
    · exact Or.inr (d.cover _ hj)
    exact Or.inl (dite_eq_right hj)
  have hr : (d.classes.card:ℝ) ≤ Real.exp v := by
    have hc : (d.classes.card:ℝ) ≤ 2^((t+1)^6) := by exact_mod_cast d.bound
    have he : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
    refine hc.trans ((pow_le_pow_left₀ (by norm_num) he _).trans_eq ?_)
    rw [← Real.exp_nat_mul,mul_one]
  refine (sum_le_sum (g := fun _ => Real.exp (-(u+v)))
    (fun a ha => Real.exp_le_exp.mpr (neg_le_neg (d.slack a ha)))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,show v + -(u+v) = -u by ring]

namespace Machine

variable [Fintype α] [Fintype Ξ] [Fintype Y] [Fintype ι] [DecidableEq ι]
  [DecidableEq γ] [∀ u l, Fintype (κ u l)]
  {m : Machine α τ κ U} {ν : Law α} {μ : Law (Store α κ U)}
  {g : Slot} {k : κ g.1 g.2} {P L : List Slot}

structure CheckKey (m : Machine α τ κ U) (ν : Law α) (P : List Slot)
    (μ : Law (Store α κ U)) (g : Slot) (k : κ g.1 g.2)
    (M F γ β Ξ Y ι δ B : Type*) [DecidableEq M] [DecidableEq F] [DecidableEq γ]
    [Fintype Ξ] [Fintype Y] [Fintype ι] [DecidableEq ι] where
  design : Design τ κ M F γ
  order : ℕ
  net : ℝ
  exposure : ℝ
  fees : Funding order net exposure (m.cost g/4) (m.fee g k)
  catalog : ∀ l : List τ, l.length < order →
    Nonempty (Catalog design l order g.1 net δ B)
  reports : ∀ h : List τ, h.length = order →
    Nonempty (m.Observation ν P μ g k exposure design h β Ξ Y ι)

def CheckKey.grant (c : m.CheckKey ν P μ g k M F γ β Ξ Y ι δ B) :
    m.Grant ν P μ g k β γ Ξ Y ι δ where
  q := c.design.price
  order := c.order
  net := c.net
  cost := c.exposure
  funded := c.fees
  extensions l hl := (c.catalog l hl).elim (fun d => d.paid hl)
  full h hh := (c.reports h hh).map Observation.exposure

variable [Fintype τ]

def checked (m : Machine α τ κ U) (ν : Law α) (L : List Slot)
    (M F γ β Ξ Y ι δ B : Type*) [DecidableEq M] [DecidableEq F] [DecidableEq γ]
    [Fintype Ξ] [Fintype Y] [Fintype ι] [DecidableEq ι] :=
  ∀ P g S, L = P ++ g::S →
    ∀ μ, m.Trace (emptyBank κ U ν) P μ →
      ∀ k, Nonempty (m.CheckKey ν P μ g k M F γ β Ξ Y ι δ B)

theorem checked.funded (c : m.checked ν L M F γ β Ξ Y ι δ B) :
    m.funded ν L β γ Ξ Y ι δ :=
  fun P g S he μ tr k => (c P g S he μ tr k).map CheckKey.grant

end Machine
end
end Erdos1183.Near.Schedule
