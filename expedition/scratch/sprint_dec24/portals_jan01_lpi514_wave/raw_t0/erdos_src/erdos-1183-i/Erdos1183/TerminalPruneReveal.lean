import Erdos1183.TerminalPruneTest

/-! Prune only against the successful starts. This permits a coarse
deterministic contact bound at the first stage and an exponentially
cheaper bound after one sample. -/

namespace Erdos1183.Terminal.Run
open Finset Law
open scoped Classical
noncomputable section

variable {α β Ω : Type*} [Fintype Ω] {μ : Law Ω} {B : Set Ω}
variable {V : Finset α} {L : α → Finset β} {r q : ℕ} {d b : ℝ}
variable {X : Ω → Finset α}

theorem realized_moment
    (h : ∀ ω ∈ B, ∀ x ∈ X ω, ((X ω).filter fun y => ¬ Disjoint (L y) (L x)).card ≤ r)
    (hd : 0 ≤ d) (hb : 0 ≤ b)
    (hx : ∀ ω ∈ B, X ω ⊆ V ∧ d+↑(q*r) ≤ ((X ω).card:ℝ))
    (hm : ∀ t ∈ records L V q, μ.P {ω | ω ∈ B ∧ ∀ i, t i ∈ X ω} ≤ b^q) :
    d^q * μ.P B ≤ ((V.card:ℝ)*b)^q := by
  let A (t : Fin q → α) := {ω | ω ∈ B ∧ ∀ i, t i ∈ X ω}
  let g (ω : Ω) := ∑ t ∈ records L V q, ind (A t) ω
  have hmark : d^q * μ.P B ≤ μ.E g := by
    refine μ.markov (fun ω => sum_nonneg fun _ _ => ind_nn _ _) ?_
    intro ω hω
    obtain ⟨hs,hc⟩ := hx ω hω
    have h₀ : d ≤ ((X ω).card-q*r:ℕ) := by
      have hh : q*r ≤ (X ω).card := by
        exact_mod_cast show ((q*r:ℕ):ℝ) ≤ ((X ω).card:ℝ) by linarith
      rw [Nat.cast_sub hh]
      linarith
    have hr : ((X ω).card-q*r)^q ≤ (records L (X ω) q).card := by
      apply records_lower
      intro x hxi
      exact h ω hω x hxi
    refine (pow_le_pow_left₀ hd h₀ q).trans ?_
    rw [← Nat.cast_pow]
    refine (Nat.cast_le.mpr hr).trans ?_
    calc
      ((records L (X ω) q).card:ℝ) =
          ∑ t ∈ records L (X ω) q, ind (A t) ω := by
        rw [sum_congr rfl (g := fun _ => (1:ℝ))
          (fun t ht => ind_of_mem (show ω ∈ A t from ⟨hω,(mem_records.mp ht).1⟩))]
        simp
      _ ≤ g ω := sum_le_sum_of_subset_of_nonneg (records_mono hs L q)
        (fun _ _ _ => ind_nn _ _)
  refine hmark.trans ?_
  unfold g
  rw [μ.E_sum _ (fun t => ind (A t)),mul_pow]
  refine (sum_le_sum hm).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast records_upper L V q) (pow_nonneg hb _)

theorem realized_half
    (h : ∀ ω ∈ B, ∀ x ∈ X ω, ((X ω).filter fun y => ¬ Disjoint (L y) (L x)).card ≤ r)
    (hd : 0 < d) (hb : 0 ≤ b) (hv : 2*((V.card:ℝ)*b) ≤ d)
    (hx : ∀ ω ∈ B, X ω ⊆ V ∧ d+↑(q*r) ≤ ((X ω).card:ℝ))
    (hm : ∀ t ∈ records L V q, μ.P {ω | ω ∈ B ∧ ∀ i, t i ∈ X ω} ≤ b^q) :
    μ.P B * 2^q ≤ 1 := by
  have hh := realized_moment h hd.le hb hx hm
  apply le_of_mul_le_mul_left _ (pow_pos hd q)
  calc
    d^q * (μ.P B * 2^q) = 2^q * (d^q * μ.P B) := by ring
    _ ≤ 2^q * ((V.card:ℝ)*b)^q := mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ d^q * 1 := by
      rw [← mul_pow,mul_one]
      exact pow_le_pow_left₀ (by positivity) hv q

end
noncomputable section

variable {β γ Ω ι : Type*} [Fintype Ω] {μ : Law Ω} {B : Set Ω}
variable {G : ℤ → β} {W : ℤ → γ} {P : Finset ℤ} {V A : Finset ℕ}
variable {R : Finset ι} {Y : ℕ → ι → Finset ℕ} {X Z : Ω → Finset ℕ}
variable {q g w s r : ℕ} {d b : ℝ}

theorem Quote.realized (h : Quote μ B X G W A (q*s) (q*g) (q*w) (b^q))
    (hr : ∀ x y : ℕ, W x = W y → G x = G y) (hb : 0 ≤ b)
    (he : ∀ ω ∈ B, ∀ j ∈ Z ω, ∃ u ∈ R, Realizes G W A s g w P Y X ω j u)
    (hc : ∀ ω ∈ B, ∀ x ∈ Z ω, ((Z ω).filter fun y =>
      ¬ Disjoint (offsetKeys G P y) (offsetKeys G P x)).card ≤ r)
    (hd : 0 < d) (hv : 2*((V.card:ℝ)*((R.card:ℝ)*b)) ≤ d)
    (hx : ∀ ω ∈ B, Z ω ⊆ V ∧ d+↑(q*r) ≤ ((Z ω).card:ℝ)) :
    μ.P B * 2^q ≤ 1 :=
  realized_half hc hd (by positivity) hv hx (fun _ ht => h.menu hr hb he ht)

end
end Erdos1183.Terminal.Run
