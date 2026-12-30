import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.StatementNamedBounds

namespace AbcNumberFields.E.MachineQ.RulesAtPrimeProofs

theorem transfer_sum {α : Type} (c a b a' b' : α → ℝ) (l₀ η : ℝ) :
    ∀ pl : List α, (∀ f ∈ pl, 0 ≤ c f) →
    (∀ f ∈ pl, |a f - l₀ * a' f| ≤ η * l₀ ∧ |b f - l₀ * b' f| ≤ η * l₀) →
    (pl.map fun f => c f * (a f + b f)).sum ≤
      l₀ * (pl.map fun f => c f * (a' f + b' f)).sum + 2 * η * l₀ * (pl.map c).sum := by
  intro pl
  induction pl with
  | nil => intro _ _; simp
  | cons x t ih =>
    intro hc hab
    have hcx : 0 ≤ c x := hc x (List.mem_cons_self ..)
    have hx := hab x (List.mem_cons_self ..)
    have ht := ih (fun f hf => hc f (List.mem_cons_of_mem _ hf))
      (fun f hf => hab f (List.mem_cons_of_mem _ hf))
    have ha := (abs_le.mp hx.1).2
    have hb := (abs_le.mp hx.2).2
    have hm : c x * (a x + b x) ≤ c x * (l₀ * (a' x + b' x) + 2 * η * l₀) :=
      mul_le_mul_of_nonneg_left (by linarith) hcx
    simp only [List.map_cons, List.sum_cons]
    nlinarith

theorem length_dimension_transfer : LengthToDimensionTransfer := by
  intro α pl c a b a' b' γ R D l₀ η e hl hη hc hR hab h1
  have hX := transfer_sum c a b a' b' l₀ η pl hc hab
  set S := (pl.map c).sum with hS
  set X := (pl.map fun f => c f * (a f + b f)).sum with hXd
  set Y := (pl.map fun f => c f * (a' f + b' f)).sum with hYd
  have key : (S - γ) * (l₀ * D - R) ≤ |S - γ| * (η * l₀) := by
    calc (S - γ) * (l₀ * D - R) ≤ |(S - γ) * (l₀ * D - R)| := le_abs_self _
      _ = |S - γ| * |l₀ * D - R| := abs_mul _ _
      _ ≤ |S - γ| * (η * l₀) :=
        mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact hR) (abs_nonneg _)
  have he : l₀ * (e / l₀) = e := mul_div_cancel₀ e (ne_of_gt hl)
  have hmain : l₀ * ((S - γ) * D) ≤ l₀ * (Y + ((|S - γ| + 2 * S) * η + e / l₀)) := by
    rw [mul_add, mul_add, he]
    linarith
  exact le_of_mul_le_mul_left hmain hl

end AbcNumberFields.E.MachineQ.RulesAtPrimeProofs
