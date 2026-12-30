module

public import AbcConjecture.Foundations.WittJets.Definitions.ExactModules

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.AutomorphicFormDictionary.JointLaw
open HCone AbcFoundations.JetTheory
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {n : ℕ} {ζ : Heights.Comb W n} {κ κ₁ : ℝ} {l : ℝ≥0}
  {τ : Type} [Fintype τ] [DecidableEq τ] {E : τ → NameSampleSpace → ZMod (p ^ n)}

def zw (n : ℕ) (α : τ) (i : ℕ) : τ × Fin n → ℝ≥0 := fun q => if q.1 = α ∧ (q.2 : ℕ) + 1 = i then 1 else 0

omit [Fintype τ] in
theorem zw_zero_eq_zero (α : τ) : zw n α 0 = 0 := funext fun q => by simp [zw]

omit [Fintype τ] in
theorem zw_succ_eq_single (α : τ) (i : Fin n) : zw n α (i + 1) = Pi.single (α, i) 1 := funext fun q => by
  simp [zw, Pi.single_apply, Prod.ext_iff, Fin.ext_iff]

variable (h : Heights.IsZeta ζ κ κ₁ l) (hE : Unif fun ω α => E α ω)
include h hE

theorem zeta_zero : ζ E 0 = 0 := by simpa using h.smul E 0 0 hE

theorem zeta_sum {J : Type} (s : Finset J) (a : J → τ × Fin n → ℝ≥0) :
    ζ E (∑ k ∈ s, a k) = finsetBoxSum s fun k => ζ E (a k) := by
  rw [finsetBoxSum, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => exact zeta_zero h hE
  | cons k l ih => rw [List.map_cons, List.sum_cons, h.add E _ _ hE, ih, List.map_cons, List.foldr_cons]

theorem zeta_frameWeight_succ (α : τ) (i : Fin n) : ζ E (zw n α (i + 1)) = ζ (fun _ : Unit => E α) (Pi.single ((), i) 1) := by
  refine (h.sub E ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ (zw n α (i + 1)) hE
    fun q hq => ite_eq_right fun e => hq ⟨(), e.1.symm⟩).trans (congrArg _ (funext fun q => ?_))
  change zw n α (i + 1) (α, q.2) = _
  simp [zw, Pi.single_apply, Prod.ext_iff, Fin.ext_iff]

theorem inner_zeta_add_right (a b c : τ × Fin n → ℝ≥0) : ip (ζ E a) (ζ E (b + c)) = ip (ζ E a) (ζ E b) + ip (ζ E a) (ζ E c) := by
  simp only [h.gram E _ _ hE, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem inner_zeta_framePoints_eq_min_mul (α γ : τ) {i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) :
    ip (ζ E (zw n α i)) (ζ E (zw n γ k)) = if α = γ then (min i k : ℕ) * κ else 0 := by
  rcases i with _ | i
  · simp [zw_zero_eq_zero, zeta_zero h hE]
  rcases k with _ | k
  · simp [zw_zero_eq_zero, zeta_zero h hE]
  rw [zw_succ_eq_single α ⟨i, hi⟩, zw_succ_eq_single γ ⟨k, hk⟩, h.gram E _ _ hE,
    Finset.sum_eq_single_of_mem (α, ⟨i, hi⟩) (Finset.mem_univ _) fun x _ hx => by simp [hx],
    Finset.sum_eq_single_of_mem (γ, ⟨k, hk⟩) (Finset.mem_univ _) fun x _ hx => by simp [hx]]
  simp [Heights.gram, min_add_add_right]

end AbcFoundations.WittJets.AutomorphicFormDictionary.JointLaw
