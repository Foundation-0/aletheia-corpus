/- Reading edition
Defines a finite character-weighted sum over torsion cosets, proves summand periodicity
and scalar proportionality to a translated function under the matrix and invariance
hypotheses, and establishes injectivity of integer lattice and modular coset
representatives.
-/

import P.AdditionalResults.A.AlgebraicityOfThetaTorsionValues

namespace Torsion5

open Complex Transcendence Transcendence.K
namespace ThetaProjection

open PiIExponential Matrix
section
variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ} {F : V n → ℂ} {m : ℕ}

noncomputable def Q (m : ℕ) (β : V n) (F : V n → ℂ) : V n → ℂ :=
  ∑ c : LayeredIndex n m, ex (-2 * sym β (localShiftPoint (up c))) • S (up c) F

theorem remaining_condition (hm : Even m) (hl : ∀ l, translateWitt 1 ((m : ℝ) • localShiftPoint l) F = F) {β : V n}
    {u : (n → ℤ) × (n → ℤ)} (hu : (m : ℝ) • β = localShiftPoint u) (c c' : (n → ℤ) × (n → ℤ)) :
    ex (-2 * sym β (localShiftPoint (c + (m : ℤ) • c'))) • S (c + (m : ℤ) • c') F =
      ex (-2 * sym β (localShiftPoint c)) • S c F := by
  rw [shiftOp_periodic hm hl]
  congr 1
  refine ex_eq_of_sub_even (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
  rw [latticePoint_add, latticePoint_zsmul, sym_add_right, sym_smul_right, ← sym_smul_left, Int.cast_natCast, hu,
    sym_latticePoint]
  push_cast
  ring

theorem exists_smul_translate_theta [NeZero m] (h : CellAssignment Ω) (hm : Even m) (hF : IsHolomorphicAtIdentity Ω 1 F)
    (hl : ∀ l, translateWitt 1 ((m : ℝ) • localShiftPoint l) F = F) {β : V n} {u : (n → ℤ) × (n → ℤ)}
    (hu : (m : ℝ) • β = localShiftPoint u) : ∃ c : ℂ, Q m β F = c • translateWitt 1 β (thetaChar Ω) := by
  have h₁ : IsHolomorphicAtIdentity Ω 1 (Q m β F) := Finset.sum_induction _ _ (fun _ _ => IsHolomorphicAtIdentity.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.translateWitt h _).smul _).smul _
  have h₂ : ∀ l, translateWitt 1 (localShiftPoint l) (Q m β F) =
      ex (l.1 ⬝ᵥ l.2 : ℤ) • ex (2 * sym β (localShiftPoint l)) • Q m β F := by
    intro l
    rw [Q, translate_finset_sum, ← sum_residues_shift_invariant (fun c => ex (-2 * sym β (localShiftPoint c)) • S c F) (remaining_condition hm hl hu) l,
      Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [translate_smul, translate_shiftOp, smul_comm, smul_smul (ex (2 * _)), ← ex_add, latticePoint_add, sym_add_right]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ := h.uniqueness2 (h₁.translateWitt h (-β)) fun l => by
    have e := congrArg (translateWitt 1 (-β)) (h₂ l)
    rw [translate_translate2, translate_smul, translate_smul, ex_intCast, smul_comm, ← inv_smul_eq_iff₀ (ex_ne_zero _)] at e
    rw [← e, translate_translate2, add_comm, smul_smul, sym_antisymm (localShiftPoint l), sym_neg_left]
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ (ex_ne_zero _), ← ex_add]
    congr 1
    push_cast
    ring
  refine ⟨c, ?_⟩
  rw [← translate_smul, ← hc, translate_translate2, sym_neg_left, sym_self, add_neg_cancel, translate_zero2]
  simp [ex_zero]

omit [Fintype n] [DecidableEq n] in
theorem lattice_embed_injective : Function.Injective (localShiftPoint (n := n)) := fun _ _ e =>
  Prod.ext (funext fun i => Int.cast_injective (congrFun (congrArg Prod.fst e) i))
    (funext fun i => Int.cast_injective (congrFun (congrArg Prod.snd e) i))

omit [Fintype n] [DecidableEq n] in
theorem eq_of_up_eq_add_smul {c c' : LayeredIndex n m} {l : (n → ℤ) × (n → ℤ)} (e : up c = up c' + (m : ℤ) • l) :
    c = c' := by
  have k : ∀ (x y : Fin m) (z : ℤ), ((x : ℕ) : ℤ) = (y : ℕ) + m * z → x = y := fun x y z e => by
    have := congrArg (· % (m : ℤ)) e
    simp only [Int.add_mul_emod_self_left, ← Int.natCast_mod, Nat.mod_eq_of_lt x.2,
      Nat.mod_eq_of_lt y.2, Nat.cast_inj] at this
    exact Fin.ext this
  exact Prod.ext (funext fun i => k _ _ _ (congrFun (congrArg Prod.fst e) i))
    (funext fun i => k _ _ _ (congrFun (congrArg Prod.snd e) i))

end

end ThetaProjection

variable {κ N : ℕ} {σ : RingAut ℂ} {τ : ℂ}
end Torsion5
