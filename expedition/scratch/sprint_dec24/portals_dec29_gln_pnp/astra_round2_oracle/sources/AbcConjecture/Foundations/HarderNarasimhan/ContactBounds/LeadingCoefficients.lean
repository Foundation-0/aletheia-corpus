module

public import AbcConjecture.Foundations.HarderNarasimhan.ContactSequence.SequenceLaws

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}
open PP PP.Sub

private theorem act_coord_zero (q : ℕ) (x : Fin (q + 1) → M.W) : act M.W (coord K (q + 1) 0) x = fun _ => x 0 := by
  funext u
  simp [act_apply, coord]

private theorem coord_zero_eq (q : ℕ) : coord K (q + 1) 0 = coord K 1 0 * trunc K 1 (q + 1) := by
  ext u j
  simp [Matrix.mul_apply, coord, trunc, eq_comm]

namespace Subbundle₂
variable (𝔟 : Subbundle₂ M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem jetLen_succ_le (q : ℕ) (X : ℕ → M.Sub Unit) : 𝔟.jetLen g (q + 1) X ≤
    FiniteLengthSystem.lg (M := M) (𝔟.fib (zeroPt g) ⊓ X 0) + 𝔟.jetLen g q fun i => X (i + 1) := by
  have lead : (𝔟.jet g (q + 1)).map (coord K (q + 1) 0) = 𝔟.fib (zeroPt g) := by
    rw [coord_zero_eq, ← Sub.map_map, 𝔟.jet_trunc hg (by omega), 𝔟.jet_one hg]
  have rest := 𝔟.jetLen_succ_of_bot hg (q := q) (X := fun i => if i = 0 then ⊥ else X i) rfl
  simp only [Nat.add_one_ne_zero, ite_false] at rest
  rw [← rest, jetLen, FiniteLengthSystem.length_eq_map_add_ker (coord K (q + 1) 0), jetLen, inf_assoc]
  refine add_le_add (FiniteLengthSystem.length_strictMono.monotone ((map_inf_le _ _ _).trans (inf_le_inf lead.le ?_)))
    (FiniteLengthSystem.length_strictMono.monotone (inf_le_inf_left _ fun x hx => (mem_directSumSub _ x).2 fun i => ?_))
  · rintro _ ⟨x, hx, rfl⟩
    rw [act_coord_zero]
    exact (mem_directSumSub _ x).1 hx 0
  · refine Fin.cases ?_ (fun i => (mem_directSumSub _ x).1 hx.1 i.succ) i
    exact act_coord_zero q x ▸ hx.2

theorem jetLen_le (q : ℕ) (X : ℕ → M.Sub Unit) :
    𝔟.jetLen g q X ≤ ∑ i : Fin q, FiniteLengthSystem.lg (M := M) (𝔟.fib (zeroPt g) ⊓ X i) := by
  induction q generalizing X with
  | zero => simp [jetLen_zero]
  | succ q ih =>
    rw [Fin.sum_univ_succ]
    exact (𝔟.jetLen_succ_le hg q X).trans (add_le_add_right (ih _) _)

theorem length_fiber_zeroPt : FiniteLengthSystem.lg (𝔟.fib (zeroPt g)) = 𝔟.rk := by
  simpa [jetLen, directSumSub_top, 𝔟.length_jet hg] using (𝔟.jetLen_one hg fun _ => ⊤).symm

theorem jetLen_pow (q : ℕ) {X : ℕ → M.Sub Unit} (hX : ∀ i, X i = ⊥ ∨ ∀ j ≥ i, X j = ⊤) :
    𝔟.jetLen g q X = ∑ i : Fin q, FiniteLengthSystem.lg (M := M) (𝔟.fib (zeroPt g) ⊓ X i) := by
  induction q generalizing X with
  | zero => simp [jetLen_zero]
  | succ q ih =>
    rcases hX 0 with h | h
    · rw [𝔟.jetLen_succ_of_bot hg h, Fin.sum_univ_succ, ih fun i => (hX (i + 1)).imp_right fun h' j hj =>
        h' (j + 1) (by omega)]
      simp [h, FiniteLengthSystem.length_bot₂]
    · simp [jetLen, h, directSumSub_top, 𝔟.length_jet hg, 𝔟.length_fiber_zeroPt hg]

theorem conSeq_le_fib (z : M.F) (q : ℕ) : 𝔟.conSeq g z q ≤ ip (Fil.ind (𝔟.fib (zeroPt g))) z * q := by
  have const : ∀ (y : M.F) a, (Subbundle₂.const (𝔟.fib (zeroPt g))).stepLen g q y a =
      ∑ i : Fin q, FiniteLengthSystem.lg (M := M) (𝔟.fib (zeroPt g) ⊓ y.step (a - (i : ℕ))) := fun y a => by
    rw [stepLen, jetLen, const_jet _ hg, directSumSub_inf, length_directSumSub]
  rw [← conSeq_const hg, conSeq_eq_integral, conSeq_eq_integral]
  refine integral_mono (integrable_stepLen_sub _ g q z 0) (integrable_stepLen_sub _ g q z 0) fun a => ?_
  simp only [const]
  refine sub_le_sub (𝔟.jetLen_le hg q fun i => z.step (a - i))
    (𝔟.jetLen_pow hg q (X := fun i => (0 : M.F).step (a - i)) fun i => ?_).ge
  rcases le_or_gt (a - i) 0 with h | h
  · exact .inr fun j hj => Fil.const_step_of_le (by linarith [(Nat.cast_le (α := ℝ)).2 hj])
  · exact .inl (Fil.const_step_of_lt h)

theorem con_le_fib (z : M.F) : 𝔟.con g z ≤ ip (Fil.ind (𝔟.fib (zeroPt g))) z := by
  refine le_of_tendsto (𝔟.tendsto_conSeq hg z) ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  exact (div_le_iff₀ (by exact_mod_cast hq)).2 (𝔟.conSeq_le_fib hg z q)

end Subbundle₂
end HarderNarasimhan
end AbcFoundations
