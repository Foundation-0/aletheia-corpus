module

public import AbcConjecture.Foundations.JetTheory.Bands.Refinement.Pullback
public import AbcConjecture.Foundations.HarderNarasimhan.GradedFiber

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Refine
open HCone HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {I : Type} [Fintype I]

theorem Tiles.d1_core (F : Tiles M I) {x h w₀ w w' c' : I → ℤ} {Y : M.Sub Unit} (hY : F.Kept h Y) {s : Finset ℤ}
    (hs : ∀ k, (-x) k ∈ s) (hc' : ∀ k l, x k = x l → (c' k ≤ c' l ↔ w' k ≤ w' l)) {B B₀ : Set I}
    (H : ∀ k ∉ B, ∀ l, h l = h k → w' l ≤ w' k → w l ≤ w k)
    (H₀ : ∀ k ∉ B₀, ∀ l, h l = h k → w l ≤ w k → w₀ l ≤ w₀ k) :
    ValLat.d1 (F.gr (-x) (F.gr w' Y)) (F.gr c' (F.gr (-x) (F.gr w Y))) ≤ 4 * val (F.E B) +
      2 * (rise (fun n => F.E {k | n ≤ (-x) k}) s (F.gr (-x) (F.gr w' Y)) -
        rise (fun n => F.E {k | n ≤ (-x) k}) s (F.gr (-x) (F.gr w₀ Y)) +
        s.card * (4 * val (F.E B)) + s.card * (4 * val (F.E B₀))) := by
  have near := Tiles.d1_gr_gr hY H
  have near₀ := Tiles.d1_gr_gr hY H₀
  have card : (0 : ℝ) ≤ s.card := s.card.cast_nonneg
  have h₁ := (F.d1_gr_le (-x) _ _).trans near
  have h₂ := F.d1_gr_comm (-x) w' (F.gr w Y) s hs
  have h₃ := (rise_sub_le (fun n => F.E {k | n ≤ (-x) k}) s _ _).trans (mul_le_mul_of_nonneg_left near card)
  have h₄ := (rise_sub_le (fun n => F.E {k | n ≤ (-x) k}) s _ _).trans (mul_le_mul_of_nonneg_left near₀ card)
  have h₅ := F.rise_le_gr w (F.gr w₀ Y) s fun n => {k | n ≤ (-x) k}
  rw [Tiles.gr_congr (F.kept_gr_neg x _) hc', F.rise_gr, F.rise_gr]
  rw [ValLat.d1_comm] at h₁
  linarith [ValLat.d1_triangle (F.gr (-x) (F.gr w' Y)) (F.gr (-x) (F.gr w' (F.gr w Y)))
    (F.gr w' (F.gr (-x) (F.gr w Y)))]

variable (K) (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
def levPow (i : ℕ) : Lev K :=
  ⟨p ^ i, pow_pos (Fact.out : p.Prime).pos i, iterateFrobeniusEquiv K p i, fun _ => rfl, fun s => by
    rw [sub_pow_char_pow, ← Polynomial.C_pow]; rfl⟩
variable {K}
theorem levPow_up (f i : ℕ) (s : OnePoint K) :
    (levPow K p i).up 1 ((Lev.frob K p).root (f + i) s) = (Lev.frob K p).root f s := by
  induction s using OnePoint.rec with
  | infty => rfl
  | coe a =>
    refine congrArg OnePoint.some ?_
    rw [add_comm, Function.iterate_add_apply, Function.iterate_one]
    exact (iterate_frobenius p i _).symm.trans
      (Function.RightInverse.iterate (frobeniusEquiv K p).apply_symm_apply i _)
theorem root_zero_pt (f : ℕ) : (Lev.frob K p).root f (0 : K) = (0 : K) :=
  congrArg OnePoint.some (iterate_map_zero _ f)
theorem levPow_up_zero (i : ℕ) : (levPow K p i).up 1 (0 : K) = (0 : K) :=
  congrArg OnePoint.some (iterate_map_zero _ 1)

variable [Infinite K]
theorem gev_add_eq_gradedFiber_pullback (f i : ℕ) {X : Subbundle₂ M} (hX : X.FinDeg) (c : HarderNarasimhan.Cells M) :
    Cv.gradedEval (f + i) (0 : K) c (Cv.gen (Lev.frob K p) f X hX) = (X.pull (levPow K p i)).subbundleGradedFiber (nodeMat (0 : K)) c := by
  have det : (nodeMat ((0 : K) : OnePoint K)).det ≠ 0 := by rw [det_nodeMat]; exact one_ne_zero
  have hX' : (X.pull (levPow K p i)).FinDeg := (X.pull_rank_degree _).2.1.2 hX
  have e : Cv.gen (Lev.frob K p) f X hX = Cv.gen (Lev.frob K p) (f + i + 0) _ hX' := Cv.ext fun s => by
    change X.fib _ = (X.pull (levPow K p i)).fib _
    rw [Subbundle₂.pull_fib _ _ _ (pt_ne_zero _), ← Lev.pt_up, add_zero, levPow_up]
  rw [e, Cv.gradedEval_gen, root_zero_pt]
  exact Subbundle₂.subbundleGradedFiber_congr det _ c det (one_smul K _).symm _ 0 (by simp [Cells.smul]) (by simp [Cells.smul])
theorem Tiles.gev_eq_iterated_gr {F : Tiles M I} {x w : I → ℤ} {R : ℕ} (hx : ∀ k, |x k| ≤ R) (f i : ℕ) {X : Subbundle₂ M}
    (hX : X.FinDeg) (hw : ∀ k, 0 ≤ w k ∧ w k < (p ^ i : ℕ)) {c : HarderNarasimhan.Cells M}
    (hc : F.Rep c fun k => (p ^ i : ℕ) * x k + w k) : Cv.gradedEval (f + i) (0 : K) c (Cv.gen (Lev.frob K p) f X hX) =
      F.gr (-x) (F.gr w (F.ungradedFiber x R (X.jet (nodeMat (0 : K)) _))) := by
  rw [gev_add_eq_gradedFiber_pullback, Tiles.gradedFiber_pullback hx X (levPow K p i) _ hw hc, levPow_up_zero]
end AbcFoundations.JetTheory.Refine
