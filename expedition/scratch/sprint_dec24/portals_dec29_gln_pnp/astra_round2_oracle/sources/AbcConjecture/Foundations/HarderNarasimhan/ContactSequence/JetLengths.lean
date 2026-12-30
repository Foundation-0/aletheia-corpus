module

public import AbcConjecture.Foundations.HarderNarasimhan.Curve
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.InjectiveImageLength

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}
open PP PP.Sub

theorem act_trunc (q e : ℕ) (x : Fin e → M.W) (i : Fin q) :
    act M.W (trunc K q e) x i = if h : (i : ℕ) < e then x ⟨i, h⟩ else 0 := by
  rw [act_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩ (fun j _ hj => ?_) (by simp)]
    · simp [trunc]
    · rw [trunc, ite_eq_right fun e => hj (Fin.ext e.symm), zero_smul]
  · exact Finset.sum_eq_zero fun j _ => by rw [trunc, ite_eq_right fun e' : (i : ℕ) = j => h (e' ▸ j.2), zero_smul]

theorem act_mulBy_X (q : ℕ) (x : Fin q → M.W) :
    act M.W (mulBy (X ^ 1 : K[X]) q (q + 1)) x = Fin.cons 0 x := by
  funext r
  rw [act_apply]
  simp only [mulBy, ← pow_add, coeff_X_pow]
  refine Fin.cases ?_ (fun r => ?_) r
  · exact Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (by simp; omega), zero_smul]
  · rw [Finset.sum_eq_single r (fun j _ hj => ?_) (by simp)]
    · simp [add_comm]
    · rw [ite_eq_right fun e => hj (Fin.ext (by simp at e; omega)), zero_smul]

namespace Subbundle₂
variable (𝔟 : Subbundle₂ M) {g : Matrix (Fin 2) (Fin 2) K}

def jetLen (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (X : ℕ → M.Sub Unit) : ℝ :=
  FiniteLengthSystem.lg (M := M) (𝔟.jet g q ⊓ directSumSub fun i : Fin q => X i)

theorem jetLen_zero (X : ℕ → M.Sub Unit) : 𝔟.jetLen g 0 X = 0 := by
  rw [jetLen, eq_of_isEmpty (_ ⊓ _) ⊥, FiniteLengthSystem.length_bot₂]

theorem jetLen_succ_of_top (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : X q = ⊤) :
    𝔟.jetLen g (q + 1) X = 𝔟.jetLen g q X + 𝔟.rk := by
  have pre : (directSumSub fun i : Fin (q + 1) => X i) = (directSumSub fun i : Fin q => X i).comap (trunc K q (q + 1)) := by
    refine ext_mem fun x => ?_
    simp only [Sub.mem_comap, mem_directSumSub, act_trunc, Fin.forall_fin_succ', Fin.val_last, h, Sub.mem_top, and_true]
    refine forall_congr' fun i => ?_
    rw [dite_eq_left (i.2.trans q.lt_succ_self)]
    rfl
  have whole := FiniteLengthSystem.length_eq_map_add_ker (trunc K q (q + 1)) (𝔟.jet g (q + 1))
  rw [𝔟.jet_trunc hg q.le_succ, 𝔟.length_jet hg, 𝔟.length_jet hg] at whole
  rw [jetLen, jetLen, FiniteLengthSystem.length_eq_map_add_ker (trunc K q (q + 1)), pre, map_inf_comap, 𝔟.jet_trunc hg q.le_succ, inf_assoc,
    inf_eq_right.2 (Sub.comap_mono _ bot_le)]
  push_cast at whole
  linarith

theorem jetLen_succ_of_bot (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : X 0 = ⊥) :
    𝔟.jetLen g (q + 1) X = 𝔟.jetLen g q fun i => X (i + 1) := by
  rw [jetLen, jetLen, ← FiniteLengthSystem.length_map_of_ker (comap_mulBy_bot (pow_ne_zero 1 X_ne_zero) q 1 (by simp)),
    ← 𝔟.jet_comap_pow hg q 1, inf_comm (Sub.comap _ _), map_inf_comap, inf_comm]
  congr 2
  refine ext_mem fun x => ?_
  simp only [Sub.mem_map, mem_directSumSub, act_mulBy_X, Fin.forall_fin_succ, Fin.val_zero, h, Sub.mem_bot, Fin.val_succ]
  constructor
  · rintro ⟨h₀, hx⟩
    exact ⟨Fin.tail x, hx, by rw [← show x 0 = 0 from congrFun h₀ (), Fin.cons_self_tail]⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨rfl, hy⟩

theorem jetLen_add_of_top (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : ∀ i ≥ q, X i = ⊤) (n : ℕ) :
    𝔟.jetLen g (q + n) X = 𝔟.jetLen g q X + n * 𝔟.rk := by
  induction n with
  | zero => simp
  | succ n ih => rw [← add_assoc, 𝔟.jetLen_succ_of_top hg (h _ (by omega)), ih]; push_cast; ring

theorem jetLen_add_of_bot (hg : g.det ≠ 0) (q : ℕ) {n : ℕ} {X : ℕ → M.Sub Unit} (h : ∀ i < n, X i = ⊥) :
    𝔟.jetLen g (q + n) X = 𝔟.jetLen g q fun i => X (i + n) := by
  induction n generalizing X with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, 𝔟.jetLen_succ_of_bot hg (h 0 (by omega)), ih fun i hi => h _ (by omega)]
    rfl

theorem jetLen_one (hg : g.det ≠ 0) (X : ℕ → M.Sub Unit) :
    𝔟.jetLen g 1 X = FiniteLengthSystem.lg (M := M) (𝔟.fib (zeroPt g) ⊓ X 0) := by
  have co : ∀ x : Fin 1 → M.W, act M.W (coord K 1 0) x = fun _ => x 0 := fun x => by
    funext u
    simp [act_apply, coord]
  have ker : PP.Sub.comap (M := M.toPP) (coord K 1 0) ⊥ = ⊥ := bot_unique fun x hx => by
    rw [Sub.mem_comap, co] at hx
    exact Sub.mem_bot.2 (funext fun i => by rw [Subsingleton.elim i 0]; exact congrFun (Sub.mem_bot.1 hx) ())
  rw [jetLen, ← FiniteLengthSystem.length_map_of_ker ker, ← 𝔟.jet_one hg, ← map_inf_comap]
  congr 3
  exact ext_mem fun x => by simp [mem_directSumSub, co]

end Subbundle₂
end HarderNarasimhan
end AbcFoundations
