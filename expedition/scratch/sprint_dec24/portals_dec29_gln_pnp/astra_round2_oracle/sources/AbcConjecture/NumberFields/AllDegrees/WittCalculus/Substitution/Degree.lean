import AbcConjecture.NumberFields.AllDegrees.WittCalculus.Substitution.Statement
import AbcConjecture.Foundations.WittJets.WittPolynomials.GridVanishing.Substitution

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Calc.GridSub
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

namespace Degree
open AbcFoundations.WittJets.WittPolynomials.GridSpan

variable {p : ℕ} [Fact p.Prime] {S k : Type} [CommRing S] [CommRing k] {Φ : WittJetsTheory.Fil S} {m : ℕ} {σ : Type}

theorem wittWeight_eval_of_totalDegree_le (hm : Monotone Φ.F) {f : k →+* S} (hf : ∀ c, f c ∈ Φ.F 0) {u : σ → WittVector p S} {γ : ℤ}
    (hγ : 0 ≤ γ) (hu : ∀ i, WittJetsTheory.ComponentsInFiltration Φ γ m (u i)) {P : MvPolynomial σ (WittVector p k)} {e₀ : ℕ}
    (hP : P.totalDegree ≤ e₀) : WittJetsTheory.ComponentsInFiltration Φ (e₀ * γ) m (eval₂ (WittVector.map f) u P) := by
  rw [eval₂_eq]
  refine WittJetsTheory.ComponentsInFiltration.sum fun a ha => ?_
  have hprod : ∀ s : Finset σ, WittJetsTheory.ComponentsInFiltration Φ (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using WittJetsTheory.ComponentsInFiltration.one
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).of_eq (by push_cast; ring)
  have hc : WittJetsTheory.ComponentsInFiltration Φ 0 m (WittVector.map f (P.coeff a)) := fun j _ => by
    rw [WittVector.map_coeff, zero_mul]
    exact hf _
  refine (hc.mul (hprod a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e₀ := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

omit [Fact p.Prime] in
theorem weight_intCast_eq_natCast_weight {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (n : ℕ) (T : Finset ι) (a : Mon dep) :
    Finsupp.weight (fun v => (wtN p n T v : ℤ)) a = (Finsupp.weight (wtN p n T) a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]

end Degree

open Degree GridSpan in
theorem substDegree : SubstDegree := by
  intro p _ K _ _ ι _ _ dep d n e₀ Ξ N R hn hΞ hR
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hm : Monotone (degFil p (fun _ : Fin d => n) K n Finset.univ).F := WittJetsTheory.filLe_mono _
  have h : ev K dep (substPoint p n K dep Ξ) R ∈
      (degFil p (fun _ : Fin d => n) K n Finset.univ).F ⌊e₀ * N * (p : ℝ) ^ n / p⌋ := by
    refine ev_mem_fil _ hm (fun c => WittJetsTheory.C_mem_filLe _ c) (g := fun l => e₀ * 1 * (p : ℤ) ^ (n - dep l))
      (fun l j _ => ?_) fun a ha => ?_
    · refine frob_mem (fun l => n - dep l)
        (fun l => eval₂ (WittVector.map C) (uni p (fun _ : Fin d => n) K) (Ξ l)) l
        (wittWeight_eval_of_totalDegree_le hm (fun c => WittJetsTheory.C_mem_filLe _ c) zero_le_one (fun i => ?_) (hΞ l)) (le_refl j)
      simpa using uni_isobaric_degFil (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ i j
    · rw [Int.le_floor, le_div_iff₀ hp]
      simp only [mul_one, mul_assoc]
      rw [← Finset.mul_sum, Int.cast_mul, mul_assoc, sum_tw hn, Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mem_dLe.1 hR a ha) (by positivity))
        (Nat.cast_nonneg _)
  refine mem_dLe.2 fun a ha => ?_
  have h1 := WittJetsTheory.mem_filLe.1 h a ha
  rw [weight_intCast_eq_natCast_weight, Int.le_floor, le_div_iff₀ hp, Int.cast_natCast, weight_top] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)

end AbcNumberFields.DegreeFree.Calc.GridSub
