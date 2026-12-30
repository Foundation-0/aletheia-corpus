module
public import AbcConjecture.Preliminaries.WittJets.LocalChart
public import AbcConjecture.Preliminaries.WittJets.ChartWeights

@[expose] public section

noncomputable section
namespace WittJetsTheory
open MvPolynomial
open scoped Polynomial ENNReal

namespace OrdAux
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p] {β : Type*}
  {B' : β → Matrix (Fin n) (Fin n) (WittVector p k)} {m μ₁ μ₂ T : ℕ} {P : MvPolynomial (V n) k}

def uw (p : ℕ) {n : ℕ} (e : Fin n → ℕ) (i0 : Fin n) (v : V n) : ℤ :=
  (wy p i0 v : ℤ) - ∑ i, (e i : ℤ) * (w0 i v : ℤ)

theorem weight_eq_weight_sub_sum (e : Fin n → ℕ) (i0 : Fin n) (a : V n →₀ ℕ) :
    Finsupp.weight (uw p e i0) a =
      (Finsupp.weight (wy p i0) a : ℤ) - ∑ i, (e i : ℤ) * (Finsupp.weight (w0 i) a : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, uw, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [nsmul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, Nat.cast_mul]; ring

theorem uw_zero_eq_neg (e : Fin n → ℕ) (i0 i : Fin n) : uw p e i0 (i, 0) = -(e i : ℤ) := by
  simp [uw, wy, w0]

theorem uw_eq_wy_of_ne_zero (e : Fin n → ℕ) (i0 : Fin n) (v : V n) (hv : v.2 ≠ 0) :
    uw p e i0 v = (wy p i0 v : ℤ) := by
  have : ∀ i : Fin n, w0 i v = 0 := fun i => by
    simp only [w0]; rw [if_neg]; rintro rfl; exact hv rfl
  simp [uw, this]

theorem key {K : Type*} [Field K] [CharP K p] [Algebra k K] {Φ : Fil K} {τ : K} (hΦ : Loc Φ τ)
    (hk : ∀ c : k, algebraMap k K c ∈ Φ.F 0) (hP : Aux B' m μ₁ μ₂ T P) (b : β)
    {e : Fin n → ℕ} {i0 : Fin n} (he : ¬ p ∣ e i0) {E : ℕ} (hE : ∀ i, e i + m + 1 ≤ E)
    {Z : WittVector p K} {S η : Fin n → WittVector p K}
    (hZ : ComponentsInFiltration Φ 0 m Z) (hZ0 : Z.coeff 0 = τ) (hS : ∀ i, ComponentsInFiltration Φ 0 m (S i))
    (hS0 : ∀ i, Φ.U ((S i).coeff 0)) (hη : ∀ i, ComponentsInFiltration Φ (-(E : ℤ)) m (η i))
    (hM : μ₂ + 2 * T * ∑ i, e i ≤ μ₁ * ∑ i, e i) :
    ev k (act (B' b) (fun i => Z ^ e i * S i + η i)) P ∈
      Φ.F (-((μ₁ * ∑ i, e i - (μ₂ + 2 * T * ∑ i, e i) : ℕ) : ℤ)) := by
  classical
  obtain ⟨y, hy0, hyj, htr⟩ := local_chart hΦ he hE hZ hZ0 hS hS0 hη
  rw [ev_congr hP.supp (z' := act (B' b) (chart p e i0 y))
    (fun i => truncate_act (B' b) (z := fun i => Z ^ e i * S i + η i) htr i)]
  set Q := ev k (act (B' b) (chart p e i0 (X : V n → MvPolynomial (V n) k))) P with hQdef
  have h1 : ev k (act (B' b) (chart p e i0 y)) P = aeval y Q := by
    rw [hQdef, map_ev]
    congr 2
    funext i
    rw [map_act]
    congr 2
    funext i'
    rw [map_chart]
    simp
  rw [h1]
  have hQs : Q ∈ supported k {v : V n | v.2 ≤ m} :=
    ev_supported (fun i => chart_supported m e i0 i) (B' b) hP.supp
  refine Fil.aeval_le Φ hΦ.mono hk (uw p e i0) y _ Q ?_ ?_
  · intro v hv
    have hvm : v.2 ≤ m := (mem_supported.1 hQs) hv
    obtain ⟨i, j⟩ := v
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [uw_zero_eq_neg]; exact hy0 i
    · rw [uw_eq_wy_of_ne_zero e i0 (i, j) (Nat.pos_iff_ne_zero.1 hj)]
      exact hyj i j hj hvm
  · intro a ha
    rw [weight_eq_weight_sub_sum]
    have hpole := hP.pole b e i0 a ha
    have hlo : μ₁ * ∑ i, e i ≤ ∑ i, e i * Finsupp.weight (w0 i) a := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ (hP.lo b e i0 i a ha)
    have hlo' : ((μ₁ * ∑ i, e i : ℕ) : ℤ) ≤ ∑ i, (e i : ℤ) * (Finsupp.weight (w0 i) a : ℤ) := by
      exact_mod_cast hlo
    have hpole' : (Finsupp.weight (wy p i0) a : ℤ) ≤ ((μ₂ + 2 * T * ∑ i, e i : ℕ) : ℤ) := by
      exact_mod_cast hpole
    rw [Nat.cast_sub hM]
    linarith

end OrdAux

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p] {β : Type*}
  {B' : β → Matrix (Fin n) (Fin n) (WittVector p k)} {m μ₁ μ₂ T : ℕ} {P : MvPolynomial (V n) k}

end WittJetsTheory
