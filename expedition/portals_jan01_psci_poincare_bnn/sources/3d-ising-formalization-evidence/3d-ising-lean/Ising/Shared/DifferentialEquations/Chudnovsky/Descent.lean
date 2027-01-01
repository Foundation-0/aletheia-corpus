import Ising.Shared.DifferentialEquations.Chudnovsky.Definitions

/-!
# Chudnovsky's theorem over `ℚ`: the key lemma, descent half

A `ℚ`-linear relation between the components of `W U` (`W` a fixed matrix of power series with
`W(0) = 1`, `U` a polynomial vector) yields a nonzero polynomial relation `λ · U = 0` whose
degree is bounded independently of `U`.
-/

open Polynomial Matrix

namespace Ising3D

/-- For a finite family `w` of power series there are a subfamily `s` that is independent over
`ℚ[X]` and a common nonzero denominator `E` such that every `E • w x` is a `ℚ[X]`-linear
combination of the `w i`, `i ∈ s`. -/
theorem chud_exists_indep_subfamily {ι : Type*} [Fintype ι] (w : ι → PowerSeries ℚ) :
    ∃ (s : Finset ι) (E : ℚ[X]) (V : ι → ι → ℚ[X]), E ≠ 0 ∧
      (∀ g : ι → ℚ[X], ∑ i ∈ s, g i • w i = 0 → ∀ i ∈ s, g i = 0) ∧
      ∀ x, E • w x = ∑ i ∈ s, V x i • w i := by
  classical
  have hne : (Finset.univ.filter fun s : Finset ι ↦
      ∀ g : ι → ℚ[X], ∑ i ∈ s, g i • w i = 0 → ∀ i ∈ s, g i = 0).Nonempty :=
    ⟨∅, by simp⟩
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image _ Finset.card hne
  have hInd : ∀ g : ι → ℚ[X], ∑ i ∈ s, g i • w i = 0 → ∀ i ∈ s, g i = 0 :=
    (Finset.mem_filter.mp hs).2
  have hx : ∀ x, ∃ e : ℚ[X], e ≠ 0 ∧ ∃ v : ι → ℚ[X], e • w x = ∑ i ∈ s, v i • w i := by
    intro x
    by_cases hxs : x ∈ s
    · refine ⟨1, one_ne_zero, fun i ↦ if i = x then 1 else 0, ?_⟩
      rw [one_smul, Finset.sum_eq_single x]
      · simp
      · intro i _ hix
        simp [hix]
      · intro h
        exact absurd hxs h
    · have hnot : ¬ ∀ g : ι → ℚ[X], ∑ i ∈ insert x s, g i • w i = 0 →
          ∀ i ∈ insert x s, g i = 0 := fun h ↦ by
        have := hmax (insert x s) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [Finset.card_insert_of_notMem hxs] at this
        omega
      push Not at hnot
      obtain ⟨g, hg, i, hi, hgi⟩ := hnot
      rw [Finset.sum_insert hxs] at hg
      have hgx : g x ≠ 0 := by
        intro h0
        rw [h0, zero_smul, zero_add] at hg
        have h1 := hInd g hg
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact hgi h0
        · exact hgi (h1 i his)
      refine ⟨g x, hgx, fun i ↦ -g i, ?_⟩
      rw [eq_neg_of_add_eq_zero_left hg, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [neg_smul]
  choose e he v hv using hx
  refine ⟨s, ∏ x, e x, fun x i ↦ (∏ y ∈ Finset.univ.erase x, e y) * v x i,
    Finset.prod_ne_zero_iff.mpr fun x _ ↦ he x, hInd, fun x ↦ ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ e (Finset.mem_univ x), mul_comm, mul_smul, hv x,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_smul]

/-- **Key lemma, descent half (A9.4, constant part and descent).** Let `W ∈ M_n(ℚ⟦X⟧)` with
`W(0) = 1`. There is `c0` such that for all `m ∈ ℚ^n`, `m ≠ 0`, and all `U ∈ ℚ[X]^n` with
`Σ_a m_a (W U)_a = 0` (where `(W U)_a = Σ_b U_b W_ab`) there is `λ ∈ ℚ[X]^n`, `λ ≠ 0`, with
`natDegree λ_i ≤ c0` and `Σ_i λ_i U_i = 0`.
Proof. *Constant part* (before `m`, `U` are given): choose a maximal family `g_1, …, g_r` among
the `n²` entries of `W` that is linearly independent over `ℚ[X]` (for the action `•` of `ℚ[X]`
on `ℚ⟦X⟧`); then there are `E ∈ ℚ[X]`, `E ≠ 0`, and `V^i_ab ∈ ℚ[X]` with
`E • W_ab = Σ_i V^i_ab • g_i` for all `a, b`. Put `c0 := max natDegree V^i_ab`. (Equivalently:
take a basis of the `RatFunc ℚ`-span of the entries of `W` inside `LaurentSeries ℚ` and clear
denominators with `IsLocalization.exist_integer_multiples_of_finset`.)
*Descent*: with `λ^i_b := Σ_a m_a V^i_ab ∈ ℚ[X]`,
`0 = E • Σ_a m_a (W U)_a = Σ_i (Σ_b λ^i_b U_b) • g_i`, so `Σ_b λ^i_b U_b = 0` for every `i` by
independence. Some `λ^i` is nonzero: otherwise `E • Σ_a m_a W_ab = Σ_i λ^i_b • g_i = 0`, hence
`Σ_a m_a W_ab = 0` for all `b` (`ℚ⟦X⟧` is a domain), and taking constant coefficients
`m_b = Σ_a m_a W_ab(0) = 0`, contradicting `m ≠ 0`. -/
theorem chud_descent {n : ℕ} (W : Matrix (Fin n) (Fin n) (PowerSeries ℚ))
    (hW0 : ∀ a b, PowerSeries.constantCoeff (W a b) = (1 : Matrix (Fin n) (Fin n) ℚ) a b) :
    ∃ c0 : ℕ, ∀ (m : Fin n → ℚ) (U : Fin n → ℚ[X]), m ≠ 0 →
      ∑ a, m a • ∑ b, U b • W a b = 0 →
      ∃ l : Fin n → ℚ[X], l ≠ 0 ∧ (∀ i, (l i).natDegree ≤ c0) ∧ ∑ i, l i * U i = 0 := by
  classical
  obtain ⟨s, E, V, hE, hInd, hV⟩ :=
    chud_exists_indep_subfamily (fun x : Fin n × Fin n ↦ W x.1 x.2)
  refine ⟨∑ x : Fin n × Fin n, ∑ i : Fin n × Fin n, (V x i).natDegree, fun m U hm hrel ↦ ?_⟩
  -- everything as multiplications in `PowerSeries ℚ`
  have hV' : ∀ a b, (E : PowerSeries ℚ) * W a b =
      ∑ i ∈ s, (V (a, b) i : PowerSeries ℚ) * W i.1 i.2 := fun a b ↦ hV (a, b)
  have hrel' : ∑ a, PowerSeries.C (m a) * ∑ b, (U b : PowerSeries ℚ) * W a b = 0 := by
    rw [← hrel]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [PowerSeries.smul_eq_C_mul]; rfl
  have hcoe : ∀ (i : Fin n × Fin n) (b : Fin n),
      ((∑ a, m a • V (a, b) i : ℚ[X]) : PowerSeries ℚ) =
        ∑ a, PowerSeries.C (m a) * (V (a, b) i : PowerSeries ℚ) := by
    intro i b
    simp only [smul_eq_C_mul, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, map_mul]
    simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
  -- the relations `λ^i · U = 0`
  have hkey : ∑ i ∈ s, (∑ b, (∑ a, m a • V (a, b) i) * U b) • W i.1 i.2 = 0 := by
    have h1 : ∀ i : Fin n × Fin n, (∑ b, (∑ a, m a • V (a, b) i) * U b) • W i.1 i.2 =
        ∑ b, ∑ a, PowerSeries.C (m a) * (U b : PowerSeries ℚ) *
          ((V (a, b) i : PowerSeries ℚ) * W i.1 i.2) := by
      intro i
      rw [chud_smul_eq_coe_mul, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_mul, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coeToPowerSeries.ringHom_apply, hcoe, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    simp only [h1]
    rw [Finset.sum_comm]
    calc ∑ b, ∑ i ∈ s, ∑ a, PowerSeries.C (m a) * (U b : PowerSeries ℚ) *
            ((V (a, b) i : PowerSeries ℚ) * W i.1 i.2)
        = ∑ b, ∑ a, PowerSeries.C (m a) * (U b : PowerSeries ℚ) *
            ((E : PowerSeries ℚ) * W a b) := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ by rw [hV', Finset.mul_sum]
      _ = (E : PowerSeries ℚ) *
            ∑ a, PowerSeries.C (m a) * ∑ b, (U b : PowerSeries ℚ) * W a b := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ ↦ by ring
      _ = 0 := by rw [hrel', mul_zero]
  have hzero := hInd _ hkey
  -- some `λ^i` is nonzero
  have hex : ∃ i ∈ s, (fun b ↦ ∑ a, m a • V (a, b) i) ≠ (0 : Fin n → ℚ[X]) := by
    by_contra hall
    push Not at hall
    apply hm
    funext b
    have h2 : (E : PowerSeries ℚ) * ∑ a, PowerSeries.C (m a) * W a b = 0 := by
      calc (E : PowerSeries ℚ) * ∑ a, PowerSeries.C (m a) * W a b
          = ∑ a, PowerSeries.C (m a) * ((E : PowerSeries ℚ) * W a b) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ ↦ by ring
        _ = ∑ i ∈ s, (∑ a, PowerSeries.C (m a) * (V (a, b) i : PowerSeries ℚ)) *
              W i.1 i.2 := by
            simp only [hV', Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
        _ = 0 := by
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            rw [← hcoe, show (∑ a, m a • V (a, b) i) = 0 from congrFun (hall i hi) b,
              Polynomial.coe_zero, zero_mul]
    have hE' : (E : PowerSeries ℚ) ≠ 0 := fun h ↦ hE (Polynomial.coe_eq_zero_iff.mp h)
    have h3 := (mul_eq_zero.mp h2).resolve_left hE'
    have h4 := congrArg PowerSeries.constantCoeff h3
    simpa [hW0, Matrix.one_apply] using h4
  obtain ⟨i, hi, hli⟩ := hex
  refine ⟨fun b ↦ ∑ a, m a • V (a, b) i, hli, fun b ↦ ?_, hzero i hi⟩
  refine natDegree_sum_le_of_forall_le _ _ fun a _ ↦ (natDegree_smul_le _ _).trans ?_
  exact (Finset.single_le_sum (f := fun i' ↦ (V (a, b) i').natDegree)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (f := fun x : Fin n × Fin n ↦ ∑ i', (V x i').natDegree)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (a, b)))

end Ising3D
