module

public import AbcConjecture.Foundations.Spectral.Preorder

@[expose] public section

open Finset

namespace AbcFoundations.Gauge

open ModOne

set_option linter.unusedSectionVars false

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

def SumRes (J H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ (n : ℕ) (R : Fin n → (∀ v, X v) → ℚ), (n : ℝ) ≤ J ∧ S = ∑ t, R t ∧
    ∀ t, IsBoundedDenomRestriction H (R t) T ∧ ∀ x, |(R t x : ℝ)| ≤ H

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} {J J' H H' : ℝ}

namespace SumRes

theorem of_fintype {τ : Type} [Fintype τ] (R : τ → (∀ v, X v) → ℚ) (hJ : (Fintype.card τ : ℝ) ≤ J)
    (hS : S = ∑ t, R t) (hR : ∀ t, IsBoundedDenomRestriction H (R t) T ∧ ∀ x, |(R t x : ℝ)| ≤ H) : SumRes J H S T :=
  ⟨_, fun t => R ((Fintype.equivFin τ).symm t), hJ, hS.trans (Equiv.sum_comp _ R).symm, fun _ => hR _⟩

theorem mono (h : SumRes J H S T) (hJ : J ≤ J') (hH : H ≤ H') : SumRes J' H' S T :=
  let ⟨n, R, hn, hS, hR⟩ := h
  ⟨n, R, hn.trans hJ, hS, fun t => ⟨(hR t).1.mono hH, fun x => ((hR t).2 x).trans hH⟩⟩

theorem trans_boundedDenomRestriction (h : SumRes J H S T) (h' : IsBoundedDenomRestriction H' T U) : SumRes J (H * H') S U :=
  let ⟨n, R, hn, hS, hR⟩ := h
  ⟨n, R, hn, hS, fun t => ⟨(hR t).1.trans h', fun x => ((hR t).2 x).trans
    (le_mul_of_one_le_right (zero_le_one.trans (hR t).1.one_le) h'.one_le)⟩⟩

theorem trans_intRestriction (h : SumRes J H S T) (h' : IsIntegerRestriction T U) : SumRes J H S U := by
  simpa using h.trans_boundedDenomRestriction (h'.denomRestriction_of_intRestriction le_rfl)

theorem sub (h : SumRes J H T U) (g : ∀ v, X v → Y v) (hS : ∀ x, S x = T fun v => g v (x v)) :
    SumRes J H S U := by
  obtain ⟨n, R, hn, rfl, hR⟩ := h
  refine ⟨n, fun t x => R t fun v => g v (x v), hn, funext fun x => ?_, fun t =>
    ⟨(IsIntegerRestriction.sub' g fun _ => rfl).trans_isBoundedDenomRestriction (hR t).1, fun x => (hR t).2 _⟩⟩
  rw [hS, Finset.sum_apply, Finset.sum_apply]

protected theorem sumRestriction_kroneckerPi {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (X i v)]
    [∀ i v, Fintype (Y i v)] {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} {J H : ι → ℝ}
    (h : ∀ i, SumRes (J i) (H i) (S i) (T i)) : SumRes (∏ i, J i) (∏ i, H i) (tensorProdFamily S) (tensorProdFamily T) := by
  choose n R hn hS hR using h
  refine of_fintype (fun t : ∀ i, Fin (n i) => tensorProdFamily fun i => R i (t i)) ?_ (funext fun x => ?_) fun t =>
    ⟨IsBoundedDenomRestriction.denomRestriction_kroneckerPi fun i => (hR i (t i)).1, fun x => ?_⟩
  · simpa [Fintype.card_pi] using prod_le_prod₀ (fun i _ => (n i).cast_nonneg) fun i _ => hn i
  · simp only [tensorProdFamily, hS, Finset.sum_apply, Fintype.prod_sum]
  · simp only [tensorProdFamily, Rat.cast_prod, abs_prod]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => (hR i (t i)).2 _

protected theorem pw (h : SumRes J H S T) (n : ℕ) : SumRes (J ^ n) (H ^ n) (pw n S) (pw n T) := by
  simpa [tensorPow_eq_kroneckerPi] using SumRes.sumRestriction_kroneckerPi (ι := Fin n) (X := fun _ => X) (Y := fun _ => Y) (J := fun _ => J)
    (H := fun _ => H) fun _ => h

protected theorem kr {X' Y' : V → Type} [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)] {S' : (∀ v, X' v) → ℚ}
    {T' : (∀ v, Y' v) → ℚ} (h : SumRes J H S T) (h' : SumRes J' H' S' T') :
    SumRes (J * J') (H * H') (kr S S') (kr T T') := by
  obtain ⟨n, R, hn, rfl, hR⟩ := h
  obtain ⟨n', R', hn', rfl, hR'⟩ := h'
  refine of_fintype (fun t : Fin n × Fin n' => kr (R t.1) (R' t.2)) ?_ (funext fun x => ?_) fun t =>
    ⟨(hR t.1).1.kr (hR' t.2).1, fun x => ?_⟩
  · simpa using mul_le_mul hn hn' n'.cast_nonneg (n.cast_nonneg.trans hn)
  · simp only [kr, Finset.sum_apply, sum_mul_sum, Fintype.sum_prod_type]
  · simp only [kr, Rat.cast_mul, abs_mul]
    exact mul_le_mul ((hR t.1).2 _) ((hR' t.2).2 _) (abs_nonneg _) (zero_le_one.trans (hR t.1).1.one_le)

variable [Nonempty V]

theorem of_res {A : Type} [Fintype A] [DecidableEq A] (h : Res S (kr (unitOn (A := A) univ) T)) :
    ∃ H, 1 ≤ H ∧ SumRes (Fintype.card A) H S T := by
  obtain ⟨H, q, hq, hH, h⟩ := h.exists_ratRestriction_of_restriction
  obtain ⟨R, hS, hR⟩ := h.exists_sum
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have hl : 0 ≤ ∑ a, l1 ((q : ℚ)⁻¹ • R a) := sum_nonneg fun _ _ => l1_nonneg _
  have hH1 : 1 ≤ H := (Nat.one_le_cast.2 hq).trans hH
  refine ⟨H + ∑ a, l1 ((q : ℚ)⁻¹ • R a), by linarith, of_fintype (fun a => (q : ℚ)⁻¹ • R a) le_rfl ?_ fun a =>
    ⟨⟨q, hq, by linarith, ?_⟩, fun x => ?_⟩⟩
  · rw [← smul_sum, ← hS, inv_smul_smul₀ hq']
  · rw [smul_inv_smul₀ hq']
    exact hR a
  · have := single_le_sum (f := fun a => l1 ((q : ℚ)⁻¹ • R a)) (fun _ _ => l1_nonneg _) (mem_univ a)
    linarith [abs_le_l1 ((q : ℚ)⁻¹ • R a) x]

theorem entries (S : (∀ v, X v) → ℚ) (hT : T ≠ 0) : ∃ H, 1 ≤ H ∧ SumRes (Fintype.card (∀ v, X v)) H S T := by
  classical
  refine of_res ((Res.unit S id fun x _ => ⟨x, rfl⟩).trans ?_)
  have h1 : Res (fun _ : V → Unit => ∏ _v : V, (1 : ℚ)) T := Res.rankOne (fun _ _ => 1) hT
  exact Res.trans (Res.sub' (fun _ x => (x, ())) fun x => by simp [kr]) ((Res.refl _).kr h1)

theorem powers (hT : T ≠ 0) {η : ℝ} (hη : 0 ≤ η) {m J : ℕ} (hm : 0 < m) (hJ : (J : ℝ) ≤ Real.exp (η * m))
    (h : Res (pw m S) (kr (unitOn (A := Fin J) univ) (pw m T))) :
    ∃ K H : ℝ, 0 < K ∧ 1 ≤ H ∧ ∀ n : ℕ, SumRes (K * Real.exp (η * n)) (H ^ n) (pw n S) (pw n T) := by
  obtain ⟨H₁, hH₁, h₁⟩ := of_res h
  obtain ⟨H₀, hH₀, h₀⟩ := entries S hT
  set c : ℝ := (Fintype.card (∀ v, X v) : ℝ)
  have hc : 0 ≤ c := Nat.cast_nonneg _
  refine ⟨(c + 1) ^ m, H₀ * H₁, by positivity, one_le_mul_of_one_le_of_one_le hH₀ hH₁, fun n => ?_⟩
  obtain ⟨l, r, hr, rfl⟩ : ∃ l r, r < m ∧ n = l * m + r :=
    ⟨n / m, n % m, Nat.mod_lt _ hm, (Nat.div_add_mod' n m).symm⟩
  obtain ⟨g₀, g₁, hg⟩ := tensorPow_split l m r S
  have hZ : IsIntegerRestriction (kr (pw r T) (pw l (pw m T))) (pw (l * m + r) T) :=
    ((kronecker_comm _ _).1.trans ((tensorPow_mul T l m).2.kr (IsIntegerRestriction.refl _))).trans (tensorPow_add₂ T _ _).2
  refine ((((h₀.pw r).kr (h₁.pw l)).trans_intRestriction hZ).sub (fun v x => (g₀ v x, g₁ v x)) hg).mono ?_ ?_
  · refine mul_le_mul ((pow_le_pow_left₀ hc (by linarith) r).trans (pow_le_pow_right₀ (by linarith) hr.le)) ?_
      (by positivity) (by positivity)
    rw [Fintype.card_fin]
    refine (pow_le_pow_left₀ J.cast_nonneg hJ l).trans ?_
    rw [← Real.exp_nat_mul, mul_left_comm]
    gcongr
    exact_mod_cast Nat.le_add_right _ _
  · rw [mul_pow]
    have : l ≤ l * m + r := (Nat.le_mul_of_pos_right l hm).trans (Nat.le_add_right _ _)
    gcongr
    omega

end SumRes

end AbcFoundations.Gauge
