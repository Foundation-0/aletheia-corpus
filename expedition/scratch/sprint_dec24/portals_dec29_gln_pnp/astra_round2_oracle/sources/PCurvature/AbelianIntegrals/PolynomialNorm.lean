import PCurvature.AbelianIntegrals.LaurentCoefficients
import PCurvature.AbelianIntegrals.CoordinateRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
namespace PCurvatureTheory.Abel
open MvPowerSeries Set Module
open scoped LaurentSeries Polynomial
variable {σ K : Type} [Field K] [CharZero K] {w : PowerSeries K} {O : Subring K⸨X⸩} (hO : IsCurve w O) {M : Subalgebra K (MvPowerSeries σ K)}

def Comb (M : Subalgebra K (MvPowerSeries σ K)) (V : Set K⸨X⸩) (f : MvPowerSeries σ K⸨X⸩) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → M) (b : ι → K⸨X⸩), (∀ j, b j ∈ V) ∧ f = ∑ j, up (c j).1 * C (b j)

theorem Comb.mul_C {V V' : Set K⸨X⸩} {f} (h : Comb M V f) {a : K⸨X⸩} (ha : ∀ v ∈ V, v * a ∈ V') : Comb M V' (f * C a) := by
  obtain ⟨ι, _, c, b, hb, rfl⟩ := h
  exact ⟨ι, ‹_›, c, (b · * a), fun j => ha _ (hb j), by simp [Finset.sum_mul, mul_assoc]⟩

theorem up_C_mul_C (a : K) (b : K⸨X⸩) : up (C a : MvPowerSeries σ K) * C b = C (a • b) := by
  rw [up, map_C, ← map_mul, HahnSeries.C_mul_eq_smul]

theorem exists_relation {ι : Type} [Fintype ι] (V : Submodule K K⸨X⸩) [FiniteDimensional K V] {v : ι → MvPowerSeries σ K⸨X⸩}
    (hv : ∀ i, Comb M V (v i)) (h : finrank K V < Fintype.card ι) : ∃ c : ι → M, c ≠ 0 ∧ ∑ i, up (c i).1 * v i = 0 := by
  let e := finBasis K V
  let T : (Fin (finrank K V) → M) →+ MvPowerSeries σ K⸨X⸩ :=
    .mk' (fun r => ∑ j, up (r j).1 * C (e j).1) (by simp [add_mul, Finset.sum_add_distrib])
  have hT (c : M) (r) : T (c • r) = up c.1 * T r := by simp [T, Finset.mul_sum, mul_assoc]
  have this (i : ι) : ∃ r, T r = v i := by
    obtain ⟨κ, _, c, b, hb, eq⟩ := hv i
    refine ⟨∑ j, c j • fun k => algebraMap K M (e.repr ⟨b j, hb j⟩ k), ?_⟩
    rw [eq, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hT]
    congr 1
    have := congrArg (fun v : V => (C v.1 : MvPowerSeries σ K⸨X⸩)) (e.sum_repr ⟨b j, hb j⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, ← up_C_mul_C] at this
    exact this
  choose r hr using this
  obtain ⟨c, hc, i, hi⟩ := (Fintype.not_linearIndependent_iff (R := M) (v := r)).1 fun li => h.not_ge (by simpa using li.fintype_card_le_finrank)
  exact ⟨c, fun h => hi (congrFun h i), by simpa only [map_sum, hT, hr, map_zero] using congrArg T hc⟩

def IsCurve.poles (n : ℕ) : Submodule K K⸨X⸩ where
  carrier := {f | f ∈ O ∧ ∀ k ≤ -(n : ℤ), f.coeff k = 0}
  add_mem' a b := ⟨add_mem a.1 b.1, fun k hk => by simp [a.2 k hk, b.2 k hk]⟩
  zero_mem' := by simp
  smul_mem' c f h := ⟨by simpa [HahnSeries.single_zero_mul_eq_smul] using mul_mem (hO.const c) h.1, fun k hk => by simp [h.2 k hk]⟩

namespace IsCurve

theorem mem_poles {n : ℕ} {f} (h : f ∈ O) (ho : -(n : ℤ) < f.order) : f ∈ hO.poles n :=
  ⟨h, fun _ hk => HahnSeries.coeff_eq_zero_of_lt_order (hk.trans_lt ho)⟩

theorem poles_zero : hO.poles 0 = ⊥ := eq_bot_iff.2 fun f h => by simpa using h.2 _ (hO.order_le f h.1)

theorem poles_succ (n : ℕ) : ∃ h, hO.poles (n + 1) ≤ hO.poles n ⊔ K ∙ h := by
  have key {f} (h : f ∈ hO.poles (n + 1)) (h0 : f.coeff (-n) = 0) : f ∈ hO.poles n :=
    ⟨h.1, fun k hk => hk.eq_or_lt.elim (· ▸ h0) fun _ => h.2 k (by omega)⟩
  by_cases! H : ∃ h ∈ hO.poles (n + 1), h.coeff (-n) ≠ 0
  · obtain ⟨h, hh, h0⟩ := H
    refine ⟨h, fun f hf => ?_⟩
    rw [← sub_add_cancel f ((f.coeff (-n) / h.coeff (-n)) • h)]
    exact Submodule.add_mem_sup (key (sub_mem hf (Submodule.smul_mem _ _ hh)) (by simp [h0])) (Submodule.mem_span_singleton.2 ⟨_, rfl⟩)
  · exact ⟨0, fun f hf => Submodule.mem_sup_left (key hf (H f hf))⟩

instance (n : ℕ) : FiniteDimensional K (hO.poles n) := by
  induction n with
  | zero => rw [hO.poles_zero]; infer_instance
  | succ n ih => obtain ⟨h, hh⟩ := hO.poles_succ n; exact Submodule.finiteDimensional_of_le hh

theorem finrank_poles (N n : ℕ) : finrank K (hO.poles (N + n)) ≤ finrank K (hO.poles N) + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨h, hh⟩ := hO.poles_succ (N + n)
    have : finrank K (K ∙ h) ≤ 1 := by simpa using finrank_span_le_card (R := K) {h}
    exact (Submodule.finrank_mono hh).trans ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans (by omega))

theorem exists_multiple {n : ℕ} {F} (hF : Comb M (hO.poles (n + 1)) F) (h0 : F ≠ 0) :
    ∃ (Q : (MvPowerSeries σ K)[X]) (H : _) (L : ℤ), Q ≠ 0 ∧ Q.natDegree ≤ n ∧ (∀ k, Q.coeff k ∈ M) ∧ Supp (Ici L) H ∧ ev Q = F * H := by
  obtain ⟨f, hf, f0, hx⟩ := hO.frac
  set a := (HahnSeries.single 1 1 * f) ^ n with ha
  have a0 : a ≠ 0 := by simp [a, f0]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, -(N : ℤ) < a.order := ⟨a.order.natAbs + 1, by omega⟩
  let e := finBasis K (hO.poles N)
  obtain ⟨c, c0, hc⟩ := exists_relation (M := M) (hO.poles (N + n))
    (v := Sum.elim (fun i : Fin (n + 1) => xp (-(i : ℕ)) * C a) fun j => F * C (e j).1) (by
      rintro (i | j)
      · refine ⟨Unit, inferInstance, 1, fun _ => HahnSeries.single (-(i : ℕ) : ℤ) 1 * a, fun _ => hO.mem_poles ?_ ?_, by simp [xp]⟩
        · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le i.is_le
          convert mul_mem (pow_mem hf i) (pow_mem hx j) using 1
          generalize (i : ℕ) = i at hj
          rw [ha, hj, pow_add, ← mul_assoc, mul_pow _ f i, ← mul_assoc]
          simp
        · rw [HahnSeries.order_mul (by simp) a0, HahnSeries.order_single one_ne_zero]; omega
      · refine hF.mul_C fun v hv => ⟨mul_mem hv.1 (e j).2.1, fun k hk => by_contra fun h => ?_⟩
        obtain ⟨x, hx, y, hy, rfl⟩ := HahnSeries.support_mul_subset h
        have := mt (hv.2 x) hx
        have := mt ((e j).2.2 y) hy
        grind) (by have := hO.finrank_poles N n; simp; omega)
  let Q := ∑ i : Fin (n + 1), Polynomial.monomial i (c (.inl i)).1
  let H := ∑ j, up (c (.inr j)).1 * C (e j).1
  have eq : ev Q * C a + F * H = 0 := by
    simp only [← hc, Fintype.sum_sum_type, Q, H, map_sum, ev_monomial, Finset.sum_mul, Finset.mul_sum, Sum.elim_inl, Sum.elim_inr, mul_assoc, mul_left_comm F]
  have sH : Supp (Ici (-N : ℤ)) H := supp_sum _ fun j k hk => (e j).2.2 k (by grind)
  refine ⟨Q, -H * C a⁻¹, -N + a⁻¹.order, fun q0 => c0 (funext ?_), ?_, fun k => ?_, sH.neg.mul (supp_C _), ?_⟩
  · rintro (i | j)
    · simpa [Q, Polynomial.coeff_monomial, Fin.val_inj] using congrArg (·.coeff i) q0
    · have H0 : H = 0 := by simpa [q0, h0] using eq
      ext α
      refine Fintype.linearIndependent_iff.1 e.linearIndependent (fun j => coeff α (c (.inr j)).1) (Subtype.ext ?_) j
      simpa [H, coeff_up, HahnSeries.single_zero_mul_eq_smul] using congrArg (coeff α) H0
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => (Polynomial.natDegree_monomial_le _).trans i.is_le
  · simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    exact sum_mem fun i _ => by split_ifs <;> simp
  · have : (C a : MvPowerSeries σ K⸨X⸩) * C a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ a0, map_one]
    linear_combination C a⁻¹ * eq - ev Q * this

theorem coeff_mem (hM : ∀ d ∈ M, d ≠ 0 → ∀ f, d * f ∈ M → f ∈ M) {P : (MvPowerSeries σ K)[X]} {v}
    (hF : Comb M (hO.poles (P.natDegree + 1)) (ev P * v)) (h0 : v ≠ 0) (hv : Supp (Ici 0) v) (h1 : constantCoeff (ev P) = 1) (hP : P.coeff 0 = 1) (k) :
    P.coeff k ∈ M := by
  obtain ⟨Q, H, L, q0, hd, hQ, sH, eq⟩ := hO.exists_multiple hF (mul_ne_zero (ne_zero_of_one h1) h0)
  rw [mul_assoc] at eq
  obtain ⟨D, hD⟩ := (hv.mul sH : Supp (Ici L) _).exists_ev (Supp.of_mul (supp_ev le_rfl).mono h1 (eq ▸ (supp_ev hd).mono))
  obtain rfl : Q = P * D := ev_injective (by rw [eq, map_mul, hD])
  rw [Polynomial.natDegree_mul (left_ne_zero_of_mul q0) (right_ne_zero_of_mul q0)] at hd
  obtain ⟨d, rfl⟩ := Polynomial.natDegree_eq_zero.1 (show D.natDegree = 0 by omega)
  exact hM d (by simpa [hP] using hQ 0) (by rintro rfl; simp at q0) _ (by simpa only [Polynomial.coeff_mul_C, mul_comm d] using hQ k)

end IsCurve
end PCurvatureTheory.Abel
