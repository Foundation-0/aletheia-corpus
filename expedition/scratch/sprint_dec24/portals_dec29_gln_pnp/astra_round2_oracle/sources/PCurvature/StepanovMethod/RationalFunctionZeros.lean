import Mathlib

namespace PCurvatureTheory.Stepanov
open Polynomial
open scoped PowerSeries

variable {k E : Type} [Field k] [Field E] [Algebra k E] {α a b : E} {y z : k⟦X⟧}

def Value (α : E) (y : k⟦X⟧) (a : E) : Prop :=
  ∃ d n : k[X], aeval α d ≠ 0 ∧ d * y = n ∧ aeval α n = aeval α d * a

theorem Value.coe (α : E) (n : k[X]) : Value α (n : k⟦X⟧) (aeval α n) := ⟨1, n, by simp⟩

theorem Value.add (h : Value α y a) (h' : Value α z b) : Value α (y + z) (a + b) := by
  obtain ⟨d, n, h1, h2, h3⟩ := h
  obtain ⟨e, m, h4, h5, h6⟩ := h'
  refine ⟨d * e, n * e + d * m, by simp [h1, h4], ?_, ?_⟩
  · push_cast; rw [← h2, ← h5]; ring
  · simp only [map_add, map_mul, h3, h6]; ring

theorem Value.mul (h : Value α y a) (h' : Value α z b) : Value α (y * z) (a * b) := by
  obtain ⟨d, n, h1, h2, h3⟩ := h
  obtain ⟨e, m, h4, h5, h6⟩ := h'
  refine ⟨d * e, n * m, by simp [h1, h4], ?_, ?_⟩
  · push_cast; rw [← h2, ← h5]; ring
  · simp only [map_mul, h3, h6]; ring

theorem Value.eq {m : k[X]} (h : Value α (m : k⟦X⟧) a) : aeval α m = a := by
  obtain ⟨d, n, h1, h2, h3⟩ := h
  obtain rfl : d * m = n := by exact_mod_cast h2
  exact mul_left_cancel₀ h1 (by rwa [map_mul] at h3)

theorem pow_dvd_of_values {q d n : k[X]} (hq : aeval α q ≠ 0) (hd : aeval α d ≠ 0) (hy : d * y = n) {M : ℕ}
    (hM : ∀ i < M, i ≠ 0 → (i : E) ≠ 0) (h : ∀ i < M, Value α ((fun y : k⟦X⟧ => q * PowerSeries.derivative y)^[i] y) 0) :
    (X - C α) ^ M ∣ n.map (algebraMap k E) := by
  induction M generalizing y d n with
  | zero => simp
  | succ M ih =>
    have hM' : ∀ i < M, i ≠ 0 → (i : E) ≠ 0 := fun i hi => hM i (by omega)
    obtain ⟨u, hu⟩ := ih hd hy hM' fun i hi => h i (by omega)
    obtain ⟨v, hv⟩ := ih (y := q * PowerSeries.derivative y) (d := d * d) (n := q * (derivative n * d - n * derivative d))
      (by simpa using hd) (by
        push_cast
        simp only [← PowerSeries.derivative_coe, ← hy, Derivation.leibniz, smul_eq_mul]
        ring) hM' fun i hi => h (i + 1) (by omega)
    cases M with
    | zero =>
      have := (Value.coe α d).mul (h 0 (by omega))
      rw [Function.iterate_zero_apply, hy] at this
      simpa [dvd_iff_isRoot] using this.eq
    | succ M =>
      rw [hu, pow_succ _ (M + 1)]
      refine mul_dvd_mul_left _ (dvd_iff_isRoot.2 ?_)
      simp only [Polynomial.map_mul, Polynomial.map_sub, ← derivative_map, hu, derivative_mul, derivative_X_sub_C_pow,
        Nat.add_sub_cancel] at hv
      have : q.map (algebraMap k E) * ((C ((M + 1 : ℕ) : E) * u + (X - C α) * derivative u) * d.map (algebraMap k E) -
          (X - C α) * u * derivative (d.map (algebraMap k E))) = (X - C α) * v :=
        mul_left_cancel₀ (pow_ne_zero M (X_sub_C_ne_zero α)) (by linear_combination hv)
      have h0 : (M + 1 : E) ≠ 0 := by exact_mod_cast hM (M + 1) (by omega) (by omega)
      simpa [hq, hd, h0] using congrArg (eval α) this

theorem card_mul_le {n : E[X]} (hn : n ≠ 0) {s : Finset E} {M : ℕ} (h : ∀ α ∈ s, (X - C α) ^ M ∣ n) :
    s.card * M ≤ n.natDegree := by
  have := natDegree_le_of_dvd (Finset.prod_dvd_of_coprime
    (fun a _ b _ hab => (pairwise_coprime_X_sub_C Function.injective_id hab).pow) h) hn
  rw [natDegree_prod _ _ fun a _ => pow_ne_zero _ (X_sub_C_ne_zero _)] at this
  simpa using this

theorem degree_ge (p : ℕ) [Fact p.Prime] [CharP E p] [IsAlgClosed E] {n : E[X]} (hn : n ≠ 0) {s : Finset E} {M j : ℕ} (hj : j ≠ 0)
    (h : ∀ α ∉ s, α ^ p ^ j = α → (X - C α) ^ M ∣ n) : p ^ j * M ≤ n.natDegree + s.card * M := by
  classical
  have hp := (Fact.out : p.Prime).one_lt
  let t := (X ^ p ^ j - X : E[X]).roots.toFinset
  have ht : t.card = p ^ j := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots (galois_poly_separable p _ (dvd_pow_self p hj))),
      IsAlgClosed.card_roots_eq_natDegree, FiniteField.X_pow_card_pow_sub_X_natDegree_eq E hj hp]
  have := card_mul_le hn (s := t \ s) (M := M) fun α ha => by
    rw [Finset.mem_sdiff] at ha
    exact h α ha.2 (by simpa [sub_eq_zero] using isRoot_of_mem_roots (Multiset.mem_toFinset.1 ha.1))
  have := Nat.mul_le_mul_right M (ht ▸ Finset.card_le_card_sdiff_add_card (s := t) (t := s))
  linarith

end PCurvatureTheory.Stepanov
