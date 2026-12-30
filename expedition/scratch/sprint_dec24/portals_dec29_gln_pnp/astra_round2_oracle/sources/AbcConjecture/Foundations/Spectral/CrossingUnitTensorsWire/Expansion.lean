module

public import AbcConjecture.Foundations.Spectral.CrossingUnitTensorsWire.Block
public import AbcConjecture.Foundations.Spectral.CrossingUnitTensorsWire.Approximation

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

open SpectralArray

namespace IsEdgeNumberingWire

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q j : ℕ}

omit [Fintype Q] in
theorem kroneckerPi_dress (B : Fin j → (End (2 * m * h) → Fin k → Q) → ℚ)
    (z : Grid m → Fin j → (End (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) :
    tensorProdFamily (X := fun _ _ => _) (fun i => gridRoundedTensor q (B i)) z =
      tensorProdFamily (X := fun _ _ => Fin k → Q) B (fun e i => (z (home (coarse e)) i).1 e) *
        pw j (diag m (Fin (h * k * q) → Q)) fun v i => (z v i).2 :=
  prod_mul_distrib

theorem tensorPow_diag_eq {A : Type} [DecidableEq A] (z : Grid m → Fin j → Bool → A) :
    pw j (diag m A) z = if ∀ e, (fun i => z (diagEnd m e false) i e) = fun i => z (diagEnd m e true) i e then 1
      else 0 := by
  simp only [pw, diag, wireSystem, funext_iff]
  split_ifs with h
  · exact prod_eq_one fun i _ => ite_eq_left fun e => h e i
  · obtain ⟨i, hi⟩ := not_forall.1 (mt forall_comm.1 h)
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem expand_gridRoundedTensor {L : Fin 3 → (Leg → Q) → ℚ} {e b : ℝ} (hL : Split L e b) (A A' : ℕ) (θ : ℝ) :
    ∃ (θ₁ : ℝ) (Z : (Grid m → Fin j → (End (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) → ℤ), ∀ z,
      |θ * pw j (gridRoundedTensor q (lines (2 * m * h) (Fin k → Q))) z - θ₁ * ∑ τ ∈ kept (2 * m * h) k j A A',
        (tensorProdFamily (X := fun _ _ => _) (fun i => gridRoundedTensor q (block L (τ i))) z : ℝ) - Z z| ≤
      1 / 2 ^ A + 3 ^ (j * k * (2 * m * h) ^ 2) * e ^ A' * b ^ (j * k * (2 * m * h) ^ 2 - A') := by
  obtain ⟨θ₁, Z, hZ⟩ := expand L hL (2 * m * h) k j A A' θ
  refine ⟨θ₁, fun z => if pw j (diag m (Fin (h * k * q) → Q)) (fun v i => (z v i).2) = 1 then
    Z fun e i => (z (home (coarse e)) i).1 e else 0, fun z => ?_⟩
  have hz := hZ fun e i => (z (home (coarse e)) i).1 e
  simp only [tensorPow_eq_kroneckerPi j (gridRoundedTensor q _), kroneckerPi_dress, ← tensorPow_eq_kroneckerPi]
  by_cases h1 : pw j (diag m (Fin (h * k * q) → Q)) (fun v i => (z v i).2) = 1
  · simpa only [h1, mul_one, ite_true] using hz
  · have h0 : pw j (diag m (Fin (h * k * q) → Q)) (fun v i => (z v i).2) = 0 := by
      rw [tensorPow_diag_eq] at h1 ⊢
      exact ite_eq_right fun h => h1 (ite_eq_left h)
    refine le_trans ?_ ((abs_nonneg _).trans hz)
    simp [h0]

theorem exists_marked {g A A' M : ℕ} {τ : Fin j → Counts g k} (hτ : τ ∈ kept g k j A A')
    (hM : M + A + A' ≤ j * k * g ^ 2) :
    ∃ ω : Fin j → Marked g k, (∀ i, (ω i).1.1 = τ i) ∧ ∑ i, marks (ω i) = M := by
  obtain ⟨-, hsum, h2, h1⟩ := mem_filter.1 hτ
  have htot : ∑ i, ∑ s, (τ i s 0 : ℕ) + ∑ i, ∑ s, (τ i s 1 : ℕ) + ∑ i, ∑ s, (τ i s 2 : ℕ) = j * k * g ^ 2 := by
    simp only [Fin.sum_univ_three] at hsum
    simp only [← sum_add_distrib, hsum, sum_const, card_univ, card_site, smul_eq_mul, Fintype.card_fin]
    ring
  obtain ⟨μ, hμ, hM'⟩ := exists_marks (M := M) (fun p : Fin j × Site g => (τ p.1 p.2 0 : ℕ))
    (by rw [Fintype.sum_prod_type]; dsimp only; omega)
  refine ⟨fun i => ⟨(τ i, fun s => ⟨μ (i, s), (hμ (i, s)).trans_lt (τ i s 0).2⟩), fun s => hμ (i, s)⟩,
    fun _ => rfl, ?_⟩
  rw [← hM', Fintype.sum_prod_type]
  rfl

theorem card_kept_le (g k j A A' : ℕ) : (#(kept g k j A A') : ℝ) ≤ Real.exp (3 * g ^ 2 * Real.log (k + 1) * j) := by
  have : #(kept g k j A A') ≤ (k + 1) ^ (3 * g ^ 2 * j) := (card_le_univ _).trans_eq (by simp [← pow_mul])
  refine le_trans (by exact_mod_cast this : _ ≤ ((k : ℝ) + 1) ^ (3 * g ^ 2 * j)) (le_of_eq ?_)
  rw [← Real.exp_log (by positivity : (0 : ℝ) < (k + 1) ^ (3 * g ^ 2 * j)), Real.log_pow]
  congr 1
  push_cast
  ring

theorem lines_comp {g : ℕ} {A B : Type} [DecidableEq A] [DecidableEq B] {f : A → B} (hf : Function.Injective f)
    (x : End g → A) : lines g B (fun e => f (x e)) = lines g A x := by
  simp only [lines, hf.eq_iff]

theorem exists_source_subst [Nonempty Q] {ϱ n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : (Fin n → (End (2 * m) → Fin ϱ → Q) × (Bool → Fin (ϱ * q) → Q)) →
        Fin j → (End (2 * m * h) → Fin (k * ϱ) → Q) × (Bool → Fin (h * (k * ϱ) * q) → Q),
      ∀ x, pw n (source m (Fin ϱ → Q) (Fin (ϱ * q) → Q)) x =
        pw j (gridRoundedTensor q (lines (2 * m * h) (Fin (k * ϱ) → Q))) fun v => r (x v) := by
  obtain ⟨r, hr⟩ := exists_coarse_subst (Q := Fin ϱ → Q) (a := 2 * m) hn
  obtain ⟨f⟩ : Nonempty ((Fin k → Fin ϱ → Q) ↪ (Fin (k * ϱ) → Q)) :=
    Function.Embedding.nonempty_of_card_le (by simp [← pow_mul, mul_comm])
  obtain ⟨φ⟩ : Nonempty ((Fin n → Fin (ϱ * q) → Q) ↪ (Fin j → Fin (h * (k * ϱ) * q) → Q)) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    simp only [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, ← pow_mul]
    refine Nat.pow_le_pow_right Fintype.card_pos ((Nat.mul_le_mul_left _ hn).trans_eq ?_)
    ring
  refine ⟨fun w i => (fun e => f (r e (fun t => (w t).1 (coarse e)) i), fun b => φ (fun t => (w t).2 b) i),
    fun x => ?_⟩
  have hsrc : pw n (source m (Fin ϱ → Q) (Fin (ϱ * q) → Q)) x =
      pw n (lines (2 * m) (Fin ϱ → Q)) (fun e t => (x (home e) t).1 e) *
        pw n (diag m (Fin (ϱ * q) → Q)) fun v t => (x v t).2 := prod_mul_distrib
  rw [hsrc, tensorPow_eq_kroneckerPi j, kroneckerPi_dress, hr, tensorPow_diag_eq, tensorPow_diag_eq]
  congr 1
  · exact prod_congr rfl fun i _ => (lines_comp f.injective _).symm
  · exact if_congr (forall_congr' fun e => φ.injective.eq_iff.symm) rfl rfl

end IsEdgeNumberingWire

end AbcFoundations
