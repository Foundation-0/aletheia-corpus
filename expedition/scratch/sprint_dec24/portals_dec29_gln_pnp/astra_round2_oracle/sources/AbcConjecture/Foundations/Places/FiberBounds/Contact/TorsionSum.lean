module

public import AbcConjecture.Foundations.Places.FiberBounds.SectionHeight
public import AbcConjecture.Foundations.Places.FiberBounds.Contact.SingleDegreeLattices
import AbcConjecture.Foundations.Places.FiltrationHeights.Local

@[expose] public section

open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Contact
open PP PP.Sub HarderNarasimhan Arith
variable {A : Arith} (d : Degree A) {k : ℕ} (E : IntegerNodeData A k)

abbrev mulFirstVarMatrix (e : ℕ) : Matrix (Fin (e + 1)) (Fin e) ℤ := mulLin 1 0 e

theorem intCastMatrix_mulFirstVarMatrix (e : ℕ) : intCastMatrix₂ ℚ (mulFirstVarMatrix e) = mulLin 1 0 e := by
  ext i j
  simp [mulLin]

theorem selectionMatrix_mul_mulFirstVarMatrix (e : ℕ) : selectionMatrix₂ ℤ (Fin.succ : Fin e → Fin (e + 1)) * mulFirstVarMatrix e = 1 := by
  rw [selectionMatrix_mul₂]
  ext i j
  simp [mulLin, Matrix.one_apply, Fin.ext_iff]

theorem ker_ev_Gam (h₀ : E.Off (0, 1)) (e : ℕ) :
    ker (ev 0 (e + 1)) (E.Gam (e + 1)) = img (mulFirstVarMatrix e) (E.Gam e) := by
  have off : E.Off (0, -1) := ⟨by simp, fun v => by simpa [Data.lin] using h₀.2 v⟩
  rw [ker, img, cast_ev, intCastMatrix_mulFirstVarMatrix, comap_evRow_bot (by simp), ← E.Gam_comap off e, map_comap, inf_comm]
  simp

theorem deg_img_mulFirstVarMatrix_le {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.Word S) :
    d.deg (img (mulFirstVarMatrix e) S) ≤ d.deg S + 2 * mg (2 * e + 1) := by
  have div := d.div_le hS (p := (0, 1)) isCoprime_one_right
  have split := d.vol_split (Twist.triv A) (selectionMatrix_mul_mulFirstVarMatrix e) hS
  rw [d.degTw_triv, d.degTw_triv, ← d.ratVolume_cast hS, intCastMatrix_mulFirstVarMatrix] at split
  simp only [ht, Int.natAbs_zero, Int.natAbs_one, zero_le, max_eq_right, Nat.cast_one, Real.log_one, mul_zero,
    Int.cast_one, Int.cast_zero, neg_zero] at div
  linarith

theorem vol_ev_le {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.Word S) : d.vol S (ev 0 e) ≤ 2 * mg (e + 1) := by
  have norm : NormLe (intCastMatrix₂ ℚ (ev 0 e)) 1 := fun k i => by
    rcases Nat.eq_zero_or_pos i with h | h
    · simp [ev_apply, h]
    · simp [ev_apply, h.ne']
  simpa [d.ratVolume_cast hS] using d.ratVolume_le hS one_pos norm

theorem tau_ev_le (h₀ : E.Off (0, 1)) (e : ℕ) : A.tau (ev 0 (e + 1)) (E.Gam (e + 1)) ≤
    d.deg (E.Gam e) - d.deg (E.Gam (e + 1)) + 4 * mg (2 * e + 2) := by
  have word := word_Gam E.toData E.fin
  have h₁ := vol_ev_le d (word (e + 1))
  have h₂ := deg_img_mulFirstVarMatrix_le d (word e)
  have h₃ := d.nonpos _ (word_map (intCastMatrix₂ ℚ (ev 0 (e + 1))) (word (e + 1)))
  have h₄ : mg (e + 1 + 1) ≤ mg (2 * e + 2) := margin_mono₂ (by omega)
  have h₅ : mg (2 * e + 1) ≤ mg (2 * e + 2) := margin_mono₂ (by omega)
  rw [Degree.vol, ker_ev_Gam E h₀] at h₁
  linarith

theorem one_le_H (hR : 1 ≤ E.RR) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  by_contra h
  have zero : E.gz v = 0 := by
    ext i j
    have : (E.gz v i j).natAbs ≤ supNorm (E.gz v) :=
      Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.gz v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    have := E.bound v
    exact Int.natAbs_eq_zero.1 (by omega)
  simpa [zero] using E.one v

theorem margin_le {R H : ℕ} (hR : 1 ≤ R) (hH : 1 ≤ H) :
    2 * R * (4 * mg (4 * R)) ≤ 96 * R ^ 2 * Real.log (2 * H * R) := by
  have hR' : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have hH' : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have h₁ : (R : ℝ) ≤ H * R := le_mul_of_one_le_left (by linarith) hH'
  have h₂ : (H * R : ℝ) ≤ (H * R) ^ 3 := le_self_pow₀ (hR'.trans h₁) three_ne_zero
  have log : Real.log (2 * (4 * R : ℕ)) ≤ 3 * Real.log (2 * H * R) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    rw [mul_assoc 2 (H : ℝ), mul_pow]
    push_cast
    linarith
  have := mul_le_mul_of_nonneg_left log (by positivity : (0 : ℝ) ≤ 32 * R ^ 2)
  rw [mg]
  push_cast at this ⊢
  linarith

def evalZeroTorsion (ℓ : Nat.Primes) : ℝ := ∑ e ∈ Finset.range (2 * E.RR), A.tauAt ℓ (ev 0 (e + 1)) (E.Gam (e + 1))

theorem evalZeroTorsion_nonneg (ℓ : Nat.Primes) : 0 ≤ evalZeroTorsion E ℓ := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem sum_evalZeroTorsion_le (h₀ : E.Off (0, 1)) (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, evalZeroTorsion E ℓ * Real.log ℓ ≤ -d.deg (E.Gam (2 * E.RR)) + 2 * E.RR * (4 * mg (4 * E.RR)) := by
  have word := word_Gam E.toData E.fin
  have one : ∀ e ∈ Finset.range (2 * E.RR), ∑ ℓ ∈ s, A.tauAt ℓ (ev 0 (e + 1)) (E.Gam (e + 1)) * Real.log ℓ ≤
      d.deg (E.Gam e) - d.deg (E.Gam (e + 1)) + 4 * mg (4 * E.RR) := fun e he => by
    have part := (summable_tau (d.summable (ev 0 (e + 1)) _ (word (e + 1)))).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    have margin : mg (2 * e + 2) ≤ mg (4 * E.RR) := margin_mono₂ (by have := Finset.mem_range.1 he; omega)
    simp only [mul_comm _ (Real.log _)]
    exact part.trans ((tau_ev_le d E h₀ e).trans (by linarith))
  have sum := Finset.sum_le_sum one
  rw [Finset.sum_add_distrib, Finset.sum_range_sub' fun e => d.deg (E.Gam e), Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Finset.sum_comm] at sum
  simp only [evalZeroTorsion, Finset.sum_mul]
  push_cast at sum
  linarith [d.nonpos _ (word 0)]

theorem sum_evalZeroTorsion_le_of_deg_Gamma {C₀ C : ℝ} (hC₀ : d.GamRedLaw C₀) (hC : C₀ + 96 ≤ C) (h₀ : E.Off (0, 1))
    (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, evalZeroTorsion E ℓ * Real.log ℓ ≤ ∑ v, d.D (E.z v) + C * E.RR ^ 2 * Real.log (2 * E.H * E.RR) := by
  rcases Nat.eq_zero_or_pos E.RR with hR | hR
  · simpa [evalZeroTorsion, hR] using Finset.sum_nonneg fun v _ => d.D_nonneg (E.fin v)
  have gam := (hC₀ E (2 * E.RR) (Nat.le_succ _) hR).1
  have log : 0 ≤ Real.log (2 * E.H * E.RR) := by exact_mod_cast Real.log_natCast_nonneg (2 * E.H * E.RR)
  have := mul_le_mul_of_nonneg_right hC (mul_nonneg (sq_nonneg (E.RR : ℝ)) log)
  rw [Finset.sum_neg_distrib] at gam
  linarith [sum_evalZeroTorsion_le d E h₀ s, margin_le hR (one_le_H E hR)]

end AbcFoundations.Contact
