import PCurvature.Hull.Use.Combo

noncomputable section
namespace PCurvatureTheory.Hull
open NumberField Module Real Submodule Matrix
open Fintype (card)

variable {F κ : Type} [Field F] [Fintype κ] {ι : F →+* ℂ} {Z : Submodule F (κ → F)} {s : ℕ} {r d : ℝ}

namespace Use

theorem norm_det_le {M : Fin s → Fin s → ℂ} {r : Fin s → ℝ} (h : ∀ i j, ‖M i j‖ ≤ r i) : ‖(of M).det‖ ≤ s ^ s * ∏ i, r i := by
  have : 0 ≤ ∏ i, r i := Finset.prod_nonneg fun i _ => (norm_nonneg _).trans (h i i)
  rw [← det_transpose, det_apply]
  refine (norm_sum_le_of_le _ (n := fun _ => ∏ i, r i) fun e _ => by rw [norm_units_zsmul, norm_prod]; gcongr; exact h ..).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  gcongr; exact mod_cast s.factorial_le_pow

theorem norm_det_add_le {M E : Fin s → Fin s → ℂ} {V : Submodule ℂ (Fin s → ℂ)} (mem : ∀ i, M i ∈ V) (hV : finrank ℂ V ≤ d) {L : ℝ} (hL : 0 ≤ L)
    (hr : 0 ≤ r) (hM : ∀ i j, ‖M i j‖ ≤ r) (hE : ∀ i j, ‖E i j‖ ≤ r * exp (-L)) : ‖(of (M + E)).det‖ ≤ (2 * s * r) ^ s * exp (-(L * (s - d))) := by
  rw [show (of (M + E)).det = ∑ u : Finset _, (of (u.piecewise M E)).det from detRowAlternating.map_add_univ M E]
  refine (norm_sum_le_of_le _ (n := fun _ => s ^ s * (r ^ s * exp (-(L * (s - d))))) fun u _ => ?_).trans (by simp [mul_pow, mul_assoc])
  by_cases h : (of (u.piecewise M E)).det = 0
  · rw [h, norm_zero]; positivity
  have li : LinearIndependent ℂ fun i : u => (⟨_, mem i⟩ : V) := .of_comp V.subtype <| by
    convert (linearIndependent_rows_of_det_ne_zero h).comp _ (Subtype.val_injective (p := (· ∈ u))) using 1
    exact funext fun i => (u.piecewise_eq_of_mem M E i.2).symm
  have : (u.card : ℝ) ≤ d := le_trans (by simpa using li.fintype_card_le_finrank) hV
  refine (norm_det_le (r := fun i => r * exp ((if i ∈ u then L else 0) - L)) fun i j => by by_cases h : i ∈ u <;> simp [h, hM, hE]).trans ?_
  rw [Finset.prod_mul_distrib, ← exp_sum, Fin.prod_const]
  gcongr; simp; nlinarith

theorem exists_minor (S : Set (κ → F)) : ∃ (v : Fin (finrank F (span F S)) → κ → F) (k : _ → κ), (∀ i, v i ∈ S) ∧ (of fun i j => v i (k j)).det ≠ 0 := by
  obtain ⟨v, mem, -, li⟩ := exists_fun_fin_finrank_span_eq F S
  have := exists_fun_fin_finrank_span_eq F (.range (flip v))
  rw [span_flip_eq_top_iff_linearIndependent.2 li, finrank_top, finrank_fin_fun] at this
  obtain ⟨c, h, -, li⟩ := this
  choose k hk using h
  obtain rfl := funext hk
  exact ⟨v, k, mem, ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 li)).ne_zero⟩

theorem finrank_span_le (ι : F →+* ℂ) (Z : Submodule F (κ → F)) : finrank ℂ (span ℂ ((ι ∘ ·) '' (Z : Set (κ → F)))) ≤ finrank F Z := by
  let b := finBasis F Z
  refine (finrank_mono (span_le.2 ?_)).trans ((finrank_range_le_card (R := ℂ) fun i => ι ∘ (b i).1).trans (by simp))
  rintro _ ⟨z, hz, rfl⟩
  exact (mem_span_range_iff_exists_fun ℂ).2 ⟨fun i => ι (b.repr ⟨z, hz⟩ i), funext fun k => by
    simpa [-Basis.sum_repr] using congr(ι ($(b.sum_repr ⟨z, hz⟩).1 k))⟩

end Use

open Use

theorem Near.finrank_hull_le [NumberField F] {S : Set (κ → ℂ)} {L a : ℝ} {N : ℕ} (h : Near ι S Z (exp (-L * N)) d) (hL : 0 ≤ L) (hN : 6 * card κ ≤ exp N) :
    L * (finrank F (hull ι (conv S) L a N) - (finrank F Z + d)) ≤ finrank ℚ F * (a + 1) * finrank F (hull ι (conv S) L a N) := by
  obtain ⟨E, hE, h⟩ := h.combo (S' := conv S) (exp_nonneg _) fun _ => id
  have hs : finrank F (hull ι (conv S) L a N) ≤ card κ := (finrank_le _).trans (by simp)
  have minor := exists_minor {v | Low (exp (a * N)) v ∧ ∃ b ∈ conv S, ‖ι ∘ v - exp (a * N) • b‖ ≤ exp ((a - L) * N)}
  rw [← hull] at minor
  generalize finrank F (hull ι (conv S) L a N) = s at *
  obtain ⟨v, k, hv, ne⟩ := minor
  obtain rfl | pos := s.eq_zero_or_pos
  · have : 0 ≤ L * (finrank F Z + d) := by have := (Nat.cast_nonneg _).trans hE; positivity
    push_cast; linarith
  replace hN : 6 * s ≤ exp N := le_trans (by gcongr) hN
  choose low b hb near using hv
  choose z hz near' using fun i => h _ (hb i)
  have top (φ : F →+* ℂ) (i l) : ‖φ (v i l)‖ ≤ exp (a * N) := (norm_embedding_le_house ..).trans (low i l).2
  have err (i l) : ‖ι (v i l) - exp (a * N) • z i l‖ ≤ 2 * exp (a * N) * exp (-(L * N)) := by
    refine (norm_le_pi_norm (ι ∘ v i - exp (a * N) • z i) l).trans ((norm_sub_le_norm_sub_add_norm_sub _ (exp (a * N) • b i) _).trans ?_)
    grw [near, ← smul_sub, norm_smul, near', norm_of_nonneg (exp_nonneg _), sub_mul, sub_eq_add_neg, exp_add]
    ring_nf; rfl
  let Δ := (of fun i j => v i (k j)).det
  have small : ‖ι Δ‖ ≤ (2 * s * (3 * exp (a * N))) ^ s * exp (-(L * N * (s - (finrank F Z + d)))) := by
    convert norm_det_add_le (M := fun i j => exp (a * N) • z i (k j)) (E := fun i j => ι (v i (k j)) - exp (a * N) • z i (k j))
      (fun i => mem_map_of_mem (f := LinearMap.funLeft ℂ ℂ k) (smul_of_tower_mem _ (exp (a * N)) (hz i))) (d := finrank F Z + d) ?_
      (L := L * N) (r := 3 * exp (a * N)) (by positivity) (by positivity) (fun i j => ?_) fun i j => (err ..).trans (by gcongr; norm_num) using 2
    · rw [RingHom.map_det]; congr 1; ext; simp
    · exact le_trans (mod_cast (finrank_map_le ..).trans ((finrank_add_le_finrank_add_finrank ..).trans (Nat.add_le_add_right (Use.finrank_span_le ι Z) _)))
        (add_le_add le_rfl hE)
    · have := mul_le_of_le_one_right (exp_nonneg (a * N)) (exp_le_one_iff.2 (neg_nonpos.2 (by positivity : 0 ≤ L * N)))
      linarith [norm_le_insert (ι (v i (k j))) (exp (a * N) • z i (k j)), err i (k j), top ι i (k j)]
  have le : 2 * s * (3 * exp (a * N)) ≤ exp ((a + 1) * N) := by rw [add_one_mul, exp_add]; nlinarith [exp_pos (a * N)]
  have all : house Δ ≤ exp ((a + 1) * N) ^ s := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun φ => by
    refine ((congrArg _ (φ.map_det _)).trans_le (norm_det_le fun i j => top φ i (k j))).trans ?_
    rw [Fin.prod_const, ← mul_pow]; gcongr; linarith [show 0 ≤ s * exp (a * N) by positivity]
  have one : 1 ≤ ‖Algebra.norm ℚ Δ‖ := by
    let x : 𝓞 F := ⟨Δ, IsIntegral.det fun i j => (low i (k j)).1⟩
    rw [← show _ = Algebra.norm ℚ Δ from Algebra.coe_norm_int x, Int.norm_cast_rat, Int.norm_eq_abs]
    exact mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.2 fun e : x = 0 => ne congr($e.1))
  replace one := one.trans (norm_norm_le_norm_mul_house_pow Δ ι)
  have := house_nonneg Δ
  grw [small, le, all] at one
  simp only [← exp_nat_mul, ← exp_add, one_le_exp_iff, Nat.cast_pred finrank_pos] at one
  have : (1 : ℝ) ≤ s := mod_cast pos
  exact le_of_mul_le_mul_right (by linarith) (one_lt_exp_iff.1 (by linarith) : (0 : ℝ) < N)

end PCurvatureTheory.Hull
