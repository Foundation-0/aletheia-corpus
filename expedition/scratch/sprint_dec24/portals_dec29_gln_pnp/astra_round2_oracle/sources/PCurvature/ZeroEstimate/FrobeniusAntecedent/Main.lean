import PCurvature.ZeroEstimate.Exponents.Main
import PCurvature.ZeroEstimate.Ultraproduct.Main
import PCurvature.ZeroEstimate.FrobeniusAntecedent.Family
import Mathlib.NumberTheory.Bertrand
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Tactic.Rify

namespace PCurvatureTheory.Zero
open Polynomial Filter Module IsLocalRing
open scoped PowerSeries
variable {F ι τ : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] [Fintype τ] {S : Sys F ι} {B : τ → Matrix ι ι F[X]}

variable (F) in
theorem Antecedent.exists_valuation {p : ℕ} (prime : p.Prime) : ∃ O : ValuationSubring F, CharP (ResidueField O) p := by
  obtain ⟨O, -, h⟩ := Ideal.image_subset_nonunits_valuationSubring (A := (⊥ : Subring F)) (.span {(p : (⊥ : Subring F))}) fun h => by
    obtain ⟨⟨x, hx⟩, e⟩ := (Ideal.span_singleton_eq_top.1 h).exists_right_inv
    obtain ⟨m, rfl⟩ := Subring.mem_bot.1 hx
    have : (p : F) * m = 1 := congrArg Subtype.val e
    exact prime.not_dvd_one (Int.natCast_dvd_natCast.1 ⟨m, by exact_mod_cast this.symm⟩)
  refine ⟨O, (CharP.charP_iff_prime_eq_zero prime).2 ?_⟩
  rw [← map_natCast (residue O), residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff]
  exact h ⟨_, Ideal.mem_span_singleton_self _, rfl⟩

theorem exact_estimate (flat : S.Flat) (irred : S.Irred) (tame : S.Tame) (eff : Effective S B) {n : ℕ} (hn : 0 < n) :
    ∃ c > (0 : ℝ), ∀ᶠ w : ℕ in atTop, ∃ k₀ : ℕ, ∀ᶠ N : ℕ in atTop, ∀ Φ : Set ((Fin n → Fin (w * N)) → F),
      (∀ k ≤ k₀, k ^ (2 * n - 1) ≤ (2 * n - 1) ^ (2 * n - 1) *
        finrank F (MvPolynomial τ F ⧸ Ideal.span (values S B Φ N) ⊔ MvPolynomial.idealOfVars τ F ^ k)) →
      finrank F (Submodule.span F Φ) ≤ (1 - c) * (w * N : ℝ) ^ n := by
  generalize hd : (family S B).deg + 1 = d
  obtain ⟨c, c0, bounded⟩ := bounded_estimate ι ((Fintype.card ι + 1) * d) hn
  choose W₁ ind using fun D => independent_red flat irred tame (D + d + Fintype.card ι * d)
  choose W₂ moves using fun D => moves_red flat irred tame eff (D + d + Fintype.card ι * d)
  refine ⟨c / 2 ^ n, by positivity, ?_⟩
  filter_upwards [eventually_forall_ge_atTop.2 bounded] with w bounded
  obtain ⟨k, bounded⟩ := bounded (w * (d + 1)) (by nlinarith) fun D => W₁ D + W₂ D + 1
  obtain ⟨p₀, large⟩ := eventually_atTop.1 <| (isOrder flat B).and <| (eventually_gt_atTop (w * (d + 1) + 2 * k)).and <|
    (Set.finite_Iic k).eventually_all.2 fun i _ => (eventually_gt_atTop (W₁ i + W₂ i + 1)).and ((ind i).and (moves i (k + 1)))
  refine ⟨k + 1, eventually_atTop.2 ⟨(p₀ + 1) * (2 * (d + 1)), fun N hN Φ thick => ?_⟩⟩
  rw [← Nat.le_div_iff_mul_le (by positivity)] at hN
  obtain ⟨p, prime, lo, hi⟩ := Nat.exists_prime_lt_and_le_two_mul (N / (2 * (d + 1))) (by omega)
  obtain ⟨order, hp, large⟩ := large p (by omega)
  replace lo : N ≤ p * (2 * (d + 1)) := ((Nat.div_lt_iff_lt_mul (by positivity)).1 lo).le
  replace hi : (d + 1) * p ≤ N := by linarith [Nat.div_mul_le_self N (2 * (d + 1)), Nat.mul_le_mul_left (d + 1) hi]
  obtain ⟨O, char⟩ := Antecedent.exists_valuation F prime
  have zero : Ideal.span (values S B Φ N) ≤ MvPolynomial.idealOfVars τ F := by
    have max : (MvPolynomial.idealOfVars τ F).IsMaximal := by
      rw [show MvPolynomial.idealOfVars τ F = RingHom.ker MvPolynomial.constantCoeff from Ideal.ext fun _ => Antecedent.mem_vars]
      exact RingHom.ker_isMaximal_of_surjective _ fun x => ⟨.C x, by simp⟩
    refine right_eq_sup.1 (max.eq_of_le (fun top => ?_) le_sup_right)
    have := thick 1 (by omega)
    rw [pow_one, top, finrank_zero_of_subsingleton] at this
    simp at this
  obtain ⟨R, _, _, _, V, nil, solves, good, grow, count⟩ := Antecedent.exists_antecedent (k := k + 1) (u := w * (d + 1)) (order prime O char) prime Φ hd
    (sup_le zero (Ideal.pow_le_self k.succ_ne_zero)) (by omega) (by linarith [Nat.mul_le_mul_left w hi]) (by linarith)
  have rank := bounded _ R V (by rw [Ne, CharP.cast_eq_zero_iff _ p, prime.dvd_factorial]; omega) nil fun i hi => by
    obtain ⟨lt, ind, moves⟩ := large i hi
    refine ⟨solves i k (by omega), good i _ (by omega) lt (fun h hh e => ?_) fun t ht g f c hg hf e => ?_,
      (thick i (by omega)).trans (Nat.mul_le_mul_left _ (grow i (by omega)))⟩
    · exact ind prime O char h hh ((pow_dvd_pow _ (Nat.mul_le_mul_right p (by omega))).trans e)
    · exact moves prime O char t ht g f c hg hf fun a b => (pow_dvd_pow _ (Nat.mul_le_mul_right p (by omega))).trans (e a b)
  rify at count lo
  have : c / 2 ^ n * (w * N : ℝ) ^ n ≤ p ^ n * jetRank (ResidueField O) n (w * (d + 1)) V.Z := by
    grw [← rank, lo]
    push_cast
    simp only [mul_pow]
    exact le_of_eq (by field_simp)
  linarith

end PCurvatureTheory.Zero
