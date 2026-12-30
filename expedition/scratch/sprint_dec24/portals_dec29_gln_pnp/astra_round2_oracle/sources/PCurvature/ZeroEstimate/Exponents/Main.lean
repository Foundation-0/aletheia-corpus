import PCurvature.Basic.ZeroCurvature
import PCurvature.Basic.Tame
import PCurvature.ZeroEstimate.Exponents.StableSubspace

namespace PCurvatureTheory.Zero
open Polynomial Filter Module IsLocalRing
open scoped PowerSeries
variable {F ι τ : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] [Fintype τ] {S : Sys F ι} {B : τ → Matrix ι ι F[X]}

namespace Expo

variable (F ι) in
theorem exists_trivial : ∃ T : Sys F ι, T.Flat ∧ T.Tame ∧ T.fund = 1 := by
  let T : Sys F ι := ⟨1, 0, by simp⟩
  have e : T.fund = 1 := (Sys.Solves.eq_fund (Y := 1) (Sys.solves_iff.2 fun a b => by by_cases h : a = b <;> simp [T, h, Matrix.one_apply])
    (Matrix.map_one _ (map_zero _) (map_one _))).symm
  refine ⟨T, Sys.flat_iff.2 ⟨T.arithmetic, fun a b => ?_⟩, Tameness.tame_of_loc .one fun x _ => by simpa [Tameness.pull, T] using Tameness.loc_zero, e⟩
  convert AlmostIntegral.coe (f := (1 : Matrix ι ι F[X]) a b) fun _ => (IsFractionRing.isAlgebraic_iff ℤ ℚ F).2 (Algebra.IsAlgebraic.isAlgebraic _)
  by_cases h : a = b <;> simp [e, h, Matrix.one_apply]

theorem exists_power (flat : S.Flat) (tame : S.Tame) (j : ℕ) :
    ∃ T : Sys F (Fin j → ι), T.Flat ∧ T.Tame ∧ ∀ a b, T.fund a b = ∏ l, S.fund (a l) (b l) := by
  induction j with
  | zero => exact (exists_trivial F _).imp fun T h => ⟨h.1, h.2.1, fun a b => by simp [h.2.2, Subsingleton.elim a b]⟩
  | succ j ih =>
    obtain ⟨T, f, t, e⟩ := ih
    refine ⟨(S.tensor T).reindex (Fin.consEquiv fun _ => ι).symm, Sys.flat_iff.2 ⟨Sys.arithmetic _, fun a b => ?_⟩, (tame.tensor t).reindex _, fun a b => ?_⟩
    · rw [Sys.fund_reindex]; exact (Sys.flat_iff.1 (flat.tensor f)).2 _ _
    · simp [Sys.fund_reindex, Sys.fund_tensor, e, Fin.prod_univ_succ, Fin.tail]

theorem dvd_redP_prod {O : ValuationSubring F} {n : ℕ} {y : ι → F⟦X⟧} (h : ∀ k < n, ∀ a, PowerSeries.coeff k (y a) ∈ O) :
    X ^ n ∣ redP O (PowerSeries.trunc n (∏ a, y a)) - ∏ a, redP O (PowerSeries.trunc n (y a)) := by
  choose Y e using fun a => exists_lift (O := O) (f := PowerSeries.trunc n (y a)) fun k => by
    rw [PowerSeries.coeff_trunc]; split_ifs with c; exacts [h k c a, zero_mem _]
  have : PowerSeries.X ^ n ∣ coeToPowerSeries.ringHom ((∏ a, Y a).map O.subtype) - ∏ a, y a := by
    have := fun a => dvd_trunc_sub n (y a)
    simp only [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, Polynomial.map_prod, map_prod, ← e] at this ⊢
    simp [this]
  simp only [e, redP_map, ← Polynomial.map_prod]
  refine X_pow_dvd_iff.2 fun k hk => ?_
  simp [PowerSeries.coeff_trunc, hk, ← sub_eq_zero.1 ((map_sub _ _ _).symm.trans (PowerSeries.X_pow_dvd_iff.1 this k hk))]

theorem large_lines (flat : S.Flat) (tame : S.Tame) (D j : ℕ) : ∀ᶠ B in atTop, ∀ᶠ O : ValuationSubring F in large F,
    letI p := ringChar (ResidueField O)
    ∃ Z : Matrix (Fin j → ι) (Fin j → ι) (ResidueField O)[X],
      (∀ a b, X ^ p ^ 2 ∣ Z a b - ∏ l, redP O (PowerSeries.trunc (p ^ 2) (S.fund (a l) (b l)))) ∧ Lines Z p (D * p) B := by
  obtain ⟨T, f, t, e⟩ := exists_power flat tame j
  obtain ⟨N, C, N0, h⟩ := large_exponents f t
  filter_upwards [eventually_ge_atTop ((T.deg + 1) * C)] with B hB
  filter_upwards [h, large_reduced f, large_step flat, large_prime, large_lt (N * D + B + 3 * D + T.deg + 2)] with O h R mem hp lt
  refine ⟨_, fun a b => ?_, fun u c φ u0 deg dvd => (R.lines hp h.1 h.2 N0 ?_ u c φ u0 deg dvd).imp fun g ⟨w, e, h⟩ => ⟨w, e, fun a => (h a).trans hB⟩⟩
  · rw [Matrix.map_apply, e]; exact dvd_redP_prod fun k hk l => (mem k hk _ _).1
  · linarith [Nat.mul_lt_mul_of_pos_right lt hp.pos, Nat.le_mul_of_pos_right B hp.pos]

theorem large_bounded {y : ι → F⟦X⟧} (h : LinearIndependent F[X] y) (B : ℕ) : ∃ M, ∀ᶠ O : ValuationSubring F in large F,
    ∀ x : ι → (ResidueField O)[X], (∀ a, (x a).natDegree ≤ B) →
      PowerSeries.X ^ M ∣ ∑ a, (x a : (ResidueField O)⟦X⟧) * termwise (red O) (y a) → x = 0 := by
  let v (a : ι × Fin (B + 1)) (n : ℕ) := PowerSeries.coeff n (PowerSeries.X ^ a.2.1 * y a.1)
  have ind : LinearIndependent F v :=
    ((linearIndependent_smul ((basisMonomials F).linearIndependent.comp _ (Fin.val_injective (n := B + 1))) h).comp _ Prod.swap_injective).map'
      (LinearMap.pi PowerSeries.coeff) (LinearMap.ker_eq_bot.2 fun _ _ e => PowerSeries.ext (congrFun e)) |> cast (by
        congr 1; ext a n; simp [v, Fund.poly_smul, ← X_pow_eq_monomial])
  rw [← span_flip_eq_top_iff_linearIndependent] at ind
  obtain ⟨t, ht⟩ := IsCompactElement.exists_finset_of_le_iSup ((Submodule.fg_iff_compact ⊤).1 Module.Finite.fg_top) _
    (ind.ge.trans Submodule.span_range_eq_iSup.le)
  obtain ⟨M, hM⟩ := t.exists_nat_subset_range
  have ind : LinearIndependent F fun a (n : Fin M) => v a n := span_flip_eq_top_iff_linearIndependent.1 <| top_unique <|
    ht.trans (iSup₂_le fun n hn => Submodule.span_mono (Set.singleton_subset_iff.2 ⟨⟨n, by simpa using hM hn⟩, rfl⟩))
  refine ⟨M, (large_independent ind).mono fun O ind x deg dvd => ?_⟩
  obtain ⟨c, rfl⟩ : ∃ c : ι × Fin (B + 1) → ResidueField O, x = fun a => ∑ k, C (c (a, k)) * X ^ k.1 :=
    ⟨fun a => (x a.1).coeff a.2, funext fun a => ((x a).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (deg a))).trans (Finset.sum_range _)⟩
  suffices ∀ a, c a = 0 by funext a; simp [this]
  refine Fintype.linearIndependent_iff.1 ind c (funext fun n => ?_)
  simp only [← coeToPowerSeries.ringHom_apply, map_sum, Finset.sum_mul] at dvd
  simpa [v, Fintype.sum_prod_type, mul_assoc, PowerSeries.coeff_X_pow_mul', termwise, apply_ite (red O)] using PowerSeries.X_pow_dvd_iff.1 dvd n n.2

end Expo
open Expo Matrix

theorem independent_red (flat : S.Flat) (irred : S.Irred) (tame : S.Tame) (D : ℕ) :
    ∃ W, ∀ᶠ p : ℕ in atTop, p.Prime → ∀ O : ValuationSubring F, CharP (ResidueField O) p →
      Independent (S.fund.map (termwise (red O))) (D * p) (W * p) := by
  obtain ⟨T, f, t, e⟩ := exists_trivial F ι
  let r := Fintype.card (ι × ι)
  let E := r * (D + r * (S.tensor T).deg)
  have := fun j (_ : j ∈ Finset.range r) => large_lines (flat.tensor f) (tame.tensor t) E (j + 1)
  simp only [← eventually_all_finset] at this
  obtain ⟨B, L⟩ := this.exists
  obtain ⟨M, hM⟩ := large_bounded (S.irred_iff.1 irred) B
  refine ⟨E + 1 + r, large_iff.1 ?_⟩
  filter_upwards [L, hM, large_reduced (flat.tensor f), large_prime, large_lt M, large_lt (E + 1 + r)] with O L hM R hp Mp lt h deg dvd
  have := ringChar.charP (ResidueField O)
  generalize ringChar (ResidueField O) = p at *
  have key {n} (hn : n ≤ p ^ 2) (x : ι × ι → (ResidueField O)[X]) :
      X ^ n ∣ ∑ b, (1 : Matrix ι ι (ResidueField O)) b.1 b.2 • (x ᵥ* (S.tensor T).fund.map fun y => redP O (PowerSeries.trunc (p ^ 2) y)) b ↔
        PowerSeries.X ^ n ∣ ∑ a, (x a : (ResidueField O)⟦X⟧) * termwise (red O) (S.fund a.1 a.2) := by
    trans X ^ n ∣ ∑ a, x a * redP O (PowerSeries.trunc (p ^ 2) (S.fund a.1 a.2))
    · simp only [vecMul, dotProduct, Finset.smul_sum]
      rw [Finset.sum_comm]
      congr! 2 with a
      simp [Fintype.sum_prod_type, Sys.fund_tensor, e, one_apply, apply_ite (PowerSeries.trunc _), apply_ite (redP O), show redP O 0 = 0 by ext; simp]
    rw [← dvd_coe, ← coeToPowerSeries.ringHom_apply, map_sum]
    refine dvd_iff_dvd_of_dvd_sub ?_
    simp only [← Finset.sum_sub_distrib, coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, ← mul_sub]
    exact Finset.dvd_sum fun a _ => .mul_left (PowerSeries.X_pow_dvd_iff.2 fun k hk => by simp [termwise, PowerSeries.coeff_trunc, hk.trans_le hn]) _
  by_contra h0
  have le : (E + 1 + r) * p ≤ p ^ 2 := by rw [sq]; gcongr
  obtain ⟨x, x0, deg, dvd⟩ := R.exists_relation (r := r) (D := D * p) (B := B) (M := M) (x := fun a => h a.1 a.2) hp le_rfl
    (fun j hj => (L j (by simpa using hj)).imp fun Z hZ => ⟨hZ.1, by convert hZ.2 using 1; ring⟩) (by simp only [E]; linarith) le
    (fun c => h0 (Matrix.ext fun a b => congrFun c (a, b))) (fun a => deg _ _) ((key le _).2 (by rwa [Fintype.sum_prod_type]))
  exact x0 (hM x deg ((key (by nlinarith) x).1 dvd))

end PCurvatureTheory.Zero
