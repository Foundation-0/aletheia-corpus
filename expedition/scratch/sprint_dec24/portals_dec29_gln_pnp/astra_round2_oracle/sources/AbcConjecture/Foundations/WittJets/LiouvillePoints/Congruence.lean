module

public import AbcConjecture.Foundations.WittJets.LiouvillePoints.LocalLength
import AbcConjecture.Foundations.WittJets.LiouvillePoints.PrimeCongruence.OnePrime
import AbcConjecture.Foundations.Heights.FinitePlaces.PrimeProduct
import AbcConjecture.Foundations.Heights.TameOperations.Scale
import AbcConjecture.Foundations.Preliminaries.Filtrations.AntitoneFamilies

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AbcFoundations.Place
variable {𝔏 : Type} [RkLat 𝔏] (v : Place 𝔏)

theorem rel_step_window_le {y y' : Fil 𝔏} (hy : (Set.range y.step).Finite) (hy' : (Set.range y'.step).Finite)
    {q : ℝ≥0} (hq : q ≠ 0) (a : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    (v.T.rel (v.bar (y.step a)) (v.T.win (g * q) (v.bar (y'.step (a - g))))).toReal ≤
      dist (v.joinMap (q • y)) (v.joinMap (q • y')) := by
  have hq' : (q : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hq
  have key := PrimeCongruence.rel_step_window_le_dist v (Fil.finite_smul hy q) (Fil.finite_smul hy' q) (a * q)
    (mul_nonneg hg q.coe_nonneg)
  rwa [Fil.smul_step hq, Fil.smul_step hq, ← sub_mul, mul_div_cancel_right₀ _ hq', mul_div_cancel_right₀ _ hq'] at key

end AbcFoundations.Place

namespace AbcFoundations.Heights
open HCone ValLat

namespace Setup
variable {R : Regime} {S : Setup R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.SubobjectSeq}

private theorem sum_log_mul_le {m : ℕ} (hm : 2 ≤ m) (d : Nat.Primes → ℝ) : ∑ ℓ ∈ supp m, Real.log ℓ * d ℓ ≤
    Real.log m * √((∑ ℓ ∈ supp m, Real.log ℓ / m.factorization ℓ * d ℓ ^ 2) / Real.log m) := by
  have pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have cs : (∑ ℓ : supp m, FinitePlaces.logWeight₂ m ℓ.1 * d ℓ.1) ^ 2 ≤ (∑ ℓ : supp m, FinitePlaces.logWeight₂ m ℓ.1 * m.factorization ℓ.1) *
      ∑ ℓ : supp m, FinitePlaces.logWeight₂ m ℓ.1 / m.factorization ℓ.1 * d ℓ.1 ^ 2 := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun ℓ _ => (mul_pos (FinitePlaces.primeWeight_pos ℓ) (FinitePlaces.val_pos ℓ)).le)
      (fun ℓ _ => mul_nonneg (div_pos (FinitePlaces.primeWeight_pos ℓ) (FinitePlaces.val_pos ℓ)).le (sq_nonneg _)) fun ℓ _ => le_of_eq ?_
    field_simp [(FinitePlaces.val_pos ℓ).ne']
  rw [FinitePlaces.sum_weight_mul_factorization_eq_one hm, one_mul, Finset.sum_coe_sort (supp m) fun ℓ => FinitePlaces.logWeight₂ m ℓ * d ℓ,
    Finset.sum_coe_sort (supp m) fun ℓ => FinitePlaces.logWeight₂ m ℓ / m.factorization ℓ * d ℓ ^ 2] at cs
  rw [← div_le_iff₀' pos, Finset.sum_div, Finset.sum_div]
  refine Real.le_sqrt_of_sq_le ?_
  convert cs using 2
  · exact Finset.sum_congr rfl fun ℓ _ => by rw [FinitePlaces.logWeight₂, div_mul_eq_mul_div]
  · rw [FinitePlaces.logWeight₂]
    ring

private theorem lenAt_step_le (m : ℕ) {w w' : S.A.M.F} (hw : (Set.range w.step).Finite)
    (hw' : (Set.range w'.step).Finite) (a : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    S.lenAt m φ (w.ctr.step a) (w'.ctr.step (a - φ)) ≤ ∑ ℓ ∈ supp m, Real.log ℓ *
      dist ((S.A.pl ℓ).nu ((m.factorization ℓ : ℝ≥0) • w)) ((S.A.pl ℓ).nu ((m.factorization ℓ : ℝ≥0) • w')) := by
  refine Finset.sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _)
  have hq : (m.factorization ℓ : ℝ≥0) ≠ 0 := by exact_mod_cast (FinitePlaces.val_pos ⟨ℓ, hℓ⟩).ne'
  rw [Place.nu, Place.nu, Fil.centering_smul, Fil.centering_smul, S.A.bar_unit, S.A.bar_unit]
  exact (S.A.pl ℓ).rel_step_window_le (Fil.finite_addConst hw _) (Fil.finite_addConst hw' _) hq a hφ

private theorem Rep.len_step_le_zero {u : ℕ → ℕ} (hu : (LimitPlaceIndex.fin u).IsAdmissiblePlace R) {g : ℝ} (hg : 0 ≤ g)
    (e : S.data.ν (.fin u) x = S.data.ν (.fin u) x') (h : S.Rep y x.1) (h' : S.Rep y' x'.1) (b : ℝ) :
    S.len u g (fun i => (y i).ctr.step (b * S.lam i)) (fun i => (y' i).ctr.step (b * S.lam i - g * S.lam i)) ≤ 0 := by
  obtain ⟨bd, pt⟩ := (S.finLink hu).ν_pt x y h
  obtain ⟨bd', pt'⟩ := (S.finLink hu).ν_pt x' y' h'
  have small := (S.finLink hu).dist_pt _ _ bd bd'
  rw [← pt, ← pt', show (S.place (.fin u)).ν x = (S.place (.fin u)).ν x' from e, dist_self] at small
  have lim := hu.2.1.tendsto_log.1.mul small.sqrt
  rw [zero_pow two_ne_zero, Real.sqrt_zero, mul_zero] at lim
  refine le_of_tendsto_of_tendsto (tendsto_len hu hg _ _) lim ?_
  filter_upwards [hu.1, TameOperations.one_le_lam S, TameOperations.one_le_J R] with i hm hl hJ
  have hl' : (0 : ℝ) < S.lam i := one_pos.trans_le hl
  have le := (lenAt_step_le (u i) (h.1.fin i).1 (h'.1.fin i).1 (b * S.lam i) (mul_nonneg hg hl'.le)).trans
    (sum_log_mul_le hm _)
  refine (div_le_div_of_nonneg_right le (by positivity)).trans_eq ?_
  rw [weightedDistSq, ← div_div _ _ ((S.lam i : ℝ) ^ 2), Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hl'.le, div_mul_div_comm,
    mul_comm (R.J i)]
  rfl

private theorem Rep.tendsto_level (h : S.Rep y x.1) (b : ℝ) :
    Tendsto (fun i => (b * S.lam i - -(y i).mean) / S.lam i) (R.U : Filter ℕ) (𝓝 b) := by
  have lim := h.1.mean.tendsto_div_nhds_zero.const_add b
  rw [add_zero] at lim
  refine lim.congr' ((TameOperations.one_le_lam S).mono fun i hl => ?_)
  have hl' : (S.lam i : ℝ) ≠ 0 := (one_pos.trans_le hl).ne'
  field_simp
  ring

theorem len_le_zero_of_ν {u : ℕ → ℕ} (hu : (LimitPlaceIndex.fin u).IsAdmissiblePlace R) {g β : ℝ} (hg : 0 ≤ g)
    (e : S.data.ν (.fin u) x = S.data.ν (.fin u) x') (h : S.cls T ≤ (S.emb x).step β)
    (h' : (S.emb x').step (β - g) ≤ S.cls T') : S.len u g T T' ≤ 0 := by
  have bound : ∀ b < β - g, S.len u g T T' ≤
      (LimitPlaceIndex.fin u).depth R * g * (val ((S.emb x').step b) - val ((S.emb x').step (β - g))) := fun b hb => by
    have rep := S.rep_rep x
    have rep' := S.rep_rep x'
    have mid := rep.len_step_le_zero hu hg e rep' (b + g)
    simp only [← sub_mul, add_sub_cancel_right] at mid
    set U : S.SubobjectSeq := fun i => (S.rep x i).ctr.step ((b + g) * S.lam i)
    set U' : S.SubobjectSeq := fun i => (S.rep x' i).ctr.step (b * S.lam i)
    have low : S.cls T ≤ S.cls U := h.trans (rep.step_le_cls (rep.tendsto_level (b + g)) (by linarith))
    have high : S.cls U' ≤ (S.emb x').step b := rep'.cls_step_le (rep'.tendsto_level b) le_rfl
    have first := len_le hu hg T U
    rw [rel_of_le low, mul_zero] at first
    have tail : rel (S.cls U') (S.cls T') ≤ val ((S.emb x').step b) - val ((S.emb x').step (β - g)) := by
      refine ((rel_mono_left high _).trans (rel_anti_right _ h')).trans_eq ?_
      rw [rel, inf_eq_right.2 ((S.emb x').anti hb.le)]
    have last := (len_le hu hg U' T').trans
      (mul_le_mul_of_nonneg_left tail (mul_nonneg hu.2.1.tendsto_log.2 hg))
    linarith [len_tri hu hg T U T', len_tri hu hg U U' T']
  have lim := ((Fil.tendsto_val_step_left (S.emb x') (β - g)).sub_const (val ((S.emb x').step (β - g)))).const_mul
    ((LimitPlaceIndex.fin u).depth R * g)
  rw [sub_self, mul_zero] at lim
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall bound)

end Setup
end AbcFoundations.Heights
