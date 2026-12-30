import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.IntegerPointStatement
import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.HeightAsSum
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.FibreFinite
import AbcConjecture.Foundations.Places.FiberBounds.PointEvaluation.Primes
import AbcConjecture.Foundations.Places.MergeDefects

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

namespace CurveGainOf
variable {A : Host} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}

theorem nodeValue_eq (C : A.Curve k R H N z) (u : ℕ) (v : Fin k) :
    CurveB.nodeValue C.E v ((u : ℤ), 1) = u - N v := by
  simp [CurveB.nodeValue, C.gz v, FiberClasses.node, sub_eq_add_neg]

theorem nrm_le {y : A.M.F} {R : ℕ} (hy : HarderNarasimhan.IsIntegerLabel y R) : nrm y ≤ R :=
  (mesh_iff_intLab.2 hy).within.nrm_le R.cast_nonneg A.mass.le

theorem norm_center_le_of_isIntegerLabel {y : A.M.F} {R : ℕ} (hy : HarderNarasimhan.IsIntegerLabel y R) : nrm y.ctr ≤ R :=
  (Fil.norm_centered_le (L := A.M.Sub Unit) A.mass y).trans (nrm_le hy)

theorem abs_mean_le {y : A.M.F} {R : ℕ} (hy : HarderNarasimhan.IsIntegerLabel y R) : |y.mean| ≤ R :=
  (Fil.abs_mean_le_nrm (L := A.M.Sub Unit) A.mass y).trans (nrm_le hy)

theorem gainAt_le (ℓ : Nat.Primes) (m : ℕ) (y x : A.M.F) :
    Real.log ℓ * (A.pl ℓ).b y ((A.pl ℓ).nu ((m : ℝ≥0) • x)) ≤ m * Real.log ℓ * (nrm x.ctr * nrm y.ctr) := by
  have h := (A.pl ℓ).abs_b_le y ((A.pl ℓ).nu ((m : ℝ≥0) • x))
  rw [Place.dist_nu_o, Fil.centering_smul, nrm_smul, NNReal.coe_natCast] at h
  calc Real.log ℓ * (A.pl ℓ).b y ((A.pl ℓ).nu ((m : ℝ≥0) • x))
      ≤ Real.log ℓ * (nrm y.ctr * (m * nrm x.ctr)) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (Real.log_natCast_nonneg _)
    _ = m * Real.log ℓ * (nrm x.ctr * nrm y.ctr) := by ring

theorem middle_le {E : A.B.IntegerNodeData₂ k} {q : A.F × A.F} (hp : E.Off q) (hR : ∀ v, E.R v = R) (t : ℝ)
    {ln δ : Fin k → ℝ} (hδ : ∀ v, 0 ≤ δ v) (h : ∀ v, t - δ v ≤ ln v) :
    t * nrm (E.fib q).ctr ^ 2 - 4 * k * R ^ 2 * ∑ v, δ v ≤ t * (nrm (E.fib q) ^ 2 - E.RR ^ 2) +
      (E.RR + (E.fib q).mean) * ∑ v, (E.R v - (E.z v).mean) * ln v := by
  have RR : (E.RR : ℝ) = k * R := by simp [HarderNarasimhan.Data.RR, hR]
  have hlab : HarderNarasimhan.IsIntegerLabel (E.fib q) E.RR := E.hnCurve_fiber_of_off hp ▸ E.intLab_fib hp.1
  have hmean : (E.fib q).mean = ∑ v, (E.z v).mean := E.hnCurve_fiber_of_off hp ▸ E.mean_fib hp.1
  have inner : t * (E.RR - (E.fib q).mean) - 2 * R * ∑ v, δ v ≤ ∑ v, (E.R v - (E.z v).mean) * ln v := by
    rw [hmean, HarderNarasimhan.Data.RR, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    obtain ⟨low, high⟩ := abs_le.1 (abs_mean_le (E.int v))
    have := mul_le_mul_of_nonneg_left (h v) (sub_nonneg.2 high)
    have := mul_le_mul_of_nonneg_right low (hδ v)
    rw [← hR v]
    linarith
  obtain ⟨low, high⟩ := abs_le.1 (abs_mean_le hlab)
  have outer := mul_le_mul_of_nonneg_left inner (neg_le_iff_add_nonneg'.1 low)
  have range := mul_le_mul_of_nonneg_right high
    (mul_nonneg R.cast_nonneg (Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => hδ v))
  rw [Fil.norm_centered_sq (show mass (A.M.Sub Unit) = 1 from A.mass)]
  rw [RR] at outer range ⊢
  linarith

theorem exists_share (hN : Function.Injective N) (hH : ∀ v, |N v| ≤ H) {u : ℤ} (hu : ∀ v, u - N v ≠ 0) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      Real.log |((u - N v : ℤ) : ℝ)| - k * Real.log (2 * H) ≤
        ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (u - N v) * Real.log ℓ := by
  classical
  have det : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ Real.log (2 * H) ∧
      ∀ m, m ∣ u - N v → m ∣ u - N w → m ∣ D := fun v w hvw => by
    have ne : N w - N v ≠ 0 := sub_ne_zero.2 fun e => hvw (hN e.symm)
    have le : |N w - N v| ≤ 2 * H := by
      have := abs_le.1 (hH v)
      have := abs_le.1 (hH w)
      exact abs_le.2 ⟨by omega, by omega⟩
    refine ⟨N w - N v, ne, Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 ne)) ?_, fun m h h' => ?_⟩
    · rw [← Int.cast_abs]
      exact_mod_cast le
    · have := dvd_sub h h'
      rwa [show u - N v - (u - N w) = N w - N v by ring] at this
  obtain ⟨𝔓, 𝔔, hd, h⟩ :=
    PointEval.exists_share hu (Real.log_natCast_nonneg (2 * H) |>.trans_eq (by push_cast; rfl)) det
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨disj, mem, lost⟩ := h v
  have all : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u - N v → ℓ ∈ 𝔓 v ∪ 𝔔 v := fun ℓ hℓ =>
    Finset.mem_union.2 ((mem ℓ).1 hℓ)
  rw [← PointEval.sum_log_eq all, Finset.sum_union disj]
  linarith

theorem log_sub_le {u : ℕ} {n : ℤ} (hu : 0 < u) (hH : 1 ≤ H) (hn : n < 0) (hnH : |n| ≤ H) :
    Real.log |((u - n : ℤ) : ℝ)| ≤ Real.log u + Real.log (2 * H) := by
  have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hn' : (-n : ℝ) ≤ H := by have := (abs_le.1 hnH).1; exact_mod_cast (by omega : -n ≤ (H : ℤ))
  have pos : (0 : ℝ) < ((u - n : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < u - n)
  rw [abs_of_pos pos, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log pos ?_
  push_cast
  nlinarith

theorem log_le_log_sub {u : ℕ} {n : ℤ} (hu : 0 < u) (hn : n < 0) : Real.log u ≤ Real.log |((u - n : ℤ) : ℝ)| := by
  have pos : (0 : ℝ) < u := by exact_mod_cast hu
  refine Real.log_le_log pos ?_
  rw [← Int.cast_abs, abs_of_pos (by omega : (0 : ℤ) < u - n)]
  exact_mod_cast (by omega : (u : ℤ) ≤ u - n)

theorem ht_eq {u : ℕ} (hu : 0 < u) : ht ((u : ℤ), 1) = Real.log u := by
  simp [ht, Nat.max_eq_left hu]

end CurveGainOf

open CurveGainOf in
theorem curveGain_of (hPt : CurveB.PointEvalBound) (hSec : CurveB.SectionDegree) : CurveGain := by
  intro A k R H N z C u hu hneg
  set E := C.E
  set p : ℤ × ℤ := ((u : ℤ), 1)
  have hs : ∀ v, (u : A.O) ≠ N v := fun v h => by
    have h' := congrArg (fun x : A.O => (x : A.F)) h
    simp only [map_natCast, map_intCast] at h'
    have : (u : ℤ) = N v := by exact_mod_cast h'
    have := hneg v
    omega
  have hpt : ((p.1 : A.F), (p.2 : A.F)) = (((u : A.O) : A.F), 1) := by simp [p]
  have hp : E.Off ((p.1 : A.F), (p.2 : A.F)) := hpt ▸ CurveA.FiberObject.off C hs
  have exists_place_above₆ : C.fib u = E.fib ((p.1 : A.F), (p.2 : A.F)) := by rw [hpt]; rfl
  have hRR : (E.RR : ℝ) = k * R := by simp [E, HarderNarasimhan.Data.RR, C.range]
  have hlab : HarderNarasimhan.IsIntegerLabel (E.fib ((p.1 : A.F), (p.2 : A.F))) E.RR := E.hnCurve_fiber_of_off hp ▸ E.intLab_fib hp.1
  have hz : 0 ≤ ∑ v, A.D (z v) := Finset.sum_nonneg fun v _ => A.D_nonneg (C.lab v ▸ C.E.fin v)
  have hL : 0 ≤ Real.log (2 * (H : ℝ)) := by exact_mod_cast Real.log_natCast_nonneg (2 * H)
  have hM : 0 ≤ Real.log (2 * (k : ℝ) * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
  have herr : 0 ≤ twistedFiberError 2000 k R H := by unfold twistedFiberError; positivity
  have herrk : twistedFiberError 2000 k R H ≤ (k + 1) * twistedFiberError 2000 k R H := by
    nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) herr]
  have hny := norm_center_le_of_isIntegerLabel hlab
  have hny0 := nrm_nonneg (E.fib ((p.1 : A.F), (p.2 : A.F))).ctr
  rw [exists_place_above₆]
  rcases Nat.eq_zero_or_pos E.RR with h0 | hR1
  · have hD := CurveB.heightAsSum A _ E.RR (exists_place_above₆ ▸ CurveA.FiberObject.fin C hs) hlab
    rw [h0] at hD hny
    simp only [CharP.cast_eq_zero, neg_zero, Finset.Ioc_self, Finset.sum_empty] at hD hny
    have : nrm (E.fib ((p.1 : A.F), (p.2 : A.F))).ctr = 0 := le_antisymm hny hny0
    rw [hD, this]
    nlinarith
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · have : E.RR = 0 := by simp [E, HarderNarasimhan.Data.RR, h]
      omega
    · exact h
  have hH : 1 ≤ H := by
    have := C.le ⟨0, hk⟩
    have := hneg ⟨0, hk⟩
    have : (1 : ℤ) ≤ H := by rw [abs_of_neg (by assumption)] at *; omega
    exact_mod_cast this
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR' : (1 : ℝ) ≤ k * R := by rw [← hRR]; exact_mod_cast hR1
  have hnz : ∀ v, nrm (E.z v).ctr ≤ R := fun v => (norm_center_le_of_isIntegerLabel (E.int v)).trans_eq (by rw [C.range])
  obtain ⟨𝔓, hd, share⟩ := exists_share (u := (u : ℤ)) C.inj C.le fun v => by have := hneg v; omega
  have nv : ∀ v, CurveB.nodeValue E v p = u - N v := nodeValue_eq C u
  have main := hPt A E p 𝔓 isCoprime_one_right hp hd
  have sec := hSec A E (2 * E.RR) (by omega) hR1
  simp only [nv] at main
  rw [ht_eq hu] at main
  set y := E.fib ((p.1 : A.F), (p.2 : A.F)) with hy
  set t := Real.log u
  set L := Real.log (2 * (H : ℝ))
  have mid := middle_le hp C.range t (ln := fun v => ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (u - N v) * Real.log ℓ)
    (δ := fun _ => k * L) (fun _ => by positivity) fun v => by
      have := share v
      have := log_le_log_sub hu (hneg v)
      linarith
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at mid
  have gains : ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.pl ℓ).b y ((A.pl ℓ).nu ((padicValInt ℓ (u - N v) : ℝ≥0) • E.z v)) ≤
      t * (nrm y.ctr * ∑ v, nrm (E.z v).ctr) + L * (nrm y.ctr * ∑ v, nrm (E.z v).ctr) := by
    have one : ∀ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.pl ℓ).b y ((A.pl ℓ).nu ((padicValInt ℓ (u - N v) : ℝ≥0) • E.z v)) ≤
        (t + L) * (nrm (E.z v).ctr * nrm y.ctr) := fun v => by
      refine (Finset.sum_le_sum fun ℓ _ => gainAt_le ℓ _ y (E.z v)).trans ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (nrm_nonneg _) hny0)
      exact (PointEval.sum_log_le _ _).trans (log_sub_le hu hH (hneg v) (C.le v))
    refine (Finset.sum_le_sum fun v _ => one v).trans_eq ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hS : ∑ v, nrm (E.z v).ctr ≤ k * R := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun v => nrm (E.z v).ctr) R fun v _ => hnz v
    simpa using this
  have hS0 : 0 ≤ ∑ v, nrm (E.z v).ctr := Finset.sum_nonneg fun v _ => nrm_nonneg _
  have prod : L * (nrm y.ctr * ∑ v, nrm (E.z v).ctr) ≤ L * ((k * R) * (k * R)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (hny.trans_eq hRR) hS hS0 (by positivity)) hL
  have logHR : Real.log (2 * E.H * E.RR) ≤ L + Real.log (2 * (k : ℝ) * R) := by
    rw [C.H_eq, hRR, show (2 : ℝ) * H * (k * R) = (2 * H) * (k * R) by ring,
      Real.log_mul (by positivity) (by positivity)]
    have : Real.log ((k : ℝ) * R) ≤ Real.log (2 * (k : ℝ) * R) := Real.log_le_log (by positivity) (by linarith)
    linarith
  have logR : Real.log (2 * (E.RR : ℝ)) = Real.log (2 * (k : ℝ) * R) := by rw [hRR, mul_assoc]
  rw [logR, hRR] at main
  rw [hRR] at mid sec logHR
  simp only [← hy] at mid
  have lab : ∀ v, A.D (E.z v) = A.D (z v) := fun v => by rw [C.lab]
  have labn : ∀ v, nrm (E.z v).ctr = nrm (z v).ctr := fun v => by rw [C.lab]
  simp only [Finset.sum_neg_distrib, lab] at sec
  simp only [labn] at gains prod hS0 ⊢
  have cube : (k : ℝ) ^ 2 * R ^ 2 * L ≤ k ^ 3 * R ^ 2 * L := by
    have : (k : ℝ) ^ 2 ≤ k ^ 3 := by nlinarith
    have := mul_le_mul_of_nonneg_right this (mul_nonneg (sq_nonneg (R : ℝ)) hL)
    linarith
  have sqM : 0 ≤ ((k : ℝ) * R) ^ 2 * Real.log (2 * (k : ℝ) * R) := by positivity
  have sqL := mul_le_mul_of_nonneg_right logHR (sq_nonneg ((k : ℝ) * R))
  have errE : twistedFiberError 2000 k R H =
      2000 * (k ^ 3 * R ^ 2 * L) + 2000 * (((k : ℝ) * R) ^ 2 * Real.log (2 * (k : ℝ) * R)) := by
    unfold twistedFiberError; ring
  have cube0 : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * L := by positivity
  linarith
end AbcNumberFields.DegreeFree.Laws
