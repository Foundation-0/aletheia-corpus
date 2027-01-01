import Ising.PaperII.Results.Definitions.Identification
import Ising.PaperII.Numerics.Estimates.Data
import Ising.PaperII.Numerics.Estimates.IntervalArithmetic

set_option autoImplicit false

/-!
# Paper II challenge: C61 and C62 (appendix D: the hyperscaling Padé estimates)

The statements are copied verbatim from Part II of `IsingGaloisPressure/Challenge.lean`; a
script compares them (`IsingGaloisPressure/compare.py`). The proofs are kernel computations on
the data (no `native_decide`).
-/

open Polynomial Filter Topology Metric MeasureTheory
open scoped PowerSeries TensorProduct

noncomputable section

namespace IsingGalois

/-! ### Padé pairs from a certificate

Two `[L/M]` Padé pairs have the same value at `1` (Frobenius), so one exact certificate, checked
by the kernel, proves both clauses of `PadeAtOne`. -/

section PadeHelpers

/-- The polynomial with coefficient list `l`. -/
def chNP_aux_poly (l : List ℚ) : ℚ[X] :=
  ∑ i ∈ Finset.range l.length, Polynomial.C (l.getD i 0) * Polynomial.X ^ i

/-- The coefficients of `chNP_aux_poly l` are the entries of `l`. -/
lemma chNP_aux_coeff_poly (l : List ℚ) (k : ℕ) : (chNP_aux_poly l).coeff k = l.getD k 0 := by
  rw [chNP_aux_poly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    rw [List.getD_eq_default _ _ h]

/-- The degree of `chNP_aux_poly l`. -/
lemma chNP_aux_natDegree_poly {l : List ℚ} {L : ℕ} (h : l.length ≤ L + 1) :
    (chNP_aux_poly l).natDegree ≤ L := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [chNP_aux_coeff_poly, List.getD_eq_default _ _ (by omega)]

/-- The value at `1` of `chNP_aux_poly l` is the sum of `l`. -/
lemma chNP_aux_eval_poly (l : List ℚ) : (chNP_aux_poly l).eval 1 = l.sum := by
  rw [chNP_aux_poly, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    one_pow, mul_one]
  rw [← chND_aux_sum_map_range (fun (i : ℕ) ↦ l.getD i 0), chND_aux_map_getD_range l _ rfl]

/-- If the coefficients of `e` vanish up to `N`, so do those of `a * e`. -/
lemma chNP_aux_coeff_mul_eq_zero {a e : ℚ⟦X⟧} {N : ℕ}
    (he : ∀ i ≤ N, PowerSeries.coeff i e = 0) : ∀ i ≤ N, PowerSeries.coeff i (a * e) = 0 := by
  intro i hi
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_eq_zero fun p hp ↦ by
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    rw [he p.2 (by omega), mul_zero]

/-- Two `[L/M]` Padé pairs of the same series satisfy `P₁ Q₂ = P₂ Q₁`. -/
lemma chNP_aux_pade_cross {f : ℚ⟦X⟧} {L M : ℕ} {P₁ Q₁ P₂ Q₂ : ℚ[X]}
    (h₁ : IsPadePair f L M P₁ Q₁) (h₂ : IsPadePair f L M P₂ Q₂) : P₁ * Q₂ = P₂ * Q₁ := by
  have key : ((P₁ * Q₂ - P₂ * Q₁ : ℚ[X]) : ℚ⟦X⟧) =
      (Q₁ : ℚ⟦X⟧) * ((Q₂ : ℚ⟦X⟧) * f - P₂) - (Q₂ : ℚ⟦X⟧) * ((Q₁ : ℚ⟦X⟧) * f - P₁) := by
    push_cast; ring
  have hlow : ∀ i ≤ L + M, (P₁ * Q₂ - P₂ * Q₁).coeff i = 0 := by
    intro i hi
    rw [← Polynomial.coeff_coe, key, map_sub, chNP_aux_coeff_mul_eq_zero h₂.2.2.2 i hi,
      chNP_aux_coeff_mul_eq_zero h₁.2.2.2 i hi, sub_zero]
  have hdeg : (P₁ * Q₂ - P₂ * Q₁).natDegree ≤ L + M := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (add_le_add h₁.1 h₂.2.1)
    · exact natDegree_mul_le.trans (add_le_add h₂.1 h₁.2.1)
  refine sub_eq_zero.1 ?_
  ext i
  rw [coeff_zero]
  by_cases hi : i ≤ L + M
  · exact hlow i hi
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- All Padé pairs with `Q(1) ≠ 0` have the same value at `1`. -/
lemma chNP_aux_pade_value_unique {f : ℚ⟦X⟧} {L M : ℕ} {P₁ Q₁ P₂ Q₂ : ℚ[X]}
    (h₁ : IsPadePair f L M P₁ Q₁) (h₂ : IsPadePair f L M P₂ Q₂) (hq₁ : Q₁.eval 1 ≠ 0)
    (hq₂ : Q₂.eval 1 ≠ 0) : P₁.eval 1 / Q₁.eval 1 = P₂.eval 1 / Q₂.eval 1 := by
  have := congrArg (Polynomial.eval 1) (chNP_aux_pade_cross h₁ h₂)
  simp only [eval_mul] at this
  rw [div_eq_div_iff hq₁ hq₂]
  exact this

/-- `[w^k] (q m)` for coefficient lists. -/
def chNP_aux_conv (q m : List ℚ) (k : ℕ) : ℚ :=
  ((List.range (k + 1)).map fun (j : ℕ) ↦ q.getD j 0 * m.getD (k - j) 0).sum

/-- The check of the Padé conditions `[w^k](Q m - P) = 0`, `k ≤ L + M`. -/
def chNP_aux_padeOK (m p q : List ℚ) (L M : ℕ) : Bool :=
  (List.range (L + M + 1)).all fun (k : ℕ) ↦ chNP_aux_conv q m k - p.getD k 0 = 0

/-- A checked certificate is a Padé pair. -/
lemma chNP_aux_isPadePair {f : ℚ⟦X⟧} {L M : ℕ} {m p q : List ℚ}
    (hm : ∀ i ≤ L + M, m.getD i 0 = PowerSeries.coeff i f)
    (hok : chNP_aux_padeOK m p q L M = true) (hp : p.length ≤ L + 1) (hq : q.length ≤ M + 1)
    (hq0 : q.getD 0 0 = 1) :
    IsPadePair f L M (chNP_aux_poly p) (chNP_aux_poly q) := by
  refine ⟨chNP_aux_natDegree_poly hp, chNP_aux_natDegree_poly hq,
    by rw [chNP_aux_coeff_poly, hq0], fun i hi ↦ ?_⟩
  have hk := List.all_eq_true.1 hok i (List.mem_range.2 (by omega))
  rw [decide_eq_true_eq] at hk
  rw [map_sub, sub_eq_zero, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun (j k : ℕ) ↦ PowerSeries.coeff j (chNP_aux_poly q : ℚ⟦X⟧) * PowerSeries.coeff k f),
    Polynomial.coeff_coe, chNP_aux_coeff_poly, ← sub_eq_zero.1 hk, chNP_aux_conv,
    chND_aux_sum_map_range]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.1 hj
  rw [Polynomial.coeff_coe, chNP_aux_coeff_poly, hm (i - j) (by omega)]

/-- A checked certificate with `Q(1) ≠ 0` decides `PadeAtOne`. -/
lemma chNP_aux_padeAtOne {f : ℚ⟦X⟧} {L M : ℕ} {m p q : List ℚ} {P : ℝ → Prop}
    (hm : ∀ i ≤ L + M, m.getD i 0 = PowerSeries.coeff i f)
    (hok : chNP_aux_padeOK m p q L M = true) (hp : p.length ≤ L + 1) (hq : q.length ≤ M + 1)
    (hq0 : q.getD 0 0 = 1) (hs : q.sum ≠ 0) (hP : P ((p.sum / q.sum : ℚ) : ℝ)) :
    PadeAtOne f L M P := by
  have h₀ := chNP_aux_isPadePair hm hok hp hq hq0
  have hs' : (chNP_aux_poly q).eval 1 ≠ 0 := by rwa [chNP_aux_eval_poly]
  refine ⟨⟨_, _, h₀, hs'⟩, fun P' Q' h h1 ↦ ?_⟩
  rw [chNP_aux_pade_value_unique h h₀ h1 hs', chNP_aux_eval_poly, chNP_aux_eval_poly]
  exact hP

/-- `PadeAtOne` is monotone in the property. -/
lemma chNP_aux_padeAtOne_mono {f : ℚ⟦X⟧} {L M : ℕ} {P P' : ℝ → Prop}
    (h : PadeAtOne f L M P) (hP : ∀ t, P t → P' t) : PadeAtOne f L M P' :=
  ⟨h.1, fun P Q hpq hq ↦ hP _ (h.2 P Q hpq hq)⟩

end PadeHelpers

/-! ### Truncated quotients of coefficient lists -/

section Quotients

/-- Truncated quotient `a / b` (`b₀ ≠ 0`), `n` terms, by the recurrence. -/
def chNP_aux_tdiv (n : ℕ) (a b : List ℚ) : List ℚ :=
  (List.range n).foldl (fun (q : List ℚ) (i : ℕ) ↦
    q ++ [(a.getD i 0 - ((List.range i).map fun (k : ℕ) ↦ b.getD (i - k) 0 * q.getD k 0).sum) /
      b.getD 0 1]) []

/-- One more term of `chNP_aux_tdiv`. -/
lemma chNP_aux_tdiv_succ (n : ℕ) (a b : List ℚ) :
    chNP_aux_tdiv (n + 1) a b = chNP_aux_tdiv n a b ++
      [(a.getD n 0 - ((List.range n).map fun (k : ℕ) ↦
        b.getD (n - k) 0 * (chNP_aux_tdiv n a b).getD k 0).sum) / b.getD 0 1] := by
  simp only [chNP_aux_tdiv, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- `chNP_aux_tdiv n a b` lists the coefficients of `A B⁻¹`. -/
lemma chNP_aux_approx_tdiv {n : ℕ} {a b : List ℚ} {A B : ℚ⟦X⟧}
    (ha : ∀ i < n, a.getD i 0 = PowerSeries.coeff i A)
    (hb : ∀ i < n, b.getD i 0 = PowerSeries.coeff i B) (hB : PowerSeries.coeff 0 B ≠ 0) :
    chND_aux_ApproxQ n (chNP_aux_tdiv n a b) (A * B⁻¹) := by
  have hC : A * B⁻¹ * B = A := by
    rw [mul_assoc, PowerSeries.inv_mul_cancel _
      (by rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply]), mul_one]
  suffices h : ∀ k ≤ n, chND_aux_ApproxQ k (chNP_aux_tdiv k a b) (A * B⁻¹) from h n le_rfl
  intro k
  induction k with
  | zero => intro _; exact ⟨rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk
    obtain ⟨hlen, hT⟩ := ih (by omega)
    rw [chNP_aux_tdiv_succ]
    refine ⟨by simp [hlen], fun i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [List.getD_append _ _ _ _ (by rw [hlen]; exact hi), hT i hi]
    · rw [List.getD_append_right _ _ _ _ (by rw [hlen]), hlen, Nat.sub_self,
        List.getD_cons_zero]
      have hb0 : b.getD 0 1 = PowerSeries.coeff 0 B := by
        rw [← hb 0 (by omega)]
        cases b with
        | nil => exact absurd (hb 0 (by omega)).symm (by simpa using hB)
        | cons x l => rfl
      have hcoef := congrArg (PowerSeries.coeff i) hC
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun j l ↦ PowerSeries.coeff j (A * B⁻¹) * PowerSeries.coeff l B),
        Finset.sum_range_succ, Nat.sub_self] at hcoef
      have hsum : ((List.range i).map fun (j : ℕ) ↦
          b.getD (i - j) 0 * (chNP_aux_tdiv i a b).getD j 0).sum =
          ∑ j ∈ Finset.range i, PowerSeries.coeff j (A * B⁻¹) * PowerSeries.coeff (i - j) B := by
        rw [chND_aux_sum_map_range]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' := Finset.mem_range.1 hj
        rw [hb (i - j) (by omega), hT j hj', mul_comm]
      rw [hb0, ha i (by omega), hsum, div_eq_iff hB]
      linear_combination -hcoef

end Quotients

/-! ### The series `(v_c - v) d log Y/dv` at `v = v_c x(w)` as a coefficient list -/

section Series

/-- The coefficients of `v⁰, …, v³²` of `Y = -χ₄/(2χ₂²)`. -/
def chNP_aux_YLit : List ℚ := [
  1, 12, 78, 492, 2694, 15084, 77814, 410700, 2065158, 10552172, 52204110, 261287148, 1278023742,
  6306680076, 30589884198, 149412546668, 720058854342, 3489829016748, 16732810508510,
  80605202500140, 384881054292006, 1845002808602572, 8779442479835814, 41917371780965964,
  198886429408108990, 946402529502269484, 4479313369380454734, 21254341483309693484,
  100381453382505681774, 475149280882517555052, 2239876856329195192454,
  10579897436506636668012, 49792114128398899531782]

/-- The coefficients of `v⁰, …, v³¹` of `Y'/Y`. -/
def chNP_aux_RLit : List ℚ := [
  12, 12, 396, -816, 16092, -70740, 688476, -3777120, 29829996, -182740788, 1323009612,
  -8531626032, 59405478300, -392161391316, 2682338152476, -17900375834304, 121436675110284,
  -814495878710964, 5504729988442476, -37007735180519856, 249678941832388380,
  -1680391899645766548, 11327904694037618172, -76277651271782557536, 514013127585531120492,
  -3461972034353891218356, 23325203302139632069836, -157116543001176917424816,
  1058495645527717912702332, -7130293556871800738729940, 48035077738313307263947356,
  -323583946493065927741363584]

set_option maxRecDepth 100000 in
/-- The list of `Y` is the quotient computed from the lists of `χ₂`, `χ₄`. -/
lemma chNP_aux_YLit_eq : chNP_aux_YLit =
    (chNP_aux_tdiv 33 chND_aux_chi4L (chND_aux_tmul 33 chND_aux_chi2L chND_aux_chi2L)).map
      fun (y : ℚ) ↦ -(1 / 2) * y := by
  rw [chND_aux_chi2L_eq, chND_aux_chi4L_eq]
  decide +kernel

set_option maxRecDepth 100000 in
/-- The list of `Y'/Y` is the quotient computed from the list of `Y`. -/
lemma chNP_aux_RLit_eq : chNP_aux_RLit = chNP_aux_tdiv 32
    ((List.range 32).map fun (i : ℕ) ↦ chNP_aux_YLit.getD (i + 1) 0 * ((i : ℚ) + 1))
    chNP_aux_YLit := by
  decide +kernel

/-- `getD` of a map by a function fixing `0`. -/
lemma chNP_aux_getD_map {f : ℚ → ℚ} (hf : f 0 = 0) (l : List ℚ) (i : ℕ) :
    (l.map f).getD i 0 = f (l.getD i 0) := by
  rw [← List.getD_map l 0 f, hf]

/-- `chNP_aux_YLit` lists the coefficients of `Y`. -/
lemma chNP_aux_approx_Y : chND_aux_ApproxQ 33 chNP_aux_YLit YV := by
  have h2 := chND_aux_approx_chi2
  have h4 := chND_aux_approx_chi4
  have hs : chND_aux_ApproxQ 33 (chND_aux_tmul 33 chND_aux_chi2L chND_aux_chi2L)
      (chi2V ^ 2) := by
    rw [sq]
    exact chND_aux_approx_tmul (d := 0) (by simp) h2.2 h2.2
  have h0 : PowerSeries.coeff 0 (chi2V ^ 2) ≠ 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← h2.2 0 (by norm_num),
      chND_aux_chi2L_eq]
    norm_num
  have hd := chNP_aux_approx_tdiv h4.2 hs.2 h0
  rw [chNP_aux_YLit_eq]
  refine ⟨by simp [hd.1], fun i hi ↦ ?_⟩
  rw [chNP_aux_getD_map (by ring), hd.2 i hi, YV, PowerSeries.coeff_smul, smul_eq_mul]

/-- `chNP_aux_RLit` lists the coefficients of `Y'/Y`. -/
lemma chNP_aux_approx_R :
    chND_aux_ApproxQ 32 chNP_aux_RLit (PowerSeries.derivative YV * YV⁻¹) := by
  have hY := chNP_aux_approx_Y
  have h0 : PowerSeries.coeff 0 YV ≠ 0 := by
    rw [← hY.2 0 (by norm_num)]
    norm_num [chNP_aux_YLit]
  rw [chNP_aux_RLit_eq]
  refine chNP_aux_approx_tdiv (fun i hi ↦ ?_) (fun i hi ↦ hY.2 i (by omega)) h0
  rw [chND_aux_getD_map_range hi, PowerSeries.coeff_derivative, hY.2 (i + 1) (by omega)]

/-- The coefficients of `v⁰, …, v³¹` of `(v_c - v) Y'/Y`. -/
def chNP_aux_gL (vc : ℚ) : List ℚ :=
  (List.range 32).map fun (i : ℕ) ↦
    vc * chNP_aux_RLit.getD i 0 - if i = 0 then 0 else chNP_aux_RLit.getD (i - 1) 0

/-- `chNP_aux_gL vc` lists the coefficients of `logDerivV vc`. -/
lemma chNP_aux_approx_g (vc : ℚ) : chND_aux_ApproxQ 32 (chNP_aux_gL vc) (logDerivV vc) := by
  have hR := chNP_aux_approx_R
  refine ⟨by simp [chNP_aux_gL], fun i hi ↦ ?_⟩
  rw [chNP_aux_gL, chND_aux_getD_map_range hi, logDerivV, mul_assoc, sub_mul, map_sub,
    PowerSeries.coeff_C_mul, hR.2 i hi]
  rcases i with _ | j
  · simp
  · rw [PowerSeries.coeff_succ_X_mul]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [hR.2 j (by omega)]

/-- A list product over `range n` is a `Finset` product. -/
lemma chNP_aux_prod_map_range (g : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map g).prod = ∏ j ∈ Finset.range n, g j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]
    simp

/-- The coefficients of `w⁰, …, w³¹` of `z(w) = 1 - (1 - w)^{1/θ}`. -/
def chNP_aux_zL (θ : ℚ) : List ℚ :=
  (List.range 32).map fun (i : ℕ) ↦
    if i = 0 then 0 else
      -(-1) ^ i * ((List.range i).map fun (m : ℕ) ↦ θ⁻¹ - (m : ℚ)).prod / (i.factorial : ℚ)

/-- `chNP_aux_zL θ` lists the coefficients of `zW θ`. -/
lemma chNP_aux_approx_z (θ : ℚ) : chND_aux_ApproxQ 32 (chNP_aux_zL θ) (zW θ) := by
  refine ⟨by simp [chNP_aux_zL], fun i hi ↦ ?_⟩
  rw [chNP_aux_zL, chND_aux_getD_map_range hi, zW, PowerSeries.coeff_mk,
    descPochhammer_eval_eq_prod_range, chNP_aux_prod_map_range]

/-- The denominator `1 + a - a z` of `x(w)`. -/
def chNP_aux_denL (a : ℚ) (z : List ℚ) : List ℚ :=
  (List.range 32).map fun (i : ℕ) ↦ (if i = 0 then 1 + a else 0) - a * z.getD i 0

/-- The coefficients of `w⁰, …, w³¹` of `v_c x(w)`. -/
def chNP_aux_yL (vc θ a : ℚ) : List ℚ :=
  let z := chNP_aux_zL θ
  (chNP_aux_tdiv 32 z (chNP_aux_denL a z)).map fun (t : ℚ) ↦ vc * t

/-- `chNP_aux_yL vc θ a` lists the coefficients of `v_c x(w)`. -/
lemma chNP_aux_approx_y (vc θ a : ℚ) (ha : 1 + a ≠ 0) :
    chND_aux_ApproxQ 32 (chNP_aux_yL vc θ a) (PowerSeries.C vc * xW θ a) := by
  have hz := chNP_aux_approx_z θ
  have hz0 : PowerSeries.coeff 0 (zW θ) = 0 := by rw [zW, PowerSeries.coeff_mk]; simp
  have hD : ∀ i < 32, (chNP_aux_denL a (chNP_aux_zL θ)).getD i 0 =
      PowerSeries.coeff i (1 + PowerSeries.C a - PowerSeries.C a * zW θ) := by
    intro i hi
    rw [chNP_aux_denL, chND_aux_getD_map_range hi, map_sub, map_add, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_one, PowerSeries.coeff_C, hz.2 i hi]
    split_ifs <;> ring
  have hD0 : PowerSeries.coeff 0 (1 + PowerSeries.C a - PowerSeries.C a * zW θ) ≠ 0 := by
    rw [← hD 0 (by norm_num), chNP_aux_denL, chND_aux_getD_map_range (by norm_num),
      hz.2 0 (by norm_num), hz0]
    simpa using ha
  have hx := chNP_aux_approx_tdiv hz.2 hD hD0
  refine ⟨by simp [chNP_aux_yL, hx.1], fun i hi ↦ ?_⟩
  rw [chNP_aux_yL, chNP_aux_getD_map (by ring), hx.2 i hi, PowerSeries.coeff_C_mul, xW]

/-- `v_c x(w)` has constant coefficient `0`. -/
lemma chNP_aux_constantCoeff_y (vc θ a : ℚ) :
    PowerSeries.constantCoeff (PowerSeries.C vc * xW θ a) = 0 := by
  rw [xW, map_mul, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply (zW θ), zW,
    PowerSeries.coeff_mk]
  simp

/-- The coefficients of a substitution `f(y)`, `y(0) = 0`, below `N`, as a finite sum. -/
lemma chNP_aux_coeff_subst {f y : ℚ⟦X⟧} (hy : PowerSeries.constantCoeff y = 0) {N i : ℕ}
    (hi : i < N) : PowerSeries.coeff i (f.subst y) =
      ∑ d ∈ Finset.range N, PowerSeries.coeff d f * PowerSeries.coeff i (y ^ d) := by
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hy),
    finsum_eq_sum_of_support_subset (s := Finset.range N)]
  · simp only [smul_eq_mul]
  · intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra h
    apply hd
    obtain ⟨z, rfl⟩ := PowerSeries.X_dvd_iff.2 hy
    rw [mul_pow, PowerSeries.coeff_X_pow_mul']
    simp [show ¬d ≤ i by omega]

/-- Horner's rule for power series. -/
lemma chNP_aux_foldr_horner (c : ℕ → ℚ) (y : ℚ⟦X⟧) (n : ℕ) (S : ℚ⟦X⟧) :
    (List.range n).foldr (fun (j : ℕ) (T : ℚ⟦X⟧) ↦ PowerSeries.C (c j) + y * T) S =
      ∑ d ∈ Finset.range n, PowerSeries.C (c d) * y ^ d + y ^ n * S := by
  induction n generalizing S with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil, ih,
      Finset.sum_range_succ]
    ring

/-- Addition of a constant to a coefficient list. -/
def chNP_aux_addHead (c : ℚ) : List ℚ → List ℚ
  | [] => []
  | h :: t => (h + c) :: t

/-- `chNP_aux_addHead c` adds the constant `c`. -/
lemma chNP_aux_approx_addHead {n : ℕ} {l : List ℚ} {S : ℚ⟦X⟧} (c : ℚ)
    (h : chND_aux_ApproxQ n l S) :
    chND_aux_ApproxQ n (chNP_aux_addHead c l) (PowerSeries.C c + S) := by
  obtain ⟨hl, hS⟩ := h
  rcases l with _ | ⟨s, l⟩
  · subst hl
    exact ⟨rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  · refine ⟨by simpa [chNP_aux_addHead] using hl, fun i hi ↦ ?_⟩
    rw [map_add, ← hS i hi, PowerSeries.coeff_C]
    rcases i with _ | i
    · simp [chNP_aux_addHead, add_comm]
    · simp [chNP_aux_addHead]

/-- The Horner evaluation on lists follows the Horner evaluation on series. -/
lemma chNP_aux_approx_foldr (l : List ℕ) {g yl : List ℚ} {c : ℕ → ℚ} {y : ℚ⟦X⟧}
    (hg : ∀ j ∈ l, g.getD j 0 = c j) (hy : ∀ i < 32, yl.getD i 0 = PowerSeries.coeff i y) :
    chND_aux_ApproxQ 32 (l.foldr (fun (j : ℕ) (m : List ℚ) ↦
        chNP_aux_addHead (g.getD j 0) (chND_aux_tmul 32 yl m)) (List.replicate 32 0))
      (l.foldr (fun (j : ℕ) (T : ℚ⟦X⟧) ↦ PowerSeries.C (c j) + y * T) 0) := by
  induction l with
  | nil =>
    refine ⟨by simp, fun i hi ↦ ?_⟩
    rw [List.foldr_nil, List.foldr_nil, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp [hi]
  | cons j l ih =>
    have ih' := ih fun k hk ↦ hg k (List.mem_cons_of_mem _ hk)
    have ht := chND_aux_approx_tmul (n := 32) (d := 0) (by simp) hy ih'.2
    rw [List.foldr_cons, List.foldr_cons, hg j List.mem_cons_self]
    exact chNP_aux_approx_addHead _ ht

/-- The coefficients of `w⁰, …, w³¹` of `roskiesSeries vc θ a`, by Horner's rule. -/
def chNP_aux_mapped (vc θ a : ℚ) : List ℚ :=
  let g := chNP_aux_gL vc
  let y := chNP_aux_yL vc θ a
  (List.range 32).foldr (fun (j : ℕ) (m : List ℚ) ↦
    chNP_aux_addHead (g.getD j 0) (chND_aux_tmul 32 y m)) (List.replicate 32 0)

/-- `chNP_aux_mapped vc θ a` lists the coefficients of `roskiesSeries vc θ a`. -/
lemma chNP_aux_approx_mapped {vc θ a : ℚ} (ha : 1 + a ≠ 0) :
    chND_aux_ApproxQ 32 (chNP_aux_mapped vc θ a) (roskiesSeries vc θ a) := by
  have hy := chNP_aux_approx_y vc θ a ha
  have hg := chNP_aux_approx_g vc
  have h := chNP_aux_approx_foldr (List.range 32)
    (c := fun (j : ℕ) ↦ PowerSeries.coeff j (logDerivV vc))
    (fun j hj ↦ hg.2 j (List.mem_range.1 hj)) hy.2
  rw [chNP_aux_foldr_horner, mul_zero, add_zero] at h
  refine ⟨h.1, fun i hi ↦ ?_⟩
  refine Eq.trans (h.2 i hi) ?_
  rw [roskiesSeries,
    chNP_aux_coeff_subst (chNP_aux_constantCoeff_y vc θ a) hi, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [PowerSeries.coeff_C_mul]

end Series

/-! ### The Padé certificate (unverified elimination, verified check) -/

section Certificate

/-- One step of Gaussian elimination on augmented rows (unverified; the result is checked). -/
def chNP_aux_gaussStep (rows : List (List ℚ)) (col : ℕ) : List (List ℚ) :=
  match (rows.drop col).findIdx? (fun (r : List ℚ) ↦ r.getD col 0 ≠ 0) with
  | none => rows
  | some p' =>
    let p := col + p'
    let piv := rows.getD p []
    let rows' := (rows.set p (rows.getD col [])).set col piv
    rows'.mapIdx fun (i : ℕ) (r : List ℚ) ↦ if i = col then r else
      let f := r.getD col 0 / piv.getD col 1
      r.zipWith (fun (u v : ℚ) ↦ u - f * v) piv

/-- Gaussian elimination (unverified). -/
def chNP_aux_gaussSolve (M : ℕ) (rows : List (List ℚ)) : List ℚ :=
  let red := (List.range M).foldl chNP_aux_gaussStep rows
  (List.range M).map fun (i : ℕ) ↦ (red.getD i []).getD M 0 / (red.getD i []).getD i 1

/-- The denominator `(1, q_1, …, q_M)` of the `[L/M]` Padé approximant of `m` (unverified). -/
def chNP_aux_padeQ (m : List ℚ) (L M : ℕ) : List ℚ :=
  1 :: chNP_aux_gaussSolve M ((List.range M).map fun (r : ℕ) ↦
    let k := L + 1 + r
    ((List.range M).map fun (c : ℕ) ↦ if c + 1 ≤ k then m.getD (k - (c + 1)) 0 else 0) ++
      [-(m.getD k 0)])

/-- The numerator of the Padé approximant for the denominator `q`. -/
def chNP_aux_padeP (m q : List ℚ) (L : ℕ) : List ℚ :=
  (List.range (L + 1)).map fun (k : ℕ) ↦ chNP_aux_conv q m k

/-- The full check: the certificate is an `[L/M]` Padé pair with `Q(1) ≠ 0` whose value has the
property `chk`. -/
def chNP_aux_padeCheck (vc θ a : ℚ) (L M : ℕ) (chk : ℚ → Bool) : Bool :=
  let m := chNP_aux_mapped vc θ a
  let q := chNP_aux_padeQ m L M
  let p := chNP_aux_padeP m q L
  chNP_aux_padeOK m p q L M && decide (p.length ≤ L + 1) && decide (q.length ≤ M + 1) &&
    decide (q.sum ≠ 0) && chk (p.sum / q.sum)

/-- Soundness of `chNP_aux_padeCheck`. -/
lemma chNP_aux_padeAtOne_of_check {vc θ a : ℚ} {L M : ℕ} {chk : ℚ → Bool} (ha : 1 + a ≠ 0)
    (hLM : L + M < 32) (h : chNP_aux_padeCheck vc θ a L M chk = true) :
    PadeAtOne (roskiesSeries vc θ a) L M (fun t ↦ ∃ r : ℚ, t = r ∧ chk r = true) := by
  have hm := chNP_aux_approx_mapped (vc := vc) (θ := θ) ha
  simp only [chNP_aux_padeCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hok, hp⟩, hq⟩, hs⟩, hc⟩ := h
  exact chNP_aux_padeAtOne (fun i hi ↦ hm.2 i (by omega)) hok hp hq
    (by simp [chNP_aux_padeQ]) hs ⟨_, rfl, hc⟩

/-- The rounding check on rationals. -/
def chNP_aux_rounds (r : ℚ) (m : ℤ) (e : ℕ) : Bool :=
  decide (((m : ℚ) - 1 / 2) / 10 ^ e ≤ r) && decide (r < ((m : ℚ) + 1 / 2) / 10 ^ e)

/-- Soundness of `chNP_aux_rounds`. -/
lemma chNP_aux_roundsTo_of {r : ℚ} {m : ℤ} {e : ℕ} (h : chNP_aux_rounds r m e = true) :
    RoundsTo (r : ℝ) m e := by
  simp only [chNP_aux_rounds, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := (Rat.cast_le (K := ℝ)).2 h.1
  have h2 := (Rat.cast_lt (K := ℝ)).2 h.2
  push_cast at h1 h2
  exact ⟨h1, h2⟩

/-- The rounding of `2 - t`. -/
lemma chNP_aux_roundsTo_two_sub {r : ℚ} {m : ℤ} {e : ℕ} (h : chNP_aux_rounds (2 - r) m e = true) :
    RoundsTo (2 - (r : ℝ)) m e := by
  have := chNP_aux_roundsTo_of h
  push_cast at this
  exact this

end Certificate

/-! ### The D.1 estimate at `(δ, w) = (1.00, 5)` -/

section CriticalCoupling

open NumI

/-- The coefficients `c_0, …, c_32` of `χ₂`. -/
def chNP_aux_cLit : List ℚ := [
    1, 6, 30, 150, 726, 3510, 16710, 79494, 375174, 1769686, 8306862, 38975286, 182265822,
    852063558, 3973784886, 18527532310, 86228667894, 401225368086, 1864308847838, 8660961643254,
    40190947325670, 186475398518726, 864404776466406, 4006394107568934, 18554916271112254,
    85923704942057238, 397637244058624494, 1839992653230056950, 8509528288325589438,
    39350934581190850230, 181885145332015353030, 840628109226856546326,
    3883554493872938687622]

/-- `c_r`. -/
def chNP_aux_c (r : ℕ) : ℚ := chNP_aux_cLit.getD r 0

/-- `chiCoeff r = c_r`, `r ≤ 32`. -/
lemma chNP_aux_chiCoeff_eq {r : ℕ} (hr : r < 33) : chiCoeff r = chNP_aux_c r := by
  have h := chND_aux_approx_chi2.2 r hr
  rw [chND_aux_chi2L_eq] at h
  rw [chiCoeff, ← h]
  rfl

/-- An enclosure of `ℓ_j`. -/
def chNP_aux_ellI (j : ℕ) : Option QI :=
  (QI.pt (chNP_aux_c (j - 2) ^ 2 / (chNP_aux_c j * chNP_aux_c (j - 4)))).log 8

/-- Soundness of `chNP_aux_ellI`. -/
lemma chNP_aux_ellI_sound {j : ℕ} (hj : j < 33) {I : QI} (h : chNP_aux_ellI j = some I) :
    I.Mem (ellMR j) := by
  have := QI.mem_log (QI.mem_pt _) h
  rw [ellMR, chNP_aux_chiCoeff_eq hj, chNP_aux_chiCoeff_eq (by omega),
    chNP_aux_chiCoeff_eq (by omega)]
  push_cast at this
  exact this

/-- An enclosure of `s_j`. -/
def chNP_aux_sI (j : ℕ) : Option QI :=
  (chNP_aux_ellI j).bind fun e1 ↦ e1.inv.bind fun u ↦
    (chNP_aux_ellI (j - 1)).bind fun e2 ↦ e2.inv.bind fun v ↦ some (u.add v).half

/-- Soundness of `chNP_aux_sI`. -/
lemma chNP_aux_sI_sound {j : ℕ} (hj : j < 33) {I : QI} (h : chNP_aux_sI j = some I) :
    I.Mem (sMR j) := by
  simp only [chNP_aux_sI, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨e1, he1, u, hu, e2, he2, v, hv, rfl⟩ := h
  exact QI.mem_half (QI.mem_add (QI.mem_inv (chNP_aux_ellI_sound hj he1) hu)
    (QI.mem_inv (chNP_aux_ellI_sound (by omega) he2) hv))

/-- An enclosure of `M_r`. -/
def chNP_aux_MI (r : ℕ) : Option QI :=
  (chNP_aux_sI r).bind fun s ↦ (chNP_aux_sI (r - 2)).bind fun s2 ↦
    ((s.add s2).div ((s.mul (s.sub s2)).add (s.mul (s.sub s2)))).bind fun e ↦
      (e.exp 14).bind fun ex ↦
        ((QI.pt (chNP_aux_c (r - 2) * chNP_aux_c (r - 3) /
          (chNP_aux_c r * chNP_aux_c (r - 1)))).root 4).bind fun rt ↦ some (rt.mul ex)

/-- Soundness of `chNP_aux_MI`. -/
lemma chNP_aux_MI_sound {r : ℕ} (hr : r < 33) {I : QI} (h : chNP_aux_MI r = some I) :
    I.Mem (modRatio r) := by
  simp only [chNP_aux_MI, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨s, hs, s2, hs2, e, he, ex, hex, rt, hrt, rfl⟩ := h
  have hs' := chNP_aux_sI_sound hr hs
  have hs2' := chNP_aux_sI_sound (by omega) hs2
  have hden : ((s.mul (s.sub s2)).add (s.mul (s.sub s2))).Mem
      (2 * sMR r * (sMR r - sMR (r - 2))) := by
    have := QI.mem_add (QI.mem_mul hs' (QI.mem_sub hs' hs2'))
      (QI.mem_mul hs' (QI.mem_sub hs' hs2'))
    convert this using 1
    ring
  have he' := QI.mem_div (QI.mem_add hs' hs2') hden he
  have hrt' := QI.mem_root (QI.mem_pt _) hrt
  push_cast at hrt'
  rw [modRatio, show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num, chNP_aux_chiCoeff_eq hr,
    chNP_aux_chiCoeff_eq (by omega), chNP_aux_chiCoeff_eq (by omega),
    chNP_aux_chiCoeff_eq (by omega)]
  exact QI.mem_mul hrt' (QI.mem_exp he' hex)

/-- The orders of the fit of parity `p` with `w = 5`. -/
def chNP_aux_orders (p : ℕ) : List ℕ := (List.range 5).map fun (i : ℕ) ↦ 32 - p - 2 * i

/-- `M_r` as an interval (`⟨0, 0⟩` on failure; `chNP_aux_okPts` excludes failure). -/
def chNP_aux_MIt (r : ℕ) : QI := (chNP_aux_MI r).getD ⟨0, 0⟩

/-- All enclosures of `M_r` succeed for the orders of parity `p`. -/
def chNP_aux_okPts (p : ℕ) : Bool := (chNP_aux_orders p).all fun r ↦ (chNP_aux_MI r).isSome

/-- An enclosure of `tanhKcEst 1.00 5`. -/
def chNP_aux_vcI : Option QI :=
  (lsI (chNP_aux_orders 0) (fun r ↦ QI.pt (1 / (r : ℚ) ^ 2)) chNP_aux_MIt).bind fun e ↦
    (lsI (chNP_aux_orders 1) (fun r ↦ QI.pt (1 / (r : ℚ) ^ 2)) chNP_aux_MIt).bind
      fun o ↦ some (e.add o).half

/-- Soundness of the least-squares fit of parity `p`. -/
lemma chNP_aux_fit_sound {p : ℕ} (hp : p ≤ 1) (hok : chNP_aux_okPts p = true) {I : QI}
    (h : lsI (chNP_aux_orders p) (fun r ↦ QI.pt (1 / (r : ℚ) ^ 2)) chNP_aux_MIt = some I) :
    I.Mem (parityIntercept 1.00 5 p) := by
  simp only [chNP_aux_okPts, List.all_eq_true, Option.isSome_iff_exists] at hok
  have hl : lastOrders 5 p = (chNP_aux_orders p).toFinset := by
    ext r
    simp [lastOrders, chNP_aux_orders]
  have hnd : (chNP_aux_orders p).Nodup :=
    List.nodup_range.map_on fun u hu v hv huv ↦ by
      simp only [List.mem_range] at hu hv
      omega
  have hmem : ∀ r ∈ chNP_aux_orders p, 0 < r ∧ r < 33 := by
    intro r hr
    simp only [chNP_aux_orders, List.mem_map, List.mem_range] at hr
    obtain ⟨i, hi, rfl⟩ := hr
    omega
  rw [parityIntercept, hl]
  refine lsI_sound hnd (fun r hr ↦ ?_) (fun r hr ↦ ?_) h
  · have hr0 : (0 : ℝ) ≤ r := by positivity
    rw [show (-1 - (1.00 : ℝ)) = -2 by norm_num, Real.rpow_neg hr0,
      show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have e : ((r : ℝ) ^ 2)⁻¹ = ((1 / (r : ℚ) ^ 2 : ℚ) : ℝ) := by push_cast; ring
    rw [e]
    exact QI.mem_pt _
  · obtain ⟨J, hJ⟩ := hok r hr
    simp only [chNP_aux_MIt, hJ, Option.getD_some]
    exact chNP_aux_MI_sound (hmem r hr).2 hJ

/-- The kernel check of the enclosure. -/
def chNP_aux_vcCheck (lo hi : ℚ) : Bool :=
  chNP_aux_okPts 0 && chNP_aux_okPts 1 && checkIn chNP_aux_vcI lo hi

/-- Soundness of `chNP_aux_vcCheck`. -/
lemma chNP_aux_vc_sound {lo hi : ℚ} (h : chNP_aux_vcCheck lo hi = true) :
    (lo : ℝ) ≤ tanhKcEst 1.00 5 ∧ tanhKcEst 1.00 5 ≤ hi := by
  simp only [chNP_aux_vcCheck, Bool.and_eq_true] at h
  obtain ⟨⟨h0, h1⟩, hc⟩ := h
  refine checkIn_sound (fun I hI ↦ ?_) hc
  simp only [chNP_aux_vcI, Option.bind_eq_some_iff, Option.some.injEq] at hI
  obtain ⟨e, he, o, ho, rfl⟩ := hI
  exact QI.mem_half (QI.mem_add (chNP_aux_fit_sound (by norm_num) h0 he)
    (chNP_aux_fit_sound (by norm_num) h1 ho))

/-- The D.1 estimate at `(δ, w) = (1.00, 5)` rounds to `0.2180978293792`. -/
lemma chNP_aux_tanhKc_round : RoundsTo (tanhKcEst 1.00 5) 2180978293792 13 := by
  have h := chNP_aux_vc_sound (lo := 2180978293791868 / 10 ^ 16)
    (hi := 2180978293791869 / 10 ^ 16) (by decide +kernel)
  unfold RoundsTo
  push_cast at h ⊢
  constructor <;> linarith [h.1, h.2]

end CriticalCoupling

/-- C62 (i): the `[18/13]` approximant at `0.2180942730`, `θ = 1`, `a = 0.7`. -/
lemma chNP_aux_range_high :
    PadeAtOne (roskiesSeries 0.2180942730 1 0.7) 18 13 (fun t ↦ RoundsTo (2 - t) 11597 5) := by
  refine chNP_aux_padeAtOne_mono (chNP_aux_padeAtOne_of_check
    (chk := fun r ↦ chNP_aux_rounds (2 - r) 11597 5) (by norm_num) (by norm_num)
    (by decide +kernel)) ?_
  rintro t ⟨r, rfl, hr⟩
  exact chNP_aux_roundsTo_two_sub hr

/-- C62 (ii): the `[17/14]` approximant at `0.2180978293792`, `θ = 0.45`, `a = 1.35`. -/
lemma chNP_aux_range_low :
    PadeAtOne (roskiesSeries 0.2180978293792 0.45 1.35) 17 14
      (fun t ↦ RoundsTo (2 - t) 8422 5) := by
  refine chNP_aux_padeAtOne_mono (chNP_aux_padeAtOne_of_check
    (chk := fun r ↦ chNP_aux_rounds (2 - r) 8422 5) (by norm_num) (by norm_num)
    (by decide +kernel)) ?_
  rintro t ⟨r, rfl, hr⟩
  exact chNP_aux_roundsTo_two_sub hr

/-- C62 (iii): the `[17/14]` approximant at `0.2180978294`, `θ = 0.45`, `a = 1.35`. -/
lemma chNP_aux_range_low_ten :
    PadeAtOne (roskiesSeries 0.2180978294 0.45 1.35) 17 14 (fun t ↦ RoundsTo (2 - t) 8421 5) := by
  refine chNP_aux_padeAtOne_mono (chNP_aux_padeAtOne_of_check
    (chk := fun r ↦ chNP_aux_rounds (2 - r) 8421 5) (by norm_num) (by norm_num)
    (by decide +kernel)) ?_
  rintro t ⟨r, rfl, hr⟩
  exact chNP_aux_roundsTo_two_sub hr

/-- **C61 (appendix D.2, the hyperscaling estimate `3ν ≃ 1.8877506`, `α ≃ 0.11225`).** At
`tanh K_c = 0.2180942730`, the `[15/16]` Padé approximant in `w = 1 - ((v_c - v)/(v_c + v))^{0.70}`
of `(v_c - v) d log Y/dv`, `Y = -χ₄/(2χ₂²)`, exists at `w = 1`, and its value `3ν` rounds to
`1.8877506` and `α = 2 - 3ν` to `0.11225`. -/
theorem hyperscaling_pade_estimate :
    PadeAtOne (roskiesSeries 0.2180942730 0.70 1) 15 16
      fun t ↦ RoundsTo t 18877506 7 ∧ RoundsTo (2 - t) 11225 5 := by
  refine chNP_aux_padeAtOne_mono (chNP_aux_padeAtOne_of_check
    (chk := fun r ↦ chNP_aux_rounds r 18877506 7 && chNP_aux_rounds (2 - r) 11225 5)
    (by norm_num) (by norm_num) (by decide +kernel)) ?_
  rintro t ⟨r, rfl, hr⟩
  rw [Bool.and_eq_true] at hr
  exact ⟨chNP_aux_roundsTo_of hr.1, chNP_aux_roundsTo_two_sub hr.2⟩

/-- **C62 (appendix D.2, the end points of the range `[0.08422, 0.11597]`; partial and
conditional).** (i) At `tanh K_c = 0.2180942730` the `[18/13]` approximant with `θ = 1`, `a = 0.7`
gives `α = 2 - P(1)/Q(1)` rounding to `0.11597`. (ii) The D.1 estimate with `(δ, w) = (1.00, 5)`
rounds to `0.2180978293792` at 13 digits; at that value the `[17/14]` approximant with
`θ = 0.45`, `a = 1.35` gives `α` rounding to `0.08422`; (iii) at the ten-digit value
`0.2180978294` the same approximant gives `α` rounding to `0.08421`.

Conditional: the printed low end point `0.08422` needs `tanh K_c` to about twelve digits, (iii)
shows the sensitivity. Partial: that no other fit of the family lies outside the range is not
stated. The variable with `a ≠ 1` (`x = z/(1 + a - a z)`) is that of ref. [DataSet]. -/
theorem hyperscaling_range_endpoints :
    PadeAtOne (roskiesSeries 0.2180942730 1 0.7) 18 13 (fun t ↦ RoundsTo (2 - t) 11597 5) ∧
      RoundsTo (tanhKcEst 1.00 5) 2180978293792 13 ∧
      PadeAtOne (roskiesSeries 0.2180978293792 0.45 1.35) 17 14
        (fun t ↦ RoundsTo (2 - t) 8422 5) ∧
      PadeAtOne (roskiesSeries 0.2180978294 0.45 1.35) 17 14 (fun t ↦ RoundsTo (2 - t) 8421 5) := by
  exact ⟨chNP_aux_range_high, chNP_aux_tanhKc_round, chNP_aux_range_low, chNP_aux_range_low_ten⟩

end IsingGalois
