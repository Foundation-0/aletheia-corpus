import Conjectures.PropertyBExposure
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Completing a partial colouring with random ranks

The central interval and first/last conflict argument of Cherkashin and Kozik,
for variable edge lengths, with ranks in a large finite set and the local lemma.
-/

namespace PropertyB

open Finset Real

section Uniform

variable {V : Type*} [Fintype V] [DecidableEq V] (M : ℕ)

/-- Uniform independent ranks in `Fin M`. -/
noncomputable def unif : V → Fin M → ℝ := fun _ _ => 1 / M

omit [Fintype V] [DecidableEq V] in
lemma isProb_unif (hM : 0 < M) : IsProb (unif (V := V) M) := by
  refine ⟨fun _ _ => by unfold unif; positivity, fun _ => ?_⟩
  have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  simp [unif, this]

lemma Pr_unif_box (hM : 0 < M) (U : Finset V) (A : V → Finset (Fin M)) :
    Pr (unif M) {r | ∀ v ∈ U, r v ∈ A v} = ∏ v ∈ U, ((A v).card : ℝ) / M := by
  rw [Pr_box (isProb_unif M hM)]
  refine prod_congr rfl fun v _ => ?_
  simp [unif, div_eq_mul_inv]

lemma card_filter_lt {a : ℕ} (ha : a ≤ M) :
    (univ.filter fun x : Fin M => x.val < a).card = a := by
  have : (univ.filter fun x : Fin M => x.val < a).map Fin.valEmbedding = range a := by
    ext n
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hn; exact ⟨⟨n, hn.trans_le ha⟩, hn, rfl⟩
  simpa using congrArg card this

lemma card_filter_ge {a : ℕ} (ha : a ≤ M) :
    (univ.filter fun x : Fin M => a ≤ x.val).card = M - a := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin M))) (fun x => x.val < a)
  simp only [not_lt, card_univ, Fintype.card_fin, card_filter_lt M ha] at h
  omega

/-- Two vertices get the same rank with probability at most `1/M`. -/
lemma Pr_tie (hM : 0 < M) {u v : V} (huv : u ≠ v) :
    Pr (unif M) {r | r u = r v} ≤ 1 / M := by
  refine (Pr_le_sum (isProb_unif M hM) univ _
    (fun x : Fin M => {r : V → Fin M | ∀ w ∈ ({u, v} : Finset V), r w ∈ ({x} : Finset (Fin M))})
    fun r hr => ⟨r u, mem_univ _, fun w hw => ?_⟩).trans ?_
  · rcases mem_insert.1 hw with rfl | hw
    · exact mem_singleton_self _
    · rw [mem_singleton.1 hw, mem_singleton]; exact (Set.mem_ofPred_eq ▸ hr).symm
  · simp only [Pr_unif_box M hM, card_singleton, Nat.cast_one, prod_const, card_pair huv,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    exact le_of_eq (by field_simp)

/-- Probability that `v` is central, last in `U` and first in `W`. -/
lemma Pr_pair (hM : 0 < M) {U W : Finset V} {v : V} (hUW : U ∩ W = {v}) (A : ℕ) :
    Pr (unif M) {r | (A ≤ (r v).val ∧ (r v).val < M - A) ∧
        (∀ u ∈ U, (r u).val ≤ (r v).val) ∧ (∀ u ∈ W, (r v).val ≤ (r u).val)} ≤
      ∑ x ∈ univ.filter (fun x : Fin M => A ≤ x.val ∧ x.val < M - A),
        1 / M * (((x.val + 1 : ℕ) : ℝ) / M) ^ (U.card - 1) *
          (((M - x.val : ℕ) : ℝ) / M) ^ (W.card - 1) := by
  have hv : v ∈ U ∩ W := hUW ▸ mem_singleton_self v
  have hvU := (mem_inter.1 hv).1
  have hvW := (mem_inter.1 hv).2
  have hdisj : Disjoint (U.erase v) (W.erase v) := by
    rw [disjoint_left]
    intro u hu hw
    have : u ∈ U ∩ W := mem_inter.2 ⟨mem_of_mem_erase hu, mem_of_mem_erase hw⟩
    rw [hUW, mem_singleton] at this
    exact (mem_erase.1 hu).1 this
  have hvn : v ∉ U.erase v ∪ W.erase v := by simp
  let box : Fin M → V → Finset (Fin M) := fun x u =>
    if u = v then {x} else
      if u ∈ U then univ.filter fun y => y.val < x.val + 1
      else univ.filter fun y => x.val ≤ y.val
  refine (Pr_le_sum (isProb_unif M hM) _ _
    (fun x : Fin M => {r : V → Fin M | ∀ u ∈ insert v (U.erase v ∪ W.erase v), r u ∈ box x u})
    fun r hr => ⟨r v, mem_filter.2 ⟨mem_univ _, hr.1⟩, fun u hu => ?_⟩).trans
      (sum_le_sum fun x _ => le_of_eq ?_)
  · by_cases huv : u = v
    · simp [box, huv]
    rcases mem_union.1 (mem_of_mem_insert_of_ne hu huv) with h | h
    · have hU := mem_of_mem_erase h
      simp only [box, huv, hU, ite_true, ite_false, mem_filter, mem_univ, true_and]
      exact Nat.lt_succ_of_le (hr.2.1 u hU)
    · have hW := mem_of_mem_erase h
      have hU : u ∉ U := fun hU => disjoint_left.1 hdisj (mem_erase.2 ⟨huv, hU⟩) h
      simp only [box, huv, hU, ite_false, mem_filter, mem_univ, true_and]
      exact hr.2.2 u hW
  · rw [Pr_unif_box M hM, prod_insert hvn, prod_union hdisj]
    have e1 : ∏ u ∈ U.erase v, ((box x u).card : ℝ) / M =
        (((x.val + 1 : ℕ) : ℝ) / M) ^ (U.card - 1) := by
      rw [← card_erase_of_mem hvU, ← prod_const]
      refine prod_congr rfl fun u hu => ?_
      have h := mem_erase.1 hu
      simp only [box, h.1, h.2, ite_true, ite_false]
      rw [card_filter_lt M (Nat.succ_le_of_lt x.isLt)]
    have e2 : ∏ u ∈ W.erase v, ((box x u).card : ℝ) / M =
        (((M - x.val : ℕ) : ℝ) / M) ^ (W.card - 1) := by
      rw [← card_erase_of_mem hvW, ← prod_const]
      refine prod_congr rfl fun u hu => ?_
      have h := mem_erase.1 hu
      have hU : u ∉ U := fun hU => disjoint_left.1 hdisj (mem_erase.2 ⟨h.1, hU⟩) hu
      simp only [box, h.1, hU, ite_false]
      rw [card_filter_ge M x.isLt.le]
    rw [e1, e2]
    simp only [box, ite_true, card_singleton, Nat.cast_one]
    ring

end Uniform

/-- The product bound for the two sides of a central rank. -/
lemma central_product {δ z p : ℝ} (hδ : 0 ≤ δ) (hp1 : p ≤ 1) (hz : |z| ≤ p + δ)
    {s t k n : ℕ} (hkn : k ≤ n) (hsn : s ≤ n) (htn : t ≤ n) (hk1 : s ≤ t + k)
    (hk2 : t ≤ s + k) :
    (1 + δ + z) ^ s * (1 + δ - z) ^ t ≤ exp (4 * n * δ + p * k) := by
  have key : ∀ (y : ℝ) (m d : ℕ), |y| ≤ p + δ → m ≤ n → d ≤ k →
      ((1 + δ + y) * (1 + δ - y)) ^ m * (1 + δ + y) ^ d ≤ exp (4 * n * δ + p * k) := by
    intro y m d hy hm hd
    have hy' := abs_le.1 hy
    have h1 : 0 ≤ 1 + δ + y := by linarith
    have h2 : 0 ≤ 1 + δ - y := by linarith
    have a : (1 + δ + y) * (1 + δ - y) ≤ exp (2 * δ) := by
      have : (1 + δ + y) * (1 + δ - y) ≤ (1 + δ) * (1 + δ) := by nlinarith [sq_nonneg y]
      refine this.trans ?_
      rw [two_mul, exp_add]
      have := add_one_le_exp δ
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (exp_pos _).le
    have b : 1 + δ + y ≤ exp (p + 2 * δ) := by
      have := add_one_le_exp (p + 2 * δ)
      linarith
    calc ((1 + δ + y) * (1 + δ - y)) ^ m * (1 + δ + y) ^ d
        ≤ exp (2 * δ) ^ m * exp (p + 2 * δ) ^ d := by
          gcongr
      _ = exp (m * (2 * δ) + d * (p + 2 * δ)) := by
          rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
      _ ≤ exp (4 * n * δ + p * k) := by
          rw [exp_le_exp]
          have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
          have hd' : (d : ℝ) ≤ k := by exact_mod_cast hd
          have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
          have hpδ : 0 ≤ p + δ := (abs_nonneg _).trans hy
          have e1 := mul_le_mul_of_nonneg_right hm' hδ
          have e2 := mul_le_mul_of_nonneg_right hd' (by linarith : 0 ≤ p + δ)
          have e3 := mul_le_mul_of_nonneg_right (hd'.trans hkn') hδ
          have e4 := mul_le_mul_of_nonneg_right hkn' hδ
          nlinarith
  rcases le_total s t with h | h
  · have e : (1 + δ + z) ^ s * (1 + δ - z) ^ t =
        ((1 + δ + -z) * (1 + δ - -z)) ^ s * (1 + δ + -z) ^ (t - s) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_sub_cancel_left, mul_pow, pow_add]
      ring
    rw [e]
    exact key (-z) s (t - s) (by rwa [abs_neg]) hsn (by omega)
  · have e : (1 + δ + z) ^ s * (1 + δ - z) ^ t =
        ((1 + δ + z) * (1 + δ - z)) ^ t * (1 + δ + z) ^ (s - t) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_sub_cancel_left, mul_pow, pow_add]
      ring
    rw [e]
    exact key z t (s - t) hz htn (by omega)

set_option maxHeartbeats 1600000 in
-- one long argument with many local definitions
/-- Under a small short weight and small long loads, a partial colouring extends to a
proper two-colouring. -/
theorem completion {V : Type*} [Fintype V] [DecidableEq V] (H : Finset (Finset V))
    (n : ℕ) (hn : 3 ≤ n) (huni : ∀ e ∈ H, e.card = n)
    (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (S : Finset V) (c0 : V → Bool)
    (hload : ∀ v ∉ S, load H ⌊β * n⌋₊ S c0 v ≤
      (n : ℝ) ^ (-(1 / (2 - β))) / (128 * √(log n)))
    (hshort : (∑ e ∈ H, ∑ b : Bool,
        if ⌊β * n⌋₊ ≤ (e ∩ S).card then wgt S c0 e b else 0) ≤
      1 / (128 * (n : ℝ) ^ (1 / (2 - β)))) :
    ∃ c : V → Bool, ∀ e ∈ H, ∀ b : Bool, ∃ u ∈ e, c u ≠ b := by
  set a : ℝ := 1 / (2 - β) with ha
  set k : ℕ := ⌊β * n⌋₊ with hk
  set τ : ℝ := (n : ℝ) ^ (-a) / (128 * √(log n)) with hτ
  -- numerical facts
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have ha0 : 0 < a := by rw [ha]; exact div_pos one_pos (by linarith)
  have ha1 : a ≤ 1 := by rw [ha, div_le_one (by linarith)]; linarith
  have haa : a * (2 - β) = 1 := by
    rw [ha]; exact one_div_mul_cancel (by linarith)
  have hlog1 : 1 ≤ log n := by
    rw [le_log_iff_exp_le hn0]
    exact le_trans (exp_one_lt_d9.le.trans (by norm_num)) hnR
  have hlogn : log n ≤ n := log_le_self hn0.le
  have hsq : 1 ≤ √(log n) := by simpa using sqrt_le_sqrt hlog1
  set p : ℝ := a * log n / n with hp
  have hp0 : 0 < p := by
    rw [hp]; exact div_pos (mul_pos ha0 (by linarith)) hn0
  have hpn : p * n = a * log n := by rw [hp]; field_simp
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one hn0]
    calc a * log n ≤ 1 * log n := mul_le_mul_of_nonneg_right ha1 (by linarith)
      _ ≤ n := by linarith
  have hkβ : (k : ℝ) ≤ β * n := Nat.floor_le (mul_nonneg hβ0.le hn0.le)
  have hkn : k ≤ n := by
    have : (k : ℝ) ≤ n := hkβ.trans (mul_le_of_le_one_left hn0.le hβ1.le)
    exact_mod_cast this
  have hklt : k < n := by
    have : (k : ℝ) < n := hkβ.trans_lt (mul_lt_of_lt_one_left hn0 hβ1)
    exact_mod_cast this
  have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
  -- the number of ranks
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 256 * n * (Fintype.card V + 1) := ⟨_, rfl⟩
  have hMn : 256 * n ≤ M := hM ▸ Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hM0 : 0 < M := by omega
  have hMR : (256 : ℝ) * n ≤ M := by exact_mod_cast hMn
  have hM0R : (0 : ℝ) < M := by exact_mod_cast hM0
  set δ : ℝ := 1 / M with hδ
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hδn : δ * n ≤ 1 / 256 := by
    rw [hδ, div_mul_eq_mul_div, one_mul, div_le_iff₀ hM0R]; linarith
  have hδM : δ * M = 1 := one_div_mul_cancel hM0R.ne'
  have hpM : 2 ≤ p * M := by
    have h1 : a * log n * 256 ≤ p * M := by
      have := mul_le_mul_of_nonneg_left hMR hp0.le
      nlinarith
    have h2 : 1 / 2 ≤ a := by
      rw [ha, le_div_iff₀ (by linarith)]; linarith
    have := mul_le_mul h2 hlog1 zero_le_one ha0.le
    linarith
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = ⌊(M : ℝ) * (1 - p) / 2⌋₊ := ⟨_, rfl⟩
  have hAle : (A : ℝ) ≤ M * (1 - p) / 2 := by
    rw [hA]; exact Nat.floor_le (div_nonneg (mul_nonneg hM0R.le (by linarith)) (by norm_num))
  have hAgt : M * (1 - p) / 2 < A + 1 := by
    rw [hA]; exact Nat.lt_floor_add_one _
  have h2A : 2 * A ≤ M := by
    have : (2 : ℝ) * A ≤ M := by nlinarith
    exact_mod_cast this
  have hAM : A ≤ M := by omega
  have hMA : M - (M - A) = A := by omega
  -- copies
  obtain ⟨C, hC⟩ : ∃ C : Finset (Finset V × Bool),
      C = (H ×ˢ univ).filter (fun i => ∀ u ∈ i.1 ∩ S, c0 u = i.2) := ⟨_, rfl⟩
  set U : Finset V × Bool → Finset V := fun i => i.1 \ S with hU
  set w : Finset V × Bool → ℝ := fun i => (1 / 2) ^ (U i).card with hw
  obtain ⟨Sh, hSh⟩ : ∃ s, s = C.filter (fun i => k ≤ (i.1 ∩ S).card) := ⟨_, rfl⟩
  obtain ⟨Lo, hLo⟩ : ∃ s, s = C.filter (fun i => (i.1 ∩ S).card < k) := ⟨_, rfl⟩
  obtain ⟨Pa, hPa⟩ : ∃ s, s = ((Lo.filter fun i => i.2 = true) ×ˢ
      ((Lo.filter fun i => i.2 = false) ×ˢ (univ : Finset V))).filter
        (fun q => U q.1 ∩ U q.2.1 = {q.2.2}) := ⟨_, rfl⟩
  obtain ⟨Ti, hTi⟩ : ∃ s, s = (univ \ S).offDiag := ⟨_, rfl⟩
  have hw0 : ∀ i, 0 ≤ w i := fun i => by positivity
  have hmemC : ∀ i ∈ C, i.1 ∈ H ∧ ∀ u ∈ i.1 ∩ S, c0 u = i.2 := fun i hi => by
    rw [hC, mem_filter, mem_product] at hi
    exact ⟨hi.1.1, hi.2⟩
  have hcard : ∀ i ∈ C, (U i).card + (i.1 ∩ S).card = n := fun i hi => by
    rw [← huni i.1 (hmemC i hi).1]
    exact card_sdiff_add_card_inter _ _
  have hsum_copies : ∀ (Q : Finset V × Bool → Prop) [DecidablePred Q],
      ∑ i ∈ C.filter Q, w i =
        ∑ e ∈ H, ∑ b : Bool, if Q (e, b) then wgt S c0 e b else 0 := by
    intro Q _
    rw [hC, filter_filter, sum_filter, sum_product]
    refine sum_congr rfl fun e _ => sum_congr rfl fun b _ => ?_
    unfold wgt
    by_cases h1 : ∀ u ∈ e ∩ S, c0 u = b
    · by_cases h2 : Q (e, b)
      · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h2, ite_eq_left h1]
      · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right h2]
    · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1, ite_self]
  have hShw : ∑ i ∈ Sh, w i ≤ 1 / (128 * (n : ℝ) ^ a) := by
    rw [hSh, hsum_copies]; exact hshort
  have hLov : ∀ v ∉ S, ∑ i ∈ Lo.filter (fun i => v ∈ U i), w i ≤ τ := by
    intro v hv
    refine le_of_eq_of_le ?_ (hload v hv)
    rw [hLo, filter_filter, hsum_copies, load]
    refine sum_congr rfl fun e _ => sum_congr rfl fun b _ => if_congr ?_ rfl rfl
    simp [hU, hv]
  -- events
  let low : Finset (Fin M) := univ.filter fun x => x.val < A
  let high : Finset (Fin M) := univ.filter fun x => M - A ≤ x.val
  have hlow : low.card = A := card_filter_lt M hAM
  have hhigh : high.card = A := (card_filter_ge M (Nat.sub_le M A)).trans hMA
  let nothigh : Finset (Fin M) := univ.filter fun x => x.val < M - A
  let notlow : Finset (Fin M) := univ.filter fun x => A ≤ x.val
  have hnothigh : nothigh.card = M - A := card_filter_lt M (Nat.sub_le M A)
  have hnotlow : notlow.card = M - A := card_filter_ge M hAM
  let ι := (Finset V × Bool) ⊕ ((Finset V × Bool) ⊕
    (((Finset V × Bool) × ((Finset V × Bool) × V)) ⊕ (V × V)))
  classical
  let E : Finset ι := Sh.disjSum (Lo.disjSum (Pa.disjSum Ti))
  let B : ι → Set (V → Fin M) := Sum.elim
    (fun i => {r | ∀ u ∈ U i, r u ∈ if i.2 then nothigh else notlow})
    (Sum.elim (fun i => {r | ∀ u ∈ U i, r u ∈ if i.2 then low else high})
      (Sum.elim (fun q => {r | (A ≤ (r q.2.2).val ∧ (r q.2.2).val < M - A) ∧
            (∀ u ∈ U q.1, (r u).val ≤ (r q.2.2).val) ∧
            (∀ u ∈ U q.2.1, (r q.2.2).val ≤ (r u).val)})
        (fun q => {r | r q.1 = r q.2})))
  let supp : ι → Finset V := Sum.elim U (Sum.elim U
    (Sum.elim (fun q => insert q.2.2 (U q.1 ∪ U q.2.1)) (fun q => {q.1, q.2})))
  have hPr := isProb_unif (V := V) M hM0
  have dep : ∀ e : ι, DependsOnSet (· ∈ B e) (supp e) := by
    rintro (i | i | q | q) r r' h
    · exact propext (forall₂_congr fun u hu => by rw [h u hu])
    · exact propext (forall₂_congr fun u hu => by rw [h u hu])
    · change ∀ u ∈ insert q.2.2 (U q.1 ∪ U q.2.1), r u = r' u at h
      have hv : r q.2.2 = r' q.2.2 := h _ (mem_insert_self _ _)
      have h1 : ∀ u ∈ U q.1, r u = r' u := fun u hu =>
        h u (mem_insert_of_mem (mem_union_left _ hu))
      have h2 : ∀ u ∈ U q.2.1, r u = r' u := fun u hu =>
        h u (mem_insert_of_mem (mem_union_right _ hu))
      change (_ ∧ _ ∧ _) = (_ ∧ _ ∧ _)
      refine propext (and_congr (by rw [hv]) (and_congr ?_ ?_))
      · exact forall₂_congr fun u hu => by rw [h1 u hu, hv]
      · exact forall₂_congr fun u hu => by rw [h2 u hu, hv]
    · change ∀ u ∈ ({q.1, q.2} : Finset V), r u = r' u at h
      change (r q.1 = r q.2) = (r' q.1 = r' q.2)
      rw [h q.1 (by simp), h q.2 (by simp)]
  have hSh' : ∀ i ∈ Sh, i ∈ C ∧ k ≤ (i.1 ∩ S).card := fun i hi => by
    rwa [hSh, mem_filter] at hi
  have hLo' : ∀ i ∈ Lo, i ∈ C ∧ (i.1 ∩ S).card < k := fun i hi => by
    rwa [hLo, mem_filter] at hi
  have hUn : ∀ i ∈ C, (U i).card ≤ n := fun i hi => by have := hcard i hi; omega
  have hULo : ∀ i ∈ Lo, n - k ≤ (U i).card ∧ (U i).card ≤ n := fun i hi => by
    have h1 := hcard i (hLo' i hi).1
    have h2 := (hLo' i hi).2
    omega
  have hUnotS : ∀ i : Finset V × Bool, ∀ u ∈ U i, u ∉ S := fun i u hu => (mem_sdiff.1 hu).2
  -- probabilities of the events
  have hbox : ∀ (W : Finset V) (T : Finset (Fin M)),
      Pr (unif M) {r | ∀ u ∈ W, r u ∈ T} = ((T.card : ℝ) / M) ^ W.card := by
    intro W T
    rw [Pr_unif_box M hM0, prod_const]
  have hpowhalf : ∀ (x : ℝ) (y : ℝ) (m : ℕ), 0 ≤ x → x ≤ exp y / 2 →
      x ^ m ≤ exp (y * m) * (1 / 2) ^ m := by
    intro x y m hx h
    calc x ^ m ≤ (exp y / 2) ^ m := pow_le_pow_left₀ hx h m
      _ = exp (y * m) * (1 / 2) ^ m := by
          rw [mul_comm y, exp_nat_mul, ← mul_pow, mul_one_div]
  have hnpow : ∀ x : ℝ, exp (x * log n) = (n : ℝ) ^ x := fun x => by
    rw [rpow_def_of_pos hn0, mul_comm]
  have hPsh : ∀ i ∈ Sh, Pr (unif M) (B (.inl i)) ≤ 2 * (n : ℝ) ^ a * w i := by
    intro i hi
    have hBi : B (.inl i) = {r | ∀ u ∈ U i, r u ∈ if i.2 then nothigh else notlow} := rfl
    have hc : (if i.2 then nothigh else notlow).card = M - A := by
      split_ifs
      exacts [hnothigh, hnotlow]
    rw [hBi, hbox, hc]
    have hx : ((M - A : ℕ) : ℝ) / M ≤ exp (p + 2 * δ) / 2 := by
      have h1 : ((M - A : ℕ) : ℝ) / M ≤ (1 + p + 2 * δ) / 2 := by
        rw [div_le_iff₀ hM0R, Nat.cast_sub hAM]
        nlinarith
      have := add_one_le_exp (p + 2 * δ)
      linarith
    refine (hpowhalf _ _ _ (by positivity) hx).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hUi : ((U i).card : ℝ) ≤ n := by exact_mod_cast hUn i (hSh' i hi).1
    calc exp ((p + 2 * δ) * (U i).card) ≤ exp (a * log n + 1 / 2) := by
          rw [exp_le_exp]
          have := mul_le_mul_of_nonneg_left hUi (by positivity : 0 ≤ p + 2 * δ)
          nlinarith
      _ = (n : ℝ) ^ a * exp (1 / 2) := by rw [exp_add, hnpow]
      _ ≤ (n : ℝ) ^ a * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h := exp_bound_div_one_sub_of_interval (x := 1 / 2) (by norm_num) (by norm_num)
          norm_num at h ⊢
          exact h
      _ = 2 * (n : ℝ) ^ a := mul_comm _ _
  have hPlo : ∀ i ∈ Lo, Pr (unif M) (B (.inr (.inl i))) ≤ (n : ℝ) ^ (-(a * (1 - β))) * w i := by
    intro i hi
    have hBi : B (.inr (.inl i)) = {r | ∀ u ∈ U i, r u ∈ if i.2 then low else high} := rfl
    have hc : (if i.2 then low else high).card = A := by
      split_ifs
      exacts [hlow, hhigh]
    rw [hBi, hbox, hc]
    have hx : (A : ℝ) / M ≤ exp (-p) / 2 := by
      have h1 : (A : ℝ) / M ≤ (1 - p) / 2 := by
        rw [div_le_iff₀ hM0R]; linarith
      have := add_one_le_exp (-p)
      linarith
    refine (hpowhalf _ _ _ (by positivity) hx).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← hnpow, exp_le_exp]
    have hUi : (1 - β) * n ≤ ((U i).card : ℝ) := by
      have h1 : ((n - k : ℕ) : ℝ) ≤ (U i).card := by exact_mod_cast (hULo i hi).1
      rw [Nat.cast_sub hkn] at h1
      linarith
    have := mul_le_mul_of_nonneg_left hUi hp0.le
    have e : p * ((1 - β) * n) = a * (1 - β) * log n := by
      linear_combination (1 - β) * hpn
    linarith
  have hPpa : ∀ q ∈ Pa, Pr (unif M) (B (.inr (.inr (.inl q)))) ≤
      16 * p * (n : ℝ) ^ (a * β) * (w q.1 * w q.2.1) := by
    intro q hq
    rw [hPa, mem_filter, mem_product, mem_product] at hq
    obtain ⟨⟨h1, h2, -⟩, hint⟩ := hq
    have h1 := (mem_filter.1 h1).1
    have h2 := (mem_filter.1 h2).1
    refine (Pr_pair M hM0 hint A).trans ?_
    set s := (U q.1).card - 1 with hs
    set t := (U q.2.1).card - 1 with ht
    have hs1 := hULo _ h1
    have ht1 := hULo _ h2
    have hvm : q.2.2 ∈ U q.1 ∩ U q.2.1 := hint ▸ mem_singleton_self _
    have hspos : 0 < (U q.1).card := card_pos.2 ⟨_, (mem_inter.1 hvm).1⟩
    have htpos : 0 < (U q.2.1).card := card_pos.2 ⟨_, (mem_inter.1 hvm).2⟩
    have hws : w q.1 = (1 / 2) ^ s * (1 / 2) := by
      rw [← pow_succ]; simp only [hw]; congr 1; omega
    have hwt : w q.2.1 = (1 / 2) ^ t * (1 / 2) := by
      rw [← pow_succ]; simp only [hw]; congr 1; omega
    have hterm : ∀ x ∈ univ.filter (fun x : Fin M => A ≤ x.val ∧ x.val < M - A),
        1 / (M : ℝ) * (((x.val + 1 : ℕ) : ℝ) / M) ^ s * (((M - x.val : ℕ) : ℝ) / M) ^ t ≤
          1 / M * (8 * (n : ℝ) ^ (a * β) * (w q.1 * w q.2.1)) := by
      intro x hx
      obtain ⟨-, hx1, hx2⟩ := mem_filter.1 hx
      set z : ℝ := (2 * x.val + 1) / M - 1 with hz
      have e1 : ((x.val + 1 : ℕ) : ℝ) / M = (1 + δ + z) * (1 / 2) := by
        rw [hz, hδ]; push_cast; field_simp; ring
      have e2 : ((M - x.val : ℕ) : ℝ) / M = (1 + δ - z) * (1 / 2) := by
        rw [Nat.cast_sub x.isLt.le, hz, hδ]; field_simp; ring
      have hzb : |z| ≤ p + δ := by
        have c1 : (A : ℝ) + 1 ≤ x.val + 1 := by exact_mod_cast Nat.succ_le_succ hx1
        have c2 : (x.val : ℝ) + 1 ≤ M - A := by
          have : x.val + 1 + A ≤ M := by omega
          have : (x.val : ℝ) + 1 + A ≤ M := by exact_mod_cast this
          linarith
        have zM : z * M = 2 * x.val + 1 - M := by rw [hz]; field_simp
        have pM : (p + δ) * M = p * M + 1 := by rw [add_mul, hδM]
        rw [abs_le]
        constructor
        · refine le_of_mul_le_mul_right ?_ hM0R
          rw [neg_mul, zM, pM]; linarith
        · refine le_of_mul_le_mul_right ?_ hM0R
          rw [zM, pM]
          have := Nat.cast_le (α := ℝ).2 (show A ≤ A from le_rfl)
          nlinarith
      have hcp := central_product hδ0 hp1 hzb hkn (s := s) (t := t)
        (by omega) (by omega) (by omega) (by omega)
      have hexp : exp (4 * n * δ + p * k) ≤ 2 * (n : ℝ) ^ (a * β) := by
        have h3 : p * k ≤ a * β * log n := by
          have := mul_le_mul_of_nonneg_left hkβ hp0.le
          have e : p * (β * n) = a * β * log n := by linear_combination β * hpn
          linarith
        calc exp (4 * n * δ + p * k) ≤ exp (1 / 2 + a * β * log n) := by
              rw [exp_le_exp]; nlinarith
          _ = exp (1 / 2) * (n : ℝ) ^ (a * β) := by rw [exp_add, hnpow]
          _ ≤ 2 * (n : ℝ) ^ (a * β) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have h := exp_bound_div_one_sub_of_interval (x := 1 / 2) (by norm_num)
                (by norm_num)
              norm_num at h ⊢
              exact h
      rw [e1, e2, mul_pow, mul_pow, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc (1 + δ + z) ^ s * (1 / 2) ^ s * ((1 + δ - z) ^ t * (1 / 2) ^ t)
          = ((1 + δ + z) ^ s * (1 + δ - z) ^ t) * ((1 / 2) ^ s * (1 / 2) ^ t) := by ring
        _ ≤ (2 * (n : ℝ) ^ (a * β)) * ((1 / 2) ^ s * (1 / 2) ^ t) :=
            mul_le_mul_of_nonneg_right (hcp.trans hexp) (by positivity)
        _ = 8 * (n : ℝ) ^ (a * β) * (w q.1 * w q.2.1) := by rw [hws, hwt]; ring
    refine (sum_le_sum hterm).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hcount : ((univ.filter (fun x : Fin M => A ≤ x.val ∧ x.val < M - A)).card : ℝ) ≤
        2 * (p * M) := by
      have hsub : (univ.filter (fun x : Fin M => A ≤ x.val ∧ x.val < M - A)).card ≤
          M - 2 * A := by
        have : (univ.filter (fun x : Fin M => A ≤ x.val ∧ x.val < M - A)).map Fin.valEmbedding ⊆
            Ico A (M - A) := by
          intro y hy
          obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
          exact mem_Ico.2 (mem_filter.1 hx).2
        have := card_le_card this
        rw [card_map, Nat.card_Ico] at this
        omega
      have := Nat.cast_le (α := ℝ).2 hsub
      rw [Nat.cast_sub h2A] at this
      push_cast at this
      nlinarith
    have hnn : 0 ≤ (n : ℝ) ^ (a * β) * (w q.1 * w q.2.1) :=
      mul_nonneg (by positivity) (mul_nonneg (hw0 _) (hw0 _))
    calc _ ≤ 2 * (p * M) * (1 / M * (8 * (n : ℝ) ^ (a * β) * (w q.1 * w q.2.1))) :=
          mul_le_mul_of_nonneg_right hcount
            (mul_nonneg (by positivity) (by rw [mul_assoc]; linarith))
      _ = 16 * p * (n : ℝ) ^ (a * β) * (w q.1 * w q.2.1) := by field_simp; ring
  have hPti : ∀ q ∈ Ti, Pr (unif M) (B (.inr (.inr (.inr q)))) ≤ 1 / M := by
    intro q hq
    exact Pr_tie M hM0 (mem_offDiag.1 (hTi ▸ hq)).2.2
  set P : ι → ℝ := fun e => Pr (unif M) (B e) with hP
  have hP0 : ∀ e, 0 ≤ P e := fun e => Pr_nonneg hPr _
  -- total weight of the short events
  have htotSh : ∑ i ∈ Sh, P (.inl i) ≤ 1 / 64 := by
    calc ∑ i ∈ Sh, P (.inl i) ≤ ∑ i ∈ Sh, 2 * (n : ℝ) ^ a * w i := sum_le_sum hPsh
      _ = 2 * (n : ℝ) ^ a * ∑ i ∈ Sh, w i := by rw [mul_sum]
      _ ≤ 2 * (n : ℝ) ^ a * (1 / (128 * (n : ℝ) ^ a)) :=
          mul_le_mul_of_nonneg_left hShw (by positivity)
      _ = 1 / 64 := by
          have : (n : ℝ) ^ a ≠ 0 := (rpow_pos_of_pos hn0 _).ne'
          field_simp
          ring
  -- loads at a free vertex
  have hVlo : ∀ v ∉ S, ∑ i ∈ Lo, (if v ∈ U i then P (.inr (.inl i)) else 0) ≤
      1 / 128 / n := by
    intro v hv
    rw [← sum_filter]
    have h1 : ∑ i ∈ Lo.filter (fun i => v ∈ U i), P (.inr (.inl i)) ≤
        (n : ℝ) ^ (-(a * (1 - β))) * τ := by
      refine (sum_le_sum fun i hi => hPlo i (mem_filter.1 hi).1).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hLov v hv) (by positivity)
    have h2 : (n : ℝ) ^ (-(a * (1 - β))) * (n : ℝ) ^ (-a) = (n : ℝ)⁻¹ := by
      rw [← rpow_add hn0, ← rpow_neg_one]
      congr 1
      linear_combination -haa
    refine h1.trans ?_
    rw [hτ, ← mul_div_assoc, h2, inv_eq_one_div, div_div, div_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith
  have hVpa : ∀ v ∉ S, ∑ q ∈ Pa, (if v ∈ supp (.inr (.inr (.inl q))) then
      P (.inr (.inr (.inl q))) else 0) ≤ 1 / 512 / n := by
    intro v hv
    set K : ℝ := 16 * p * (n : ℝ) ^ (a * β) with hK
    have hK0 : 0 ≤ K := by positivity
    have half : ∀ (f g : (Finset V × Bool) × ((Finset V × Bool) × V) → Finset V × Bool),
        (∀ q ∈ Pa, f q ∈ Lo ∧ g q ∈ Lo ∧ q.2.2 ∈ U (f q) ∧ q.2.2 ∈ U (g q)) →
        Set.InjOn (fun q => (f q, (q.2.2, g q))) Pa →
        ∑ q ∈ Pa.filter (fun q => v ∈ U (f q)), w (f q) * w (g q) ≤ τ * (n * τ) := by
      intro f g hfg hinj
      set T : Finset ((Finset V × Bool) × (V × (Finset V × Bool))) :=
        (Lo ×ˢ (univ ×ˢ Lo)).filter
          (fun x => v ∈ U x.1 ∧ x.2.1 ∈ U x.1 ∧ x.2.1 ∈ U x.2.2) with hT
      have step : ∑ q ∈ Pa.filter (fun q => v ∈ U (f q)), w (f q) * w (g q) ≤
          ∑ x ∈ T, w x.1 * w x.2.2 := by
        have hi : Set.InjOn (fun q => (f q, (q.2.2, g q)))
            (Pa.filter fun q => v ∈ U (f q)) :=
          hinj.mono (coe_subset.2 (filter_subset _ _))
        rw [← sum_image (s := Pa.filter fun q => v ∈ U (f q))
          (g := fun q => (f q, (q.2.2, g q))) (f := fun x => w x.1 * w x.2.2) hi]
        refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_)
          (fun _ _ _ => mul_nonneg (hw0 _) (hw0 _))
        obtain ⟨q, hq, rfl⟩ := mem_image.1 hx
        obtain ⟨hq, hvq⟩ := mem_filter.1 hq
        obtain ⟨a1, a2, a3, a4⟩ := hfg q hq
        rw [hT, mem_filter, mem_product, mem_product]
        exact ⟨⟨a1, mem_univ _, a2⟩, hvq, a3, a4⟩
      have eT : ∑ x ∈ T, w x.1 * w x.2.2 =
          ∑ i ∈ Lo.filter (fun i => v ∈ U i), w i *
            ∑ u ∈ U i, ∑ j ∈ Lo.filter (fun j => u ∈ U j), w j := by
        rw [hT, sum_filter, sum_product, sum_filter]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_product]
        by_cases h : v ∈ U i
        · rw [ite_eq_left h, mul_sum, ← sum_subset (subset_univ (U i))]
          · refine sum_congr rfl fun u hu => ?_
            rw [mul_sum, sum_filter]
            simp [h, hu]
          · intro u _ hu
            simp [hu]
        · rw [ite_eq_right h]
          exact sum_eq_zero fun u _ => sum_eq_zero fun j _ => by simp [h]
      have inner : ∀ i ∈ Lo.filter (fun i => v ∈ U i),
          w i * ∑ u ∈ U i, ∑ j ∈ Lo.filter (fun j => u ∈ U j), w j ≤ w i * (n * τ) := by
        intro i hi
        refine mul_le_mul_of_nonneg_left ?_ (hw0 _)
        refine (sum_le_sum fun u hu => hLov u (hUnotS i u hu)).trans ?_
        rw [sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ hτ0
        exact_mod_cast (hULo i (mem_filter.1 hi).1).2
      refine step.trans (eT.le.trans ((sum_le_sum inner).trans ?_))
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hLov v hv) (mul_nonneg hn0.le hτ0)
    have hPa' : ∀ q ∈ Pa, q.1 ∈ Lo ∧ q.2.1 ∈ Lo ∧ q.2.2 ∈ U q.1 ∧ q.2.2 ∈ U q.2.1 := by
      intro q hq
      rw [hPa, mem_filter, mem_product, mem_product] at hq
      obtain ⟨⟨h1, h2, -⟩, hint⟩ := hq
      have hvm : q.2.2 ∈ U q.1 ∩ U q.2.1 := hint ▸ mem_singleton_self _
      exact ⟨(mem_filter.1 h1).1, (mem_filter.1 h2).1, (mem_inter.1 hvm).1,
        (mem_inter.1 hvm).2⟩
    have s1 := half (fun q => q.1) (fun q => q.2.1) hPa' (by
      intro x _ y _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1))
    have s2 := half (fun q => q.2.1) (fun q => q.1) (fun q hq =>
      ⟨(hPa' q hq).2.1, (hPa' q hq).1, (hPa' q hq).2.2.2, (hPa' q hq).2.2.1⟩) (by
      intro x _ y _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2.2 (Prod.ext h.1 h.2.1))
    have hb : ∑ q ∈ Pa, (if v ∈ supp (.inr (.inr (.inl q))) then
        P (.inr (.inr (.inl q))) else 0) ≤
        K * (∑ q ∈ Pa.filter (fun q => v ∈ U q.1), w q.1 * w q.2.1) +
        K * (∑ q ∈ Pa.filter (fun q => v ∈ U q.2.1), w q.2.1 * w q.1) := by
      rw [sum_filter, sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun q hq => ?_
      have hnn : 0 ≤ K * (w q.1 * w q.2.1) := mul_nonneg hK0 (mul_nonneg (hw0 _) (hw0 _))
      have hnn' : 0 ≤ K * (w q.2.1 * w q.1) := by rwa [mul_comm (w q.2.1)]
      have hle : P (.inr (.inr (.inl q))) ≤ K * (w q.1 * w q.2.1) := hPpa q hq
      have c1 : 0 ≤ if v ∈ U q.1 then K * (w q.1 * w q.2.1) else 0 := by
        split_ifs
        exacts [hnn, le_rfl]
      have c2 : 0 ≤ if v ∈ U q.2.1 then K * (w q.2.1 * w q.1) else 0 := by
        split_ifs
        exacts [hnn', le_rfl]
      simp only [mul_ite, mul_zero]
      by_cases h : v ∈ supp (.inr (.inr (.inl q)))
      swap
      · rw [ite_eq_right h]; exact add_nonneg c1 c2
      rw [ite_eq_left h]
      change v ∈ insert q.2.2 (U q.1 ∪ U q.2.1) at h
      have h' : v ∈ U q.1 ∨ v ∈ U q.2.1 := by
        rcases mem_insert.1 h with rfl | h
        · exact Or.inl (hPa' q hq).2.2.1
        · exact mem_union.1 h
      rcases h' with h' | h'
      · rw [ite_eq_left h']; exact hle.trans (le_add_of_nonneg_right c2)
      · rw [ite_eq_left h', mul_comm (w q.2.1)]
        rw [mul_comm (w q.2.1)] at c2
        exact hle.trans (le_add_of_nonneg_left c1)
    refine hb.trans ?_
    have h3 : K * (τ * (n * τ)) + K * (τ * (n * τ)) ≤ 1 / 512 / n := by
      have hτ2 : τ * τ = (n : ℝ) ^ (-a) * (n : ℝ) ^ (-a) / (16384 * log n) := by
        have hs : √(log n) * √(log n) = log n := mul_self_sqrt (by linarith)
        rw [hτ, div_mul_div_comm]
        congr 1
        linear_combination (16384 : ℝ) * hs
      have h4 : (n : ℝ) ^ (a * β) * ((n : ℝ) ^ (-a) * (n : ℝ) ^ (-a)) = (n : ℝ)⁻¹ := by
        rw [← rpow_add hn0, ← rpow_add hn0, ← rpow_neg_one]
        congr 1
        linear_combination -haa
      have e : K * (τ * (n * τ)) + K * (τ * (n * τ)) = a / 512 / n := by
        have hl : log n ≠ 0 := by positivity
        have h5 : K * (τ * (n * τ)) =
            16 * (p * n) * ((n : ℝ) ^ (a * β) * (τ * τ)) := by rw [hK]; ring
        rw [h5, hpn, hτ2,
          show (n : ℝ) ^ (a * β) * ((n : ℝ) ^ (-a) * (n : ℝ) ^ (-a) / (16384 * log n)) =
            (n : ℝ) ^ (a * β) * ((n : ℝ) ^ (-a) * (n : ℝ) ^ (-a)) / (16384 * log n) by ring,
          h4]
        field_simp
        ring
      rw [e]
      gcongr
    refine le_trans ?_ h3
    exact add_le_add (mul_le_mul_of_nonneg_left s1 hK0) (mul_le_mul_of_nonneg_left s2 hK0)
  have hVti : ∀ v : V, ∑ q ∈ Ti, (if v ∈ supp (.inr (.inr (.inr q))) then
      P (.inr (.inr (.inr q))) else 0) ≤ 1 / 128 / n := by
    intro v
    rw [← sum_filter]
    refine (sum_le_sum fun q hq => hPti q (mem_filter.1 hq).1).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hc : (Ti.filter (fun q => v ∈ supp (.inr (.inr (.inr q))))).card ≤
        2 * Fintype.card V := by
      have : Ti.filter (fun q => v ∈ supp (.inr (.inr (.inr q)))) ⊆
          univ.image (fun u => (v, u)) ∪ univ.image (fun u => (u, v)) := by
        intro q hq
        have h : v ∈ ({q.1, q.2} : Finset V) := (mem_filter.1 hq).2
        rw [mem_union, mem_image, mem_image]
        rcases mem_insert.1 h with h | h
        · exact Or.inl ⟨q.2, mem_univ _, by rw [h]⟩
        · exact Or.inr ⟨q.1, mem_univ _, by rw [mem_singleton.1 h]⟩
      refine (card_le_card this).trans ((card_union_le _ _).trans ?_)
      rw [two_mul]
      exact add_le_add (card_image_le.trans_eq card_univ) (card_image_le.trans_eq card_univ)
    have hcR : ((Ti.filter (fun q => v ∈ supp (.inr (.inr (.inr q))))).card : ℝ) ≤
        2 * Fintype.card V := by exact_mod_cast hc
    refine (mul_le_mul_of_nonneg_right hcR (by positivity)).trans ?_
    rw [mul_one_div, div_div, div_le_div_iff₀ hM0R (by positivity), hM]
    push_cast
    nlinarith
  -- the neighbourhoods
  set Γ : ι → Finset ι := fun e => E.filter (fun f => ¬ Disjoint (supp e) (supp f)) with hΓ
  have hEsum : ∀ g : ι → ℝ, ∑ e ∈ E, g e = ∑ i ∈ Sh, g (.inl i) +
      (∑ i ∈ Lo, g (.inr (.inl i)) + (∑ q ∈ Pa, g (.inr (.inr (.inl q))) +
        ∑ q ∈ Ti, g (.inr (.inr (.inr q))))) := by
    intro g
    change ∑ e ∈ Sh.disjSum (Lo.disjSum (Pa.disjSum Ti)), g e = _
    rw [sum_disjSum, sum_disjSum, sum_disjSum]
  have hsize : ∀ e ∈ E, (supp e).card ≤ 2 * n ∧ (supp e).Nonempty := by
    intro e he
    change e ∈ Sh.disjSum (Lo.disjSum (Pa.disjSum Ti)) at he
    rw [mem_disjSum] at he
    rcases he with ⟨i, hi, rfl⟩ | ⟨e, he, rfl⟩
    · refine ⟨(hUn i (hSh' i hi).1).trans (by omega), ?_⟩
      change (U i).Nonempty
      rw [nonempty_iff_ne_empty]
      intro h0
      have h1 : w i ≤ 1 / (128 * (n : ℝ) ^ a) :=
        (single_le_sum (fun j _ => hw0 j) hi).trans hShw
      have h2 : w i = 1 := by simp [hw, h0]
      have h3 : (1 : ℝ) ≤ (n : ℝ) ^ a := one_le_rpow (by linarith) ha0.le
      rw [h2, le_div_iff₀ (by positivity)] at h1
      linarith
    rw [mem_disjSum] at he
    rcases he with ⟨i, hi, rfl⟩ | ⟨e, he, rfl⟩
    · refine ⟨(hULo i hi).2.trans (by omega), ?_⟩
      change (U i).Nonempty
      rw [← card_pos]
      have := (hULo i hi).1
      omega
    rw [mem_disjSum] at he
    rcases he with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · have hq' := hq
      rw [hPa, mem_filter, mem_product, mem_product] at hq'
      obtain ⟨⟨h1, h2, -⟩, hint⟩ := hq'
      have h1 := (mem_filter.1 h1).1
      have h2 := (mem_filter.1 h2).1
      refine ⟨?_, ⟨_, mem_insert_self _ _⟩⟩
      change (insert q.2.2 (U q.1 ∪ U q.2.1)).card ≤ 2 * n
      have hvm : q.2.2 ∈ U q.1 ∩ U q.2.1 := hint ▸ mem_singleton_self _
      rw [insert_eq_of_mem (mem_union_left _ (mem_inter.1 hvm).1)]
      have := (hULo _ h1).2
      have := (hULo _ h2).2
      have := card_union_le (U q.1) (U q.2.1)
      omega
    · exact ⟨card_le_two.trans (by omega), ⟨q.1, mem_insert_self _ _⟩⟩
  have hfree : ∀ e ∈ E, ∀ v ∈ supp e, v ∉ S := by
    intro e he v hv
    change e ∈ Sh.disjSum (Lo.disjSum (Pa.disjSum Ti)) at he
    rw [mem_disjSum] at he
    rcases he with ⟨i, hi, rfl⟩ | ⟨e, he, rfl⟩
    · exact hUnotS i v hv
    rw [mem_disjSum] at he
    rcases he with ⟨i, hi, rfl⟩ | ⟨e, he, rfl⟩
    · exact hUnotS i v hv
    rw [mem_disjSum] at he
    rcases he with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · change v ∈ insert q.2.2 (U q.1 ∪ U q.2.1) at hv
      rw [hPa, mem_filter] at hq
      have hvm : q.2.2 ∈ U q.1 ∩ U q.2.1 := hq.2 ▸ mem_singleton_self _
      rcases mem_insert.1 hv with rfl | hv
      · exact hUnotS _ _ (mem_inter.1 hvm).1
      rcases mem_union.1 hv with hv | hv
      exacts [hUnotS _ _ hv, hUnotS _ _ hv]
    · change v ∈ ({q.1, q.2} : Finset V) at hv
      have h := mem_offDiag.1 (hTi ▸ hq)
      rcases mem_insert.1 hv with rfl | hv
      · exact (mem_sdiff.1 h.1).2
      · rw [mem_singleton.1 hv]; exact (mem_sdiff.1 h.2.1).2
  have hnbr : ∀ e ∈ E, ∑ f ∈ Γ e, P f ≤ 1 / 4 := by
    intro e he
    set g : ι → ℝ := fun f => ∑ v ∈ supp e, if v ∈ supp f then P f else 0 with hg
    have hg0 : ∀ f, 0 ≤ g f := fun f => sum_nonneg fun v _ => by
      split_ifs
      exacts [hP0 _, le_rfl]
    have hpt : ∀ f, (if ¬ Disjoint (supp e) (supp f) then P f else 0) ≤ g f := by
      intro f
      split_ifs with h
      · exact hg0 f
      · obtain ⟨v, hv1, hv2⟩ := not_disjoint_iff.1 h
        refine le_trans ?_ (single_le_sum (fun u _ => ?_) hv1)
        · rw [ite_eq_left hv2]
        · split_ifs
          exacts [hP0 _, le_rfl]
    have hptSh : ∀ f, (if ¬ Disjoint (supp e) (supp f) then P f else 0) ≤ P f := fun f => by
      split_ifs
      exacts [hP0 _, le_rfl]
    have h1 : ∑ f ∈ Γ e, P f ≤ ∑ i ∈ Sh, P (.inl i) +
        (∑ i ∈ Lo, g (.inr (.inl i)) + (∑ q ∈ Pa, g (.inr (.inr (.inl q))) +
          ∑ q ∈ Ti, g (.inr (.inr (.inr q))))) := by
      rw [hΓ]
      simp only
      rw [sum_filter, hEsum]
      exact add_le_add (sum_le_sum fun i _ => hptSh _) (add_le_add (sum_le_sum fun i _ => hpt _)
        (add_le_add (sum_le_sum fun i _ => hpt _) (sum_le_sum fun i _ => hpt _)))
    have h2 : ∑ i ∈ Lo, g (.inr (.inl i)) + (∑ q ∈ Pa, g (.inr (.inr (.inl q))) +
          ∑ q ∈ Ti, g (.inr (.inr (.inr q)))) ≤ (supp e).card * (1 / 32 / n) := by
      simp only [hg]
      rw [sum_comm, sum_comm (s := Pa), sum_comm (s := Ti), ← sum_add_distrib,
        ← sum_add_distrib, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun v hv => ?_
      have hvS := hfree e he v hv
      have x1 := hVlo v hvS
      have x2 := hVpa v hvS
      have x3 := hVti v
      have y : (1 : ℝ) / 128 / n + (1 / 512 / n + 1 / 128 / n) ≤ 1 / 32 / n := by
        rw [← add_div, ← add_div]
        exact div_le_div_of_nonneg_right (by norm_num) hn0.le
      exact (add_le_add x1 (add_le_add x2 x3)).trans y
    have h3 : ((supp e).card : ℝ) * (1 / 32 / n) ≤ 1 / 16 := by
      have : ((supp e).card : ℝ) ≤ 2 * n := by exact_mod_cast (hsize e he).1
      refine (mul_le_mul_of_nonneg_right this (by positivity)).trans (le_of_eq ?_)
      field_simp
      ring
    linarith
  -- the local lemma
  have hself : ∀ e ∈ E, e ∈ Γ e := by
    intro e he
    refine mem_filter.2 ⟨he, fun h => ?_⟩
    exact (hsize e he).2.ne_empty (disjoint_self.1 h)
  have hP4 : ∀ e ∈ E, P e ≤ 1 / 4 := fun e he =>
    (single_le_sum (fun f _ => hP0 f) (hself e he)).trans (hnbr e he)
  have hpos : 0 < Pr (unif M) (avoid B E) := by
    refine lll (Pr (unif (V := V) M)) (Pr_nonneg hPr) (Pr_univ hPr) Pr_add E B Γ
      (fun e => 2 * P e) (fun e _ => by linarith [hP0 e])
      (fun e he => by linarith [hP4 e he]) (fun e he T hT heT hdisj => ?_)
    have hind : Pr (unif M) (B e ∩ avoid B T) = P e * Pr (unif M) (avoid B T) := by
      refine Pr_inter_of_disjoint hPr (S := supp e) (T := T.biUnion supp) (dep e) ?_ ?_
      · intro r r' h
        refine propext (forall₂_congr fun f hf => not_congr (iff_of_eq (dep f r r' ?_)))
        exact fun v hv => h v (mem_biUnion.2 ⟨f, hf, hv⟩)
      · rw [disjoint_biUnion_right]
        intro f hf
        by_contra hc
        exact disjoint_left.1 hdisj hf (mem_filter.2 ⟨hT hf, hc⟩)
    rw [hind]
    refine mul_le_mul_of_nonneg_right ?_ (Pr_nonneg hPr _)
    have hsub : E ∩ Γ e = Γ e := inter_eq_right.2 (filter_subset _ _)
    have h12 : (1 : ℝ) / 2 ≤ ∏ f ∈ E ∩ Γ e, (1 - 2 * P f) := by
      rw [hsub]
      refine le_trans ?_ (one_sub_sum_le_prod (Γ e) (fun f => 2 * P f)
        (fun f _ => by linarith [hP0 f])
        (fun f hf => by linarith [hP4 f (mem_filter.1 hf).1]))
      rw [← mul_sum]
      linarith [hnbr e he]
    have := mul_le_mul_of_nonneg_left h12 (show 0 ≤ 2 * P e by linarith [hP0 e])
    linarith
  -- read off the colouring
  obtain ⟨r, hr⟩ : (avoid B E).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    rw [h] at hpos
    simp [Pr, Ex] at hpos
  have avSh : ∀ i ∈ Sh, r ∉ B (.inl i) := fun i hi => hr _ (inl_mem_disjSum.2 hi)
  have avLo : ∀ i ∈ Lo, r ∉ B (.inr (.inl i)) := fun i hi =>
    hr _ (inr_mem_disjSum.2 (inl_mem_disjSum.2 hi))
  have avPa : ∀ q ∈ Pa, r ∉ B (.inr (.inr (.inl q))) := fun q hq =>
    hr _ (inr_mem_disjSum.2 (inr_mem_disjSum.2 (inl_mem_disjSum.2 hq)))
  have avTi : ∀ q ∈ Ti, r ∉ B (.inr (.inr (.inr q))) := fun q hq =>
    hr _ (inr_mem_disjSum.2 (inr_mem_disjSum.2 (inr_mem_disjSum.2 hq)))
  let central : V → Prop := fun v => A ≤ (r v).val ∧ (r v).val < M - A
  let demF : V → Prop := fun v => central v ∧
    ∃ i ∈ Lo, i.2 = true ∧ v ∈ U i ∧ ∀ u ∈ U i, (r u).val ≤ (r v).val
  let demT : V → Prop := fun v => central v ∧
    ∃ i ∈ Lo, i.2 = false ∧ v ∈ U i ∧ ∀ u ∈ U i, (r v).val ≤ (r u).val
  classical
  let c : V → Bool := fun v => if v ∈ S then c0 v else
    if demF v then false else if demT v then true else decide ((r v).val < A)
  have cS : ∀ v ∈ S, c v = c0 v := fun v hv => ite_eq_left hv
  have clow : ∀ v ∉ S, (r v).val < A → c v = true := by
    intro v hv h
    have nc : ¬ central v := fun hc => absurd hc.1 (not_le.2 h)
    have d1 : ¬ demF v := fun d => nc d.1
    have d2 : ¬ demT v := fun d => nc d.1
    simp only [c, hv, d1, d2, ite_false, h, decide_true]
  have chigh : ∀ v ∉ S, M - A ≤ (r v).val → c v = false := by
    intro v hv h
    have nc : ¬ central v := fun hc => absurd hc.2 (not_lt.2 h)
    have d1 : ¬ demF v := fun d => nc d.1
    have d2 : ¬ demT v := fun d => nc d.1
    have h' : ¬ (r v).val < A := by omega
    simp only [c, hv, d1, d2, ite_false, h', decide_false]
  refine ⟨c, fun e he b => ?_⟩
  by_cases hsur : ∀ u ∈ e ∩ S, c0 u = b
  swap
  · push Not at hsur
    obtain ⟨u, hu, hne⟩ := hsur
    exact ⟨u, (mem_inter.1 hu).1, by rwa [cS u (mem_inter.1 hu).2]⟩
  have hiC : (e, b) ∈ C := by
    rw [hC, mem_filter, mem_product]
    exact ⟨⟨he, mem_univ _⟩, hsur⟩
  suffices h : ∃ u ∈ U (e, b), c u ≠ b by
    obtain ⟨u, hu, hne⟩ := h
    exact ⟨u, (mem_sdiff.1 hu).1, hne⟩
  by_cases hlong : (e ∩ S).card < k
  swap
  · have hi : (e, b) ∈ Sh := by
      rw [hSh]; exact mem_filter.2 ⟨hiC, not_lt.1 hlong⟩
    have hb : ¬ ∀ u ∈ U (e, b), r u ∈ if b then nothigh else notlow := avSh _ hi
    push Not at hb
    obtain ⟨u, hu, hmem⟩ := hb
    refine ⟨u, hu, ?_⟩
    have huS := hUnotS _ u hu
    cases b
    · have : (r u).val < A := by
        simpa [notlow] using hmem
      rw [clow u huS this]; decide
    · have : M - A ≤ (r u).val := by
        simpa [nothigh] using hmem
      rw [chigh u huS this]; decide
  have hi : (e, b) ∈ Lo := by
    rw [hLo]; exact mem_filter.2 ⟨hiC, hlong⟩
  have hb : ¬ ∀ u ∈ U (e, b), r u ∈ if b then low else high := avLo _ hi
  push Not at hb
  obtain ⟨u0, hu0, hmem⟩ := hb
  cases b
  · have h0 : (r u0).val < M - A := by
      simp [high] at hmem
      omega
    obtain ⟨v, hv, hmin⟩ := exists_min_image (U (e, false)) (fun u => (r u).val) ⟨u0, hu0⟩
    have hvS := hUnotS _ v hv
    have hvlt : (r v).val < M - A := (hmin u0 hu0).trans_lt h0
    refine ⟨v, hv, ?_⟩
    by_cases hvA : (r v).val < A
    · rw [clow v hvS hvA]; decide
    have hcen : central v := ⟨not_lt.1 hvA, hvlt⟩
    have dT : demT v := ⟨hcen, _, hi, rfl, hv, hmin⟩
    have dF : ¬ demF v := by
      rintro ⟨-, i, hiL, hib, hvi, hmax⟩
      have hint : U i ∩ U (e, false) = {v} := by
        refine eq_singleton_iff_unique_mem.2 ⟨mem_inter.2 ⟨hvi, hv⟩, fun u hu => ?_⟩
        obtain ⟨h1, h2⟩ := mem_inter.1 hu
        by_contra hne
        have e1 : r u = r v := Fin.ext (le_antisymm (hmax u h1) (hmin u h2))
        refine avTi (u, v) ?_ e1
        rw [hTi, mem_offDiag]
        exact ⟨mem_sdiff.2 ⟨mem_univ _, hUnotS _ u h1⟩,
          mem_sdiff.2 ⟨mem_univ _, hvS⟩, hne⟩
      refine avPa (i, ((e, false), v)) ?_ ⟨hcen, hmax, hmin⟩
      rw [hPa, mem_filter, mem_product, mem_product]
      exact ⟨⟨mem_filter.2 ⟨hiL, hib⟩, mem_filter.2 ⟨hi, rfl⟩, mem_univ _⟩, hint⟩
    have : c v = true := by simp only [c, hvS, dF, dT, ite_false, ite_true]
    rw [this]; decide
  · have h0 : A ≤ (r u0).val := by simpa [low] using hmem
    obtain ⟨v, hv, hmax⟩ := exists_max_image (U (e, true)) (fun u => (r u).val) ⟨u0, hu0⟩
    have hvS := hUnotS _ v hv
    have hvge : A ≤ (r v).val := h0.trans (hmax u0 hu0)
    refine ⟨v, hv, ?_⟩
    by_cases hvh : M - A ≤ (r v).val
    · rw [chigh v hvS hvh]; decide
    have dF : demF v := ⟨⟨hvge, not_le.1 hvh⟩, _, hi, rfl, hv, hmax⟩
    have : c v = false := by simp only [c, hvS, dF, ite_false, ite_true]
    rw [this]; decide

end PropertyB
