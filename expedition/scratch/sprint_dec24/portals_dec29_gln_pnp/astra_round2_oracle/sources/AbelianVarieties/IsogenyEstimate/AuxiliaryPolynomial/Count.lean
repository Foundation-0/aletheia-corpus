import Mathlib
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.X.GenericRelationBounds

section SimplexConeIntegral

variable {K : Type} [Field K]

noncomputable def ival (v : AddValuation K (WithTop ℤ)) (x : K) : ℤ := (v x).untopD 0

theorem valuation_eq_coe_intVal (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) :
    v x = (ival v x : WithTop ℤ) := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ((AddValuation.ne_top_iff v).mpr hx)
  rw [ival, ← hn, WithTop.untopD_coe]

theorem intVal_mul (v : AddValuation K (WithTop ℤ)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ival v (x * y) = ival v x + ival v y := by
  have h := v.map_mul x y
  rw [valuation_eq_coe_intVal v hx, valuation_eq_coe_intVal v hy, valuation_eq_coe_intVal v (mul_ne_zero hx hy)] at h
  exact_mod_cast h

theorem intVal_one (v : AddValuation K (WithTop ℤ)) : ival v 1 = 0 := by
  have h := valuation_eq_coe_intVal v one_ne_zero
  rw [AddValuation.map_one] at h
  exact_mod_cast h.symm

theorem intVal_inv (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) :
    ival v x⁻¹ = - ival v x := by
  have h := intVal_mul v hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, intVal_one] at h
  omega

theorem intVal_pow (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) (n : ℕ) :
    ival v (x ^ n) = n * ival v x := by
  induction n with
  | zero => simp [intVal_one]
  | succ n ih =>
    rw [pow_succ, intVal_mul v (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem intVal_div (v : AddValuation K (WithTop ℤ)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ival v (x / y) = ival v x - ival v y := by
  rw [div_eq_mul_inv, intVal_mul v hx (inv_ne_zero hy), intVal_inv v hy]
  ring

theorem intVal_add_of_lt (v : AddValuation K (WithTop ℤ)) {x y : K} (hx : x ≠ 0) (h : v x < v y) :
    x + y ≠ 0 ∧ ival v (x + y) = ival v x := by
  have e := AddValuation.map_add_eq_of_lt_left v h
  have hxy : x + y ≠ 0 := by
    intro h0
    rw [h0, AddValuation.map_zero] at e
    exact (AddValuation.ne_top_iff v).mpr hx e.symm
  refine ⟨hxy, ?_⟩
  rw [valuation_eq_coe_intVal v hxy, valuation_eq_coe_intVal v hx] at e
  exact_mod_cast e

theorem intVal_eq_one_of_valuation_eq_one (v : AddValuation K (WithTop ℤ)) {π : K} (h : v π = 1) :
    π ≠ 0 ∧ ival v π = 1 := by
  have hπ : π ≠ 0 := by
    rintro rfl
    rw [AddValuation.map_zero] at h
    exact WithTop.top_ne_coe h
  refine ⟨hπ, ?_⟩
  have e := valuation_eq_coe_intVal v hπ
  rw [h] at e
  exact_mod_cast e.symm

theorem val_eq_of_le (v1 v2 : AddValuation K (WithTop ℤ)) (π1 π2 : K) (h1 : v1 π1 = 1)
    (h2 : v2 π2 = 1) (H : ∀ a : K, 0 ≤ v2 a → 0 ≤ v1 a) : v1 = v2 := by
  obtain ⟨hπ1, e1⟩ := intVal_eq_one_of_valuation_eq_one v1 h1
  obtain ⟨hπ2, e2⟩ := intVal_eq_one_of_valuation_eq_one v2 h2
  have H' : ∀ a : K, a ≠ 0 → 0 ≤ ival v2 a → 0 ≤ ival v1 a := by
    intro a ha h
    have := H a (by rw [valuation_eq_coe_intVal v2 ha]; exact_mod_cast h)
    rw [valuation_eq_coe_intVal v1 ha] at this
    exact_mod_cast this
  have P : ∀ a : K, a ≠ 0 → 0 < ival v1 a → 0 < ival v2 a := by
    intro a ha h
    by_contra hc
    push Not at hc
    have := H' a⁻¹ (inv_ne_zero ha) (by rw [intVal_inv v2 ha]; omega)
    rw [intVal_inv v1 ha] at this
    omega
  have Z : ∀ y : K, y ≠ 0 → ival v2 y = 0 → ival v1 y = 0 := by
    intro y hy h
    have a1 := H' y hy (by omega)
    have a2 := H' y⁻¹ (inv_ne_zero hy) (by rw [intVal_inv v2 hy]; omega)
    rw [intVal_inv v1 hy] at a2
    omega
  have hπi : π2⁻¹ ≠ 0 := inv_ne_zero hπ2
  have hr : 0 < ival v2 π1 := P π1 hπ1 (by omega)
  have hs : 1 ≤ ival v1 π2 := by
    have h0 : 0 ≤ ival v1 π2 := H' π2 hπ2 (by omega)
    by_contra hc
    have hz : ival v1 π2 = 0 := by omega
    have hx0 : π1 * π2⁻¹ ^ ((ival v2 π1).toNat + 1) ≠ 0 := mul_ne_zero hπ1 (pow_ne_zero _ hπi)
    have hpos : 0 < ival v1 (π1 * π2⁻¹ ^ ((ival v2 π1).toNat + 1)) := by
      rw [intVal_mul v1 hπ1 (pow_ne_zero _ hπi), intVal_pow v1 hπi, intVal_inv v1 hπ2, e1, hz]
      simp
    have h3 := P _ hx0 hpos
    rw [intVal_mul v2 hπ1 (pow_ne_zero _ hπi), intVal_pow v2 hπi, intVal_inv v2 hπ2, e2] at h3
    have h4 : ((ival v2 π1).toNat : ℤ) = ival v2 π1 := Int.toNat_of_nonneg hr.le
    push_cast at h3
    omega
  have key : ∀ x : K, x ≠ 0 → ival v1 x = ival v2 x * ival v1 π2 := by
    intro x hx
    rcases le_or_gt 0 (ival v2 x) with hk | hk
    · have hy : x * π2⁻¹ ^ (ival v2 x).toNat ≠ 0 := mul_ne_zero hx (pow_ne_zero _ hπi)
      have h4 : ((ival v2 x).toNat : ℤ) = ival v2 x := Int.toNat_of_nonneg hk
      have := Z _ hy (by rw [intVal_mul v2 hx (pow_ne_zero _ hπi), intVal_pow v2 hπi, intVal_inv v2 hπ2, e2, h4]; ring)
      rw [intVal_mul v1 hx (pow_ne_zero _ hπi), intVal_pow v1 hπi, intVal_inv v1 hπ2, h4] at this
      linarith
    · have hy : x * π2 ^ (-ival v2 x).toNat ≠ 0 := mul_ne_zero hx (pow_ne_zero _ hπ2)
      have h4 : ((-ival v2 x).toNat : ℤ) = -ival v2 x := Int.toNat_of_nonneg (by omega)
      have := Z _ hy (by rw [intVal_mul v2 hx (pow_ne_zero _ hπ2), intVal_pow v2 hπ2, e2, h4]; ring)
      rw [intVal_mul v1 hx (pow_ne_zero _ hπ2), intVal_pow v1 hπ2, h4] at this
      linarith
  have hs1 : ival v1 π2 = 1 := by
    have := key π1 hπ1
    rw [e1] at this
    nlinarith
  refine AddValuation.ext fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [valuation_eq_coe_intVal v1 hx, valuation_eq_coe_intVal v2 hx, key x hx, hs1, mul_one]

theorem exists_sep (v1 v2 : AddValuation K (WithTop ℤ)) (π1 π2 : K) (h1 : v1 π1 = 1)
    (h2 : v2 π2 = 1) (hne : v1 ≠ v2) : ∃ x : K, x ≠ 0 ∧ ival v1 x < 0 ∧ 0 < ival v2 x := by
  have A : ∃ a : K, 0 ≤ v2 a ∧ v1 a < 0 := by
    by_contra hc
    push Not at hc
    exact hne (val_eq_of_le v1 v2 π1 π2 h1 h2 hc)
  have B : ∃ b : K, 0 ≤ v1 b ∧ v2 b < 0 := by
    by_contra hc
    push Not at hc
    exact hne (val_eq_of_le v2 v1 π2 π1 h2 h1 hc).symm
  obtain ⟨a, ha2, ha1⟩ := A
  obtain ⟨b, hb1, hb2⟩ := B
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha1
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb2
  rw [valuation_eq_coe_intVal v2 ha0] at ha2
  rw [valuation_eq_coe_intVal v1 ha0] at ha1
  rw [valuation_eq_coe_intVal v1 hb0] at hb1
  rw [valuation_eq_coe_intVal v2 hb0] at hb2
  norm_cast at ha2 ha1 hb1 hb2
  refine ⟨a / b, div_ne_zero ha0 hb0, ?_, ?_⟩ <;> rw [intVal_div _ ha0 hb0] <;> omega

theorem exists_approx {ι : Type} [DecidableEq ι] (nu : ι → AddValuation K (WithTop ℤ))
    (pi : ι → K) (hpi : ∀ j, nu j (pi j) = 1) (hinj : Function.Injective nu) (j : ι) :
    ∀ S : Finset ι, j ∉ S → ∃ x : K, x ≠ 0 ∧ ival (nu j) x < 0 ∧ ∀ i ∈ S, 0 < ival (nu i) x := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    obtain ⟨hp, e⟩ := intVal_eq_one_of_valuation_eq_one (nu j) (hpi j)
    refine ⟨(pi j)⁻¹, inv_ne_zero hp, ?_, by simp⟩
    rw [intVal_inv _ hp, e]
    norm_num
  | insert k S hkS ih =>
    intro hj
    have hjk : j ≠ k := fun h => hj (h ▸ Finset.mem_insert_self _ _)
    obtain ⟨a, ha0, haj, haS⟩ := ih (fun h => hj (Finset.mem_insert_of_mem h))
    obtain ⟨b, hb0, hbj, hbk⟩ :=
      exists_sep (nu j) (nu k) (pi j) (pi k) (hpi j) (hpi k) (fun h => hjk (hinj h))
    set n : ℕ := (∑ i ∈ S, |ival (nu i) b|).toNat + 1 with hn
    have hnb : ∀ i ∈ S, -ival (nu i) b < n := by
      intro i hi
      have h1 : |ival (nu i) b| ≤ ∑ i ∈ S, |ival (nu i) b| :=
        Finset.single_le_sum (f := fun i => |ival (nu i) b|) (fun i _ => abs_nonneg _) hi
      have h2 : (∑ i ∈ S, |ival (nu i) b|) ≤ ((∑ i ∈ S, |ival (nu i) b|).toNat : ℤ) :=
        Int.self_le_toNat _
      have h3 := neg_abs_le (ival (nu i) b)
      rw [hn]
      push_cast
      linarith
    have hn1 : (1 : ℤ) ≤ n := by rw [hn]; push_cast; omega
    have han : a ^ n ≠ 0 := pow_ne_zero _ ha0
    by_cases hka : 0 ≤ ival (nu k) a
    · refine ⟨a ^ n * b, mul_ne_zero han hb0, ?_, ?_⟩
      · rw [intVal_mul _ han hb0, intVal_pow _ ha0]
        nlinarith
      · intro i hi
        rw [intVal_mul _ han hb0, intVal_pow _ ha0]
        rcases Finset.mem_insert.mp hi with rfl | hi
        · nlinarith
        · have := haS i hi
          have := hnb i hi
          nlinarith
    · push Not at hka
      have big : ∀ i, ival (nu i) a < 0 → a ^ n + 1 ≠ 0 ∧ ival (nu i) (a ^ n + 1) = n * ival (nu i) a := by
        intro i hi
        have hlt : nu i (a ^ n) < nu i 1 := by
          rw [AddValuation.map_one, valuation_eq_coe_intVal _ han, intVal_pow _ ha0]
          exact_mod_cast (by nlinarith : (n : ℤ) * ival (nu i) a < 0)
        obtain ⟨h1, h2⟩ := intVal_add_of_lt (nu i) han hlt
        exact ⟨h1, by rw [h2, intVal_pow _ ha0]⟩
      have small : ∀ i ∈ S, ival (nu i) (a ^ n + 1) = 0 := by
        intro i hi
        have hlt : nu i 1 < nu i (a ^ n) := by
          rw [AddValuation.map_one, valuation_eq_coe_intVal _ han, intVal_pow _ ha0]
          have := haS i hi
          exact_mod_cast (by nlinarith : (0 : ℤ) < n * ival (nu i) a)
        obtain ⟨_, h2⟩ := intVal_add_of_lt (nu i) one_ne_zero hlt
        rw [add_comm, h2, intVal_one]
      obtain ⟨hd0, hdj⟩ := big j haj
      have hdk := (big k hka).2
      refine ⟨a ^ n * b / (a ^ n + 1), div_ne_zero (mul_ne_zero han hb0) hd0, ?_, ?_⟩
      · rw [intVal_div _ (mul_ne_zero han hb0) hd0, intVal_mul _ han hb0, intVal_pow _ ha0, hdj]
        linarith
      · intro i hi
        rw [intVal_div _ (mul_ne_zero han hb0) hd0, intVal_mul _ han hb0, intVal_pow _ ha0]
        rcases Finset.mem_insert.mp hi with rfl | hi
        · rw [hdk]; linarith
        · rw [small i hi]
          have := haS i hi
          have := hnb i hi
          nlinarith

end SimplexConeIntegral

end IsogenyEstimate.X.GenericRelationBounds

namespace IsogenyEstimate.X.GenericRelationBounds

section Poly

open Polynomial

variable {kap K : Type} [Field kap] [Field K] [Algebra kap K]

theorem val_aeval_nonneg (σ : K) (v : AddValuation K (WithTop ℤ))
    (h0 : ∀ c : kap, c ≠ 0 → v (algebraMap kap K c) = 0) (hs : 0 ≤ v σ) (p : kap[X]) :
    0 ≤ v (aeval σ p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact le_trans (le_min hp hq) (v.map_add _ _)
  | monomial n a =>
    rw [aeval_monomial, AddValuation.map_mul, AddValuation.map_pow]
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · rw [h0 a ha, zero_add]; exact nsmul_nonneg hs n

theorem val_eq_zero_of_not_dvd (σ : K) (v : AddValuation K (WithTop ℤ))
    (h0 : ∀ c : kap, c ≠ 0 → v (algebraMap kap K c) = 0) (hs : 0 ≤ v σ) {q f : kap[X]}
    (hq : Irreducible q) (hqv : 0 < v (aeval σ q)) (hf : ¬ q ∣ f) : v (aeval σ f) = 0 := by
  obtain ⟨u, w, huw⟩ := (hq.coprime_iff_not_dvd).mpr hf
  have e := congrArg (aeval σ) huw
  rw [map_add, map_mul, map_mul, map_one] at e
  refine le_antisymm ?_ (val_aeval_nonneg σ v h0 hs f)
  by_contra hlt
  push Not at hlt
  have h1 : 0 < v (aeval σ u * aeval σ q) := by
    rw [v.map_mul]
    exact lt_of_lt_of_le hqv (le_add_of_nonneg_left (val_aeval_nonneg σ v h0 hs u))
  have h2 : 0 < v (aeval σ w * aeval σ f) := by
    rw [v.map_mul]
    exact lt_of_lt_of_le hlt (le_add_of_nonneg_left (val_aeval_nonneg σ v h0 hs w))
  have h3 := v.map_lt_add h1 h2
  rw [e, v.map_one] at h3
  exact lt_irrefl _ h3

theorem aeval_ne_zero_of_tr {σ : K} (htr : Transcendental kap σ) {p : kap[X]} (hp : p ≠ 0) :
    aeval σ p ≠ 0 := fun h => hp (transcendental_iff.mp htr p h)

theorem intVal_aeval_pow_mul (σ : K) (htr : Transcendental kap σ) (v : AddValuation K (WithTop ℤ))
    (h0 : ∀ c : kap, c ≠ 0 → v (algebraMap kap K c) = 0) (hs : 0 ≤ v σ) {q : kap[X]}
    (hq : Irreducible q) (hqv : 0 < v (aeval σ q)) (n : ℕ) {f1 : kap[X]} (hf1 : f1 ≠ 0)
    (hnd : ¬ q ∣ f1) : ival v (aeval σ (q ^ n * f1)) = n * ival v (aeval σ q) := by
  have hq0 := aeval_ne_zero_of_tr htr hq.ne_zero
  have hf0 := aeval_ne_zero_of_tr htr hf1
  rw [map_mul, map_pow, intVal_mul v (pow_ne_zero _ hq0) hf0, intVal_pow v hq0]
  have h := val_eq_zero_of_not_dvd σ v h0 hs hq hqv hnd
  rw [valuation_eq_coe_intVal v hf0] at h
  have h' : ival v (aeval σ f1) = 0 := by exact_mod_cast h
  rw [h', add_zero]

theorem intVal_pos_of_valuation_pos (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) (h : 0 < v x) :
    0 < ival v x := by
  rw [valuation_eq_coe_intVal v hx] at h
  exact_mod_cast h

theorem sign_transfer (σ : K) (htr : Transcendental kap σ) (v1 v2 : AddValuation K (WithTop ℤ))
    (h01 : ∀ c : kap, c ≠ 0 → v1 (algebraMap kap K c) = 0) (hs1 : 0 ≤ v1 σ)
    (h02 : ∀ c : kap, c ≠ 0 → v2 (algebraMap kap K c) = 0) (hs2 : 0 ≤ v2 σ) {q : kap[X]}
    (hq : Irreducible q) (hq1 : 0 < v1 (aeval σ q)) (hq2 : 0 < v2 (aeval σ q)) {c : K}
    (hc : c ∈ IntermediateField.adjoin kap {σ}) (h : 0 ≤ v1 c) : 0 ≤ v2 c := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (F := kap) c).mp hc
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  obtain ⟨a, r1, hra, rfl⟩ := WfDvdMonoid.max_power_factor hr hq
  obtain ⟨b, s1, hsb, rfl⟩ := WfDvdMonoid.max_power_factor hs hq
  have hr1 : r1 ≠ 0 := by rintro rfl; exact hra (dvd_zero _)
  have hs1' : s1 ≠ 0 := by rintro rfl; exact hsb (dvd_zero _)
  have hR := aeval_ne_zero_of_tr htr hr
  have hS := aeval_ne_zero_of_tr htr hs
  have hq0 := aeval_ne_zero_of_tr htr hq.ne_zero
  have e1 := intVal_pos_of_valuation_pos v1 hq0 hq1
  have e2 := intVal_pos_of_valuation_pos v2 hq0 hq2
  rw [valuation_eq_coe_intVal v1 (div_ne_zero hR hS), intVal_div v1 hR hS,
    intVal_aeval_pow_mul σ htr v1 h01 hs1 hq hq1 a hr1 hra,
    intVal_aeval_pow_mul σ htr v1 h01 hs1 hq hq1 b hs1' hsb] at h
  rw [valuation_eq_coe_intVal v2 (div_ne_zero hR hS), intVal_div v2 hR hS,
    intVal_aeval_pow_mul σ htr v2 h02 hs2 hq hq2 a hr1 hra,
    intVal_aeval_pow_mul σ htr v2 h02 hs2 hq hq2 b hs1' hsb]
  have h' : (0 : ℤ) ≤ a * ival v1 (aeval σ q) - b * ival v1 (aeval σ q) := by exact_mod_cast h
  have hab : (b : ℤ) ≤ a := by
    by_contra hc
    push Not at hc
    nlinarith
  have : (0 : ℤ) ≤ a * ival v2 (aeval σ q) - b * ival v2 (aeval σ q) := by nlinarith
  exact_mod_cast this

end Poly

end IsogenyEstimate.X.GenericRelationBounds

namespace IsogenyEstimate.X.GenericRelationBounds

section Count

open Polynomial

variable {kap K : Type} [Field kap] [Field K] [Algebra kap K]

theorem val_prod_zero (σ : K) (v : AddValuation K (WithTop ℤ)) (s : Multiset kap[X])
    (h : ∀ q ∈ s, v (aeval σ q) = 0) : v (aeval σ s.prod) = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, map_mul, v.map_mul, h a (Multiset.mem_cons_self _ _),
      ih (fun q hq => h q (Multiset.mem_cons_of_mem hq)), add_zero]

theorem card_group_le (σ : K) (htr : Transcendental kap σ)
    [FiniteDimensional (IntermediateField.adjoin kap {σ}) K]
    {ι : Type} [Fintype ι] [DecidableEq ι] (nu : ι → AddValuation K (WithTop ℤ)) (pi : ι → K)
    (hP : ∀ j, IsogenyEstimate.G.IsPrimeVal (κ := kap) σ (nu j) (pi j)) (hinj : Function.Injective nu)
    {q : kap[X]} (hq : Irreducible q) (G : Finset ι) (hG : ∀ j ∈ G, 0 < nu j (aeval σ q)) :
    G.card ≤ Module.finrank (IntermediateField.adjoin kap {σ}) K := by
  classical
  set L := IntermediateField.adjoin kap {σ} with hL
  have hx : ∀ j, ∃ x : K, x ≠ 0 ∧ ival (nu j) x < 0 ∧
      ∀ i ∈ Finset.univ.erase j, 0 < ival (nu i) x :=
    fun j => exists_approx nu pi (fun j => (hP j).2.2) hinj j _ (Finset.notMem_erase j _)
  choose x hx0 hxj hxi using hx
  have li : LinearIndependent L (fun j : G => x j.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    by_contra hj
    set T := Finset.univ.filter (fun i : G => g i ≠ 0) with hT
    obtain ⟨j0, hj0T, hmin⟩ := Finset.exists_min_image T (fun i => ival (nu j.1) (g i : K))
      ⟨j, by simp [hT, hj]⟩
    have hgj0 : g j0 ≠ 0 := (Finset.mem_filter.mp hj0T).2
    have hgj0K : (g j0 : K) ≠ 0 := by simpa using hgj0
    have hcoef : ∀ i : G, 0 ≤ nu j0.1 ((g i : K) / (g j0 : K)) := by
      intro i
      by_cases hgi : g i = 0
      · simp [hgi]
      have hgiK : (g i : K) ≠ 0 := by simpa using hgi
      have hmi := hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgi⟩)
      have h1 : 0 ≤ nu j.1 ((g i : K) / (g j0 : K)) := by
        rw [valuation_eq_coe_intVal _ (div_ne_zero hgiK hgj0K), intVal_div _ hgiK hgj0K]
        exact_mod_cast sub_nonneg.mpr hmi
      exact sign_transfer σ htr (nu j.1) (nu j0.1) (hP j.1).1 (hP j.1).2.1 (hP j0.1).1
        (hP j0.1).2.1 hq (hG j.1 j.2) (hG j0.1 j0.2) (L.div_mem (g i).2 (g j0).2) h1
    have hsum0 : ∑ i : G, (g i : K) * x i.1 = 0 := by
      simpa [Algebra.smul_def, IntermediateField.algebraMap_apply] using hg
    have hsum : ∑ i : G, ((g i : K) / (g j0 : K)) * x i.1 = 0 := by
      calc ∑ i : G, ((g i : K) / (g j0 : K)) * x i.1
          = (g j0 : K)⁻¹ * ∑ i : G, (g i : K) * x i.1 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [div_eq_mul_inv]
            ring
        _ = 0 := by rw [hsum0, mul_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0), div_self hgj0K, one_mul] at hsum
    have hneg : nu j0.1 (x j0.1) < 0 := by
      rw [valuation_eq_coe_intVal _ (hx0 j0.1)]
      exact_mod_cast hxj j0.1
    have hlt : nu j0.1 (x j0.1) <
        nu j0.1 (∑ i ∈ Finset.univ.erase j0, ((g i : K) / (g j0 : K)) * x i.1) := by
      apply AddValuation.map_lt_sum _ ((AddValuation.ne_top_iff _).mpr (hx0 j0.1))
      intro i hi
      have hij : i.1 ≠ j0.1 := fun h => (Finset.ne_of_mem_erase hi) (Subtype.ext h)
      rw [AddValuation.map_mul]
      have hpos : 0 < nu j0.1 (x i.1) := by
        rw [valuation_eq_coe_intVal _ (hx0 i.1)]
        exact_mod_cast hxi i.1 j0.1 (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩)
      calc nu j0.1 (x j0.1) < 0 := hneg
        _ < nu j0.1 (x i.1) := hpos
        _ ≤ _ := le_add_of_nonneg_left (hcoef i)
    have e := AddValuation.map_add_eq_of_lt_left _ hlt
    rw [hsum, AddValuation.map_zero] at e
    exact (AddValuation.ne_top_iff _).mpr (hx0 j0.1) e.symm
  have := li.fintype_card_le_finrank
  simpa using this

theorem x1a_main : IsogenyEstimate.X.X1a := by
  intro kap K _ _ _ _ σ htr hfin N ρ dN hN hdeg hρ ι _ nu pi hinj hP hpos
  classical
  set T := (UniqueFactorizationMonoid.normalizedFactors N).toFinset with hT
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hN
  have hex : ∀ j, ∃ q ∈ T, 0 < nu j (aeval σ q) := by
    intro j
    by_contra hc
    push Not at hc
    have hz : ∀ q ∈ UniqueFactorizationMonoid.normalizedFactors N, nu j (aeval σ q) = 0 :=
      fun q hq => le_antisymm (hc q (Multiset.mem_toFinset.mpr hq))
        (val_aeval_nonneg σ (nu j) (hP j).1 (hP j).2.1 q)
    have hprod := val_prod_zero σ (nu j) _ hz
    obtain ⟨r, hr, hCr⟩ := Polynomial.isUnit_iff.mp u.isUnit
    have hu0 : nu j (aeval σ (u : kap[X])) = 0 := by
      rw [← hCr, aeval_C]
      exact (hP j).1 r hr.ne_zero
    have h := hpos j
    rw [← hu, map_mul, AddValuation.map_mul, hprod, hu0, add_zero] at h
    exact lt_irrefl _ h
  choose f hfT hfpos using hex
  have hcard := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := T) (f := f)
    (fun j _ => hfT j)
  have hgrp : ∀ q ∈ T, (Finset.univ.filter (fun j => f j = q)).card ≤ ρ := by
    intro q hq
    refine (card_group_le σ htr nu pi hP hinj
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor q (Multiset.mem_toFinset.mp hq))
      _ ?_).trans hρ
    intro j hj
    rw [← (Finset.mem_filter.mp hj).2]
    exact hfpos j
  have hTc : T.card ≤ dN := by
    refine (Multiset.toFinset_card_le _).trans (le_trans ?_ hdeg)
    have hdeg' : N.natDegree = (Multiset.map Polynomial.natDegree
        (UniqueFactorizationMonoid.normalizedFactors N)).sum := by
      rw [← Polynomial.natDegree_multiset_prod _
        (UniqueFactorizationMonoid.zero_notMem_normalizedFactors N)]
      exact Polynomial.natDegree_eq_of_degree_eq
        (Polynomial.degree_eq_degree_of_associated ⟨u, hu⟩).symm
    rw [hdeg']
    have := Multiset.card_nsmul_le_sum
      (s := Multiset.map Polynomial.natDegree (UniqueFactorizationMonoid.normalizedFactors N))
      (a := 1) (by
        intro d hd
        obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hd
        exact (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq).natDegree_pos)
    simpa using this
  calc Fintype.card ι = (Finset.univ : Finset ι).card := Finset.card_univ.symm
    _ = _ := hcard
    _ ≤ T.card • ρ := Finset.sum_le_card_nsmul _ _ _ hgrp
    _ ≤ dN * ρ := by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ hTc

end Count

end IsogenyEstimate.X.GenericRelationBounds

namespace IsogenyEstimate.X

theorem X1a_holds : X1a := GenericRelationBounds.x1a_main

end IsogenyEstimate.X
