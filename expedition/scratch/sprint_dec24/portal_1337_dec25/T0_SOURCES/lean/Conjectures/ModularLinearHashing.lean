import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Modular linear hashing in small prime universes

Formalization of `results/modular-linear-hashing/proof.md`.
-/

namespace ModularLinearHashing

open Finset

variable {p : ℕ} [Fact p.Prime]

/-- `R_L(d)`: the largest number of keys on an `L`-term progression of step `d`. -/
def R (A : Finset (ZMod p)) (L : ℕ) (d : ZMod p) : ℕ :=
  univ.sup fun x : ZMod p => (A ∩ (range L).image fun i : ℕ => x + (i : ZMod p) * d).card

omit [Fact p.Prime] in
lemma card_fiber_pairs {α β γ : Type*} [DecidableEq γ] [Fintype γ]
    (s : Finset α) (t : Finset β) (f : α → γ) (g : β → γ) :
    ((s ×ˢ t).filter fun q => f q.1 = g q.2).card =
      ∑ z, (s.filter fun a => f a = z).card * (t.filter fun b => g b = z).card := by
  rw [card_eq_sum_card_fiberwise (f := fun q : α × β => f q.1) (t := univ)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun z _ => ?_
  rw [← card_product]
  congr 1
  ext ⟨a, b⟩
  simp only [mem_filter, mem_product]
  constructor
  · rintro ⟨⟨⟨ha, hb⟩, h⟩, hz⟩
    exact ⟨⟨ha, hz⟩, hb, h ▸ hz⟩
  · rintro ⟨⟨ha, hz⟩, hb, hz'⟩
    exact ⟨⟨⟨ha, hb⟩, hz.trans hz'.symm⟩, hz⟩

lemma natCast_injOn {T : ℕ} (hT : T ≤ p) :
    Set.InjOn (fun i : ℕ => (i : ZMod p)) (range T : Set ℕ) := by
  intro i hi j hj h
  simp only [coe_range, Set.mem_Iio] at hi hj
  have h' := (ZMod.natCast_eq_natCast_iff' i j p).1 h
  rwa [Nat.mod_eq_of_lt (lt_of_lt_of_le hi hT), Nat.mod_eq_of_lt (lt_of_lt_of_le hj hT)] at h'

/-- The second moment estimate for representation counts. -/
lemma second_moment (A D : Finset (ZMod p)) (γ l : ZMod p) (s : ZMod p → ZMod p)
    (T : ℕ) (hT : T ≤ p) (hγ : γ ≠ 0) (hl : l ≠ 0) :
    ∑ d ∈ D, ∑ z, ((A ×ˢ range T).filter
        fun q => γ * q.1 + s d + (q.2 : ZMod p) * (l * d) = z).card ^ 2 ≤
      D.card * (A.card * T) + A.card ^ 2 * (T * T - T) := by
  set P := A ×ˢ range T with hP
  set f : ZMod p → ZMod p × ℕ → ZMod p :=
    fun d q => γ * q.1 + s d + (q.2 : ZMod p) * (l * d) with hf
  have h1 : ∀ d, ∑ z, (P.filter fun q => f d q = z).card ^ 2 =
      ((P ×ˢ P).filter fun q => f d q.1 = f d q.2).card := by
    intro d
    rw [card_fiber_pairs]
    exact sum_congr rfl fun z _ => sq _
  have h2 : ∀ d, ((P ×ˢ P).filter fun q => f d q.1 = f d q.2).card ≤
      A.card * T + ((P ×ˢ P).filter fun q => f d q.1 = f d q.2 ∧ q.1.2 ≠ q.2.2).card := by
    intro d
    rw [← card_filter_add_card_filter_not
      (s := (P ×ˢ P).filter fun q => f d q.1 = f d q.2) (fun q => q.1.2 ≠ q.2.2), add_comm]
    refine Nat.add_le_add ?_ (le_of_eq (by rw [filter_filter]))
    have : A.card * T = P.card := by rw [hP, card_product, card_range]
    rw [this]
    refine card_le_card_of_injOn Prod.fst (fun q hq => ?_) ?_
    · simp only [coe_filter, mem_filter, mem_product, Set.mem_ofPred_eq] at hq ⊢
      exact hq.1.1.1
    · have key : ∀ q ∈ ((P ×ˢ P).filter fun q => f d q.1 = f d q.2).filter
          (fun q => ¬q.1.2 ≠ q.2.2), q.1 = q.2 := by
        intro q hq
        simp only [mem_filter, not_not] at hq
        obtain ⟨⟨_, he⟩, ht⟩ := hq
        simp only [hf, ht] at he
        have := mul_left_cancel₀ hγ (add_right_cancel (add_right_cancel he))
        exact Prod.ext this ht
      intro q hq q' hq' h
      exact Prod.ext h (by rw [← key q hq, ← key q' hq', h])
  have h3 : ∑ d ∈ D, ((P ×ˢ P).filter fun q => f d q.1 = f d q.2 ∧ q.1.2 ≠ q.2.2).card ≤
      A.card ^ 2 * (T * T - T) := by
    have : A.card ^ 2 * (T * T - T) = ((A ×ˢ A) ×ˢ (range T).offDiag).card := by
      rw [card_product, card_product, offDiag_card, card_range, sq]
    rw [this, ← card_sigma]
    refine card_le_card_of_injOn (fun q => ((q.2.1.1, q.2.2.1), (q.2.1.2, q.2.2.2))) ?_ ?_
    · rintro ⟨d, q⟩ hq
      simp only [coe_sigma, Set.mem_sigma_iff, coe_filter, mem_product, Set.mem_ofPred_eq,
        hP] at hq
      simp only [coe_product, Set.mem_prod, mem_coe, mem_offDiag]
      exact ⟨⟨hq.2.1.1.1, hq.2.1.2.1⟩, hq.2.1.1.2, hq.2.1.2.2, hq.2.2.2⟩
    · rintro ⟨d, ⟨b, t⟩, ⟨b', t'⟩⟩ hq ⟨e, ⟨c, u⟩, ⟨c', u'⟩⟩ hq' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
      simp only [coe_sigma, Set.mem_sigma_iff, coe_filter, mem_product, Set.mem_ofPred_eq,
        hP] at hq hq'
      obtain ⟨_, ⟨⟨_, ht⟩, _, ht'⟩, he, hne⟩ := hq
      obtain ⟨_, _, he', _⟩ := hq'
      have hsub : (t : ZMod p) - (t' : ZMod p) ≠ 0 :=
        sub_ne_zero.2 fun h => hne (natCast_injOn hT (mem_coe.2 ht) (mem_coe.2 ht') h)
      simp only [hf] at he he'
      have : ((t : ZMod p) - t') * l * (d - e) = 0 := by linear_combination he - he'
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd h0 (mul_ne_zero hsub hl)
      · rw [sub_eq_zero] at h0
        subst h0
        rfl
  calc ∑ d ∈ D, ∑ z, (P.filter fun q => f d q = z).card ^ 2
      ≤ ∑ d ∈ D, (A.card * T +
          ((P ×ˢ P).filter fun q => f d q.1 = f d q.2 ∧ q.1.2 ≠ q.2.2).card) :=
        sum_le_sum fun d _ => (h1 d).le.trans (h2 d)
    _ ≤ D.card * (A.card * T) + A.card ^ 2 * (T * T - T) := by
        rw [sum_add_distrib, sum_const, smul_eq_mul]
        exact Nat.add_le_add_left h3 _

/-- Inequality (4): the common-neighbor estimate. -/
lemma common_neighbor (A D : Finset (ZMod p)) (x : ZMod p → ZMod p) (I : ZMod p → Finset ℕ)
    (L : ℕ) (hL : 0 < L) (h2L : 2 * L ≤ p) (hI : ∀ d ∈ D, I d ⊆ range L)
    (l : ZMod p) (hl0 : l ≠ 0) (hl1 : l ≠ 1) :
    ∑ d ∈ D, ∑ i ∈ I d, (A.filter fun b =>
        (1 - l) * (x d + (i : ZMod p) * d) + l * b ∈ A).card ≤
      2 * A.card * (D.card + A.card * L) := by
  have h1l : (1 : ZMod p) - l ≠ 0 := sub_ne_zero.2 (Ne.symm hl1)
  set F : ZMod p → ZMod p → ℕ := fun d z => ((A ×ˢ range L).filter
    fun q => 1 * q.1 + 0 + (q.2 : ZMod p) * ((1 - l) * d) = z).card with hF
  set V : ZMod p → ZMod p → ℕ := fun d z => ((A ×ˢ range (2 * L)).filter
    fun q => l * q.1 + (1 - l) * x d + (q.2 : ZMod p) * ((1 - l) * d) = z).card with hV
  set N := ∑ d ∈ D, ∑ i ∈ I d, (A.filter fun b =>
    (1 - l) * (x d + (i : ZMod p) * d) + l * b ∈ A).card with hN
  have hstep : ∀ d ∈ D, (∑ i ∈ I d, (A.filter fun b =>
      (1 - l) * (x d + (i : ZMod p) * d) + l * b ∈ A).card) * L ≤ ∑ z, F d z * V d z := by
    intro d hd
    rw [hF, hV]
    dsimp only
    rw [← card_fiber_pairs, sum_mul]
    have : ∀ i, (A.filter fun b => (1 - l) * (x d + (i : ZMod p) * d) + l * b ∈ A).card * L
        = ((A.filter fun b => (1 - l) * (x d + (i : ZMod p) * d) + l * b ∈ A) ×ˢ
          range L).card := fun i => by rw [card_product, card_range]
    simp only [this]
    rw [← card_sigma]
    refine card_le_card_of_injOn (fun q =>
      (((1 - l) * (x d + (q.1 : ZMod p) * d) + l * q.2.1, q.2.2), (q.2.1, q.1 + q.2.2))) ?_ ?_
    · rintro ⟨i, b, j⟩ hq
      simp only [coe_sigma, Set.mem_sigma_iff, coe_product, Set.mem_prod, coe_filter,
        Set.mem_ofPred_eq, mem_coe, mem_range] at hq
      obtain ⟨hi, ⟨hb, hc⟩, hj⟩ := hq
      have hiL := mem_range.1 (hI d hd hi)
      simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq]
      refine ⟨⟨⟨hc, hj⟩, hb, by omega⟩, ?_⟩
      push_cast
      ring
    · rintro ⟨i, b, j⟩ _ ⟨i', b', j'⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨_, rfl⟩, rfl, h⟩ := h
      obtain rfl : i = i' := by omega
      rfl
  have hLN : N * L ≤ ∑ q ∈ D ×ˢ univ, F q.1 q.2 * V q.1 q.2 := by
    rw [hN, sum_mul, sum_product]
    exact sum_le_sum hstep
  have hFF : ∑ q ∈ D ×ˢ univ, F q.1 q.2 ^ 2 ≤ A.card * L * (D.card + A.card * L) := by
    rw [sum_product]
    refine (second_moment A D 1 (1 - l) (fun _ => 0) L (by omega) one_ne_zero h1l).trans ?_
    have : A.card ^ 2 * (L * L - L) ≤ A.card ^ 2 * (L * L) :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    refine (Nat.add_le_add_left this _).trans (le_of_eq (by ring))
  have hVV : ∑ q ∈ D ×ˢ univ, V q.1 q.2 ^ 2 ≤
      2 * (A.card * L) * (D.card + 2 * (A.card * L)) := by
    rw [sum_product]
    refine (second_moment A D l (1 - l) (fun d => (1 - l) * x d) (2 * L) h2L hl0 h1l).trans ?_
    have : A.card ^ 2 * (2 * L * (2 * L) - 2 * L) ≤ A.card ^ 2 * (2 * L * (2 * L)) :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    refine (Nat.add_le_add_left this _).trans (le_of_eq (by ring))
  have hCS := sum_mul_sq_le_sq_mul_sq (R := ℕ) (D ×ˢ univ) (fun q => F q.1 q.2)
    (fun q => V q.1 q.2)
  have hsq : (N * L) ^ 2 ≤ (2 * A.card * (D.card + A.card * L) * L) ^ 2 := by
    refine (Nat.pow_le_pow_left hLN 2).trans (hCS.trans
      ((Nat.mul_le_mul hFF hVV).trans ?_))
    have h4 : 2 * (D.card + 2 * (A.card * L)) ≤ 4 * (D.card + A.card * L) := by omega
    calc A.card * L * (D.card + A.card * L) *
          (2 * (A.card * L) * (D.card + 2 * (A.card * L)))
        = (A.card * L) ^ 2 * (D.card + A.card * L) * (2 * (D.card + 2 * (A.card * L))) := by
          ring
      _ ≤ (A.card * L) ^ 2 * (D.card + A.card * L) * (4 * (D.card + A.card * L)) :=
          Nat.mul_le_mul_left _ h4
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right ((Nat.pow_le_pow_iff_left two_ne_zero).1 hsq) hL

/-- The sum of `gcd` over a square. -/
lemma sum_gcd_le (N : ℕ) :
    ((∑ t ∈ Ioc 0 N, ∑ u ∈ Ioc 0 N, Nat.gcd t u : ℕ) : ℝ) ≤
      (N : ℝ) ^ 2 * (1 + Real.log N) := by
  have h1 : ∑ t ∈ Ioc 0 N, ∑ u ∈ Ioc 0 N, Nat.gcd t u ≤
      ∑ g ∈ Ioc 0 N, (N / g) * (N / g) * g := by
    have hterm : ∀ t ∈ Ioc 0 N, ∀ u ∈ Ioc 0 N, Nat.gcd t u ≤
        ∑ g ∈ Ioc 0 N, (if g ∣ t then 1 else 0) * (if g ∣ u then 1 else 0) * g := by
      intro t ht u _
      rw [mem_Ioc] at ht
      have hg : Nat.gcd t u ∈ Ioc 0 N := mem_Ioc.2
        ⟨Nat.gcd_pos_of_pos_left _ ht.1, (Nat.le_of_dvd ht.1 (Nat.gcd_dvd_left _ _)).trans ht.2⟩
      refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) hg)
      simp [Nat.gcd_dvd_left, Nat.gcd_dvd_right]
    refine (sum_le_sum fun t ht => sum_le_sum fun u hu => hterm t ht u hu).trans (le_of_eq ?_)
    rw [sum_congr rfl fun t _ => sum_comm, sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [← Nat.Ioc_filter_dvd_card_eq_div N g, card_filter, sum_mul_sum, sum_mul]
    exact sum_congr rfl fun t _ => (sum_mul _ _ _).symm
  have h2 : ∀ g ∈ Ioc 0 N, (((N / g) * (N / g) * g : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 * (g : ℝ)⁻¹ := by
    intro g hg
    have hg0 : (0 : ℝ) < g := by exact_mod_cast (mem_Ioc.1 hg).1
    have h := Nat.cast_div_le (α := ℝ) (m := N) (n := g)
    rw [Nat.cast_mul, Nat.cast_mul]
    calc ((N / g : ℕ) : ℝ) * ((N / g : ℕ) : ℝ) * g ≤ (N / g : ℝ) * (N / g : ℝ) * g := by
          gcongr
      _ = (N : ℝ) ^ 2 * (g : ℝ)⁻¹ := by field_simp
  have h3 : (∑ g ∈ Ioc 0 N, (g : ℝ)⁻¹) ≤ 1 + Real.log N := by
    have h := harmonic_le_one_add_log N
    rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h
    simp only [Rat.cast_inv, Rat.cast_natCast] at h
    have : Icc 1 N = Ioc 0 N := by
      ext; simp only [mem_Icc, mem_Ioc]; omega
    rwa [this] at h
  calc ((∑ t ∈ Ioc 0 N, ∑ u ∈ Ioc 0 N, Nat.gcd t u : ℕ) : ℝ)
      ≤ ((∑ g ∈ Ioc 0 N, (N / g) * (N / g) * g : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ ∑ g ∈ Ioc 0 N, (N : ℝ) ^ 2 * (g : ℝ)⁻¹ := by
        rw [Nat.cast_sum]; exact sum_le_sum h2
    _ ≤ _ := by
        rw [← mul_sum]; exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)

/-- Residue classes modulo `t` of a set of indices. -/
def cls (S : Finset ℕ) (t r : ℕ) : Finset ℕ := S.filter fun i => i % t = r

/-- Points in classes of size at most two cost at most `2t`. -/
lemma large_classes (S : Finset ℕ) (t : ℕ) (ht : 0 < t) :
    S.card ≤ 2 * t + ∑ r ∈ (range t).filter (fun r => 3 ≤ (cls S t r).card),
      (cls S t r).card := by
  have h : S.card = ∑ r ∈ range t, (cls S t r).card :=
    card_eq_sum_card_fiberwise (f := fun i => i % t)
      (fun i _ => mem_coe.2 (mem_range.2 (Nat.mod_lt _ ht)))
  rw [h, ← sum_filter_add_sum_filter_not (range t) (fun r => 3 ≤ (cls S t r).card), add_comm]
  refine Nat.add_le_add_right ?_ _
  refine (sum_le_card_nsmul _ _ 2 fun r hr => ?_).trans ?_
  · have := (mem_filter.1 hr).2
    omega
  · rw [smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left _ ((card_filter_le _ _).trans_eq (card_range t))

/-- Two progressions of steps `d` and `(t/u)d` meet at most `gcd t u` classes modulo `t`. -/
lemma meet_card_le (x y d e : ZMod p) (t u L K : ℕ) (S : Finset ℕ) (hS : S ⊆ range L)
    (ht : 0 < t) (hu : 0 < u) (htK : 8 * t ≤ K) (huK : 8 * u ≤ K) (hKL : K * L ≤ 2 * p)
    (hd : d ≠ 0) (he : (u : ZMod p) * e = (t : ZMod p) * d) :
    ((range t).filter fun r => ∃ i ∈ cls S t r, ∃ k < L,
      x + (i : ZMod p) * d = y + (k : ZMod p) * e).card ≤ Nat.gcd t u := by
  set Q := (range t).filter fun r => ∃ i ∈ cls S t r, ∃ k < L,
      x + (i : ZMod p) * d = y + (k : ZMod p) * e with hQ
  rcases Q.eq_empty_or_nonempty with h | ⟨r₀, hr₀⟩
  · simp [h]
  set g := Nat.gcd t u with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ ht
  set m := t / g with hm
  have hmg : m * g = t := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hm0 : 0 < m := Nat.pos_of_mul_pos_right (hmg ▸ ht)
  have key : ∀ r ∈ Q, r % m = r₀ % m := by
    intro r hr
    rw [hQ, mem_filter] at hr hr₀
    obtain ⟨_, i, hi, k, hk, h1⟩ := hr
    obtain ⟨_, i₀, hi₀, k₀, hk₀, h0⟩ := hr₀
    rw [cls, mem_filter] at hi hi₀
    have hiL := mem_range.1 (hS hi.1)
    have hi₀L := mem_range.1 (hS hi₀.1)
    have hmod : (((u : ℤ) * ((i : ℤ) - i₀) - (t : ℤ) * ((k : ℤ) - k₀) : ℤ) : ZMod p) = 0 := by
      have : d * ((u : ZMod p) * ((i : ZMod p) - i₀) - t * ((k : ZMod p) - k₀)) = 0 := by
        linear_combination (u : ZMod p) * (h1 - h0) + ((k : ZMod p) - k₀) * he
      push_cast
      exact (mul_eq_zero.1 this).resolve_left hd
    have hz : (u : ℤ) * ((i : ℤ) - i₀) - (t : ℤ) * ((k : ℤ) - k₀) = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hmod) ?_
      have hL : 0 < L := by omega
      have hb : ∀ a b : ℕ, a < L → b < L → |(a : ℤ) - b| ≤ (L : ℤ) - 1 := by
        intro a b ha hb
        rw [abs_le]
        omega
      have h1' := hb i i₀ hiL hi₀L
      have h2' := hb k k₀ hk hk₀
      have h3 : |(u : ℤ) * ((i : ℤ) - i₀) - (t : ℤ) * ((k : ℤ) - k₀)| ≤
          (u + t : ℤ) * ((L : ℤ) - 1) := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast, add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left h1' (by positivity))
          (mul_le_mul_of_nonneg_left h2' (by positivity))
      refine h3.trans_lt ?_
      have h4 : 4 * (u + t) ≤ K := by omega
      have h5 : (u + t) * L < p := by
        have h6 : 4 * (u + t) * L ≤ 2 * p := (Nat.mul_le_mul_right _ h4).trans hKL
        have h7 : 4 * (u + t) * L = 4 * ((u + t) * L) := by ring
        have := (Fact.out : p.Prime).pos
        omega
      have h8 : (u + t : ℤ) * (L : ℤ) < (p : ℤ) := by exact_mod_cast h5
      have h9 : (0 : ℤ) ≤ (u : ℤ) + t := by positivity
      nlinarith
    have hdvd : (m : ℤ) ∣ (i : ℤ) - i₀ := by
      have h1'' : (m : ℤ) ∣ ((u / g : ℕ) : ℤ) * ((i : ℤ) - i₀) := by
        refine ⟨(k : ℤ) - k₀, ?_⟩
        have hug : u / g * g = u := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
        refine mul_left_cancel₀ (show (g : ℤ) ≠ 0 by exact_mod_cast hg0.ne') ?_
        have e1 : (g : ℤ) * ((u / g : ℕ) : ℤ) = u := by rw [mul_comm]; exact_mod_cast hug
        have e2 : (g : ℤ) * (m : ℤ) = t := by rw [mul_comm]; exact_mod_cast hmg
        rw [← mul_assoc, ← mul_assoc, e1, e2]
        linarith
      have hco : Nat.Coprime m (u / g) := Nat.coprime_div_gcd_div_gcd hg0
      exact Int.dvd_of_dvd_mul_right_of_gcd_one h1''
        (by rw [Int.gcd_natCast_natCast]; exact hco)
    have hii : i₀ % m = i % m := Nat.modEq_iff_dvd.2 hdvd
    have hmt : m ∣ t := ⟨g, hmg.symm⟩
    rw [← hi.2, ← hi₀.2, Nat.mod_mod_of_dvd _ hmt, Nat.mod_mod_of_dvd _ hmt, hii]
  have hsub : Q ⊆ (range g).image fun j => r₀ % m + m * j := by
    intro r hr
    have hrt : r < t := mem_range.1 (mem_filter.1 hr).1
    refine mem_image.2 ⟨r / m, mem_range.2 ?_, ?_⟩
    · exact Nat.div_lt_of_lt_mul (hmg.symm ▸ hrt)
    · rw [← key r hr, Nat.mod_add_div]
  exact (card_le_card hsub).trans (card_image_le.trans (card_range g).le)

/-- Summing weights bounded by one on each fibre. -/
lemma sum_inv_le_card_image {α β : Type*} [DecidableEq β] (E : Finset α) (f : α → β)
    (W : α → ℕ) (τ : α → ℕ)
    (hinj : ∀ a ∈ E, ∀ b ∈ E, f a = f b → τ a = τ b → a = b)
    (hW : ∀ a ∈ E, ((E.filter fun b => f b = f a).image τ).card ≤ W a) :
    ∑ a ∈ E, ((W a : ℝ))⁻¹ ≤ (E.image f).card := by
  rw [← sum_fiberwise_of_maps_to (g := f) (t := E.image f) fun a ha => mem_image_of_mem f ha]
  refine (sum_le_card_nsmul _ _ (1 : ℝ) fun s hs => ?_).trans_eq (by simp)
  set F := E.filter fun a => f a = s with hF
  have hcard : (F.image τ).card = F.card := by
    refine card_image_of_injOn fun a ha b hb h => ?_
    rw [hF, coe_filter] at ha hb
    exact hinj a ha.1 b hb.1 (ha.2.trans hb.2.symm) h
  have : ∀ a ∈ F, ((W a : ℝ))⁻¹ ≤ (F.card : ℝ)⁻¹ := by
    intro a ha
    have haE := (mem_filter.1 ha)
    have h := hW a haE.1
    rw [haE.2, ← hF, hcard] at h
    have h0 : (0 : ℝ) < F.card := by exact_mod_cast card_pos.2 ⟨a, ha⟩
    exact inv_anti₀ h0 (by exact_mod_cast h)
  refine (sum_le_card_nsmul _ _ _ this).trans ?_
  rw [nsmul_eq_mul]
  exact mul_inv_le_one

set_option maxHeartbeats 1600000 in
-- The counting argument of Section 2 is one long proof.
/-- The counting estimate (3), with witnesses chosen. -/
lemma prop_witness (A D₀ : Finset (ZMod p)) (x : ZMod p → ZMod p) (I : ZMod p → Finset ℕ)
    (K L : ℕ) (hK : 64 ≤ K) (hKn : K ≤ A.card) (hKL' : K ≤ L) (hKL : K * L ≤ 2 * p)
    (hD : ∀ d ∈ D₀, d ≠ 0) (hI : ∀ d ∈ D₀, I d ⊆ range L) (hIc : ∀ d ∈ D₀, (I d).card = K)
    (hIA : ∀ d ∈ D₀, ∀ i ∈ I d, x d + (i : ZMod p) * d ∈ A) :
    (D₀.card : ℝ) ^ 2 * (K : ℝ) ^ 5 ≤ 805306368 * (A.card : ℝ) ^ 2 * (L : ℝ) ^ 2 *
      (D₀.card + A.card * L) * Real.log (2 * K) := by
  have hlog : 1 ≤ Real.log (2 * K) := by
    have h : (128 : ℝ) ≤ 2 * K := by
      have : (64 : ℝ) ≤ K := by exact_mod_cast hK
      linarith
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  rcases Nat.eq_zero_or_pos D₀.card with hM0 | hM0
  · rw [hM0, Nat.cast_zero, zero_pow two_ne_zero, zero_mul]
    positivity
  have hp : p.Prime := Fact.out
  have hn0 : 0 < A.card := by omega
  have hL0 : 0 < L := by omega
  have h64L : 64 * L ≤ 2 * p := (Nat.mul_le_mul_right _ hK).trans hKL
  have h32L : 32 * L ≤ p := by omega
  have h2L : 2 * L ≤ p := by omega
  have hLp : L ≤ p := by omega
  -- Incidences and heavily used points
  set Dg : ZMod p → ℕ := fun a =>
    ∑ d ∈ D₀, ((I d).filter fun i : ℕ => x d + (i : ZMod p) * d = a).card with hDg
  set As := A.filter fun a => D₀.card * K ≤ 4 * A.card * Dg a with hAs
  set Is : ZMod p → Finset ℕ := fun d => (I d).filter fun i : ℕ => x d + (i : ZMod p) * d ∈ As
    with hIs
  have hlost : 4 * ∑ d ∈ D₀, (K - (Is d).card) ≤ D₀.card * K := by
    have h1 : ∀ d ∈ D₀, K - (Is d).card =
        ∑ a ∈ A \ As, ((I d).filter fun i : ℕ => x d + (i : ZMod p) * d = a).card := by
      intro d hd
      have h2 : ((I d).filter fun i : ℕ => ¬ x d + (i : ZMod p) * d ∈ As).card =
          ∑ a ∈ A \ As, ((I d).filter fun i : ℕ => x d + (i : ZMod p) * d = a).card := by
        rw [card_eq_sum_card_fiberwise (f := fun i : ℕ => x d + (i : ZMod p) * d)
          (t := A \ As)]
        · refine sum_congr rfl fun a ha => ?_
          rw [filter_filter]
          refine congrArg card (filter_congr fun i _ => ?_)
          constructor
          · exact fun h => h.2
          · exact fun h => ⟨h ▸ (mem_sdiff.1 ha).2, h⟩
        · intro i hi
          rw [mem_coe, mem_filter] at hi
          exact mem_coe.2 (mem_sdiff.2 ⟨hIA d hd i hi.1, hi.2⟩)
      have h3 := card_filter_add_card_filter_not (s := I d)
        (fun i : ℕ => x d + (i : ZMod p) * d ∈ As)
      rw [hIc d hd, h2] at h3
      simp only [hIs]
      omega
    rw [sum_congr rfl h1, sum_comm]
    have h4 : ∀ a ∈ A \ As, A.card * (4 * Dg a) ≤ D₀.card * K := by
      intro a ha
      rw [mem_sdiff, hAs, mem_filter] at ha
      have : ¬ D₀.card * K ≤ 4 * A.card * Dg a := fun h => ha.2 ⟨ha.1, h⟩
      have e : A.card * (4 * Dg a) = 4 * A.card * Dg a := by ring
      omega
    have h5 := sum_le_card_nsmul (A \ As) _ _ h4
    rw [← mul_sum, ← mul_sum, smul_eq_mul] at h5
    exact Nat.le_of_mul_le_mul_left
      (h5.trans (Nat.mul_le_mul_right _ (card_le_card sdiff_subset))) hn0
  set D' := D₀.filter fun d => K ≤ 2 * (Is d).card with hD'
  have hD'half : D₀.card ≤ 2 * D'.card := by
    have h1 : (D₀.filter fun d => ¬ K ≤ 2 * (Is d).card).card * K ≤
        ∑ d ∈ D₀, 2 * (K - (Is d).card) := by
      rw [← smul_eq_mul]
      refine (card_nsmul_le_sum _ (fun d => 2 * (K - (Is d).card)) K fun d hd => ?_).trans
        (sum_le_sum_of_subset (filter_subset _ _))
      have := (mem_filter.1 hd).2
      omega
    rw [← mul_sum] at h1
    have h2 : (D₀.filter fun d => ¬ K ≤ 2 * (Is d).card).card * 2 ≤ D₀.card := by
      refine Nat.le_of_mul_le_mul_right ?_ (show 0 < K by omega)
      have e : ∀ a : ℕ, a * 2 * K = 2 * (a * K) := fun a => by ring
      rw [e]
      omega
    have h3 := card_filter_add_card_filter_not (s := D₀) (fun d => K ≤ 2 * (Is d).card)
    rw [← hD'] at h3
    omega
  -- Multipliers
  set T := Ioc ((K - 1) / 16) (K / 8) with hT
  have hTmem : ∀ t ∈ T, 0 < t ∧ 8 * t ≤ K ∧ K ≤ 16 * t := by
    intro t ht
    rw [hT, mem_Ioc] at ht
    omega
  have hTcard : K ≤ 32 * T.card := by
    rw [hT, Nat.card_Ioc]
    omega
  have hcast : ∀ t ∈ T, (t : ZMod p) ≠ 0 := by
    intro t ht h
    rw [ZMod.natCast_eq_zero_iff] at h
    have h1 := hTmem t ht
    have := Nat.le_of_dvd h1.1 h
    omega
  set J := (D' ×ˢ T).sigma fun q =>
    (range q.2).filter fun r => 3 ≤ (cls (Is q.1) q.2 r).card with hJ
  set m : (Σ _ : ZMod p × ℕ, ℕ) → ℕ := fun q => (cls (Is q.1.1) q.1.2 q.2).card with hm
  set Meets : ZMod p → ℕ → ℕ → ℕ → Prop := fun d t r u =>
    (t : ZMod p) * d / u ∈ D' ∧ ∃ i ∈ cls (Is d) t r, ∃ k < L,
      x d + (i : ZMod p) * d =
        x ((t : ZMod p) * d / u) + (k : ZMod p) * ((t : ZMod p) * d / u) with hMeets
  classical
  set w : (Σ _ : ZMod p × ℕ, ℕ) → ℕ := fun q =>
    1 + ((T.erase q.1.2).filter fun u => Meets q.1.1 q.1.2 q.2 u).card with hw
  have hD'mem : ∀ d ∈ D', d ∈ D₀ ∧ K ≤ 2 * (Is d).card := fun d hd => mem_filter.1 hd
  have hIsL : ∀ d ∈ D', Is d ⊆ range L := fun d hd =>
    (filter_subset _ _).trans (hI d (hD'mem d hd).1)
  -- The total class size
  have hsum_m : D'.card * T.card * K ≤ 4 * ∑ q ∈ J, m q := by
    have h0 : D'.card * T.card * K = ∑ _q ∈ D' ×ˢ T, K := by
      rw [sum_const, card_product, smul_eq_mul]
    rw [h0, hJ, sum_sigma, mul_sum]
    refine sum_le_sum fun q hq => ?_
    rw [mem_product] at hq
    have h1 := large_classes (Is q.1) q.2 (hTmem _ hq.2).1
    have h2 := (hD'mem _ hq.1).2
    have h3 := (hTmem _ hq.2).2.1
    simp only [hm]
    omega
  -- The total weight
  have hsum_w : ((∑ q ∈ J, w q : ℕ) : ℝ) ≤ (D₀.card : ℝ) * (K : ℝ) ^ 2 * Real.log (2 * K) := by
    have h1 : ∑ q ∈ J, w q ≤ D₀.card * (∑ t ∈ T, t + ∑ t ∈ T, ∑ u ∈ T, Nat.gcd t u) := by
      have h2 : ∑ q ∈ J, w q ≤ ∑ d ∈ D', ∑ t ∈ T, (t + ∑ u ∈ T, Nat.gcd t u) := by
        rw [hJ, sum_sigma, sum_product]
        refine sum_le_sum fun d hd => sum_le_sum fun t ht => ?_
        simp only [hw]
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
        refine Nat.add_le_add ((card_filter_le _ _).trans (card_range t).le) ?_
        simp only [card_filter]
        rw [sum_comm]
        refine (sum_le_sum fun u hu => ?_).trans
          (sum_le_sum_of_subset (erase_subset t T))
        rw [← card_filter]
        have hu' := mem_of_mem_erase hu
        by_cases he : (t : ZMod p) * d / u ∈ D'
        · refine le_trans (card_le_card ?_) (meet_card_le (x d) (x ((t : ZMod p) * d / u)) d
            ((t : ZMod p) * d / u) t u L K (Is d) (hIsL d hd) (hTmem t ht).1 (hTmem u hu').1
            (hTmem t ht).2.1 (hTmem u hu').2.1 hKL (hD d (hD'mem d hd).1)
            (mul_div_cancel₀ _ (hcast u hu')))
          intro r hr
          rw [mem_filter, mem_filter] at hr
          exact mem_filter.2 ⟨hr.1.1, hr.2.2⟩
        · rw [filter_false_of_mem fun r _ h => he h.1]
          simp
      refine h2.trans ?_
      rw [sum_const, smul_eq_mul, sum_add_distrib]
      exact Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))
    have h3 : ((∑ t ∈ T, t + ∑ t ∈ T, ∑ u ∈ T, Nat.gcd t u : ℕ) : ℝ) ≤
        (K : ℝ) ^ 2 * Real.log (2 * K) := by
      set N := K / 8 with hN
      have hTsub : T ⊆ Ioc 0 N := Ioc_subset_Ioc_left (Nat.zero_le _)
      have hNK : (N : ℝ) * 8 ≤ K := by exact_mod_cast Nat.div_mul_le_self K 8
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      have hlogN : Real.log N ≤ Real.log (2 * K) := by
        refine Real.log_le_log (by linarith) ?_
        linarith
      have h4 : ∑ t ∈ T, t ≤ N * N := by
        refine (sum_le_sum_of_subset hTsub).trans ?_
        refine (sum_le_card_nsmul _ _ N fun t ht => (mem_Ioc.1 ht).2).trans_eq ?_
        rw [Nat.card_Ioc, Nat.sub_zero, smul_eq_mul]
      have h5 : ∑ t ∈ T, ∑ u ∈ T, Nat.gcd t u ≤
          ∑ t ∈ Ioc 0 N, ∑ u ∈ Ioc 0 N, Nat.gcd t u :=
        (sum_le_sum fun t _ => sum_le_sum_of_subset hTsub).trans (sum_le_sum_of_subset hTsub)
      have h6 : ((∑ t ∈ T, ∑ u ∈ T, Nat.gcd t u : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 * (1 + Real.log N) :=
        le_trans (by exact_mod_cast h5) (sum_gcd_le N)
      have h7 : ((∑ t ∈ T, t : ℕ) : ℝ) ≤ (N : ℝ) * N := by exact_mod_cast h4
      rw [Nat.cast_add]
      have h8 : (N : ℝ) ^ 2 * (2 + Real.log N) ≤ (K : ℝ) ^ 2 * Real.log (2 * K) := by
        have h9 : (N : ℝ) ^ 2 * 64 ≤ (K : ℝ) ^ 2 := by nlinarith
        have h10 : 2 + Real.log N ≤ 64 * Real.log (2 * K) := by linarith
        have h11 : 0 ≤ Real.log N := Real.log_nonneg hN1
        nlinarith [mul_le_mul_of_nonneg_left h10 (sq_nonneg (N : ℝ)),
          mul_le_mul_of_nonneg_right h9 (show 0 ≤ Real.log (2 * K) by linarith)]
      nlinarith
    calc ((∑ q ∈ J, w q : ℕ) : ℝ)
        ≤ (D₀.card : ℝ) * ((∑ t ∈ T, t + ∑ t ∈ T, ∑ u ∈ T, Nat.gcd t u : ℕ) : ℝ) := by
          exact_mod_cast h1
      _ ≤ (D₀.card : ℝ) * ((K : ℝ) ^ 2 * Real.log (2 * K)) :=
          mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
      _ = _ := by ring
  -- Cauchy–Schwarz
  have hCS : (D₀.card : ℝ) * (K : ℝ) ^ 2 ≤
      98304 * Real.log (2 * K) * ∑ q ∈ J, (m q : ℝ) * ((m q : ℝ) - 1) / (w q : ℝ) := by
    set M : ℝ := (D₀.card : ℝ) with hM
    have hMpos : 0 < M := by rw [hM]; exact_mod_cast hM0
    have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    set Sm : ℝ := ∑ q ∈ J, (m q : ℝ) with hSm
    set Sw : ℝ := ∑ q ∈ J, (w q : ℝ) with hSw
    have hSmlow : M * (K : ℝ) ^ 2 ≤ 256 * Sm := by
      have h1 : D₀.card * K * K ≤ 256 * ∑ q ∈ J, m q := by
        calc D₀.card * K * K ≤ (2 * D'.card) * (32 * T.card) * K :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul hD'half hTcard)
          _ = 64 * (D'.card * T.card * K) := by ring
          _ ≤ 64 * (4 * ∑ q ∈ J, m q) := Nat.mul_le_mul_left _ hsum_m
          _ = _ := by ring
      have h2 : (D₀.card : ℝ) * K * K ≤ 256 * ∑ q ∈ J, (m q : ℝ) := by exact_mod_cast h1
      rw [hM, hSm, sq, ← mul_assoc]
      exact h2
    have hSwup : Sw ≤ M * (K : ℝ) ^ 2 * Real.log (2 * K) := by
      rw [hSw, hM, ← Nat.cast_sum]
      exact hsum_w
    have hwpos : ∀ q ∈ J, (0 : ℝ) < w q := by
      intro q _
      exact_mod_cast (show 0 < w q by simp only [hw]; omega)
    have hSmpos : 0 < Sm := by
      have : 0 < M * (K : ℝ) ^ 2 := by positivity
      linarith
    have hSwpos : 0 < Sw := by
      rcases J.eq_empty_or_nonempty with h | h
      · rw [hSm, h, sum_empty] at hSmpos
        exact absurd hSmpos (lt_irrefl _)
      · exact sum_pos hwpos h
    have hT2 : Sm ^ 2 / Sw ≤ ∑ q ∈ J, (m q : ℝ) ^ 2 / (w q : ℝ) :=
      sq_sum_div_le_sum_sq_div J _ hwpos
    have h3 : 2 / 3 * ∑ q ∈ J, (m q : ℝ) ^ 2 / (w q : ℝ) ≤
        ∑ q ∈ J, (m q : ℝ) * ((m q : ℝ) - 1) / (w q : ℝ) := by
      rw [mul_sum]
      refine sum_le_sum fun q hq => ?_
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (hwpos q hq).le
      have h3m : (3 : ℝ) ≤ m q := by
        rw [hJ, mem_sigma, mem_filter] at hq
        exact_mod_cast hq.2.2
      nlinarith
    have h4 : M * (K : ℝ) ^ 2 ≤ 65536 * Real.log (2 * K) * (Sm ^ 2 / Sw) := by
      rw [← mul_div_assoc, le_div_iff₀ hSwpos]
      have h5 : (M * (K : ℝ) ^ 2) ^ 2 ≤ 65536 * Sm ^ 2 := by
        refine (pow_le_pow_left₀ (by positivity) hSmlow 2).trans_eq (by ring)
      calc M * (K : ℝ) ^ 2 * Sw ≤ M * (K : ℝ) ^ 2 * (M * (K : ℝ) ^ 2 * Real.log (2 * K)) :=
            mul_le_mul_of_nonneg_left hSwup (by positivity)
        _ = (M * (K : ℝ) ^ 2) ^ 2 * Real.log (2 * K) := by ring
        _ ≤ 65536 * Sm ^ 2 * Real.log (2 * K) :=
            mul_le_mul_of_nonneg_right h5 (by linarith)
        _ = 65536 * Real.log (2 * K) * Sm ^ 2 := by ring
    refine h4.trans ?_
    have h6 := mul_le_mul_of_nonneg_left (hT2) (show 0 ≤ 65536 * Real.log (2 * K) by linarith)
    have h7 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 98304 * Real.log (2 * K) by linarith)
    nlinarith
  -- Labelled pairs
  set E := J.sigma fun q => (cls (Is q.1.1) q.1.2 q.2).offDiag with hE
  have hthird : ∀ e ∈ E, ∃ c ∈ cls (Is e.1.1.1) e.1.1.2 e.1.2, c ≠ e.2.1 ∧ c ≠ e.2.2 := by
    intro e he
    rw [hE, mem_sigma, hJ, mem_sigma, mem_filter] at he
    have h3 := he.1.2.2
    have : (((cls (Is e.1.1.1) e.1.1.2 e.1.2).erase e.2.1).erase e.2.2).Nonempty := by
      rw [← card_pos]
      have h1 := pred_card_le_card_erase (a := e.2.1) (s := cls (Is e.1.1.1) e.1.1.2 e.1.2)
      have h2 := pred_card_le_card_erase (a := e.2.2)
        (s := (cls (Is e.1.1.1) e.1.1.2 e.1.2).erase e.2.1)
      omega
    obtain ⟨c, hc⟩ := this
    rw [mem_erase, mem_erase] at hc
    exact ⟨c, hc.2.2, hc.2.1, hc.1⟩
  choose! third hthird_mem hthird_ne using hthird
  set f : (Σ _ : (Σ _ : ZMod p × ℕ, ℕ), ℕ × ℕ) → ZMod p × ZMod p × ℤ × ℤ := fun e =>
    (x e.1.1.1 + (e.2.1 : ZMod p) * e.1.1.1, x e.1.1.1 + (e.2.2 : ZMod p) * e.1.1.1,
      ((e.2.2 : ℤ) - e.2.1) / e.1.1.2, ((third e : ℤ) - e.2.1) / e.1.1.2) with hf
  set H : ℕ := 16 * L / K with hH
  set Z : Finset ℤ := (Icc (-(H : ℤ)) H).erase 0 with hZ
  set Lab := (Z ×ˢ Z).filter fun hj => hj.1 ≠ hj.2 with hLab
  have hE' : ∀ e ∈ E, (e.1.1.1 ∈ D' ∧ e.1.1.2 ∈ T ∧ e.1.2 < e.1.1.2) ∧
      (e.2.1 ∈ cls (Is e.1.1.1) e.1.1.2 e.1.2 ∧ e.2.2 ∈ cls (Is e.1.1.1) e.1.1.2 e.1.2 ∧
        e.2.1 ≠ e.2.2) := by
    intro e he
    rw [hE, mem_sigma, hJ, mem_sigma, mem_filter, mem_product, mem_range, mem_offDiag] at he
    exact ⟨⟨he.1.1.1, he.1.1.2, he.1.2.1⟩, he.2⟩
  have hdiv : ∀ e ∈ E, ∀ a b : ℕ, a ∈ cls (Is e.1.1.1) e.1.1.2 e.1.2 →
      b ∈ cls (Is e.1.1.1) e.1.1.2 e.1.2 →
      (e.1.1.2 : ℤ) * (((b : ℤ) - a) / e.1.1.2) = (b : ℤ) - a := by
    intro e _ a b ha hb
    refine Int.mul_ediv_cancel' ?_
    have h : a % e.1.1.2 = b % e.1.1.2 := by
      rw [(mem_filter.1 ha).2, (mem_filter.1 hb).2]
    exact Nat.modEq_iff_dvd.1 h
  have hclsL : ∀ e ∈ E, ∀ a ∈ cls (Is e.1.1.1) e.1.1.2 e.1.2,
      a < L ∧ x e.1.1.1 + (a : ZMod p) * e.1.1.1 ∈ As ∧
        x e.1.1.1 + (a : ZMod p) * e.1.1.1 ∈ A := by
    intro e he a ha
    have h1 := (mem_filter.1 ha).1
    refine ⟨mem_range.1 (hIsL _ (hE' e he).1.1 h1), (mem_filter.1 h1).2, ?_⟩
    exact hIA _ (hD'mem _ (hE' e he).1.1).1 _ (mem_filter.1 h1).1
  have hlab : ∀ e ∈ E, ((f e).2.2.1, (f e).2.2.2) ∈ Lab ∧
      (e.1.1.2 : ℤ) * (f e).2.2.1 = (e.2.2 : ℤ) - e.2.1 ∧
      (e.1.1.2 : ℤ) * (f e).2.2.2 = (third e : ℤ) - e.2.1 := by
    intro e he
    obtain ⟨⟨_, ht, _⟩, ha, hb, hab⟩ := hE' e he
    have hc := hthird_mem e he
    have h1 := hdiv e he _ _ ha hb
    have h2 := hdiv e he _ _ ha hc
    refine ⟨?_, h1, h2⟩
    have haL := (hclsL e he _ ha).1
    have hbL := (hclsL e he _ hb).1
    have hcL := (hclsL e he _ hc).1
    have htm := hTmem _ ht
    have hbound : ∀ q : ℤ, ∀ b : ℕ, b < L → b ≠ e.2.1 → (e.1.1.2 : ℤ) * q = (b : ℤ) - e.2.1 →
        q ∈ Z := by
      intro q b hbL hne hq
      have hq0 : q ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hq
        omega
      have habs : |q| * (K : ℤ) ≤ 16 * L := by
        have h3 : |q| * (e.1.1.2 : ℤ) ≤ L := by
          rw [← Nat.abs_cast (e.1.1.2), ← abs_mul, mul_comm, hq, abs_le]
          omega
        have h4 : (K : ℤ) ≤ 16 * e.1.1.2 := by exact_mod_cast htm.2.2
        calc |q| * (K : ℤ) ≤ |q| * (16 * e.1.1.2) :=
              mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
          _ = 16 * (|q| * e.1.1.2) := by ring
          _ ≤ 16 * L := by omega
      have hle : |q| ≤ (H : ℤ) := by
        have h5 : q.natAbs ≤ H := by
          rw [hH, Nat.le_div_iff_mul_le (by omega)]
          have h6 : ((q.natAbs * K : ℕ) : ℤ) ≤ ((16 * L : ℕ) : ℤ) := by
            push_cast
            exact habs
          exact_mod_cast h6
        rw [Int.abs_eq_natAbs]
        exact_mod_cast h5
      rw [hZ, mem_erase, mem_Icc]
      exact ⟨hq0, abs_le.1 hle⟩
    rw [hLab, mem_filter, mem_product]
    refine ⟨⟨hbound _ _ hbL (Ne.symm hab) h1, hbound _ _ hcL (hthird_ne e he).1 h2⟩, ?_⟩
    intro h
    change ((e.2.2 : ℤ) - e.2.1) / e.1.1.2 = ((third e : ℤ) - e.2.1) / e.1.1.2 at h
    rw [h, h2] at h1
    exact (hthird_ne e he).2 (by omega)
  have hsmall : ∀ q : ℤ, q ≠ 0 → |q| ≤ 2 * (H : ℤ) → (q : ZMod p) ≠ 0 := by
    intro q hq0 hq h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    refine hq0 (Int.eq_zero_of_abs_lt_dvd h (hq.trans_lt ?_))
    have h1 : H * 64 ≤ 16 * L := (Nat.mul_le_mul_left _ hK).trans (Nat.div_mul_le_self _ _)
    exact_mod_cast (show 2 * H < p by omega)
  have hLabmem : ∀ hj ∈ Lab, ((hj.1 : ZMod p) ≠ 0 ∧ (hj.2 : ZMod p) ≠ 0 ∧
      (hj.1 : ZMod p) ≠ hj.2) := by
    intro hj h
    rw [hLab, mem_filter, mem_product, hZ, mem_erase, mem_erase, mem_Icc, mem_Icc] at h
    obtain ⟨⟨⟨h1, h1'⟩, h2, h2'⟩, h3⟩ := h
    refine ⟨hsmall _ h1 ?_, hsmall _ h2 ?_, fun e => ?_⟩
    · rw [abs_le]; omega
    · rw [abs_le]; omega
    · refine hsmall (hj.1 - hj.2) (sub_ne_zero.2 h3) ?_ ?_
      · rw [abs_le]; omega
      · rw [Int.cast_sub, e, sub_self]
  -- Each labelled pair has total weight at most one
  have hS : ∑ e ∈ E, ((w e.1 : ℝ))⁻¹ ≤ (E.image f).card := by
    have hrec : ∀ e ∈ E, ∀ e' ∈ E, f e = f e' → e.1.1.2 = e'.1.1.2 →
        e.1.1.1 = e'.1.1.1 := by
      intro e he e' he' h ht
      have h1 := (hlab e he).2.1
      have h2 := (hlab e' he').2.1
      have hh : (f e).2.2.1 = (f e').2.2.1 := by rw [h]
      have ha : x e.1.1.1 + (e.2.1 : ZMod p) * e.1.1.1 =
          x e'.1.1.1 + (e'.2.1 : ZMod p) * e'.1.1.1 := congrArg Prod.fst h
      have hb : x e.1.1.1 + (e.2.2 : ZMod p) * e.1.1.1 =
          x e'.1.1.1 + (e'.2.2 : ZMod p) * e'.1.1.1 := congrArg (fun q => q.2.1) h
      have h3 := congrArg (fun z : ℤ => (z : ZMod p)) h1
      have h4 := congrArg (fun z : ℤ => (z : ZMod p)) h2
      rw [← hh, ← ht] at h4
      push_cast at h3 h4
      have hq0 : (((f e).2.2.1 : ℤ) : ZMod p) ≠ 0 := (hLabmem _ (hlab e he).1).1
      have ht0 : (e.1.1.2 : ZMod p) ≠ 0 := hcast _ (hE' e he).1.2.1
      refine mul_left_cancel₀ (mul_ne_zero ht0 hq0) ?_
      linear_combination e.1.1.1 * h3 - e'.1.1.1 * h4 + hb - ha
    refine sum_inv_le_card_image E f (fun e => w e.1) (fun e => e.1.1.2) ?_ ?_
    · intro e he e' he' h ht
      have hd := hrec e he e' he' h ht
      obtain ⟨⟨hdD, _, _⟩, ha, hb, _⟩ := hE' e he
      obtain ⟨_, ha', hb', _⟩ := hE' e' he'
      have hinj := natCast_injOn (p := p) hLp
      have hd0 := hD _ (hD'mem _ hdD).1
      have hidx : ∀ i j : ℕ, i < L → j < L →
          x e.1.1.1 + (i : ZMod p) * e.1.1.1 = x e'.1.1.1 + (j : ZMod p) * e'.1.1.1 → i = j := by
        intro i j hi hj hij
        rw [← hd] at hij
        exact hinj (by simpa using hi) (by simpa using hj)
          (mul_right_cancel₀ hd0 (add_left_cancel hij))
      have e1 : e.2.1 = e'.2.1 := hidx _ _ (hclsL e he _ ha).1 (hclsL e' he' _ ha').1
        (congrArg Prod.fst h)
      have e2 : e.2.2 = e'.2.2 := hidx _ _ (hclsL e he _ hb).1 (hclsL e' he' _ hb').1
        (congrArg (fun q => q.2.1) h)
      have er : e.1.2 = e'.1.2 := by
        rw [← (mem_filter.1 ha).2, ← (mem_filter.1 ha').2, e1, ht]
      obtain ⟨⟨⟨d, t⟩, r⟩, a, b⟩ := e
      obtain ⟨⟨⟨d', t'⟩, r'⟩, a', b'⟩ := e'
      simp only at hd ht er e1 e2
      subst hd ht er e1 e2
      rfl
    · intro e he
      set V := (E.filter fun e' => f e' = f e).image fun e' => e'.1.1.2 with hV
      have htV : e.1.1.2 ∈ V := mem_image.2 ⟨e, mem_filter.2 ⟨he, rfl⟩, rfl⟩
      have hsub : V.erase e.1.1.2 ⊆
          (T.erase e.1.1.2).filter fun u => Meets e.1.1.1 e.1.1.2 e.1.2 u := by
        intro u hu
        rw [mem_erase] at hu
        obtain ⟨hne, hu⟩ := hu
        obtain ⟨e', he', rfl⟩ := mem_image.1 hu
        rw [mem_filter] at he'
        obtain ⟨he', hff⟩ := he'
        obtain ⟨⟨hdD', htT', _⟩, ha', _, _⟩ := hE' e' he'
        obtain ⟨_, ha, _, _⟩ := hE' e he
        refine mem_filter.2 ⟨mem_erase.2 ⟨hne, htT'⟩, ?_⟩
        have hstep : (e.1.1.2 : ZMod p) * e.1.1.1 / (e'.1.1.2 : ZMod p) = e'.1.1.1 := by
          rw [div_eq_iff (hcast _ htT')]
          have h1 := congrArg (fun z : ℤ => (z : ZMod p)) (hlab e he).2.1
          have h2 := congrArg (fun z : ℤ => (z : ZMod p)) (hlab e' he').2.1
          have hh : (f e').2.2.1 = (f e).2.2.1 := by rw [hff]
          have hxa : x e'.1.1.1 + (e'.2.1 : ZMod p) * e'.1.1.1 =
              x e.1.1.1 + (e.2.1 : ZMod p) * e.1.1.1 := congrArg Prod.fst hff
          have hxb : x e'.1.1.1 + (e'.2.2 : ZMod p) * e'.1.1.1 =
              x e.1.1.1 + (e.2.2 : ZMod p) * e.1.1.1 := congrArg (fun q => q.2.1) hff
          rw [hh] at h2
          push_cast at h1 h2
          have hq0 : (((f e).2.2.1 : ℤ) : ZMod p) ≠ 0 := (hLabmem _ (hlab e he).1).1
          refine mul_right_cancel₀ hq0 ?_
          linear_combination e.1.1.1 * h1 - e'.1.1.1 * h2 + hxa - hxb
        refine ⟨by rw [hstep]; exact hdD', e.2.1, ha, e'.2.1, (hclsL e' he' _ ha').1, ?_⟩
        rw [hstep]
        exact (congrArg Prod.fst hff).symm
      have h1 := card_le_card hsub
      have h2 := card_erase_add_one htV
      simp only [hw]
      omega
  have hSsum : ∑ e ∈ E, ((w e.1 : ℝ))⁻¹ = ∑ q ∈ J, (m q : ℝ) * ((m q : ℝ) - 1) / (w q : ℝ) := by
    rw [hE, sum_sigma]
    refine sum_congr rfl fun q _ => ?_
    dsimp only
    rw [sum_const, offDiag_card, nsmul_eq_mul, div_eq_mul_inv]
    congr 1
    simp only [hm]
    rw [Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
    ring
  -- Combining with the common-neighbor estimate
  set g : ℤ × ℤ → ZMod p → ℕ := fun hj a =>
    (A.filter fun b => (1 - (hj.2 : ZMod p) / hj.1) * a + (hj.2 : ZMod p) / hj.1 * b ∈ A).card
    with hg
  have hDg_sum : ∀ hj : ℤ × ℤ, ∑ a ∈ A, Dg a * g hj a =
      ∑ d ∈ D₀, ∑ i ∈ I d, g hj (x d + (i : ZMod p) * d) := by
    intro hj
    simp only [hDg, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun d hd => ?_
    rw [← sum_fiberwise_of_maps_to (s := I d) (t := A)
      (g := fun i : ℕ => x d + (i : ZMod p) * d) (hIA d hd)]
    refine sum_congr rfl fun a _ => ?_
    rw [← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]
  have hupper : ∑ hj ∈ Lab, ∑ a ∈ A, Dg a * g hj a ≤
      Lab.card * (2 * A.card * (D₀.card + A.card * L)) := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun hj h => ?_
    obtain ⟨h1, h2, h3⟩ := hLabmem hj h
    rw [hDg_sum]
    refine common_neighbor A D₀ x I L hL0 h2L hI _ (div_ne_zero h2 h1) ?_
    rw [Ne, div_eq_one_iff_eq h1]
    exact Ne.symm h3
  have hlower : (E.image f).card * (D₀.card * K) ≤
      4 * A.card * ∑ hj ∈ Lab, ∑ a ∈ A, Dg a * g hj a := by
    have h1 : ∀ s ∈ E.image f, D₀.card * K ≤ 4 * A.card * Dg s.1 ∧
        (s.2.2, s.1) ∈ Lab ×ˢ A ∧ s.2.1 ∈ A.filter fun b =>
          (1 - (s.2.2.2 : ZMod p) / s.2.2.1) * s.1 + (s.2.2.2 : ZMod p) / s.2.2.1 * b ∈ A := by
      intro s hs
      obtain ⟨e, he, rfl⟩ := mem_image.1 hs
      obtain ⟨_, ha, hb, _⟩ := hE' e he
      have hc := hthird_mem e he
      have hAsa := (hclsL e he _ ha).2.1
      rw [hAs, mem_filter] at hAsa
      refine ⟨hAsa.2, mem_product.2 ⟨(hlab e he).1, (hclsL e he _ ha).2.2⟩,
        mem_filter.2 ⟨(hclsL e he _ hb).2.2, ?_⟩⟩
      have h1 := congrArg (fun z : ℤ => (z : ZMod p)) (hlab e he).2.1
      have h2 := congrArg (fun z : ℤ => (z : ZMod p)) (hlab e he).2.2
      push_cast at h1 h2
      have hq0 : (((f e).2.2.1 : ℤ) : ZMod p) ≠ 0 := (hLabmem _ (hlab e he).1).1
      convert (hclsL e he _ hc).2.2 using 1
      change (1 - (((f e).2.2.2 : ℤ) : ZMod p) / ((f e).2.2.1 : ZMod p)) *
          (x e.1.1.1 + (e.2.1 : ZMod p) * e.1.1.1) +
        (((f e).2.2.2 : ℤ) : ZMod p) / ((f e).2.2.1 : ZMod p) *
          (x e.1.1.1 + (e.2.2 : ZMod p) * e.1.1.1) = _
      field_simp
      linear_combination (-(e.1.1.1 * (((f e).2.2.2 : ℤ) : ZMod p))) * h1 +
        (e.1.1.1 * (((f e).2.2.1 : ℤ) : ZMod p)) * h2
    rw [← smul_eq_mul, ← sum_const, ← sum_product', mul_sum]
    rw [← sum_fiberwise_of_maps_to (s := E.image f) (t := Lab ×ˢ A)
      (g := fun s => (s.2.2, s.1)) fun s hs => (h1 s hs).2.1]
    refine sum_le_sum fun q _ => ?_
    set F := (E.image f).filter fun s => (s.2.2, s.1) = q with hF
    have hFc : F.card ≤ g q.1 q.2 := by
      refine card_le_card_of_injOn (fun s => s.2.1) (fun s hs => ?_) (fun s hs s' hs' h => ?_)
      · rw [hF, coe_filter] at hs
        have := (h1 s hs.1).2.2
        rw [← hs.2]
        exact this
      · rw [hF, coe_filter] at hs hs'
        have e := hs.2.trans hs'.2.symm
        rw [Prod.mk.injEq] at e
        exact Prod.ext e.2 (Prod.ext h e.1)
    have : ∀ s ∈ F, D₀.card * K ≤ 4 * A.card * Dg q.2 := by
      intro s hs
      rw [hF, mem_filter] at hs
      rw [← hs.2]
      exact (h1 s hs.1).1
    refine (sum_le_card_nsmul F _ _ this).trans ?_
    rw [smul_eq_mul]
    calc F.card * (4 * A.card * Dg q.2) ≤ g q.1 q.2 * (4 * A.card * Dg q.2) :=
          Nat.mul_le_mul_right _ hFc
      _ = _ := by ring
  have hLabcard : Lab.card * K ^ 2 ≤ 1024 * L ^ 2 := by
    have h1 : Lab.card ≤ (2 * H) ^ 2 := by
      have hZc : Z.card = 2 * H := by
        rw [hZ, card_erase_of_mem (show (0 : ℤ) ∈ Icc (-(H : ℤ)) H by simp), Int.card_Icc]
        omega
      rw [sq, ← hZc, ← card_product]
      exact card_filter_le _ _
    have h2 : H * K ≤ 16 * L := Nat.div_mul_le_self _ _
    calc Lab.card * K ^ 2 ≤ (2 * H) ^ 2 * K ^ 2 := Nat.mul_le_mul_right _ h1
      _ = 4 * (H * K) ^ 2 := by ring
      _ ≤ 4 * (16 * L) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 2)
      _ = _ := by ring
  have hfinal : (E.image f).card * D₀.card * K ^ 3 ≤
      8192 * A.card ^ 2 * L ^ 2 * (D₀.card + A.card * L) := by
    calc (E.image f).card * D₀.card * K ^ 3
        = (E.image f).card * (D₀.card * K) * K ^ 2 := by ring
      _ ≤ 4 * A.card * (Lab.card * (2 * A.card * (D₀.card + A.card * L))) * K ^ 2 :=
          Nat.mul_le_mul_right _ (hlower.trans (Nat.mul_le_mul_left _ hupper))
      _ = 8 * A.card ^ 2 * (D₀.card + A.card * L) * (Lab.card * K ^ 2) := by ring
      _ ≤ 8 * A.card ^ 2 * (D₀.card + A.card * L) * (1024 * L ^ 2) :=
          Nat.mul_le_mul_left _ hLabcard
      _ = _ := by ring
  have hfinalR : ((E.image f).card : ℝ) * D₀.card * (K : ℝ) ^ 3 ≤
      8192 * (A.card : ℝ) ^ 2 * (L : ℝ) ^ 2 * (D₀.card + A.card * L) := by
    exact_mod_cast hfinal
  have hlow : (D₀.card : ℝ) * (K : ℝ) ^ 2 ≤ 98304 * Real.log (2 * K) * (E.image f).card := by
    refine hCS.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    rw [← hSsum]
    exact hS
  calc (D₀.card : ℝ) ^ 2 * (K : ℝ) ^ 5
      = ((D₀.card : ℝ) * (K : ℝ) ^ 2) * (D₀.card * (K : ℝ) ^ 3) := by ring
    _ ≤ (98304 * Real.log (2 * K) * (E.image f).card) * (D₀.card * (K : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_right hlow (by positivity)
    _ = 98304 * Real.log (2 * K) * ((E.image f).card * D₀.card * (K : ℝ) ^ 3) := by ring
    _ ≤ 98304 * Real.log (2 * K) *
          (8192 * (A.card : ℝ) ^ 2 * (L : ℝ) ^ 2 * (D₀.card + A.card * L)) :=
        mul_le_mul_of_nonneg_left hfinalR (by linarith)
    _ = _ := by ring

/-- The proposition of Section 2: many directions with many hits force (3). -/
theorem proposition (A D : Finset (ZMod p)) (K L : ℕ) (hK : 64 ≤ K) (hKn : K ≤ A.card)
    (hKL' : K ≤ L) (hKL : K * L ≤ 2 * p) (hD : ∀ d ∈ D, d ≠ 0 ∧ K ≤ R A L d) :
    (D.card : ℝ) ^ 2 * (K : ℝ) ^ 5 ≤ 805306368 * (A.card : ℝ) ^ 2 * (L : ℝ) ^ 2 *
      (D.card + A.card * L) * Real.log (2 * K) := by
  have h : ∀ d ∈ D, ∃ y : ZMod p × Finset ℕ, y.2 ⊆ range L ∧ y.2.card = K ∧
      ∀ i ∈ y.2, y.1 + (i : ZMod p) * d ∈ A := by
    intro d hd
    have h1 := (hD d hd).2
    unfold R at h1
    obtain ⟨y, _, hy⟩ := (Finset.le_sup_iff (show ⊥ < K by rw [bot_eq_zero]; omega)).1 h1
    have h2 : K ≤ ((range L).filter fun i : ℕ => y + (i : ZMod p) * d ∈ A).card := by
      refine hy.trans (le_trans (card_le_card ?_)
        (card_image_le (f := fun i : ℕ => y + (i : ZMod p) * d)))
      intro a ha
      rw [mem_inter, mem_image] at ha
      obtain ⟨haA, i, hi, rfl⟩ := ha
      exact mem_image.2 ⟨i, mem_filter.2 ⟨hi, haA⟩, rfl⟩
    obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq h2
    exact ⟨(y, S), hS.trans (filter_subset _ _), hSc, fun i hi => (mem_filter.1 (hS hi)).2⟩
  choose! y hy1 hy2 hy3 using h
  exact prop_witness A D (fun d => (y d).1) (fun d => (y d).2) K L hK hKn hKL' hKL
    (fun d hd => (hD d hd).1) hy1 hy2 hy3

/-! ## Consequences -/

/-- The largest number of keys of `A` sent to one of `n = |A|` bins by
`a ↦ ((u a + v) mod p) mod n`. -/
def maxLoad (A : Finset (ZMod p)) (u v : ZMod p) : ℕ :=
  (range A.card).sup fun k => (A.filter fun a => (u * a + v).val % A.card = k).card

lemma R_le_card (A : Finset (ZMod p)) (L : ℕ) (d : ZMod p) : R A L d ≤ A.card :=
  Finset.sup_le fun _ _ => card_le_card inter_subset_left

lemma R_le_length (A : Finset (ZMod p)) (L : ℕ) (d : ZMod p) : R A L d ≤ L :=
  Finset.sup_le fun _ _ => (card_le_card inter_subset_right).trans
    (card_image_le.trans_eq (card_range L))

/-- `⌈p / n⌉`. -/
def len (p n : ℕ) : ℕ := (p + n - 1) / n

omit [Fact p.Prime] in
lemma len_bounds {n : ℕ} (hn : 0 < n) (hnp : n < p) :
    p ≤ n * len p n ∧ n * len p n < 2 * p := by
  have h1 := Nat.div_add_mod (p + n - 1) n
  have h2 := Nat.mod_lt (p + n - 1) hn
  unfold len
  omega

lemma one_le_base {n : ℕ} (hn : 2 ≤ n) : 1 ≤ (p : ℝ) * Real.log (2 * n) := by
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have h4 : (4 : ℝ) ≤ 2 * n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hlog : 1 ≤ Real.log (2 * n) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  nlinarith

/-- **Theorem 1, progressions.** The expected value of `R_L(d)` over a uniform nonzero step,
with `L = ⌈p/n⌉`, is `O((p log 2n)^{1/5})`. -/
theorem expected_progression_hits (A : Finset (ZMod p)) (hn : 2 ≤ A.card) (hnp : A.card < p) :
    (∑ d ∈ univ.erase (0 : ZMod p), (R A (len p A.card) d : ℝ)) / ((p : ℝ) - 1) ≤
      200065 * ((p : ℝ) * Real.log (2 * A.card)) ^ (1 / 5 : ℝ) := by
  set n := A.card with hn'
  set L := len p n with hL
  set B : ℝ := ((p : ℝ) * Real.log (2 * n)) ^ (1 / 5 : ℝ) with hB
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hbase := one_le_base (p := p) hn
  have hB1 : 1 ≤ B := Real.one_le_rpow hbase (by norm_num)
  have hB5 : B ^ 5 = (p : ℝ) * Real.log (2 * n) := by
    rw [hB, one_div]
    exact Real.rpow_inv_natCast_pow (by linarith) (by norm_num : (5 : ℕ) ≠ 0)
  obtain ⟨hpnL, hnL2⟩ := len_bounds (p := p) (show 0 < n by omega) hnp
  rw [← hL] at hpnL hnL2
  set D := univ.erase (0 : ZMod p) with hD
  have hDcard : D.card = p - 1 := by
    rw [hD, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  set T := max 64 ⌈B⌉₊ with hT
  have hT64 : 64 ≤ T := le_max_left _ _
  have hBT : B ≤ T := (Nat.le_ceil B).trans (by exact_mod_cast le_max_right 64 ⌈B⌉₊)
  have hTB : (T : ℝ) ≤ 65 * B := by
    rw [hT, Nat.cast_max]
    refine max_le (by push_cast; linarith) ?_
    have := Nat.ceil_lt_add_one (show 0 ≤ B by linarith)
    linarith
  set M : ℕ → Finset (ZMod p) := fun K => D.filter fun d => K ≤ R A L d with hM
  have hsplit : ∑ d ∈ D, R A L d ≤ D.card * T + ∑ K ∈ Ioc T n, (M K).card := by
    have h1 : ∀ d ∈ D, R A L d ≤ T + ((Ioc T n).filter fun K => K ≤ R A L d).card := by
      intro d _
      have h2 : Ioc T (R A L d) ⊆ (Ioc T n).filter fun K => K ≤ R A L d := by
        intro K hK
        rw [mem_Ioc] at hK
        have := R_le_card A L d
        rw [mem_filter, mem_Ioc]
        omega
      have := card_le_card h2
      rw [Nat.card_Ioc] at this
      omega
    refine (sum_le_sum h1).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_const, smul_eq_mul]
    congr 1
    simp only [hM, card_filter]
    exact sum_comm
  have hMbound : ∀ K ∈ Ioc T n, ((M K).card : ℝ) ≤ 100000 * p * B ^ 2 * ((K : ℝ) ^ 2)⁻¹ := by
    intro K hK
    rw [mem_Ioc] at hK
    have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    rcases (M K).eq_empty_or_nonempty with h | ⟨d, hd⟩
    · rw [h, card_empty, Nat.cast_zero]
      positivity
    have hKL : K ≤ L := by
      rw [hM, mem_filter] at hd
      exact hd.2.trans (R_le_length A L d)
    have h1 := proposition A (M K) K L (by omega) (hn' ▸ hK.2) hKL
      (by
        have := Nat.mul_le_mul_right L hK.2
        omega)
      (fun d hd => by
        rw [hM, mem_filter, hD, mem_erase] at hd
        exact ⟨hd.1.1, hd.2⟩)
    rw [← hn'] at h1
    set m : ℝ := ((M K).card : ℝ) with hm
    have hm0 : 0 ≤ m := Nat.cast_nonneg _
    have hmp : m ≤ p := by
      have : (M K).card ≤ p := (card_le_univ _).trans_eq (ZMod.card p)
      rw [hm]
      exact_mod_cast this
    have hnL : (n : ℝ) * L ≤ 2 * p := by exact_mod_cast hnL2.le
    have hlogK : Real.log (2 * K) ≤ Real.log (2 * n) := by
      refine Real.log_le_log (by linarith) ?_
      have : (K : ℝ) ≤ n := by exact_mod_cast hK.2
      linarith
    have hlogK0 : 0 ≤ Real.log (2 * K) := by
      refine Real.log_nonneg ?_
      have : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
      linarith
    have h2 : m ^ 2 * (K : ℝ) ^ 5 ≤ 9663676416 * (p : ℝ) ^ 2 * B ^ 5 := by
      refine h1.trans ?_
      have e : 805306368 * (n : ℝ) ^ 2 * (L : ℝ) ^ 2 * (m + n * L) * Real.log (2 * K) =
          805306368 * ((n : ℝ) * L) ^ 2 * (m + n * L) * Real.log (2 * K) := by ring
      rw [e, hB5]
      have h3 : ((n : ℝ) * L) ^ 2 ≤ (2 * p) ^ 2 := pow_le_pow_left₀ (by positivity) hnL 2
      have h4 : m + n * L ≤ 3 * p := by linarith
      calc 805306368 * ((n : ℝ) * L) ^ 2 * (m + n * L) * Real.log (2 * K)
          ≤ 805306368 * (2 * p) ^ 2 * (3 * p) * Real.log (2 * n) := by gcongr
        _ = _ := by ring
    have h5 : (m * (K : ℝ) ^ 2) ^ 2 ≤ (100000 * p * B ^ 2) ^ 2 := by
      have h6 : (m * (K : ℝ) ^ 2) ^ 2 * B ≤ (100000 * p * B ^ 2) ^ 2 * B := by
        have hBK : B ≤ K := hBT.trans (by exact_mod_cast hK.1.le)
        calc (m * (K : ℝ) ^ 2) ^ 2 * B ≤ (m * (K : ℝ) ^ 2) ^ 2 * K :=
              mul_le_mul_of_nonneg_left hBK (sq_nonneg _)
          _ = m ^ 2 * (K : ℝ) ^ 5 := by ring
          _ ≤ 9663676416 * (p : ℝ) ^ 2 * B ^ 5 := h2
          _ ≤ 10000000000 * (p : ℝ) ^ 2 * B ^ 5 := by gcongr; norm_num
          _ = _ := by ring
      exact le_of_mul_le_mul_right h6 (by linarith)
    have h7 := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h5
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact h7
  have htail : ∑ K ∈ Ioc T n, ((M K).card : ℝ) ≤ 100000 * p * B := by
    refine (sum_le_sum hMbound).trans ?_
    rw [← mul_sum]
    have h1 : ∑ K ∈ Ioc T n, ((K : ℝ) ^ 2)⁻¹ ≤ (T : ℝ)⁻¹ := by
      rcases le_or_gt T n with h | h
      · refine (sum_Ioc_inv_sq_le_sub (α := ℝ) (by omega : T ≠ 0) h).trans ?_
        exact sub_le_self _ (by positivity)
      · rw [Ioc_eq_empty (by omega), sum_empty]
        positivity
    have h2 : (T : ℝ)⁻¹ ≤ B⁻¹ := inv_anti₀ (by linarith) hBT
    refine (mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)).trans_eq ?_
    have : B ≠ 0 := by positivity
    field_simp
  have hsum : ∑ d ∈ D, (R A L d : ℝ) ≤ D.card * (T : ℝ) + 100000 * p * B := by
    have : (∑ d ∈ D, (R A L d : ℝ)) ≤ D.card * (T : ℝ) + ∑ K ∈ Ioc T n, ((M K).card : ℝ) := by
      exact_mod_cast hsplit
    linarith
  have hDR : (D.card : ℝ) = (p : ℝ) - 1 := by
    rw [hDcard, Nat.cast_sub (by omega), Nat.cast_one]
  rw [div_le_iff₀ (by linarith)]
  refine hsum.trans ?_
  rw [hDR]
  have h1 : ((p : ℝ) - 1) * T ≤ ((p : ℝ) - 1) * (65 * B) :=
    mul_le_mul_of_nonneg_left hTB (by linarith)
  have h2 : (p : ℝ) * B ≤ 2 * ((p : ℝ) - 1) * B :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  nlinarith

lemma maxLoad_le_card (A : Finset (ZMod p)) (u v : ZMod p) : maxLoad A u v ≤ A.card :=
  Finset.sup_le fun _ _ => card_filter_le _ _

/-- For a nonzero multiplier, every bin lies on a progression of step `n / u`. -/
lemma maxLoad_le_R (A : Finset (ZMod p)) (hn : 0 < A.card) (hnp : A.card < p)
    (u v : ZMod p) (hu : u ≠ 0) :
    maxLoad A u v ≤ R A (len p A.card) ((A.card : ZMod p) / u) := by
  refine Finset.sup_le fun k _ => ?_
  unfold R
  refine le_trans (card_le_card fun a ha => ?_)
    (le_sup (f := fun x : ZMod p => (A ∩ (range (len p A.card)).image
      fun i : ℕ => x + (i : ZMod p) * ((A.card : ZMod p) / u)).card)
      (mem_univ (((k : ZMod p) - v) / u)))
  rw [mem_filter] at ha
  obtain ⟨haA, hak⟩ := ha
  refine mem_inter.2 ⟨haA, mem_image.2 ⟨(u * a + v).val / A.card, mem_range.2 ?_, ?_⟩⟩
  · exact Nat.div_lt_of_lt_mul
      ((ZMod.val_lt (u * a + v)).trans_le (len_bounds hn hnp).1)
  · have h1 := Nat.mod_add_div (u * a + v).val A.card
    rw [hak] at h1
    have h2 := congrArg (fun z : ℕ => (z : ZMod p)) h1
    rw [ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_mul] at h2
    field_simp
    linear_combination h2

/-- **Theorem 1, hashing.** With independent uniform `u, v`, the expected maximum load of
`a ↦ ((u a + v) mod p) mod n` is `O((p log 2n)^{1/5})`. -/
theorem expected_max_load (A : Finset (ZMod p)) (hn : 2 ≤ A.card) (hnp : A.card < p) :
    (∑ u : ZMod p, ∑ v : ZMod p, (maxLoad A u v : ℝ)) / (p : ℝ) ^ 2 ≤
      200066 * ((p : ℝ) * Real.log (2 * A.card)) ^ (1 / 5 : ℝ) := by
  have h1 := expected_progression_hits A hn hnp
  set B : ℝ := ((p : ℝ) * Real.log (2 * A.card)) ^ (1 / 5 : ℝ) with hB
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hB1 : 1 ≤ B := Real.one_le_rpow (one_le_base hn) (by norm_num)
  rw [div_le_iff₀ (by linarith)] at h1
  have hn0 : (A.card : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    have := Nat.le_of_dvd (by omega) h
    omega
  have h2 : ∑ u ∈ univ.erase (0 : ZMod p), ∑ v : ZMod p, (maxLoad A u v : ℝ) ≤
      p * ∑ d ∈ univ.erase (0 : ZMod p), (R A (len p A.card) d : ℝ) := by
    have h3 : ∑ u ∈ univ.erase (0 : ZMod p), (R A (len p A.card) ((A.card : ZMod p) / u) : ℝ) =
        ∑ d ∈ univ.erase (0 : ZMod p), (R A (len p A.card) d : ℝ) := by
      have hmem : ∀ u ∈ univ.erase (0 : ZMod p),
          (A.card : ZMod p) / u ∈ univ.erase (0 : ZMod p) := by
        intro u hu
        exact mem_erase.2 ⟨div_ne_zero hn0 (mem_erase.1 hu).1, mem_univ _⟩
      have hinv : ∀ u ∈ univ.erase (0 : ZMod p),
          (A.card : ZMod p) / ((A.card : ZMod p) / u) = u :=
        fun u _ => div_div_cancel₀ hn0
      exact sum_nbij' (fun u => (A.card : ZMod p) / u) (fun u => (A.card : ZMod p) / u)
        hmem hmem hinv hinv (fun _ _ => rfl)
    rw [← h3, mul_sum]
    refine sum_le_sum fun u hu => ?_
    refine (sum_le_card_nsmul _ _ (R A (len p A.card) ((A.card : ZMod p) / u) : ℝ)
      fun v _ => ?_).trans_eq (by rw [card_univ, ZMod.card, nsmul_eq_mul])
    exact_mod_cast maxLoad_le_R A (by omega) hnp u v (mem_erase.1 hu).1
  have h4 : ∑ v : ZMod p, (maxLoad A 0 v : ℝ) ≤ p * A.card := by
    refine (sum_le_card_nsmul _ _ (A.card : ℝ) fun v _ => ?_).trans_eq
      (by rw [card_univ, ZMod.card, nsmul_eq_mul])
    exact_mod_cast maxLoad_le_card A 0 v
  rw [div_le_iff₀ (by positivity), ← add_sum_erase _ _ (mem_univ (0 : ZMod p))]
  have h5 : (A.card : ℝ) ≤ p := by exact_mod_cast hnp.le
  have h6 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ p by linarith)
  have h7 : (p : ℝ) * A.card ≤ p * p := mul_le_mul_of_nonneg_left h5 (by linarith)
  have h8 : (p : ℝ) * p ≤ p * p * B := le_mul_of_one_le_right (by positivity) hB1
  have h9 : (0 : ℝ) ≤ p * B := by positivity
  nlinarith

/-- The consequence for `p ≤ n^{5/3 - ε}`: a power saving over the cube-root bound. -/
theorem expected_max_load_small_prime (A : Finset (ZMod p)) (hn : 2 ≤ A.card)
    (hnp : A.card < p) (ε : ℝ) (hp : (p : ℝ) ≤ (A.card : ℝ) ^ (5 / 3 - ε)) :
    (∑ u : ZMod p, ∑ v : ZMod p, (maxLoad A u v : ℝ)) / (p : ℝ) ^ 2 ≤
      200066 * ((A.card : ℝ) ^ (1 / 3 - ε / 5) *
        Real.log (2 * A.card) ^ (1 / 5 : ℝ)) := by
  refine (expected_max_load A hn hnp).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hn0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have hlog : 0 ≤ Real.log (2 * A.card) := by
    refine Real.log_nonneg ?_
    have : (2 : ℝ) ≤ A.card := by exact_mod_cast hn
    linarith
  rw [Real.mul_rpow (Nat.cast_nonneg p) hlog]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hlog _)
  refine (Real.rpow_le_rpow (Nat.cast_nonneg p) hp (by norm_num)).trans_eq ?_
  rw [← Real.rpow_mul hn0]
  ring_nf

/-- **Theorem 2.** A set containing a `K`-term progression of every nonzero step is large. -/
theorem all_directions (A : Finset (ZMod p)) (K : ℕ) (hK : 64 ≤ K) (hKp : K ^ 2 ≤ p)
    (hA : ∀ d : ZMod p, d ≠ 0 → ∃ x : ZMod p, ∀ i < K, x + (i : ZMod p) * d ∈ A) :
    (1 / 100000 : ℝ) * min (((p : ℝ) * (K : ℝ) ^ 3 / Real.log (2 * K)) ^ (1 / 2 : ℝ))
      (((p : ℝ) ^ 2 * (K : ℝ) ^ 2 / Real.log (2 * K)) ^ (1 / 3 : ℝ)) ≤ (A.card : ℝ) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hKK : K * K ≤ p := by rwa [sq] at hKp
  have hKp' : K ≤ p := (Nat.le_mul_self K).trans hKK
  have hR : ∀ d : ZMod p, d ≠ 0 → K ≤ R A K d := by
    intro d hd
    obtain ⟨x, hx⟩ := hA d hd
    have h1 : ((range K).image fun i : ℕ => x + (i : ZMod p) * d).card = K := by
      rw [card_image_of_injOn, card_range]
      intro i hi j hj h
      exact natCast_injOn hKp' hi hj (mul_right_cancel₀ hd (add_left_cancel h))
    refine le_trans ?_ (le_sup (f := fun x : ZMod p => (A ∩ (range K).image
      fun i : ℕ => x + (i : ZMod p) * d).card) (mem_univ x))
    refine h1.symm.le.trans (card_le_card (subset_inter (fun a ha => ?_) Subset.rfl))
    obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
    exact hx i (mem_range.1 hi)
  have hKn : K ≤ A.card := (hR 1 one_ne_zero).trans (R_le_card A K 1)
  set D := univ.erase (0 : ZMod p) with hD
  have hDR : (D.card : ℝ) = (p : ℝ) - 1 := by
    rw [hD, card_erase_of_mem (mem_univ _), card_univ, ZMod.card, Nat.cast_sub (by omega),
      Nat.cast_one]
  have h1 := proposition A D K K hK hKn le_rfl (by omega)
    (fun d hd => ⟨(mem_erase.1 hd).1, hR d (mem_erase.1 hd).1⟩)
  rw [hDR] at h1
  set n : ℝ := (A.card : ℝ) with hn
  set l := Real.log (2 * K) with hl
  have hKR : (64 : ℝ) ≤ K := by exact_mod_cast hK
  have hl0 : 0 < l := Real.log_pos (by linarith)
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have h2 : (p : ℝ) ^ 2 * (K : ℝ) ^ 3 ≤ 3221225472 * n ^ 2 * (p + n * K) * l := by
    have h3 : (p : ℝ) ^ 2 ≤ 4 * ((p : ℝ) - 1) ^ 2 := by nlinarith
    have h4 : ((p : ℝ) - 1) ^ 2 * (K : ℝ) ^ 3 ≤ 805306368 * n ^ 2 * (p - 1 + n * K) * l := by
      refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < (K : ℝ) ^ 2 by positivity)
      calc ((p : ℝ) - 1) ^ 2 * (K : ℝ) ^ 3 * (K : ℝ) ^ 2
          = ((p : ℝ) - 1) ^ 2 * (K : ℝ) ^ 5 := by ring
        _ ≤ _ := h1
        _ = _ := by ring
    have h5 : 805306368 * n ^ 2 * (p - 1 + n * K) * l ≤ 805306368 * n ^ 2 * (p + n * K) * l := by
      gcongr
      linarith
    have h6 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ (K : ℝ) ^ 3 by positivity)
    nlinarith
  have hcube : ∀ (a : ℝ) (k : ℕ), k ≠ 0 → 0 ≤ a → a ≤ (100000 * n) ^ k →
      a ^ (1 / k : ℝ) ≤ 100000 * n := by
    intro a k hk ha h
    refine (Real.rpow_le_rpow ha h (by positivity)).trans_eq ?_
    rw [one_div]
    exact Real.pow_rpow_inv_natCast (by positivity) hk
  rw [one_div_mul_eq_div, div_le_iff₀ (by norm_num), mul_comm n]
  rcases le_or_gt (n * K) p with h | h
  · refine (min_le_left _ _).trans ?_
    have := hcube ((p : ℝ) * (K : ℝ) ^ 3 / l) 2 two_ne_zero (by positivity) (by
      rw [div_le_iff₀ hl0]
      refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < p by linarith)
      have h3 : 3221225472 * n ^ 2 * (p + n * K) * l ≤ 3221225472 * n ^ 2 * (2 * p) * l := by
        gcongr
        linarith
      have h4 : (0 : ℝ) ≤ n ^ 2 * p * l := by positivity
      nlinarith)
    exact_mod_cast this
  · refine (min_le_right _ _).trans ?_
    have := hcube ((p : ℝ) ^ 2 * (K : ℝ) ^ 2 / l) 3 three_ne_zero (by positivity) (by
      rw [div_le_iff₀ hl0]
      refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < K by linarith)
      have h3 : 3221225472 * n ^ 2 * (p + n * K) * l ≤
          3221225472 * n ^ 2 * (2 * (n * K)) * l := by
        gcongr
        linarith
      have h4 : (0 : ℝ) ≤ n ^ 3 * K * l := by positivity
      nlinarith)
    exact_mod_cast this

/-- The case `K = ⌊p^{1/4}⌋` of Theorem 2: `n ≫ p^{5/6} / (log p)^{1/3}`. -/
theorem all_directions_quarter (A : Finset (ZMod p)) (hp : 64 ^ 4 ≤ p)
    (hA : ∀ d : ZMod p, d ≠ 0 → ∃ x : ZMod p,
      ∀ i < ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊, x + (i : ZMod p) * d ∈ A) :
    (1 / 1000000 : ℝ) * ((p : ℝ) ^ (5 / 6 : ℝ) / Real.log p ^ (1 / 3 : ℝ)) ≤ (A.card : ℝ) := by
  set q : ℝ := (p : ℝ) ^ (1 / 4 : ℝ) with hq
  set K := ⌊q⌋₊ with hK
  have hpR : (64 : ℝ) ^ 4 ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le (by norm_num) hpR
  have hq0 : 0 < q := Real.rpow_pos_of_pos hp0 _
  have hq4 : q ^ 4 = p := by
    rw [hq, one_div]
    exact Real.rpow_inv_natCast_pow hp0.le (by norm_num : (4 : ℕ) ≠ 0)
  have hq64 : 64 ≤ q :=
    (pow_le_pow_iff_left₀ (by norm_num) hq0.le (by norm_num : (4 : ℕ) ≠ 0)).1 (hq4 ▸ hpR)
  have hK64 : 64 ≤ K := Nat.le_floor (by exact_mod_cast hq64)
  have hKq : (K : ℝ) ≤ q := Nat.floor_le hq0.le
  have hqK : q / 2 ≤ K := by
    have := Nat.lt_floor_add_one q
    rw [← hK] at this
    linarith
  have hK2 : K ^ 2 ≤ p := by
    have h1 : (K : ℝ) ^ 2 ≤ p := by
      rw [← hq4]
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hKq 2).trans
        (pow_le_pow_right₀ (by linarith) (by norm_num))
    exact_mod_cast h1
  have h := all_directions A K hK64 hK2 hA
  have hlogp : 0 < Real.log p := Real.log_pos (lt_of_lt_of_le (by norm_num) hpR)
  have hKR : (64 : ℝ) ≤ K := by exact_mod_cast hK64
  have hl0 : 0 < Real.log (2 * K) := Real.log_pos (by linarith)
  have hlK : Real.log (2 * K) ≤ Real.log p := by
    refine Real.log_le_log (by linarith) ?_
    have h1 : (2 : ℝ) * K ≤ (K : ℝ) ^ 2 := by nlinarith
    exact h1.trans (by exact_mod_cast hK2)
  have hlogq : Real.log p ≤ 4 * q := by
    have h1 : Real.log p = 4 * Real.log q := by
      rw [← hq4, Real.log_pow]
      norm_num
    have := Real.log_le_self hq0.le
    linarith
  set s : ℝ := Real.log p ^ (1 / 3 : ℝ) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hlogp _
  have hs3 : s ^ 3 = Real.log p := by
    rw [hs, one_div]
    exact Real.rpow_inv_natCast_pow hlogp.le (by norm_num : (3 : ℕ) ≠ 0)
  have hp56 : ((p : ℝ) ^ (5 / 6 : ℝ)) ^ 6 = q ^ 20 := by
    rw [← Real.rpow_mul_natCast hp0.le]
    have e : (5 / 6 : ℝ) * ((6 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) := by norm_num
    rw [e, Real.rpow_natCast, ← hq4, ← pow_mul]
  set y : ℝ := (p : ℝ) ^ (5 / 6 : ℝ) / s / 10 with hy
  have hy0 : 0 ≤ y := by positivity
  have hy6 : y ^ 6 = q ^ 20 / Real.log p ^ 2 / 1000000 := by
    rw [hy, div_pow, div_pow, hp56, ← hs3, ← pow_mul]
    norm_num
  have hlow : ∀ (a : ℝ) (k j : ℕ), k ≠ 0 → k * j = 6 → 0 ≤ a → y ^ 6 ≤ a ^ j →
      y ≤ a ^ (1 / k : ℝ) := by
    intro a k j hk hkj ha h
    have hj : j ≠ 0 := by
      rintro rfl
      omega
    have h1 : y ^ k ≤ a := by
      refine (pow_le_pow_iff_left₀ (by positivity) ha hj).1 ?_
      rwa [← pow_mul, hkj]
    refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (by positivity) h1 (by positivity))
    rw [one_div, Real.pow_rpow_inv_natCast hy0 hk]
  have hA' : y ≤ ((p : ℝ) * (K : ℝ) ^ 3 / Real.log (2 * K)) ^ (1 / 2 : ℝ) := by
    have h1 : q ^ 7 / 8 / Real.log p ≤ (p : ℝ) * (K : ℝ) ^ 3 / Real.log (2 * K) := by
      refine div_le_div₀ (by positivity) ?_ hl0 hlK
      have := pow_le_pow_left₀ (by positivity) hqK 3
      calc q ^ 7 / 8 = (p : ℝ) * (q / 2) ^ 3 := by rw [← hq4]; ring
        _ ≤ (p : ℝ) * (K : ℝ) ^ 3 := mul_le_mul_of_nonneg_left this hp0.le
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) h1 (by norm_num))
    refine hlow _ 2 3 two_ne_zero rfl (by positivity) ?_
    rw [hy6, div_div, div_pow, div_pow, ← pow_mul,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : Real.log p ≤ 1000 * q := by linarith
    have h3 : (0 : ℝ) ≤ q ^ 20 * Real.log p ^ 2 := by positivity
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    nlinarith
  have hB' : y ≤ ((p : ℝ) ^ 2 * (K : ℝ) ^ 2 / Real.log (2 * K)) ^ (1 / 3 : ℝ) := by
    have h1 : q ^ 10 / 4 / Real.log p ≤ (p : ℝ) ^ 2 * (K : ℝ) ^ 2 / Real.log (2 * K) := by
      refine div_le_div₀ (by positivity) ?_ hl0 hlK
      have := pow_le_pow_left₀ (by positivity) hqK 2
      calc q ^ 10 / 4 = (p : ℝ) ^ 2 * (q / 2) ^ 2 := by rw [← hq4]; ring
        _ ≤ (p : ℝ) ^ 2 * (K : ℝ) ^ 2 := mul_le_mul_of_nonneg_left this (by positivity)
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) h1 (by norm_num))
    refine hlow _ 3 2 three_ne_zero rfl (by positivity) ?_
    rw [hy6, div_div, div_pow, div_pow, ← pow_mul,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : (0 : ℝ) ≤ q ^ 20 * Real.log p ^ 2 := by positivity
    nlinarith
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (le_min hA' hB')
    (show (0 : ℝ) ≤ 1 / 100000 by norm_num)).trans h)
  rw [hy]
  ring

end ModularLinearHashing
