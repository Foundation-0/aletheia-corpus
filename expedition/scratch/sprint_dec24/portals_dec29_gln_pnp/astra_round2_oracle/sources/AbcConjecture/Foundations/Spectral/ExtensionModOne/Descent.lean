module

public import AbcConjecture.Foundations.Spectral.ExtensionModOne.Words
import AbcConjecture.Foundations.Spectral.PreorderDuality.DirectSum

@[expose] public section

open Finset Filter

namespace AbcFoundations.ExtendMod

theorem eq_zero_of_tLe_zero {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] {O : ThresholdClass}
    {S : (∀ v, X v) → ℚ} (h : TensorLeModOne O S (0 : (∀ v, Y v) → ℚ)) : S = 0 :=
  h.eq_zero

theorem exists_onset (k H : ℝ) (hH : 1 ≤ H) {η : ℝ} (hη : 0 < η) : ∃ n₁ : ℝ, ∀ n : ℕ, n₁ ≤ n →
    0 < n ∧ k ≤ Real.exp (η / 2 * n) ∧ H ^ n ≤ Real.exp (Real.exp (η * n)) := by
  refine ⟨max 1 (max (k / (η / 2)) (2 * Real.log H / η ^ 2)), fun n hn => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨h₁, h₂, h₃⟩ := hn
  refine ⟨by exact_mod_cast one_pos.trans_le h₁, ?_, ?_⟩
  · rw [div_le_iff₀' (half_pos hη)] at h₂
    linarith [Real.add_one_le_exp (η / 2 * n)]
  · rw [div_le_iff₀' (by positivity)] at h₃
    rw [← Real.exp_log (one_pos.trans_le hH), ← Real.exp_nat_mul, Real.exp_le_exp]
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (η * n) (by positivity) 2)
    rw [Nat.factorial_two, Nat.cast_ofNat]
    nlinarith

variable {P Z : Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Z] [DecidableEq Z] {O : ThresholdClass}
  {A D : P → Type} {A' Y : P ⊕ Z → Type} [∀ p, Fintype (A p)] [∀ p, Fintype (D p)] [∀ v, Fintype (A' v)]
  [∀ v, Fintype (Y v)]

def Descends (A : P → Type) (A' : P ⊕ Z → Type) (H : ℝ) (T : (∀ v, Y v) → ℚ) (U : (∀ p, D p) → ℚ) : Prop :=
  ∀ (C : ∀ v, A' v → Y v → ℤ) (a₀ : ∀ v, A' v) (e : ∀ p, A p → A' (.inl p)),
    IsBoundedDenomRestriction H (fun x => tensorImage (fun v a b => (C v a b : ℚ)) T (ev a₀ e x)) U

theorem tLe_of_descends {B' : (∀ v, A' v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ p, D p) → ℚ} (hU : Integral U)
    (h : TensorLeModOne O B' T) (a₀ : ∀ v, A' v) (e : ∀ p, A p → A' (.inl p)) {β : Type} [Fintype β] {H : ℝ} (hH : 1 ≤ H)
    (split : ∀ n, 0 < n → ∃ Tb : β → (∀ v, Fin n → Y v) → ℚ, pw n T = ∑ b, Tb b ∧ ∀ b,
      (∀ y, |(Tb b y : ℝ)| ≤ H ^ n) ∧
      Descends (fun p => Fin n → A p) (fun v => Fin n → A' v) (H ^ n) (Tb b) (pw n U)) :
    TensorLeModOne O (fun x => B' (ev a₀ e x)) U := by
  refine TensorLeModOne.of_approx hU fun η hη => ?_
  obtain ⟨f, hf, happ⟩ := h (η / 2) (half_pos hη)
  have hc : (0 : ℝ) ≤ ∏ v, (Fintype.card (Y v) : ℝ) := by positivity
  obtain ⟨n₁, hn₁⟩ := exists_onset (Fintype.card β) ((∏ v, (Fintype.card (Y v) : ℝ) + 1) * H) (by nlinarith) hη
  obtain ⟨g, hg, hmax⟩ := O.max f hf _ (O.const n₁)
  refine ⟨g, hg, fun C hC n hn θ => ?_⟩
  obtain ⟨hn0, hβ, hHn⟩ := hn₁ n ((hmax C hC).2.trans hn)
  obtain ⟨J, hJ, M, k, Zz, hZ⟩ := happ C hC n ((hmax C hC).1.trans hn) θ
  obtain ⟨Tb, hT, hb⟩ := split n hn0
  let ε : (∀ p, Fin n → A p) → ∀ v, Fin n → A' v := ev (fun v _ => a₀ v) fun p a i => e p (a i)
  refine ⟨Fin J × β, inferInstance, fun t x => signImage (M t.1) (Tb t.2) (ε x), fun t => 1 / 2 ^ k t.1,
    fun x => Zz (ε x), ?_, fun t => ⟨?_, fun x => ?_⟩, fun x => ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, show η * n = η / 2 * n + η / 2 * n by ring, Real.exp_add]
    exact mul_le_mul hJ hβ (Nat.cast_nonneg _) (Real.exp_pos _).le
  · have := (hb t.2).2 (fun v a b => M t.1 v a b) (fun v _ => a₀ v) fun p a i => e p (a i)
    simp only [SignType.intCast_cast] at this
    exact this.mono (le_trans (pow_le_pow_left₀ (by linarith) (by nlinarith) n) hHn)
  · refine (abs_tableImage_le (a := fun _ => 1) (fun v a b => ?_) (hb t.2).1 _).trans (le_trans ?_ hHn)
    · cases M t.1 v a b <;> simp
    · simp only [one_mul, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, prod_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) n
  · have hev : pw n (fun x => B' (ev a₀ e x)) x = pw n B' (ε x) :=
      prod_congr rfl fun i _ => congrArg B' (funext fun v => by rcases v with p | z <;> rfl)
    have hsum : ∑ t : Fin J × β, 1 / 2 ^ k t.1 * (signImage (M t.1) (Tb t.2) (ε x) : ℝ) =
        ∑ j, (signImage (M j) (pw n T) (ε x) : ℝ) / 2 ^ k j := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      simp only [hT, signImage, tableImage_sum, Finset.sum_apply, Rat.cast_sum, ← mul_sum]
      ring
    rw [hev, hsum]
    exact hZ (ε x)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem descends_sum {κ : Type} [Fintype κ] [DecidableEq κ] {Y' : P ⊕ Z → Type}
    [∀ v, Fintype (Y' v)] {T : κ → (∀ v, Y v) → ℚ} {U : (∀ v, Y' v) → ℚ} {q : ℕ} (hq : 0 < q) {H : ℝ} (hH : q ≤ H)
    (h : ∀ u, IsIntegerRestriction ((q : ℚ) • T u) U) (s : Z → P) :
    Descends A A' H (∑ u, T u) (kr (unitOn (A := κ) univ) (push (Sum.elim id s) U)) := by
  refine fun C a₀ e => ⟨q, hq, hH, ?_⟩
  have hsum : (q : ℚ) • (fun x => tensorImage (fun v a b => (C v a b : ℚ)) (∑ u, T u) (ev a₀ e x)) =
      ∑ u, fun x => tensorImage (fun v a b => (C v a b : ℚ)) ((q : ℚ) • T u) (ev a₀ e x) := by
    funext x
    simp only [tableImage_sum, tensorImage_smul, Pi.smul_apply, Finset.sum_apply, smul_sum]
  rw [hsum]
  refine IsIntegerRestriction.sum fun u => (eval_intRestriction_push a₀ e s _).trans (IsIntegerRestriction.push ?_ _)
  exact IsIntegerRestriction.trans ⟨C, fun _ => rfl⟩ (h u)

abbrev cover {L : ℕ} (S : ι → (∀ v, Y v) → ℚ) (N : (ι → Fin (L + 1)) → ℕ) (s : (ι → Fin (L + 1)) → Z → P) :=
  tensorDirectSum fun b => kr (unitOn (A := Fin (N b)) (univ : Finset P)) (push (Sum.elim id (s b)) (block S b))

omit [Nonempty P] in
theorem integral_cover {L : ℕ} {S : ι → (∀ v, Y v) → ℚ} (hS : ∀ j, Integral (S j)) (N : (ι → Fin (L + 1)) → ℕ)
    (s : (ι → Fin (L + 1)) → Z → P) : Integral (cover S N s) :=
  Integral.integral_directSum fun _ => (integral_unitOn _).kr ((Integral.integral_kroneckerPi fun _ => hS _).push _)

set_option synthInstance.maxSize 512 in
theorem descends_type {L n : ℕ} (hn : 0 < n) {S : ι → (∀ v, Y v) → ℚ} {y : ι → ∀ v, Y v} {t : ι → ℤ}
    (ht : ∀ j, S j (y j) = t j) (ht0 : ∀ j, t j ≠ 0) {N : (ι → Fin (L + 1)) → ℕ} (s : (ι → Fin (L + 1)) → Z → P)
    (b : ι → Fin (L + 1)) (hN : Fintype.card {u : Fin n × Fin L → ι // type u = b} ≤ N b ^ n) {H : ℝ}
    (hH : ((∏ m : Σ j, Fin (b j + 1), t m.1).natAbs : ℝ) ≤ H) :
    Descends A A' (H ^ n) (∑ u : {u : Fin n × Fin L → ι // type u = b}, term S u.1) (pw n (cover S N s)) := by
  intro C a₀ e
  have hq : 0 < (∏ m : Σ j, Fin (b j + 1), t m.1).natAbs := Int.natAbs_pos.2 (prod_ne_zero_iff.2 fun m _ => ht0 _)
  rcases isEmpty_or_nonempty {u : Fin n × Fin L → ι // type u = b} with hu | hu
  · rw [Fintype.sum_empty, tableImage_zero]
    exact (intRestriction_zero _).denomRestriction_of_intRestriction (one_le_pow₀ (le_trans (by exact_mod_cast hq) hH))
  have : Nonempty (Fin n → Fin (N b)) := Fintype.card_pos_iff.1 (by simpa using Fintype.card_pos.trans_le hN)
  refine (descends_sum (U := pw n (block S b)) (pow_pos hq n) ?_ ?_ (s b) C a₀ e).trans_intRestriction_right ?_
  · rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hH n
  · rintro ⟨u, rfl⟩
    exact term_intRestriction_pow_block ht hn u
  · refine IsIntegerRestriction.trans ?_ ((tensorPow_kronecker _ _ n).2.trans ((IsIntegerRestriction.intRestriction_directSum (fun b =>
      kr (unitOn (A := Fin (N b)) (univ : Finset P)) (push (Sum.elim id (s b)) (block S b))) b).pw n))
    refine IsIntegerRestriction.kr ((unitOn_mono univ (by simpa using hN)).trans (tensorPow_unitOn_intEquiv univ n).2) ?_
    exact IsIntegerRestriction.sub' (fun _ a i v => a v i) fun _ => rfl

theorem tLe_cover {X : P → Type} [∀ p, Fintype (X p)] {B : (∀ p, X p) → ℚ} (hB : B ≠ 0) {S : ι → (∀ v, Y v) → ℚ}
    (hS : ∀ j, Integral (S j) ∧ S j ≠ 0) (h : TensorLeModOne O (push Sum.inl B) (∑ j, S j)) (L : ℕ) {N : (ι → Fin (L + 1)) → ℕ}
    (hN : ∀ n, 0 < n → ∀ b, Fintype.card {u : Fin n × Fin L → ι // type u = b} ≤ N b ^ n)
    (s : (ι → Fin (L + 1)) → Z → P) : TensorLeModOne O (pw L B) (cover S N s) := by
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 hB
  choose y hy using fun j => Function.ne_iff.1 (hS j).2
  choose t ht using fun j => (hS j).1 (y j)
  have ht0 : ∀ j, t j ≠ 0 := fun j h0 => hy j (by rw [ht, h0]; rfl)
  obtain ⟨r, hr⟩ := Finite.exists_le fun p : ι × ∀ v, Y v => |(S p.1 p.2 : ℝ)|
  obtain ⟨r', hr'⟩ := Finite.exists_le fun b : ι → Fin (L + 1) => ((∏ m : Σ j, Fin (b j + 1), t m.1).natAbs : ℝ)
  obtain ⟨H, hH1, hHr, hHr'⟩ : ∃ H : ℝ, 1 ≤ H ∧ (Fintype.card ι * |r|) ^ L ≤ H ∧ r' ≤ H :=
    ⟨max 1 (max _ r'), by simp, le_max_of_le_right (le_max_left ..), by simp⟩
  have hev : pw L B = fun x => pw L (push Sum.inl B) (ev (A' := fun _ : P ⊕ Z => Fin L → ∀ p, X p) (fun _ _ => x₀)
      (fun p a l => Function.update x₀ p (a l)) x) := funext fun x => by simp [pw, push, ev]
  rw [hev]
  refine tLe_of_descends (integral_cover (fun j => (hS j).1) N s) (h.pw L) _ _ (β := ι → Fin (L + 1)) hH1
    fun n hn => ⟨fun b => ∑ u : {u : Fin n × Fin L → ι // type u = b}, term S u.1, ?_, fun b => ⟨fun z => ?_,
      descends_type hn ht ht0 s b (hN n hn b) ((hr' b).trans hHr')⟩⟩
  · rw [tensorPow_tensorPow_sum, Fintype.sum_fiberwise]
  · have hcard : Fintype.card {u : Fin n × Fin L → ι // type u = b} ≤ (Fintype.card ι ^ L) ^ n :=
      (Fintype.card_subtype_le _).trans_eq (by simp [← pow_mul, mul_comm])
    simp only [Finset.sum_apply, Rat.cast_sum]
    calc _ ≤ ∑ _u : {u : Fin n × Fin L → ι // type u = b}, (|r| ^ L) ^ n := (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun u _ => abs_term_le (fun j y => (hr (j, y)).trans (le_abs_self r)) _ _)
      _ ≤ ((Fintype.card ι : ℝ) ^ L) ^ n * (|r| ^ L) ^ n := by
          rw [sum_const, card_univ, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ ≤ H ^ n := by
          rw [← mul_pow, ← mul_pow]
          exact pow_le_pow_left₀ (by positivity) hHr n

end AbcFoundations.ExtendMod
