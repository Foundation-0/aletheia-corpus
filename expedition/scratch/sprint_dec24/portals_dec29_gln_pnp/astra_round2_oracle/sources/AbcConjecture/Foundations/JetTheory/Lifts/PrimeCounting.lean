module

public import AbcConjecture.Foundations.HadamardValuedLattices
import AbcConjecture.Foundations.JetTheory.Lifts.PrimeCounting.MarkovInequality
import AbcConjecture.Foundations.JetTheory.Lifts.PrimeCounting.PrimesInInterval

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone

structure Sc where
  J : ℝ
  lam : ℝ
namespace Sc
def t (s : Sc) : ℝ := Real.log s.J
def eta (s : Sc) : ℝ := (Real.log s.J)⁻¹ ^ 2
def er (s : Sc) (a : ℕ) : ℝ := s.t⁻¹ ^ a
def ti (s : Sc) (c : ℕ) : ℝ := s.lam⁻¹ ^ c
def Adm (C : ℕ) (s : Sc) : Prop := (C : ℝ) ≤ s.t ∧ s.t ^ C ≤ s.lam ∧ s.lam ^ C ≤ s.J
def base (s : Sc) (n C₀ : ℕ) : ℕ := ⌈s.J ^ ((n + 4) * C₀ + 20)⌉₊
def Del (s : Sc) (n C₀ : ℕ) : ℝ := Real.log (s.base n C₀)
end Sc
def adm : Filter Sc := ⨅ C : ℕ, 𝓟 {s | s.Adm C}

theorem Sc.Adm.mono {C C' : ℕ} {s : Sc} (h : s.Adm C) (hC : C' ≤ C) : s.Adm C' := by
  rcases Nat.eq_zero_or_pos C with rfl | hpos
  · rwa [Nat.le_zero.1 hC]
  obtain ⟨h1, h2, h3⟩ := h
  have ht : 1 ≤ s.t := le_trans (by exact_mod_cast hpos) h1
  have hl : 1 ≤ s.lam := (one_le_pow₀ ht).trans h2
  exact ⟨le_trans (by exact_mod_cast hC) h1, (pow_le_pow_right₀ ht hC).trans h2, (pow_le_pow_right₀ hl hC).trans h3⟩
theorem eventually_adm {p : Sc → Prop} : (∀ᶠ s in adm, p s) ↔ ∃ C, ∀ s : Sc, s.Adm C → p s := by
  have hanti : Antitone fun C : ℕ => {s : Sc | s.Adm C} := fun _ _ hC _ hs => Sc.Adm.mono hs hC
  simpa [adm] using (HasAntitoneBasis.iInf_principal hanti).1.eventually_iff (q := p)
theorem ev_adm (C : ℕ) : ∀ᶠ s : Sc in adm, s.Adm C := eventually_adm.2 ⟨C, fun _ h => h⟩
theorem ev_t (c : ℝ) : ∀ᶠ s : Sc in adm, c ≤ s.t :=
  (ev_adm ⌈c⌉₊).mono fun _ h => (Nat.le_ceil c).trans h.1
theorem ev_lam (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in adm, c * s.t ^ a ≤ s.lam := by
  filter_upwards [ev_t c, ev_t 0, ev_adm (a + 1)] with s hc h0 h
  calc c * s.t ^ a ≤ s.t * s.t ^ a := by gcongr
    _ = s.t ^ (a + 1) := by ring
    _ ≤ s.lam := h.2.1
theorem ev_lam_ge (c : ℝ) : ∀ᶠ s : Sc in adm, c ≤ s.lam := by simpa using ev_lam c 0
theorem ev_J (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in adm, c * s.lam ^ a ≤ s.J := by
  filter_upwards [ev_lam_ge c, ev_lam_ge 0, ev_adm (a + 1)] with s hc h0 h
  calc c * s.lam ^ a ≤ s.lam * s.lam ^ a := by gcongr
    _ = s.lam ^ (a + 1) := by ring
    _ ≤ s.J := h.2.2
theorem ev_J_ge (c : ℝ) : ∀ᶠ s : Sc in adm, c ≤ s.J := by simpa using ev_J c 0
theorem ev_pos : ∀ᶠ s : Sc in adm, 2 ≤ s.t ∧ s.t ≤ s.lam ∧ s.lam ≤ s.J := by
  filter_upwards [ev_t 2, ev_adm 1] with s h2 h
  exact ⟨h2, by simpa using h.2.1, by simpa using h.2.2⟩
private theorem mul_pow_mul_inv_pow_le {c x : ℝ} (hx : 0 < x) (hc : c ≤ x) (b a : ℕ) :
    c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x⁻¹ ^ a :=
  calc c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x * x ^ b * x⁻¹ ^ (a + b + 1) := by gcongr
    _ = (x * x⁻¹) ^ (b + 1) * x⁻¹ ^ a := by ring
    _ = x⁻¹ ^ a := by rw [mul_inv_cancel₀ hx.ne', one_pow, one_mul]
theorem eventually_mul_pow_mul_error_le (c : ℝ) (b a : ℕ) : ∀ᶠ s : Sc in adm, c * s.t ^ b * s.er (a + b + 1) ≤ s.er a := by
  filter_upwards [ev_t c, ev_t 1] with s hc h1
  exact mul_pow_mul_inv_pow_le (one_pos.trans_le h1) hc b a
theorem eventually_mul_pow_mul_tinyError_le (c : ℝ) (b a : ℕ) : ∀ᶠ s : Sc in adm, c * s.lam ^ b * s.ti (a + b + 1) ≤ s.ti a := by
  filter_upwards [ev_lam_ge c, ev_lam_ge 1] with s hc h1
  exact mul_pow_mul_inv_pow_le (one_pos.trans_le h1) hc b a
theorem eventually_mul_tinyError_le_error (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in adm, c * s.ti 1 ≤ s.er a := by
  filter_upwards [ev_lam c a, ev_t 1, ev_lam_ge 1] with s hc ht hl
  have hta : 0 < s.t ^ a := by positivity
  rw [Sc.ti, Sc.er, pow_one, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) hta, one_mul]
  exact hc
theorem ev_one_le (a : ℕ) : ∀ᶠ s : Sc in adm, 1 ≤ s.er a * s.lam := by
  filter_upwards [ev_lam 1 a, ev_t 1] with s hc ht
  rw [Sc.er, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hc
theorem eventually_error_pos_antitone : ∀ᶠ s : Sc in adm, (∀ a, 0 < s.er a) ∧ Antitone s.er ∧ (∀ a, 0 < s.ti a) ∧ Antitone s.ti := by
  filter_upwards [ev_t 1, ev_lam_ge 1] with s ht hl
  refine ⟨fun a => by unfold Sc.er; positivity, fun a b hab => ?_, fun a => by unfold Sc.ti; positivity,
    fun a b hab => ?_⟩
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ht) hab
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hl) hab
theorem ev_Del (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in adm, 20 * s.t ≤ s.Del n C₀ ∧
    s.Del n C₀ ≤ ((n + 4) * C₀ + 21) * s.t ∧ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 ≤ s.base n C₀ := by
  filter_upwards [ev_J_ge 2, ev_J_ge (2 ^ (n + 3)), ev_t 0] with s h2 hn ht
  set N := (n + 4) * C₀ + 20 with hN
  have hJ : 0 < s.J := by linarith
  have hJN : 1 ≤ s.J ^ N := one_le_pow₀ (by linarith)
  have hlow : s.J ^ N ≤ s.base n C₀ := Nat.le_ceil _
  have hup : (s.base n C₀ : ℝ) ≤ s.J ^ (N + 1) :=
    calc (s.base n C₀ : ℝ) ≤ s.J ^ N + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ s.J ^ N * 2 := by linarith
      _ ≤ s.J ^ N * s.J := by gcongr
      _ = s.J ^ (N + 1) := (pow_succ _ _).symm
  refine ⟨?_, ?_, le_trans ?_ hlow⟩
  · calc 20 * s.t ≤ (N : ℝ) * s.t := by gcongr; exact_mod_cast Nat.le_add_left _ _
      _ = Real.log (s.J ^ N) := (Real.log_pow _ _).symm
      _ ≤ s.Del n C₀ := Real.log_le_log (by positivity) hlow
  · calc s.Del n C₀ ≤ Real.log (s.J ^ (N + 1)) := Real.log_le_log (by linarith) hup
      _ = ((n + 4) * C₀ + 21) * s.t := by rw [Real.log_pow, hN, Sc.t]; push_cast; ring
  · have hC : (2 : ℝ) ^ (n + 3) ≤ s.J ^ C₀ := hn.trans (le_self_pow₀ (by linarith) (by omega))
    calc (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 = 2 ^ (n + 3) * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by ring
      _ ≤ s.J ^ C₀ * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by gcongr
      _ = s.J ^ N := by rw [hN]; ring
theorem adm_link {p : Sc → Prop} (h : ∀ᶠ s in adm, p s) : ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ᶠ J : ℝ in atTop,
    ∀ l : ℝ, Real.log J ^ b / 2 ≤ l → l ≤ Real.log J ^ b → p ⟨J, l⟩ := by
  obtain ⟨C, hC⟩ := eventually_adm.1 h
  refine ⟨C + 1, fun b hb => ?_⟩
  have hsmall : ∀ᶠ J : ℝ in atTop, Real.log J ^ (b * C) ≤ J := by
    filter_upwards [(Real.isLittleO_pow_log_id_atTop (n := b * C)).eventuallyLE, eventually_ge_atTop 0] with J hJ h0
    simpa [abs_of_nonneg h0] using (le_abs_self _).trans hJ
  filter_upwards [hsmall, Real.tendsto_log_atTop.eventually_ge_atTop (C : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 2] with J hJ hCJ h2 l hl hl'
  have hpow : Real.log J ^ C ≤ l :=
    calc Real.log J ^ C = Real.log J ^ C * 2 / 2 := by ring
      _ ≤ Real.log J ^ C * Real.log J / 2 := by gcongr
      _ ≤ Real.log J ^ b / 2 := by rw [← pow_succ]; gcongr; linarith
      _ ≤ l := hl
  refine hC _ ⟨hCJ, hpow, ?_⟩
  calc l ^ C ≤ (Real.log J ^ b) ^ C := pow_le_pow_left₀ (le_trans (by positivity) hpow) hl' C
    _ ≤ J := by rwa [← pow_mul]

def PrimeWindow₂ (C₀ : ℕ) (J : ℝ) : Type := {p : Nat.Primes // J ^ C₀ ≤ (p : ℕ) ∧ ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀}
theorem PrimeWindow₂.val_injective (C₀ : ℕ) (J : ℝ) : Function.Injective fun p : PrimeWindow₂ C₀ J => p.1.1 :=
  fun _ _ h => Subtype.ext (Subtype.ext h)
theorem PrimeWindow₂.mem_window_iff {C₀ : ℕ} {J : ℝ} {q : ℕ} :
    q ∈ (Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime ↔ ∃ p : PrimeWindow₂ C₀ J, p.1.1 = q := by
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hq⟩
    exact ⟨⟨⟨q, hq⟩, Nat.ceil_le.1 h1, (Nat.le_floor_iff' hq.ne_zero).1 h2⟩, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨⟨Nat.ceil_le.2 p.2.1, Nat.le_floor p.2.2⟩, p.1.2⟩
theorem PrimeWindow₂.finite (C₀ : ℕ) (J : ℝ) : Finite (PrimeWindow₂ C₀ J) :=
  Finite.of_injective (β := ↥((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime))
    (fun p => ⟨p.1.1, PrimeWindow₂.mem_window_iff.2 ⟨p, rfl⟩⟩) fun _ _ h => PrimeWindow₂.val_injective C₀ J (Subtype.mk.inj h)
instance (C₀ : ℕ) (J : ℝ) : Finite (PrimeWindow₂ C₀ J) := PrimeWindow₂.finite C₀ J
def nP (C₀ : ℕ) (J : ℝ) : ℕ := ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card
theorem PrimeWindow₂.card_le {C₀ : ℕ} {J : ℝ} (T : Finset (PrimeWindow₂ C₀ J)) : T.card ≤ nP C₀ J :=
  Finset.card_le_card_of_injOn (fun p => p.1.1) (fun p _ => Finset.mem_coe.2 (PrimeWindow₂.mem_window_iff.2 ⟨p, rfl⟩))
    (PrimeWindow₂.val_injective C₀ J).injOn
def Most {C₀ : ℕ} {J : ℝ} (ε : ℝ) (Q : PrimeWindow₂ C₀ J → Prop) : Prop :=
  ∃ bad : Finset ℕ, (bad.card : ℝ) ≤ ε * nP C₀ J ∧ ∀ p : PrimeWindow₂ C₀ J, p.1.1 ∉ bad → Q p
namespace Most
variable {C₀ : ℕ} {J ε ε' : ℝ} {Q Q' : PrimeWindow₂ C₀ J → Prop}
theorem of_forall (hε : 0 ≤ ε) (h : ∀ p, Q p) : Most ε Q := ⟨∅, by simpa using by positivity, fun p _ => h p⟩
theorem mono (h : Most ε Q) (hε : ε ≤ ε') (hQ : ∀ p, Q p → Q' p) : Most ε' Q' :=
  let ⟨b, hb, H⟩ := h
  ⟨b, hb.trans (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)), fun p hp => hQ p (H p hp)⟩
theorem of_finset (T : Finset (PrimeWindow₂ C₀ J)) (hT : (T.card : ℝ) ≤ ε * nP C₀ J) (h : ∀ p ∉ T, Q p) : Most ε Q :=
  ⟨T.image fun p => p.1.1, le_trans (by exact_mod_cast Finset.card_image_le) hT,
    fun p hp => h p fun hpT => hp (Finset.mem_image_of_mem _ hpT)⟩
theorem and (h : Most ε Q) (h' : Most ε' Q') : Most (ε + ε') fun p => Q p ∧ Q' p := by
  obtain ⟨b, hb, H⟩ := h
  obtain ⟨b', hb', H'⟩ := h'
  refine ⟨b ∪ b', ?_, fun p hp => ?_⟩
  · have : ((b ∪ b').card : ℝ) ≤ b.card + b'.card := by exact_mod_cast Finset.card_union_le b b'
    linarith
  · rw [Finset.mem_union, not_or] at hp
    exact ⟨H p hp.1, H' p hp.2⟩
theorem forall_fin {N : ℕ} {Q : Fin N → PrimeWindow₂ C₀ J → Prop} (h : ∀ i, Most ε (Q i)) :
    Most (N * ε) fun p => ∀ i, Q i p := by
  choose b hb H using h
  refine ⟨Finset.univ.biUnion b, ?_, fun p hp i => H i p fun hi => hp (Finset.mem_biUnion.2 ⟨i, by simp, hi⟩)⟩
  calc ((Finset.univ.biUnion b).card : ℝ) ≤ ∑ i, ((b i).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin N, ε * nP C₀ J := Finset.sum_le_sum fun i _ => hb i
    _ = N * ε * nP C₀ J := by simp [mul_assoc]
theorem exists_good (h : Most ε Q) (hε : ε < 1) (hn : 0 < nP C₀ J) : ∃ p, Q p := by
  obtain ⟨b, hb, H⟩ := h
  have hn' : (0 : ℝ) < nP C₀ J := by exact_mod_cast hn
  have hlt : b.card < nP C₀ J := by exact_mod_cast hb.trans_lt (mul_lt_of_lt_one_left hn' hε)
  obtain ⟨q, hq, hqb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨p, rfl⟩ := PrimeWindow₂.mem_window_iff.1 hq
  exact ⟨p, H p hqb⟩
theorem of_log_sum (f : Nat.Primes → ℝ) (h0 : ∀ p, 0 ≤ f p) {B δ : ℝ} (hδ : 0 < δ)
    (h : ∀ s : Finset Nat.Primes, ∑ p ∈ s, f p * Real.log (p : ℕ) ≤ B) (hB : 2 * B ≤ ε * δ * nP C₀ J) :
    Most (C₀ := C₀) (J := J) ε fun p => f p.1 ≤ δ := by
  classical
  have := Fintype.ofFinite (PrimeWindow₂ C₀ J)
  have hB0 : 0 ≤ B := by simpa using h ∅
  have hM : 0 ≤ ε * nP C₀ J := nonneg_of_mul_nonneg_right (a := δ) (by linarith) hδ
  have hlog : ∀ p : Nat.Primes, 1 ≤ 2 * Real.log (p : ℕ) := fun p => by
    have : Real.log 2 ≤ Real.log (p : ℕ) := Real.log_le_log two_pos (by exact_mod_cast p.2.two_le)
    linarith [Real.log_two_gt_d9]
  have hsum : ∑ p : PrimeWindow₂ C₀ J, f p.1 ≤ δ * (ε * nP C₀ J) :=
    calc ∑ p : PrimeWindow₂ C₀ J, f p.1 ≤ ∑ p : PrimeWindow₂ C₀ J, 2 * (f p.1 * Real.log (p.1 : ℕ)) :=
          Finset.sum_le_sum fun p _ => by nlinarith [h0 p.1, hlog p.1]
      _ = 2 * ∑ q ∈ Finset.univ.image fun p : PrimeWindow₂ C₀ J => p.1, f q * Real.log (q : ℕ) := by
          rw [← Finset.mul_sum]
          exact congrArg _ (Finset.sum_image (f := fun q : Nat.Primes => f q * Real.log (q : ℕ))
            fun _ _ _ _ h => Subtype.ext h).symm
      _ ≤ 2 * B := by gcongr; exact h _
      _ ≤ δ * (ε * nP C₀ J) := by linarith
  exact of_finset _ (Scale.card_filter_lt_le _ _ (fun p _ => h0 p.1) hδ.le hM hsum) fun p hp => by simpa using hp
theorem not_dvd {m : ℤ} (hm : m ≠ 0) (h : 2 * Real.log |(m : ℝ)| ≤ ε * nP C₀ J) :
    Most (C₀ := C₀) (J := J) ε fun p => ¬ ((p.1.1 : ℕ) : ℤ) ∣ m := by
  have hm' : m.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hm
  refine ⟨m.natAbs.primeFactors, (Scale.card_primeFactors_le hm').trans ?_, fun p hp hd => hp ?_⟩
  · rwa [Nat.cast_natAbs, Int.cast_abs]
  · exact Nat.mem_primeFactors.2 ⟨p.1.2, Int.natCast_dvd.1 hd, hm'⟩
theorem choice {Θ : Type} [Fintype Θ] [Nonempty Θ] (f₀ : Θ → ℝ) (f : Θ → PrimeWindow₂ C₀ J → ℝ)
    (h₀ : ∀ θ, 0 ≤ f₀ θ) (h : ∀ θ p, 0 ≤ f θ p) {B₀ B : ℝ} (hB₀ : (𝔼 θ, f₀ θ) ≤ B₀) (hε : 0 < ε)
    (hB : Most ε' fun p => (𝔼 θ, f θ p) ≤ B) :
    ∃ θ, f₀ θ ≤ 3 * B₀ ∧ Most (ε + ε') fun p => f θ p ≤ 3 * B / ε := by
  classical
  have := Fintype.ofFinite (PrimeWindow₂ C₀ J)
  set good : Finset (PrimeWindow₂ C₀ J) := Finset.univ.filter fun p => (𝔼 θ, f θ p) ≤ B
  have hmean : (𝔼 θ, ∑ p ∈ good, f θ p) ≤ B * good.card := by
    rw [Finset.expect_sum_comm, mul_comm, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun p hp => (Finset.mem_filter.1 hp).2
  obtain ⟨θ, hθ₀, hθ⟩ := Scale.exists_le_three_mul f₀ (fun θ => ∑ p ∈ good, f θ p) h₀
    (fun θ => Finset.sum_nonneg fun p _ => h θ p) hB₀ hmean
  refine ⟨θ, hθ₀, ?_⟩
  have hcard : ((good.filter fun p => 3 * B / ε < f θ p).card : ℝ) ≤ ε * good.card := by
    rcases good.eq_empty_or_nonempty with hg | ⟨p, hp⟩
    · simp [hg]
    have hB0 : 0 ≤ B := (Finset.expect_nonneg fun θ _ => h θ p).trans (Finset.mem_filter.1 hp).2
    refine Scale.card_filter_lt_le _ _ (fun p _ => h θ p) (by positivity) (by positivity) (hθ.trans_eq ?_)
    field_simp
  have hMarkov : Most ε fun p => p ∈ good → f θ p ≤ 3 * B / ε := by
    refine of_finset _ (hcard.trans ?_) fun p hp hg => not_lt.1 fun hlt => hp (Finset.mem_filter.2 ⟨hg, hlt⟩)
    gcongr
    exact PrimeWindow₂.card_le good
  exact (hMarkov.and hB).mono le_rfl fun p hp => hp.1 (Finset.mem_filter.2 ⟨Finset.mem_univ p, hp.2⟩)
end Most
theorem eventually_pow_nine_le_primeCount {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in adm, s.J ^ 9 ≤ nP C₀ s.J := by
  filter_upwards [ev_J_ge (361 ^ 2)] with s hJ
  have h1 : 1 ≤ s.J := le_trans (by norm_num) hJ
  have hx : 1 ≤ s.J ^ C₀ := one_le_pow₀ h1
  set m := ⌊s.J ^ C₀⌋₊
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have hlt : s.J ^ C₀ < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ s.J ^ C₀ := Nat.floor_le (by positivity)
  have hsub : Scale.bertrandPrimes m ⊆ (Finset.Icc ⌈s.J ^ C₀⌉₊ ⌊2 * s.J ^ C₀⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨hq1, hq2⟩ := Finset.mem_Ioc.1 hq
    refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans (by exact_mod_cast hq1)), Nat.le_floor ?_⟩
    have : (q : ℝ) ≤ 2 * m := by exact_mod_cast hq2
    linarith
  have hten : s.J ^ 10 ≤ 2 * m := by linarith [pow_le_pow_right₀ h1 h]
  exact (Scale.pow_nine_le_card hJ hten).trans (by exact_mod_cast Finset.card_le_card hsub)
theorem eventually_primeCount_pos {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in adm, 0 < nP C₀ s.J := by
  filter_upwards [eventually_pow_nine_le_primeCount h, ev_J_ge 1] with s hs h1
  exact_mod_cast (one_pos.trans_le (one_le_pow₀ h1)).trans_le hs

end AbcFoundations.JetTheory
