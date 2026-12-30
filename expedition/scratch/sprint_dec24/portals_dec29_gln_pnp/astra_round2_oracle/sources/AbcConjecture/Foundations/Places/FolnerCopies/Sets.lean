module

public import AbcConjecture.Foundations.Places.Folner.Lindeberg

@[expose] public section

open Filter Finset
noncomputable section
namespace AbcFoundations.FolnerCopies

def leaving (F : Finset ℕ) (q : ℕ) : Finset ℕ := F.filter fun d => d * q ∉ F

theorem card_leaving_mul (F : Finset ℕ) {q : ℕ} (hq : q ≠ 0) (q' : ℕ) :
    #(leaving F (q * q')) ≤ #(leaving F q) + #(leaving F q') := by
  have inj : #(leaving F (q * q') \ leaving F q) ≤ #(leaving F q') := by
    refine card_le_card_of_injOn (· * q) (fun d hd => ?_) fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hq.bot_lt e
    simp only [leaving, coe_sdiff, coe_filter, Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_not] at hd ⊢
    exact ⟨hd.2 hd.1.1, by rw [mul_assoc]; exact hd.1.2⟩
  have := le_card_sdiff (leaving F q) (leaving F (q * q'))
  omega

theorem card_leaving_prime {N p n : ℕ} (hp : p.Prime) (h : p ^ n ∣ N) :
    #(leaving N.divisors p) * (n + 1) ≤ #N.divisors := by
  have mem : ∀ {d}, d ∈ leaving N.divisors p → d ∣ N ∧ N ≠ 0 ∧ ¬d * p ∣ N := fun hd => by
    simp only [leaving, mem_filter, Nat.mem_divisors, not_and, not_not] at hd
    exact ⟨hd.1.1, hd.1.2, fun e => hd.1.2 (hd.2 e)⟩
  have dvd : ∀ {d k}, d ∈ leaving N.divisors p → k < n + 1 → p ^ k ∣ d := fun {d k} hd hk => by
    obtain ⟨⟨e, rfl⟩, -, out⟩ := mem hd
    have cop : Nat.Coprime p e := hp.coprime_iff_not_dvd.2 fun h => out (mul_dvd_mul_left d h)
    exact (pow_dvd_pow p (Nat.lt_succ_iff.1 hk)).trans ((cop.pow_left n).dvd_of_dvd_mul_right h)
  have le : ∀ {c k k'}, p ^ k * c ∈ leaving N.divisors p → p ^ k' * c ∈ leaving N.divisors p → k' ≤ k :=
    fun {c k k'} hk hk' => not_lt.1 fun lt => (mem hk).2.2 (Dvd.dvd.trans (by
      rw [mul_right_comm, ← pow_succ]
      exact mul_dvd_mul_right (pow_dvd_pow p lt) c) (mem hk').1)
  rw [← card_range (n + 1), ← card_product]
  refine card_le_card_of_injOn (fun z => z.1 / p ^ z.2) ?_ ?_
  · rintro ⟨d, k⟩ hz
    obtain ⟨hd, hk⟩ := mem_product.1 hz
    exact Nat.mem_divisors.2 ⟨(Nat.div_dvd_of_dvd (dvd hd (mem_range.1 hk))).trans (mem hd).1, (mem hd).2.1⟩
  · rintro ⟨d, k⟩ hz ⟨d', k'⟩ hz' e
    obtain ⟨hd, hk⟩ := mem_product.1 hz
    obtain ⟨hd', hk'⟩ := mem_product.1 hz'
    obtain ⟨c, rfl⟩ : p ^ k ∣ d := dvd hd (mem_range.1 hk)
    obtain ⟨c', rfl⟩ : p ^ k' ∣ d' := dvd hd' (mem_range.1 hk')
    simp only [Nat.mul_div_cancel_left _ (pow_pos hp.pos _)] at e
    subst e
    rw [le_antisymm (le hd hd') (le hd' hd)]

def folner (i : ℕ) : Finset ℕ := (i.factorial ^ i).divisors

theorem one_mem_folner (i : ℕ) : 1 ∈ folner i := Nat.one_mem_divisors.2 (by positivity)

theorem pos_of_mem_folner {i d : ℕ} (h : d ∈ folner i) : 0 < d := Nat.pos_of_mem_divisors h

private theorem card_leaving_folner {p i : ℕ} (hp : p.Prime) (hi : p ≤ i) :
    #(leaving (folner i) p) * (i + 1) ≤ #(folner i) :=
  card_leaving_prime hp (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hi) i)

theorem eventually_leaving_le {q : ℕ} (hq : q ≠ 0) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, (#(leaving (folner i) q) : ℝ) ≤ δ * #(folner i) := by
  induction q using Nat.recOnMul with
  | zero => exact absurd rfl hq
  | one =>
    refine fun δ hδ => .of_forall fun i => ?_
    rw [leaving, filter_false_of_mem (by simp), card_empty, Nat.cast_zero]
    positivity
  | prime p hp =>
    intro δ hδ
    filter_upwards [eventually_ge_atTop p, tendsto_natCast_atTop_atTop.eventually_ge_atTop δ⁻¹] with i hi hi'
    have bound : (#(leaving (folner i) p) : ℝ) * (i + 1) ≤ #(folner i) := by exact_mod_cast card_leaving_folner hp hi
    have big : 1 ≤ δ * (i + 1) := by
      rw [← inv_le_iff_one_le_mul₀' hδ]
      linarith
    calc (#(leaving (folner i) p) : ℝ) ≤ δ * (i + 1) * #(leaving (folner i) p) :=
          le_mul_of_one_le_left (Nat.cast_nonneg _) big
      _ ≤ δ * #(folner i) := by
          rw [mul_assoc, mul_comm (i + 1 : ℝ)]
          exact mul_le_mul_of_nonneg_left bound hδ.le
  | mul q q' ih ih' =>
    intro δ hδ
    filter_upwards [ih (left_ne_zero_of_mul hq) _ (half_pos hδ), ih' (right_ne_zero_of_mul hq) _ (half_pos hδ)]
      with i h h'
    have sub : (#(leaving (folner i) (q * q')) : ℝ) ≤ #(leaving (folner i) q) + #(leaving (folner i) q') := by
      exact_mod_cast card_leaving_mul _ (left_ne_zero_of_mul hq) q'
    linarith

theorem eventually_one_le_card {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ i in atTop, 1 ≤ δ * #(folner i) := by
  filter_upwards [eventually_leaving_le two_ne_zero δ hδ] with i hi
  refine le_trans ?_ hi
  have ne : (folner i).Nonempty := ⟨1, one_mem_folner i⟩
  have top : (folner i).max' ne ∈ leaving (folner i) 2 := mem_filter.2 ⟨max'_mem _ _, fun h => by
    have := le_max' _ _ h
    have := pos_of_mem_folner (max'_mem _ ne)
    omega⟩
  exact_mod_cast card_pos.2 ⟨_, top⟩

def labels (F : Finset ℕ) : Finset ℕ := (F.sigma range).image fun z => Nat.pair z.1 z.2

theorem mem_labels {F : Finset ℕ} {c : ℕ} : c ∈ labels F ↔ c.unpair.1 ∈ F ∧ c.unpair.2 < c.unpair.1 := by
  simp only [labels, mem_image, mem_sigma, mem_range]
  refine ⟨?_, fun h => ⟨⟨_, _⟩, h, Nat.pair_unpair c⟩⟩
  rintro ⟨z, h, rfl⟩
  simpa only [Nat.unpair_pair] using h

def weight (i c : ℕ) : ℝ := 1 / √(#(folner i) * c.unpair.1)

theorem sum_weight_sq (i : ℕ) {F : Finset ℕ} (hF : F ⊆ folner i) :
    ∑ c ∈ labels F, weight i c ^ 2 = #F / #(folner i) := by
  rw [labels, sum_image fun z _ z' _ e => by
    obtain ⟨e₁, e₂⟩ := Nat.pair_eq_pair.1 e
    exact Sigma.ext e₁ (heq_of_eq e₂), sum_sigma, card_eq_sum_ones F, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun d hd => ?_
  have pos : (0 : ℝ) < d := Nat.cast_pos.2 (pos_of_mem_folner (hF hd))
  simp only [weight, Nat.unpair_pair, sum_const, card_range, nsmul_eq_mul]
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp
  simp

private theorem card_folner_pos (i : ℕ) : (0 : ℝ) < #(folner i) := Nat.cast_pos.2 (card_pos.2 ⟨1, one_mem_folner i⟩)

theorem weight_pos {i c : ℕ} (hc : c ∈ labels (folner i)) : 0 < weight i c := by
  have := card_folner_pos i
  have : (0 : ℝ) < c.unpair.1 := Nat.cast_pos.2 (pos_of_mem_folner (mem_labels.1 hc).1)
  rw [weight]
  positivity

def word (i : ℕ) : CopyWord where
  s := labels (folner i)
  w := weight i
  pos _ := weight_pos
  sq := by rw [sum_weight_sq i Subset.rfl, div_self (card_folner_pos i).ne']

theorem fine_word : CopyWord.Fine word := by
  intro ε hε
  filter_upwards [eventually_one_le_card (pow_pos hε 2)] with i hi c hc
  have one : (1 : ℝ) ≤ c.unpair.1 := Nat.one_le_cast.2 (pos_of_mem_folner (mem_labels.1 hc).1)
  have pos := card_folner_pos i
  refine le_of_sq_le_sq ?_ hε.le
  change weight i c ^ 2 ≤ _
  rw [weight, div_pow, Real.sq_sqrt (by positivity), one_pow, div_le_iff₀ (by positivity), ← mul_assoc]
  exact hi.trans (le_mul_of_one_le_right (by positivity) one)

structure Absorbs (W : CopyWord) (q : ℕ) (δ : ℝ) (T : Finset ℕ) (e : Fin q × ℕ → ℕ) : Prop where
  sub : T ⊆ W.s
  mem : ∀ k, ∀ c ∈ T, e (k, c) ∈ W.s
  inj : Function.Injective e
  weight : ∀ k, ∀ c ∈ T, W.w (e (k, c)) = W.w c * (1 / √q)
  rest : ∑ c ∈ W.s \ T, W.w c ^ 2 ≤ δ

theorem eventually_absorbs {q : ℕ} (hq : 0 < q) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∃ T e, Absorbs (word i) q δ T e := by
  filter_upwards [eventually_leaving_le hq.ne' δ hδ] with i hi
  refine ⟨(word i).s \ labels (leaving (folner i) q),
    fun z => Nat.pair (z.2.unpair.1 * q) (z.2.unpair.2 * q + z.1), sdiff_subset, fun k c hc => ?_, ?_,
    fun k c _ => ?_, ?_⟩
  · simp only [word, Finset.mem_sdiff, mem_labels, leaving, mem_filter, Nat.unpair_pair] at hc ⊢
    refine ⟨by tauto, ?_⟩
    calc c.unpair.2 * q + k < (c.unpair.2 + 1) * q := by rw [add_one_mul]; exact Nat.add_lt_add_left k.2 _
      _ ≤ c.unpair.1 * q := Nat.mul_le_mul_right q hc.1.2
  · rintro ⟨k, c⟩ ⟨k', c'⟩ e
    obtain ⟨e₁, e₂⟩ := Nat.pair_eq_pair.1 e
    have hk : k = k' := Fin.ext (by
      simpa only [Nat.mul_add_mod_of_lt k.2, Nat.mul_add_mod_of_lt k'.2] using congrArg (· % q) e₂)
    subst hk
    have hc : c.unpair = c'.unpair := Prod.ext (Nat.eq_of_mul_eq_mul_right hq e₁)
      (Nat.eq_of_mul_eq_mul_right hq (Nat.add_right_cancel e₂))
    rw [← Nat.pair_unpair c, hc, Nat.pair_unpair]
  · simp only [word, weight, Nat.unpair_pair, Nat.cast_mul]
    rw [← mul_assoc, Real.sqrt_mul' _ (Nat.cast_nonneg q), one_div_mul_one_div]
  · have sub : labels (leaving (folner i) q) ⊆ (word i).s := fun c hc =>
      mem_labels.2 ⟨filter_subset _ _ (mem_labels.1 hc).1, (mem_labels.1 hc).2⟩
    rw [Finset.sdiff_sdiff_eq_self sub]
    exact (sum_weight_sq i (filter_subset _ _)).trans_le ((div_le_iff₀ (card_folner_pos i)).2 hi)

end AbcFoundations.FolnerCopies
