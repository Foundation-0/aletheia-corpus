module

public import AbcConjecture.Foundations.Tiling.SupportFunction.CircleIntegrals

@[expose] public section

open Bornology Real
noncomputable section
namespace AbcFoundations.Tiling.SupportFunction
variable {V V' : Type} [Fintype V] [Fintype V'] {θ : ℝ}

theorem max_sub_min_three (a b c : ℝ) :
    max a (max b c) + max (-a) (max (-b) (-c)) = (|a - b| + |b - c| + |c - a|) / 2 := by
  simp only [max_def, abs]
  split_ifs <;> linarith

theorem width_triple (p q r : E2) (θ : ℝ) :
    supp (Set.range ![p, q, r]) θ + supp (Set.range ![p, q, r]) (θ + π) =
      (|dirForm θ (p - q)| + |dirForm θ (q - r)| + |dirForm θ (r - p)|) / 2 := by
  simp only [supp_triple, dirForm_add_pi, dirForm_sub, max_sub_min_three]

theorem supp_trapezoid_right {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (h : 0 ≤ cos θ) :
    supp (Set.range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) θ =
      max (dirForm θ !₂[a', 0]) (dirForm θ !₂[c', L]) := by
  refine le_antisymm (supp_range_le fun i => ?_) (max_le
    (le_supp_range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 1 θ)
    (le_supp_range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 3 θ))
  have h1 : dirForm θ !₂[a, 0] ≤ dirForm θ !₂[a', 0] := by
    simpa only [dirForm_mk, add_le_add_iff_right] using mul_le_mul_of_nonneg_right ha h
  have h2 : dirForm θ !₂[c, L] ≤ dirForm θ !₂[c', L] := by
    simpa only [dirForm_mk, add_le_add_iff_right] using mul_le_mul_of_nonneg_right hc h
  fin_cases i
  exacts [h1.trans (le_max_left _ _), le_max_left _ _, h2.trans (le_max_right _ _), le_max_right _ _]

theorem supp_trapezoid_left {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (h : cos θ ≤ 0) :
    supp (Set.range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) θ =
      max (dirForm θ !₂[a, 0]) (dirForm θ !₂[c, L]) := by
  refine le_antisymm (supp_range_le fun i => ?_) (max_le
    (le_supp_range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 0 θ)
    (le_supp_range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 2 θ))
  have h1 : dirForm θ !₂[a', 0] ≤ dirForm θ !₂[a, 0] := by
    simpa only [dirForm_mk, add_le_add_iff_right] using mul_le_mul_of_nonpos_right ha h
  have h2 : dirForm θ !₂[c', L] ≤ dirForm θ !₂[c, L] := by
    simpa only [dirForm_mk, add_le_add_iff_right] using mul_le_mul_of_nonpos_right hc h
  fin_cases i
  exacts [le_max_left _ _, h1.trans (le_max_left _ _), le_max_right _ _, h2.trans (le_max_right _ _)]

theorem supp_corners_up (k : V → E2) {a a' d : ℝ} (h : ∀ i, -d ≤ k i 1) (ha : ∃ i, k i 0 = a)
    (ha' : ∃ i, k i 0 = a') (hθ : 0 ≤ sin θ) :
    supp (Set.range (Sum.elim k ![!₂[a, -d], !₂[a', -d]])) θ = supp (Set.range k) θ := by
  have corner : ∀ x : ℝ, (∃ i, k i 0 = x) → dirForm θ !₂[x, -d] ≤ supp (Set.range k) θ := by
    rintro _ ⟨i, rfl⟩
    refine le_trans ?_ (le_supp_range k i θ)
    rw [dirForm_mk, dirForm]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (h i) hθ) _
  have : Nonempty V := ⟨ha.choose⟩
  refine le_antisymm (supp_range_le ?_)
    (supp_range_le fun i => le_supp_range (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inl i) θ)
  rintro (i | i)
  · exact le_supp_range k i θ
  · fin_cases i
    exacts [corner a ha, corner a' ha']

theorem supp_corners_low (k : V → E2) {a a' d : ℝ} (h : ∀ i, a ≤ k i 0 ∧ k i 0 ≤ a' ∧ -d ≤ k i 1)
    (hθ : sin θ ≤ 0) :
    supp (Set.range (Sum.elim k ![!₂[a, -d], !₂[a', -d]])) θ =
      max (dirForm θ !₂[a, -d]) (dirForm θ !₂[a', -d]) := by
  refine le_antisymm (supp_range_le ?_) (max_le
    (le_supp_range (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inr 0) θ)
    (le_supp_range (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inr 1) θ))
  rintro (i | i)
  · obtain ⟨h1, h2, h3⟩ := h i
    have hs := mul_le_mul_of_nonpos_right h3 hθ
    rw [Sum.elim_inl, dirForm_mk, dirForm_mk, dirForm]
    rcases le_total 0 (cos θ) with hc | hc
    · exact le_max_of_le_right (add_le_add (mul_le_mul_of_nonneg_right h2 hc) hs)
    · exact le_max_of_le_left (add_le_add (mul_le_mul_of_nonpos_right h1 hc) hs)
  · fin_cases i
    exacts [le_max_left _ _, le_max_right _ _]

theorem dirForm_le_edge {p : E2} {H : ℝ} (h0 : p 0 * cos θ ≤ 0) (h1 : 0 ≤ p 1) (h2 : p 1 ≤ H) :
    dirForm θ p ≤ max (dirForm θ 0) (dirForm θ !₂[0, H]) := by
  rw [dirForm_zero, dirForm_mk, dirForm]
  rcases le_total 0 (sin θ) with hs | hs
  · exact le_max_of_le_right (by linarith [mul_le_mul_of_nonneg_right h2 hs])
  · exact le_max_of_le_left (by linarith [mul_nonpos_of_nonneg_of_nonpos h1 hs])

theorem supp_edge (y : V → E2) {u v : V} {H : ℝ} (hu : y u = 0) (hv : y v = !₂[0, H])
    (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ H) (b : E2) (hb : b 0 ≤ 0 ∧ 0 ≤ b 1 ∧ b 1 ≤ H) (θ : ℝ) :
    supp (Set.range fun o : Option V => o.elim b y) θ - supp (Set.range y) θ =
      supp (Set.range ![0, !₂[0, H], b]) θ - supp (Set.range ![0, !₂[0, H]]) θ := by
  have : Nonempty V := ⟨u⟩
  have hedge : max (dirForm θ 0) (dirForm θ !₂[0, H]) ≤ supp (Set.range y) θ :=
    max_le (hu ▸ le_supp_range y u θ) (hv ▸ le_supp_range y v θ)
  rw [supp_range_option, supp_triple, supp_pair, ← max_assoc]
  rcases le_total 0 (cos θ) with hc | hc
  · have hle := dirForm_le_edge (θ := θ) (mul_nonpos_of_nonpos_of_nonneg hb.1 hc) hb.2.1 hb.2.2
    rw [max_eq_right (hle.trans hedge), max_eq_left hle, sub_self, sub_self]
  · have heq : supp (Set.range y) θ = max (dirForm θ 0) (dirForm θ !₂[0, H]) :=
      le_antisymm (supp_range_le fun w =>
        dirForm_le_edge (mul_nonpos_of_nonneg_of_nonpos (hy w).1 hc) (hy w).2.1 (hy w).2.2) hedge
    rw [heq, max_comm]

theorem mul_cos_le_sin {s : ℝ} (hs : 0 ≤ s) (h1 : min s (π / 2) ≤ θ) (h2 : θ ≤ π / 2) : s * cos θ ≤ sin θ := by
  rcases h2.eq_or_lt with rfl | hlt
  · simp
  have hsθ : s ≤ θ := (min_le_iff.1 h1).resolve_right (not_le.2 hlt)
  have hcos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hlt⟩
  have htan := hsθ.trans (le_tan (hs.trans hsθ) hlt)
  rwa [tan_eq_sin_div_cos, le_div_iff₀ hcos] at htan

theorem dirForm_le_apex {p : E2} {ϖ Y H : ℝ} (hH : 0 < H) (hϖ : 0 ≤ ϖ) (hY : 0 ≤ Y)
    (hp : p 1 = 0 ∧ -ϖ ≤ p 0 ∧ p 0 ≤ Y) (h1 : min (Y / H) (π / 2) ≤ θ) (h2 : θ ≤ π - min (ϖ / H) (π / 2)) :
    dirForm θ p ≤ dirForm θ !₂[0, H] := by
  rw [dirForm_mk, dirForm, hp.1, zero_mul, zero_mul, add_zero, zero_add]
  rcases le_total θ (π / 2) with hθ | hθ
  · have hslope := mul_cos_le_sin (div_nonneg hY hH.le) h1 hθ
    have h0 : 0 ≤ θ := (le_min (div_nonneg hY hH.le) pi_div_two_pos.le).trans h1
    have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_div_two_pos], hθ⟩
    rw [div_mul_eq_mul_div, div_le_iff₀' hH] at hslope
    exact (mul_le_mul_of_nonneg_right hp.2.2 hc).trans hslope
  · have hslope := mul_cos_le_sin (θ := π - θ) (div_nonneg hϖ hH.le) (by linarith) (by linarith)
    have h0 : 0 ≤ min (ϖ / H) (π / 2) := le_min (div_nonneg hϖ hH.le) pi_div_two_pos.le
    have hc : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hθ (by linarith [pi_div_two_pos])
    rw [cos_pi_sub, sin_pi_sub, div_mul_eq_mul_div, div_le_iff₀' hH] at hslope
    linarith [mul_le_mul_of_nonpos_right hp.2.1 hc]

theorem supp_top_mono (base : V → E2) (k : V' → E2) (t : E2) (h0 : ∃ i, k i = 0) (θ : ℝ) :
    supp (Set.range fun o : Option V => o.elim t base) θ ≤ supp (Set.range (Sum.elim base fun i => t + k i)) θ := by
  obtain ⟨i, hi⟩ := h0
  refine supp_range_le ?_
  rintro (_ | v)
  · simpa [hi] using le_supp_range (Sum.elim base fun i => t + k i) (.inr i) θ
  · exact le_supp_range (Sum.elim base fun i => t + k i) (.inl v) θ

theorem supp_top_add [Nonempty V'] (base : V → E2) (k : V' → E2) (t : E2)
    (h : ∀ v, dirForm θ (base v) ≤ dirForm θ t) :
    supp (Set.range fun o : Option V => o.elim t base) θ + supp (Set.range k) θ ≤
      supp (Set.range (Sum.elim base fun i => t + k i)) θ := by
  have h1 : supp (Set.range fun o : Option V => o.elim t base) θ ≤ dirForm θ t := by
    refine supp_range_le ?_
    rintro (_ | v)
    exacts [le_rfl, h v]
  have h2 : supp (Set.range k) θ ≤ supp (Set.range (Sum.elim base fun i => t + k i)) θ - dirForm θ t :=
    supp_range_le fun i => by
      rw [le_sub_iff_add_le', ← dirForm_add]
      exact le_supp_range (Sum.elim base fun i => t + k i) (.inr i) θ
  linarith

omit [Fintype V'] in
theorem supp_le_radius [Nonempty V'] {k : V' → E2} {δ : ℝ} (hk : ∀ i, ‖k i‖ ≤ δ) (θ : ℝ) :
    supp (Set.range k) θ ≤ δ :=
  supp_range_le fun i => (le_abs_self _).trans ((abs_dirForm_le θ _).trans (hk i))

omit [Fintype V'] in
theorem supp_le_radius_mul [Nonempty V'] {k : V' → E2} {δ s : ℝ} (hk : ∀ i, k i 0 ≤ 0 ∧ ‖k i‖ ≤ δ) (h0 : 0 ≤ θ)
    (h1 : θ ≤ s) (h2 : θ ≤ π / 2) : supp (Set.range k) θ ≤ δ * s := by
  refine supp_range_le fun i => ?_
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_div_two_pos], h2⟩
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_div_two_pos])
  have hk1 : k i 1 ≤ δ := (le_abs_self _).trans ((PiLp.norm_apply_le (k i) 1).trans (hk i).2)
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hk i).2
  have := mul_le_mul hk1 ((sin_le h0).trans h1) hs hδ
  rw [dirForm]
  linarith [mul_nonpos_of_nonpos_of_nonneg (hk i).1 hc]

end AbcFoundations.Tiling.SupportFunction
