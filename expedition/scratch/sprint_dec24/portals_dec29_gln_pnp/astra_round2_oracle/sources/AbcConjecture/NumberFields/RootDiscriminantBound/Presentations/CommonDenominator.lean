import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.CommonDenominatorIdeals
import AbcConjecture.NumberFields.AllDegrees.GeometryOfNumbers.BalancedElement

noncomputable section
namespace AbcNumberFields.DegreeFree
open NumberField Module CommonDenominatorParts

section Lemmas
variable {F : Type} [Field F] [NumberField F]

private lemma house_le_of_places {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨φ⟩ := (inferInstance : Nonempty (F →+* ℂ))
  have hB : 0 ≤ B := by
    have h0 := h (InfinitePlace.mk φ)
    rw [InfinitePlace.apply] at h0
    exact (norm_nonneg _).trans h0
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).2 fun ψ => ?_
  rw [canonicalEmbedding.apply_at]
  have h1 := h (InfinitePlace.mk ψ)
  rwa [InfinitePlace.apply] at h1

private lemma le_exp_posLog (x : ℝ) : x ≤ Real.exp (Real.posLog x) := by
  rcases le_or_gt x 0 with hx | hx
  · exact hx.trans (Real.exp_pos _).le
  · calc x = Real.exp (Real.log x) := (Real.exp_log hx).symm
      _ ≤ Real.exp (Real.posLog x) := Real.exp_le_exp.mpr (le_max_right _ _)

private lemma exists_small_mem {D ε : ℝ} (hD : 2 * differentSize F + 5 ≤ D) (hε : 0 < ε)
    (J : Ideal (𝓞 F)) (hJ : J ≠ ⊥) (Z : InfinitePlace F → ℝ) (hZ : ∀ w, 0 ≤ Z w)
    (hsum : Real.log (Ideal.absNorm J) +
      ∑ w : InfinitePlace F, w.mult * Real.posLog (Real.exp (7 * D) * Z w / (4 * ε)) ≤
        2 * finrank ℚ F * D) :
    ∃ a ∈ J, a ≠ 0 ∧ ∀ w : InfinitePlace F, w (a : F) ≤ Real.exp (4 * D) ∧ w (a : F) * Z w ≤ ε := by
  obtain ⟨-, hlog3, -, hD3⟩ := size_facts hD
  have hμ : 0 < coverRadius F := by
    unfold coverRadius
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    positivity
  obtain ⟨p, hp⟩ : ∃ p : InfinitePlace F → ℝ,
      p = fun w => Real.posLog (Real.exp (4 * D) * Z w / ε) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : InfinitePlace F → ℝ,
      N = fun w => Real.exp (4 * D - p w - Real.log (3 * coverRadius F)) := ⟨_, rfl⟩
  have hNpos : ∀ w, 0 < N w := fun w => by rw [hN]; exact Real.exp_pos _
  have h3N : ∀ w, 3 * coverRadius F * N w = Real.exp (4 * D - p w) := by
    intro w
    rw [hN]
    dsimp only
    rw [Real.exp_sub (4 * D - p w), Real.exp_log (by positivity)]
    field_simp
  have hp0 : ∀ w, 0 ≤ p w := fun w => by rw [hp]; exact Real.posLog_nonneg
  have hJ0 : (J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≠ 0 := by
    simpa [FractionalIdeal.coeIdeal_eq_zero] using hJ
  have hsummult : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hD5 : 5 ≤ D := by linarith
  have h4 : 4 * Real.exp (4 * D) ≤ Real.exp (7 * D) := by
    have he : Real.exp (7 * D) = Real.exp (3 * D) * Real.exp (4 * D) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : (4 : ℝ) ≤ Real.exp (3 * D) := by
      have := Real.add_one_le_exp (3 * D); linarith
    rw [he]
    exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
  have hpw : ∀ w, p w ≤ Real.posLog (Real.exp (7 * D) * Z w / (4 * ε)) := by
    intro w
    rw [hp]
    have hZw := hZ w
    apply Real.posLog_le_posLog
    · have : 0 ≤ Real.exp (4 * D) * Z w / ε := by positivity
      linarith
    · rw [div_le_div_iff₀ hε (by positivity)]
      have := mul_le_mul_of_nonneg_right h4 (mul_nonneg hZw hε.le)
      nlinarith
  have hnorm : ((FractionalIdeal.absNorm (J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) : ℚ) : ℝ) ≤
      ∏ w, N w ^ w.mult := by
    rw [FractionalIdeal.coeIdeal_absNorm]
    have hNJ : (0 : ℝ) < Ideal.absNorm J := by
      exact_mod_cast Nat.pos_of_ne_zero (by simpa [Ideal.absNorm_eq_zero_iff] using hJ)
    have hprod : ∏ w, N w ^ w.mult = Real.exp (∑ w : InfinitePlace F,
        (w.mult : ℝ) * (4 * D - p w - Real.log (3 * coverRadius F))) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [hN]
      dsimp only
      rw [← Real.exp_nat_mul]
    rw [hprod]
    push_cast
    have hexp : ∑ w : InfinitePlace F, (w.mult : ℝ) * (4 * D - p w - Real.log (3 * coverRadius F)) =
        finrank ℚ F * (4 * D - Real.log (3 * coverRadius F)) - ∑ w : InfinitePlace F,
          (w.mult : ℝ) * p w := by
      rw [← hsummult, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => by ring
    have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * p w ≤ ∑ w : InfinitePlace F,
        (w.mult : ℝ) * Real.posLog (Real.exp (7 * D) * Z w / (4 * ε)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hpw w) (Nat.cast_nonneg _)
    have hd0 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
    have hkey : 0 ≤ (finrank ℚ F : ℝ) * (2 * D - Real.log (3 * coverRadius F)) :=
      mul_nonneg hd0 (by linarith)
    calc (Ideal.absNorm J : ℝ) = Real.exp (Real.log (Ideal.absNorm J)) := (Real.exp_log hNJ).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by rw [hexp]; nlinarith)
  obtain ⟨u, hu, hbal⟩ :=
    balancedElement F (J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) N hJ0 hNpos hnorm
  obtain ⟨a, ha, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hu
  have hwa : ∀ w : InfinitePlace F, w (a : F) ≤ Real.exp (4 * D - p w) := fun w => by
    rw [← h3N]; exact (hbal w).2
  refine ⟨a, ha, ?_, fun w => ⟨?_, ?_⟩⟩
  · intro h0
    have w0 : InfinitePlace F := Classical.arbitrary _
    have h1 := (hbal w0).1
    rw [h0] at h1
    simp only [map_zero] at h1
    have := mul_pos hμ (hNpos w0)
    linarith
  · exact (hwa w).trans (Real.exp_le_exp.mpr (by linarith [hp0 w]))
  · have hx' : p w = Real.posLog (Real.exp (4 * D) * Z w / ε) := by rw [hp]
    have h1 : w (a : F) * Z w ≤ Real.exp (4 * D - p w) * Z w :=
      mul_le_mul_of_nonneg_right (hwa w) (hZ w)
    have h2 : Real.exp (4 * D - p w) * Z w =
        (Real.exp (4 * D) * Z w / ε) * ε * Real.exp (- p w) := by
      rw [sub_eq_add_neg, Real.exp_add]; field_simp
    have h3 : (Real.exp (4 * D) * Z w / ε) * ε * Real.exp (- p w) ≤
        Real.exp (p w) * ε * Real.exp (- p w) := by
      rw [hx']
      gcongr
      exact le_exp_posLog _
    have h5 : Real.exp (p w) * ε * Real.exp (- p w) = ε := by
      rw [mul_comm (Real.exp (p w)), mul_assoc, ← Real.exp_add]; simp
    linarith

private lemma dualIdeal_zero : dualIdeal (0 : F) = ⊤ := by
  refine (Ideal.eq_top_iff_one _).2 ?_
  rw [mem_dualIdeal]
  intro i
  exact ⟨0, by simp⟩

private lemma budget_infinitePlace_sub_le_div_mul_exp {R ε D : ℝ} (hR : 0 < R) (hε : 0 < ε) {g y : F}
    (h : IsBoundedDenominatorBudget R ε D g y) (w : InfinitePlace F) :
    w (g - y) ≤ ε / R * Real.exp (finrank ℚ F * D) := by
  obtain ⟨-, hb⟩ := h
  have hN : 0 ≤ Real.log (Ideal.absNorm (dualIdeal y)) := Real.log_natCast_nonneg _
  have hterm : (w.mult : ℝ) * Real.posLog (R * w (g - y) / ε) ≤
      ∑ v : InfinitePlace F, v.mult * Real.posLog (R * v (g - y) / ε) :=
    Finset.single_le_sum
      (f := fun v : InfinitePlace F => (v.mult : ℝ) * Real.posLog (R * v (g - y) / ε))
      (fun v _ => mul_nonneg (by positivity) Real.posLog_nonneg) (Finset.mem_univ w)
  have hpl : Real.posLog (R * w (g - y) / ε) ≤ finrank ℚ F * D := by
    have h1 : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
    have h0 := Real.posLog_nonneg (x := R * w (g - y) / ε)
    nlinarith
  have hx0 : 0 ≤ w (g - y) := apply_nonneg w _
  rcases hx0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have hq : 0 < R * w (g - y) / ε := by positivity
    have hlog : Real.log (R * w (g - y) / ε) ≤ finrank ℚ F * D := by
      rw [Real.posLog_apply] at hpl
      exact le_trans (le_max_right _ _) hpl
    have hexp : R * w (g - y) / ε ≤ Real.exp (finrank ℚ F * D) := by
      rw [← Real.exp_log hq]; exact Real.exp_le_exp.2 hlog
    rw [div_le_iff₀ hε] at hexp
    rw [div_mul_eq_mul_div, le_div_iff₀ hR]
    nlinarith

private lemma mean_bound {R ε D : ℝ} (hR : 0 < R) (hε : 0 < ε) (t : Finset F) (y : F → F)
    (ht : ∀ u ∈ t.powerset, IsBoundedDenominatorBudget R ε D (∑ g ∈ u, g) (∑ g ∈ u, y g))
    (V : InfinitePlace F → ℝ) (hV : ∀ w, V w = 0 ∨ ∃ g ∈ t, 0 ≤ V w ∧ V w ≤ w (g - y g)) :
    Real.log (Ideal.absNorm (t.inf fun g => dualIdeal (y g))) +
      ∑ w : InfinitePlace F, w.mult * Real.posLog (R * V w / (2 * ε)) ≤ 2 * finrank ℚ F * D := by
  have hN : (0 : ℝ) < 2 ^ t.card := by positivity
  have hideal : (2 : ℝ) ^ t.card * Real.log (Ideal.absNorm (t.inf fun g => dualIdeal (y g))) ≤
      2 * ∑ u ∈ t.powerset, Real.log (Ideal.absNorm (dualIdeal (∑ g ∈ u, y g))) := by
    have hle := prod_powerset_le t y 0
    simp only [zero_add] at hle
    have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
    simp only [map_pow, map_prod] at hdvd
    have hprod : (∏ u ∈ t.powerset, Ideal.absNorm (dualIdeal (∑ g ∈ u, y g)) ^ 2) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro u hu
      exact pow_ne_zero _ fun h => (ht u hu).1 (Ideal.absNorm_eq_zero_iff.1 h)
    have hpos := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hprod hdvd)
    have hle' := Nat.le_of_dvd (Nat.pos_of_ne_zero hprod) hdvd
    have hler : ((Ideal.absNorm (t.inf fun g => dualIdeal (y g)) ^ 2 ^ t.card : ℕ) : ℝ) ≤
        ((∏ u ∈ t.powerset, Ideal.absNorm (dualIdeal (∑ g ∈ u, y g)) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hle'
    have hlog := Real.log_le_log (by exact_mod_cast hpos) hler
    push_cast at hlog
    rw [Real.log_pow, Real.log_prod] at hlog
    · simp only [Real.log_pow] at hlog
      rw [Finset.mul_sum]
      push_cast at hlog
      exact hlog
    · intro u hu
      exact pow_ne_zero _ (by exact_mod_cast fun h => (ht u hu).1 (Ideal.absNorm_eq_zero_iff.1 h))
  have hplace : ∀ w : InfinitePlace F, (2 : ℝ) ^ t.card * Real.posLog (R * V w / (2 * ε)) ≤
      2 * ∑ u ∈ t.powerset, Real.posLog (R * w (∑ g ∈ u, g - ∑ g ∈ u, y g) / ε) := by
    intro w
    rcases hV w with h0 | ⟨g, hg, hV0, hVg⟩
    · rw [h0]
      simp only [mul_zero, zero_div, Real.posLog_zero]
      exact mul_nonneg zero_le_two (Finset.sum_nonneg fun u _ => Real.posLog_nonneg)
    · have hc : 0 ≤ R / ε := by positivity
      have key := sum_powerset_posLog_ge t (fun h => h - y h) 0 w hc hg
      have h1 : Real.posLog (R * V w / (2 * ε)) ≤ Real.posLog (R / ε * w (g - y g) / 2) := by
        apply Real.posLog_le_posLog
        · have : 0 ≤ R * V w / (2 * ε) := by positivity
          linarith
        · rw [show R * V w / (2 * ε) = R / ε * V w / 2 by ring]
          gcongr
      have h2 : ∀ u ∈ t.powerset, Real.posLog (R / ε * w (0 + ∑ h ∈ u, (h - y h))) =
          Real.posLog (R * w (∑ g ∈ u, g - ∑ g ∈ u, y g) / ε) := by
        intro u _
        rw [zero_add, Finset.sum_sub_distrib]
        ring_nf
      rw [Finset.sum_congr rfl h2] at key
      calc (2 : ℝ) ^ t.card * Real.posLog (R * V w / (2 * ε))
          ≤ 2 ^ t.card * Real.posLog (R / ε * w (g - y g) / 2) := by gcongr
        _ ≤ _ := key
  have hbud : ∑ u ∈ t.powerset, (Real.log (Ideal.absNorm (dualIdeal (∑ g ∈ u, y g))) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) *
        Real.posLog (R * w (∑ g ∈ u, g - ∑ g ∈ u, y g) / ε)) ≤
      2 ^ t.card * (finrank ℚ F * D) := by
    calc _ ≤ ∑ u ∈ t.powerset, ((finrank ℚ F : ℝ) * D) :=
          Finset.sum_le_sum fun u hu => (ht u hu).2
      _ = _ := by rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]; push_cast; ring
  have hmain : (2 : ℝ) ^ t.card * (Real.log (Ideal.absNorm (t.inf fun g => dualIdeal (y g))) +
      ∑ w : InfinitePlace F, w.mult * Real.posLog (R * V w / (2 * ε))) ≤
      2 ^ t.card * (2 * finrank ℚ F * D) := by
    rw [mul_add, Finset.mul_sum]
    calc _ ≤ 2 * ∑ u ∈ t.powerset, Real.log (Ideal.absNorm (dualIdeal (∑ g ∈ u, y g))) +
          ∑ w : InfinitePlace F, (w.mult : ℝ) *
            (2 * ∑ u ∈ t.powerset, Real.posLog (R * w (∑ g ∈ u, g - ∑ g ∈ u, y g) / ε)) := by
          refine add_le_add hideal (Finset.sum_le_sum fun w _ => ?_)
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (hplace w) (by positivity)
      _ = 2 * ∑ u ∈ t.powerset, (Real.log (Ideal.absNorm (dualIdeal (∑ g ∈ u, y g))) +
          ∑ w : InfinitePlace F, (w.mult : ℝ) *
            Real.posLog (R * w (∑ g ∈ u, g - ∑ g ∈ u, y g) / ε)) := by
          rw [Finset.sum_add_distrib, mul_add]
          congr 1
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 2 * (2 ^ t.card * (finrank ℚ F * D)) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left hmain hN

private lemma witness_sum {S : Set F} {D ε : ℝ} (hD : 2 * differentSize F + 5 ≤ D) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (y : F → F) (hy : ∀ g ∈ S, IsBoundedDenominatorBudget (Real.exp (7 * D)) ε D g (y g))
    (hB : ∀ t : Finset F, (t : Set F) ⊆ S → (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 →
      ∃ z, IsBoundedDenominatorBudget (Real.exp (7 * D)) ε D (∑ g ∈ t, g) z)
    (t : Finset F) (ht : (t : Set F) ⊆ S) (hc : (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1) :
    IsBoundedDenominatorBudget (Real.exp (7 * D)) ε D (∑ g ∈ t, g) (∑ g ∈ t, y g) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have h5 : (5 : ℝ) ≤ D := by obtain ⟨h1, -, h2, -⟩ := size_facts hD; linarith
    have hd0 : (0 : ℝ) ≤ finrank ℚ F := by positivity
    obtain ⟨z, hz⟩ := hB ∅ (by simp) (by simp; nlinarith)
    have h0 : IsBoundedDenominatorBudget (Real.exp (7 * D)) ε D ((0 : F) + 0) z := by simpa using hz
    have := budget_approximant_add_eq hD hε hε1 hz hz h0
    have hz0 : z = 0 := by simpa using this
    simpa [hz0] using hz
  | insert a t ha ih =>
    have hts : (t : Set F) ⊆ S := fun x hx => ht (by simp [hx])
    have hct : (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 := by
      refine le_trans ?_ hc
      exact_mod_cast Finset.card_le_card (Finset.subset_insert a t)
    obtain ⟨z, hz⟩ := hB (insert a t) ht hc
    rw [Finset.sum_insert ha] at hz ⊢
    have hz' := budget_approximant_add_eq hD hε hε1 (hy a (ht (by simp))) (ih hts hct) hz
    rw [Finset.sum_insert ha, ← hz']
    exact hz

end Lemmas

theorem commonDenominator : CommonDenominator := by
  intro F _ _ S D ε hD hε hε1 hS
  classical
  obtain ⟨hdisc, hcov, hD1, hD2⟩ := size_facts hD
  set R := Real.exp (7 * D) with hRdef
  have hR : 0 < R := Real.exp_pos _
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hB : ∀ t : Finset F, (t : Set F) ⊆ S → (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 →
      ∃ z, IsBoundedDenominatorBudget R ε D (∑ g ∈ t, g) z := fun t ht hc => budget_exists_approximant_of_hasDenominator (hS t ht hc)
  have hsingle : ∀ g ∈ S, ∃ z, IsBoundedDenominatorBudget R ε D g z := by
    intro g hg
    obtain ⟨z, hz⟩ := hB {g} (by simpa using hg) (by simp; nlinarith)
    exact ⟨z, by simpa using hz⟩
  set y : F → F := fun g => if h : g ∈ S then Classical.choose (hsingle g h) else 0 with hydef
  have hy : ∀ g ∈ S, IsBoundedDenominatorBudget R ε D g (y g) := by
    intro g hg
    simp only [hydef, hg, ↓reduceDIte]
    exact Classical.choose_spec (hsingle g hg)
  have hI : ∀ g, dualIdeal (y g) ≠ ⊥ := by
    intro g
    by_cases hg : g ∈ S
    · exact (hy g hg).1
    · simp [hydef, hg, dualIdeal_zero]
  have hsum := witness_sum hD hε hε1 y hy hB
  rcases S.eq_empty_or_nonempty with hSe | hne
  · refine ⟨1, one_ne_zero, house_le_of_places fun w => ?_, by simp [hSe]⟩
    simpa using Real.one_le_exp (by linarith)
  have hbdd : ∀ w : InfinitePlace F, BddAbove ((fun g => w (g - y g)) '' S) := by
    intro w
    refine ⟨ε / R * Real.exp (finrank ℚ F * D), ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    exact budget_infinitePlace_sub_le_div_mul_exp hR hε (hy g hg) w
  set Z : InfinitePlace F → ℝ := fun w => sSup ((fun g => w (g - y g)) '' S) with hZdef
  have hleZ : ∀ w, ∀ g ∈ S, w (g - y g) ≤ Z w :=
    fun w g hg => le_csSup (hbdd w) ⟨g, hg, rfl⟩
  have hZ0 : ∀ w, 0 ≤ Z w := by
    intro w
    obtain ⟨g, hg⟩ := hne
    exact le_trans (by positivity) (hleZ w g hg)
  have hgw : ∀ w : InfinitePlace F, ∃ g ∈ S, Z w / 2 ≤ w (g - y g) := by
    intro w
    rcases (hZ0 w).eq_or_lt with h0 | hpos
    · obtain ⟨g, hg⟩ := hne
      exact ⟨g, hg, by rw [← h0]; simp⟩
    · obtain ⟨_, ⟨g, hg, rfl⟩, hlt⟩ :=
        exists_lt_of_lt_csSup (hne.image _) (show Z w / 2 < Z w by linarith)
      exact ⟨g, hg, hlt.le⟩
  choose gw hgwS hgw using hgw
  set k₀ : ℕ := ⌈3 * finrank ℚ F * D⌉₊ with hk₀
  have hk₀le : (k₀ : ℝ) ≤ 3 * finrank ℚ F * D + 1 :=
    (Nat.ceil_lt_add_one (by nlinarith)).le
  have hmean0 : ∀ t : Finset F, (t : Set F) ⊆ S → (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 →
      Real.log (Ideal.absNorm (t.inf fun g => dualIdeal (y g))) ≤ 2 * finrank ℚ F * D := by
    intro t ht hc
    have := mean_bound hR hε t y
      (fun u hu => hsum u (fun x hx => ht (Finset.mem_powerset.1 hu hx))
        (le_trans (by exact_mod_cast Finset.card_le_card (Finset.mem_powerset.1 hu)) hc))
      (fun _ => 0) (fun _ => Or.inl rfl)
    simpa using this
  obtain ⟨t₀, ht₀S, ht₀c, ht₀⟩ := exists_finset_inf_le S (fun g => dualIdeal (y g)) hI
    (Real.exp (2 * finrank ℚ F * D)) k₀ (by
      have hdD : 0 < (finrank ℚ F : ℝ) * D := by nlinarith
      have hl : (2 : ℝ) / 3 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have hk : 3 * (finrank ℚ F : ℝ) * D ≤ k₀ := Nat.le_ceil _
      calc Real.exp (2 * finrank ℚ F * D) < Real.exp (Real.log 2 * k₀) :=
            Real.exp_lt_exp.2 (by nlinarith)
        _ = 2 ^ k₀ := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]) (by
      intro t ht hc
      have hpos : 0 < (Ideal.absNorm (t.inf fun g => dualIdeal (y g)) : ℝ) :=
        Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h =>
          finset_inf_ne_bot _ hI _ (Ideal.absNorm_eq_zero_iff.1 h))
      have := hmean0 t ht (by
        have : (t.card : ℝ) ≤ k₀ := by exact_mod_cast hc
        nlinarith)
      calc (Ideal.absNorm (t.inf fun g => dualIdeal (y g)) : ℝ)
          = Real.exp (Real.log (Ideal.absNorm (t.inf fun g => dualIdeal (y g)))) :=
            (Real.exp_log hpos).symm
        _ ≤ Real.exp (2 * finrank ℚ F * D) := Real.exp_le_exp.2 this)
  set t := t₀ ∪ Finset.univ.image gw with htdef
  have htS : (t : Set F) ⊆ S := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact ht₀S h
    · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 h
      exact hgwS w
  have hcardw : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
    rw [← InfinitePlace.sum_mult_eq, ← Finset.card_univ, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun w _ => InfinitePlace.mult_pos
  have htc : (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 := by
    have h1 : t.card ≤ t₀.card + (Finset.univ.image gw).card := Finset.card_union_le _ _
    have h2 : (Finset.univ.image gw).card ≤ Fintype.card (InfinitePlace F) :=
      Finset.card_image_le.trans (by simp)
    have : (t.card : ℝ) ≤ k₀ + finrank ℚ F := by
      exact_mod_cast h1.trans (add_le_add ht₀c (h2.trans hcardw))
    nlinarith
  have hmean := mean_bound hR hε t y
    (fun u hu => hsum u (fun x hx => htS (Finset.mem_powerset.1 hu hx))
      (le_trans (by exact_mod_cast Finset.card_le_card (Finset.mem_powerset.1 hu)) htc))
    (fun w => Z w / 2) (fun w => Or.inr ⟨gw w, by simp [htdef], by linarith [hZ0 w], hgw w⟩)
  set J := t.inf fun g => dualIdeal (y g) with hJdef
  have hJ : J ≠ ⊥ := finset_inf_ne_bot _ hI _
  have hJle : ∀ g ∈ S, J ≤ dualIdeal (y g) := fun g hg =>
    le_trans (Finset.inf_mono Finset.subset_union_left) (ht₀ g hg)
  obtain ⟨a, haJ, ha0, ha⟩ := exists_small_mem hD hε J hJ Z hZ0 (by
    convert hmean using 4 with w
    rw [hRdef]
    ring_nf)
  refine ⟨a, ha0, house_le_of_places fun w => (ha w).1, fun g hg => ?_⟩
  refine ⟨(a : F) * y g, (mem_dualIdeal).1 (hJle g hg haJ), house_le_of_places fun w => ?_⟩
  have : (a : F) * g - (a : F) * y g = (a : F) * (g - y g) := by ring
  rw [this, map_mul]
  calc w (a : F) * w (g - y g) ≤ w (a : F) * Z w :=
        mul_le_mul_of_nonneg_left (hleZ w g hg) (by positivity)
    _ ≤ ε := (ha w).2


theorem commonDenominator_holds : CommonDenominator := commonDenominator

end AbcNumberFields.DegreeFree
