module
public import AbcConjecture.NumberFields.Vojta.PlaceClasses.Main

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Types
open AbcFoundations AbcFoundations.WittJets.WittPolynomials NumberField Module AbcVojtaHyperbolicity Height

theorem mem_dLe_of_le {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}
    {x y : ℝ} {Q : O K dep} (hQ : Q ∈ weightedDegreeLE p dep K ω x) (h : x ≤ y) : Q ∈ weightedDegreeLE p dep K ω y :=
  mem_dLe.2 fun a ha => (mem_dLe.1 hQ a ha).trans h

theorem log_finitePlace_support_finite {F φ : Type} [Field F] [NumberField F] [Finite φ] (x : φ → F)
    (hx : ∀ f, x f ≠ 0) (b : FinitePlace F → φ) :
    (Function.support fun w : FinitePlace F => Real.log (w (x (b w)))).Finite := by
  refine (Set.finite_iUnion (f := fun f => Function.mulSupport fun w : FinitePlace F => w (x f))
    fun f => FinitePlace.hasFiniteMulSupport (hx f)).subset fun w hw => Set.mem_iUnion.2 ⟨b w, ?_⟩
  rw [Function.mem_support] at hw
  rw [Function.mem_mulSupport]
  intro h1
  exact hw (by rw [h1, Real.log_one])

theorem orderSum_pow_mul_pow {F φ : Type} [Field F] [NumberField F] [Finite φ] (x y : φ → F) (hx : ∀ f, x f ≠ 0)
    (hy : ∀ f, y f ≠ 0) (m k : ℕ) (a : InfinitePlace F → φ) (b : FinitePlace F → φ) :
    orderSum (fun f => x f ^ m * y f ^ k) a b = m * orderSum x a b + k * orderSum y a b := by
  have key : ∀ r t : ℝ, r ≠ 0 → t ≠ 0 → Real.log (r ^ m * t ^ k) = m * Real.log r + k * Real.log t :=
    fun r t hr ht0 => by rw [Real.log_mul (pow_ne_zero _ hr) (pow_ne_zero _ ht0), Real.log_pow, Real.log_pow]
  have e1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (x (a v) ^ m * y (a v) ^ k)) =
      m * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (x (a v))) +
        k * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (y (a v))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_mul, map_pow, map_pow, key _ _ (InfinitePlace.pos_iff.2 (hx _)).ne' (InfinitePlace.pos_iff.2 (hy _)).ne']
    ring
  have hs : ∀ (z : φ → F) (c : ℝ), (∀ f, z f ≠ 0) →
      (Function.support fun w : FinitePlace F => c * Real.log (w (z (b w)))).Finite := fun z c hz =>
    (log_finitePlace_support_finite z hz b).subset fun w hw => by
      rw [Function.mem_support] at hw ⊢
      exact right_ne_zero_of_mul hw
  have e2 : ∑ᶠ w : FinitePlace F, Real.log (w (x (b w) ^ m * y (b w) ^ k)) =
      m * ∑ᶠ w : FinitePlace F, Real.log (w (x (b w))) + k * ∑ᶠ w : FinitePlace F, Real.log (w (y (b w))) := by
    rw [mul_finsum, mul_finsum, ← finsum_add_distrib (hs x m hx) (hs y k hy)]
    refine finsum_congr fun w => ?_
    rw [map_mul, map_pow, map_pow, key _ _ (FinitePlace.pos_iff.2 (hx _)).ne' (FinitePlace.pos_iff.2 (hy _)).ne']
  simp only [orderSum]
  rw [e1, e2]
  ring

theorem sum_log_le_sum_logHeight (sizes : LocalSizes) {F Φ : Type} [Field F] [NumberField F] [Fintype Φ]
    (v : Φ → F) (hv : ∀ g, v g ≠ 0) (a : InfinitePlace F → Φ) (b : FinitePlace F → Φ) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (v (a w))) + ∑ᶠ w : FinitePlace F, Real.log (w (v (b w))) ≤
      ∑ g, logHeight₁ (v g) := by
  obtain ⟨hfin, hle⟩ := sizes F Φ v a b
  have hlp : ∀ r : ℝ, Real.log r ≤ Real.posLog r := fun r => show Real.log r ≤ max 0 (Real.log r) from le_max_right _ _
  refine le_trans (add_le_add ?_ ?_) hle
  · exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hlp _) (Nat.cast_nonneg _)
  · exact finsum_le_finsum (log_finitePlace_support_finite v hv b) hfin fun w => hlp _

theorem classFormulaOf : ClassFormulaOf := by
  intro family cover sizes product γ Φ B _ _ _ s 𝓜 I hold hcomp n k hn C
  obtain ⟨D', hD'⟩ := family γ Φ B s 𝓜 I hold hcomp n hn
  obtain ⟨e, he⟩ := hD' k (⌈(D' : ℝ) * Fintype.card Φ * max C 0⌉₊ + 1)
  set pw : ℕ := ⌈(D' : ℝ) * Fintype.card Φ * max C 0⌉₊ + 1 with hpw_def
  refine ⟨e, fun 𝒞 l D p₀ d C' h𝒞 hforms r hr => ?_⟩
  have : Fintype 𝒞 := h𝒞.fintype
  obtain ⟨𝒜, hEt, hForm, hPt⟩ :=
    cover γ Φ B s 𝓜 𝒞 (fun f => { f.1 with N := pw * f.1.N }) (pw * l) (pw * D + D')
  have hHas : 𝒜.HasForms I n (max e p₀) e := by
    intro p _ hp c hc
    obtain ⟨Q₀, hQ₀, hQ₀k, hR₀⟩ := hforms p (lt_of_le_of_lt (le_max_right _ _) hp) c hc
    obtain ⟨m, Q, A, h, hh, hdeg, hbar, hA⟩ := he p (lt_of_le_of_lt (le_max_left _ _) hp) c hc Q₀ hQ₀ hQ₀k
    have hR : ∀ (i : Fin m) (f : 𝒞), ∃ R, R ∈ weightedDegreeLE p _ _ 1 e ∧
        Class.Form 𝓜 { f.1 with N := pw * f.1.N } (pw * l) (pw * D + D') p n c (Q i) R := by
      intro i f
      obtain ⟨R₀, hR₀k, hR₀f⟩ := hR₀ f.1 f.2
      exact (hA i).2 f.1 l D R₀ hR₀k hR₀f
    choose R hRe hRf using hR
    refine ⟨m, Q, A, R, h, hh, hdeg, hbar, fun i => ⟨mem_dLe_of_le (hA i).1 ?_, fun f => ⟨mem_dLe_of_le (hRe i f) ?_,
      hForm p n c f (Q i) (R i f) (hRf i f)⟩⟩⟩ <;> exact Nat.cast_le.2 (le_max_left _ _)
  obtain ⟨ρ, hρ, hconc⟩ := product γ (Fin s) Bool (Tower Φ s) 𝒞 𝒜 I n (max e p₀) e d trivial hn (hEt I hold) hHas
    1 one_pos (max (max C C') 0) r hr
  refine ⟨ρ, hρ, ?_⟩
  intro F _ _ hd J c t ϑ v u a b hdisc hc hcg hϑ hv hu hdl hW hel ha hb horder
  have hJ : 0 ≤ J := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F))
    have h2 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg h1
    have h3 : 0 < ρ * J := by linarith
    exact (pos_of_mul_pos_right h3 hρ.le).le
  have hd0 : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  obtain ⟨-, hinv, hroot, -, -⟩ := hold F c t ϑ v hc (isUnit_iff_ne_zero.2 hdl) hW hel
  have hv0 : ∀ g, v g ≠ 0 := fun g h0 => by
    have h1 := hinv g
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hgain0 : ∀ (κ : Class Φ B s) (l₀ D₀ : ℕ), κ.gain 𝓜 l₀ D₀ v u ≠ 0 := fun κ l₀ D₀ =>
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hv0 _)) (pow_ne_zero _ (hv0 _))) (Units.ne_zero _)
  obtain ⟨hD0, hW0, hz, hβ⟩ := hPt F c t ϑ v u hdl hW hel
  have hle : ∀ x : ℝ, x ≤ max (max C C') 0 → x * J ≤ max (max C C') 0 * J := fun x hx =>
    mul_le_mul_of_nonneg_right hx hJ
  let a' : InfinitePlace F → 𝒞 := fun w => ⟨a w, (ha w).1⟩
  let b' : FinitePlace F → 𝒞 := fun w => ⟨b w, (hb w).1⟩
  have hfun : (fun f : 𝒞 => evalRoot c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      evalAt c (Sum.elim t fun j => (u j : F)) 𝒜.D) =
      fun f : 𝒞 => f.1.gain 𝓜 l D v u ^ pw * v f.1.top ^ D' := by
    funext f
    rw [hβ f]
    simp only [Class.gain, Units.val_pow_eq_pow_val]
    ring
  have hsum := orderSum_pow_mul_pow (fun f : 𝒞 => f.1.gain 𝓜 l D v u) (fun f : 𝒞 => v f.1.top)
    (fun f => hgain0 _ _ _) (fun f => hv0 _) pw D' a' b'
  have hS : orderSum (fun f : 𝒞 => f.1.gain 𝓜 l D v u) a' b' =
      orderSum (fun κ : Class Φ B s => κ.gain 𝓜 l D v u) a b := rfl
  have hT : -(∑ g, logHeight₁ (v g)) ≤ orderSum (fun f : 𝒞 => v f.1.top) a' b' := by
    have := sum_log_le_sum_logHeight sizes v hv0 (fun w => (a w).top) (fun w => (b w).top)
    show -(∑ g, logHeight₁ (v g)) ≤ -(∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (v (a w).top)) +
      ∑ᶠ w : FinitePlace F, Real.log (w (v (b w).top)))
    linarith
  have hH : ∑ g, logHeight₁ (v g) ≤ Fintype.card Φ * (d * (max C 0 * J)) := by
    have hg : ∀ g, logHeight₁ (v g) ≤ d * (max C 0 * J) := fun g => by
      have h1 := hv g
      rw [AbcVojtaHyperbolicity.ht, hd, div_le_iff₀ hd0] at h1
      have h2 : C * J ≤ max C 0 * J := mul_le_mul_of_nonneg_right (le_max_left _ _) hJ
      calc logHeight₁ (v g) ≤ C * J * d := h1
        _ ≤ max C 0 * J * d := mul_le_mul_of_nonneg_right h2 hd0.le
        _ = d * (max C 0 * J) := by ring
    calc ∑ g, logHeight₁ (v g) ≤ ∑ _g : Φ, (d : ℝ) * (max C 0 * J) := Finset.sum_le_sum fun g _ => hg g
      _ = Fintype.card Φ * (d * (max C 0 * J)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpw : (D' : ℝ) * Fintype.card Φ * max C 0 + 1 ≤ pw := by
    rw [hpw_def]; push_cast; linarith [Nat.le_ceil ((D' : ℝ) * Fintype.card Φ * max C 0)]
  have hord : 1 * J ≤ orderSum (fun f : 𝒞 => evalRoot c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      evalAt c (Sum.elim t fun j => (u j : F)) 𝒜.D) a' b' := by
    rw [hfun, hsum, hS]
    have hdJ : 0 ≤ (d : ℝ) * J := mul_nonneg hd0.le hJ
    have h1 : (pw : ℝ) * (d * J) ≤ pw * orderSum (fun κ : Class Φ B s => κ.gain 𝓜 l D v u) a b :=
      mul_le_mul_of_nonneg_left horder (Nat.cast_nonneg _)
    have h2 : (D' : ℝ) * -(∑ g, logHeight₁ (v g)) ≤ D' * orderSum (fun f : 𝒞 => v f.1.top) a' b' :=
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)
    have h3 : (D' : ℝ) * ∑ g, logHeight₁ (v g) ≤ D' * (Fintype.card Φ * (d * (max C 0 * J))) :=
      mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)
    have h4 : ((D' : ℝ) * Fintype.card Φ * max C 0 + 1) * (d * J) ≤ pw * (d * J) :=
      mul_le_mul_of_nonneg_right hpw hdJ
    have hdn : 0 < d := by exact_mod_cast hd0
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hdn
    have h5 : J ≤ d * J := le_mul_of_one_le_left hJ hd1
    linarith
  exact hconc F hd J c (Sum.elim t fun j => (u j : F)) ϑ a' b' hdisc hc hcg
    (fun i => match i with
      | .inl i => by
        show ht (t i) ≤ _
        rw [← hroot i]
        exact (hv _).trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))
      | .inr j => (hu j).trans (hle _ ((le_max_right C C').trans (le_max_left _ 0))))
    (hϑ.trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))) hD0 hW0
    (fun f h0 => hgain0 _ _ _ (by rw [← hβ f, h0, zero_div]))
    (fun w i => by rw [hz (b' w) i]; exact (hb w).2 i) (fun w i => by rw [hz (a' w) i]; exact (ha w).2 i) hord

end AbcNumberFields.V.Types
