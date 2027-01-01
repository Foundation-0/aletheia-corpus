import Ising.Shared.Consequences.Arithmetic.EulerLog

/-!
# The mod-3 rule for diagonal Euler exponents (Proposition D11): statements C18, C19 of
`Challenge_full.lean`

Strategy. Write `F = exp g ∈ ℤ⟦x⟧` and `E(t) = F(t, …, t) = exp a(t)` with `a(t) = g(t, …, t)`.
The cyclic symmetry acts without fixed points on the monomials of total degree `n` when
`p ∤ n` (`p = 3`, resp. `p = 2`), so `p ∣ [tⁿ] E` for `p ∤ n`. A one-variable argument
(Frobenius `V ^ p ≡ V(t^p) mod p`, by induction on `N`) then shows `p ∣ e_N` for `p ∤ N`.
-/

noncomputable section

open scoped PowerSeries

namespace Ising3D

/-- `S₃` symmetry: invariance under every permutation of the three variables. -/
def IsSymm₃ (Δ : MvPowerSeries (Fin 3) ℚ) : Prop :=
  ∀ σ : Equiv.Perm (Fin 3), MvPowerSeries.rename σ Δ = Δ

/-- If the coefficients of `Q` and `R` away from the multiples of `p` lie in an ideal `I`, then
so do those of `Q * R`. -/
theorem coeff_mul_mem_of_not_dvd {A : Type*} [CommRing A] (I : Ideal A) {p : ℕ}
    {Q R : PowerSeries A} (hQ : ∀ m, ¬ p ∣ m → PowerSeries.coeff m Q ∈ I)
    (hR : ∀ m, ¬ p ∣ m → PowerSeries.coeff m R ∈ I) (m : ℕ) (hm : ¬ p ∣ m) :
    PowerSeries.coeff m (Q * R) ∈ I := by
  rw [PowerSeries.coeff_mul]
  refine I.sum_mem fun x hx ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h1 : p ∣ x.1
  · exact I.mul_mem_left _ (hR _ fun h2 ↦ hm (hx ▸ dvd_add h1 h2))
  · exact I.mul_mem_right _ (hQ _ h1)

/-- If the coefficients of `Q` away from the multiples of `p` lie in an ideal `I`, then so do
those of every power `Q ^ k`. -/
theorem coeff_pow_mem_of_not_dvd {A : Type*} [CommRing A] (I : Ideal A) {p : ℕ}
    {Q : PowerSeries A} (hQ : ∀ m, ¬ p ∣ m → PowerSeries.coeff m Q ∈ I) (k m : ℕ)
    (hm : ¬ p ∣ m) : PowerSeries.coeff m (Q ^ k) ∈ I := by
  induction k generalizing m with
  | zero =>
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact hm (dvd_zero p)
    simp [PowerSeries.coeff_one, hm0]
  | succ k ih =>
    rw [pow_succ]
    exact coeff_mul_mem_of_not_dvd I ih hQ m hm

/-- If `B` (with `B(0) = 0`) has no monomials of degree prime to `p`, neither has `exp B`. -/
theorem coeff_exp_subst_eq_zero_of_not_dvd {p : ℕ} {B : ℚ⟦X⟧}
    (hB : PowerSeries.constantCoeff B = 0) (h : ∀ m, ¬ p ∣ m → PowerSeries.coeff m B = 0)
    (m : ℕ) (hm : ¬ p ∣ m) : PowerSeries.coeff m ((PowerSeries.exp ℚ).subst B) = 0 := by
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hB)]
  refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
  have hd := coeff_pow_mem_of_not_dvd (⊥ : Ideal ℚ)
    (fun m hm ↦ Ideal.mem_bot.2 (h m hm)) d m hm
  rw [Ideal.mem_bot.1 hd, smul_zero]

/-- Frobenius: `V ^ p ≡ V(X ^ p) (mod p)`, so the coefficients of `V ^ p` in degrees prime to
`p` are divisible by `p`. -/
theorem coeff_pow_prime_mem_span {p : ℕ} (hp : p.Prime) (V : ℤ⟦X⟧) (m : ℕ) (hm : ¬ p ∣ m) :
    PowerSeries.coeff m (V ^ p) ∈ Ideal.span {(p : ℤ)} := by
  have := Fact.mk hp
  rw [Ideal.mem_span_singleton, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have key : MvPowerSeries.map (Int.castRingHom (ZMod p)) (V ^ p) =
      MvPowerSeries.expand p hp.ne_zero (MvPowerSeries.map (Int.castRingHom (ZMod p)) V) := by
    rw [map_pow, ← MvPowerSeries.map_frobenius_expand p hp.ne_zero, ZMod.frobenius_zmod,
      MvPowerSeries.map_id]
    rfl
  have h := congrArg (MvPowerSeries.coeff (Finsupp.single () m)) key
  rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_expand_of_not_dvd p hp.ne_zero _
    (i := ()) (by simpa using hm)] at h
  rw [PowerSeries.coeff_def (s := Finsupp.single () m) (by simp)]
  exact h

/-- `exp (p • A) = (exp A) ^ p`. -/
theorem exp_subst_nsmul {A : ℚ⟦X⟧} (hA : PowerSeries.constantCoeff A = 0) (p : ℕ) :
    (PowerSeries.exp ℚ).subst (p • A) = ((PowerSeries.exp ℚ).subst A) ^ p := by
  have h := exp_subst_sum (Finset.range p) (fun _ ↦ A) (fun _ _ ↦ hA)
  rwa [Finset.sum_const, Finset.card_range, Finset.prod_const, Finset.card_range] at h

/-- **Euler exponents mod `p`**: if `exp a = E` has integer coefficients and `p ∣ [tᵐ] E` whenever
`p ∤ m`, then `p ∣ e_N` whenever `p ∤ N`. -/
theorem exists_eulerExponent_eq_mul {p : ℕ} (hp : p.Prime) (a : ℚ⟦X⟧)
    (ha : PowerSeries.constantCoeff a = 0) (E : ℤ⟦X⟧)
    (hE : (PowerSeries.exp ℚ).subst a = PowerSeries.map (Int.castRingHom ℚ) E)
    (hEp : ∀ m, ¬ p ∣ m → PowerSeries.coeff m E ∈ Ideal.span {(p : ℤ)}) (N : ℕ)
    (hN : ¬ p ∣ N) : ∃ z : ℤ, eulerExponent a N = p * z := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  have hN0 : 0 < N := Nat.pos_of_ne_zero fun h ↦ hN (h ▸ dvd_zero p)
  set e := eulerExponent a with he
  set s := Finset.Icc 1 (N - 1) with hs_def
  have hs : ∀ n ∈ s, n ≠ 0 := fun n hn ↦ by
    rw [Finset.mem_Icc] at hn
    omega
  have hs₁ : ∀ n ∈ s.filter (fun n ↦ ¬ p ∣ n), n ≠ 0 := fun n hn ↦
    hs n (Finset.mem_filter.1 hn).1
  have hs₂ : ∀ n ∈ s.filter (fun n ↦ p ∣ n), n ≠ 0 := fun n hn ↦
    hs n (Finset.mem_filter.1 hn).1
  have hmul : ∀ n ∈ s.filter (fun n ↦ ¬ p ∣ n), ∃ z : ℤ, e n = p * z := fun n hn ↦ by
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    exact ih n (by omega) hn.2
  choose! z hz using hmul
  set L : ℕ → ℚ⟦X⟧ := fun n ↦ (PowerSeries.log ℚ).subst (-(PowerSeries.X : ℚ⟦X⟧) ^ n)
    with hL
  set A := ∑ n ∈ s.filter (fun n ↦ ¬ p ∣ n), (z n : ℚ) • L n with hA
  set B := ∑ n ∈ s.filter (fun n ↦ p ∣ n), e n • L n with hB
  have hA0 : PowerSeries.constantCoeff A = 0 := constantCoeff_sum_smul_log _ _ hs₁
  have hB0 : PowerSeries.constantCoeff B = 0 := constantCoeff_sum_smul_log _ _ hs₂
  obtain ⟨V, hV⟩ := exists_int_exp_subst_sum_log _ (fun n ↦ (z n : ℚ)) hs₁
    fun n _ ↦ ⟨z n, rfl⟩
  obtain ⟨U, hU⟩ := exists_int_exp_subst_sum_log _ e hs₂
    fun n _ ↦ exists_int_eulerExponent a ha E hE n
  have hsplit : -finiteEulerLog e (N - 1) = p • A + B := by
    rw [finiteEulerLog, neg_neg, ← Finset.sum_filter_add_sum_filter_not s (fun n ↦ p ∣ n),
      add_comm, hA, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [hz n hn, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  set h := a - finiteEulerLog e (N - 1) with hh
  have hexp : (PowerSeries.exp ℚ).subst h =
      PowerSeries.map (Int.castRingHom ℚ) (E * V ^ p * U) := by
    have hpA : PowerSeries.constantCoeff (p • A) = 0 := by
      rw [map_nsmul, hA0, smul_zero]
    have haA : PowerSeries.constantCoeff (a + p • A) = 0 := by
      rw [map_add, ha, hpA, add_zero]
    rw [hh, sub_eq_add_neg, hsplit, ← add_assoc, exp_subst_add haA hB0,
      exp_subst_add ha hpA, exp_subst_nsmul hA0, hE, hV, hU, map_mul, map_mul, map_pow]
  have hUp : ∀ m, ¬ p ∣ m → PowerSeries.coeff m U ∈ Ideal.span {(p : ℤ)} := by
    intro m hm
    have hBm : ∀ m, ¬ p ∣ m → PowerSeries.coeff m B = 0 := by
      intro m hm
      rw [hB, map_sum]
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hpn : p ∣ n := (Finset.mem_filter.1 hn).2
      rw [PowerSeries.coeff_smul, coeff_log_subst_neg_X_pow (hs₂ n hn),
        ite_eq_right fun hnm ↦ hm (hpn.trans hnm), smul_zero]
    have h0 := coeff_exp_subst_eq_zero_of_not_dvd hB0 hBm m hm
    rw [hU, PowerSeries.coeff_map, eq_intCast, Int.cast_eq_zero] at h0
    rw [h0]
    exact Ideal.zero_mem _
  have hlt : ∀ m < N, PowerSeries.coeff m h = 0 := fun m hm ↦ by
    rw [hh, map_sub, coeff_finiteEulerLog_eulerExponent a ha (by omega : m ≤ N - 1), sub_self]
  have hcN : PowerSeries.coeff N h = e N := by
    rw [hh, map_sub, coeff_finiteEulerLog_eulerExponent_pred a hN0]
    ring
  have hmem : PowerSeries.coeff N (E * V ^ p * U) ∈ Ideal.span {(p : ℤ)} :=
    coeff_mul_mem_of_not_dvd _ (coeff_mul_mem_of_not_dvd _ hEp
      (coeff_pow_prime_mem_span hp V)) hUp N hN
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 hmem
  refine ⟨w, ?_⟩
  rw [← hcN, ← coeff_exp_subst_of_coeff_lt hN0.ne' hlt, hexp, PowerSeries.coeff_map, eq_intCast,
    hw]
  push_cast
  rfl

/-- Orbit counting for a fixed-point-free action of order three: the sum of an invariant
integer-valued function over a stable finite set is divisible by `3`. -/
theorem three_dvd_sum_of_cycle {α : Type*} [DecidableEq α] (c : α → α)
    (hc : ∀ x, c (c (c x)) = x) (f : α → ℤ) (hf : ∀ x, f (c x) = f x) (T : Finset α)
    (hT : ∀ x ∈ T, c x ∈ T) (hfix : ∀ x ∈ T, c x ≠ x) : (3 : ℤ) ∣ ∑ x ∈ T, f x := by
  induction T using Finset.strongInduction with
  | H T ih =>
  rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  have h1 : x ≠ c x := (hfix x hx).symm
  have h2 : c x ≠ c (c x) := fun h ↦ hfix (c x) (hT x hx) h.symm
  have h3 : x ≠ c (c x) := fun h ↦ hfix x hx ((congrArg c h).trans (hc x))
  set O : Finset α := {x, c x, c (c x)} with hO
  have hOT : O ⊆ T := by
    intro y hy
    simp only [hO, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact hx
    · exact hT _ hx
    · exact hT _ (hT _ hx)
  have hsum : ∑ y ∈ O, f y = 3 * f x := by
    rw [hO, Finset.sum_insert (by simp [h1, h3]), Finset.sum_pair h2]
    simp only [hf]
    ring
  have hT' : ∀ y ∈ T \ O, c y ∈ T \ O := by
    intro y hy
    rw [Finset.mem_sdiff] at hy ⊢
    refine ⟨hT y hy.1, fun hcy ↦ hy.2 ?_⟩
    simp only [hO, Finset.mem_insert, Finset.mem_singleton] at hcy ⊢
    rcases hcy with h | h | h
    · refine Or.inr (Or.inr ?_)
      rw [← hc y, h]
    · refine Or.inl ?_
      rw [← hc y, h, hc]
    · refine Or.inr (Or.inl ?_)
      rw [← hc y, h, hc]
  have hrest := ih (T \ O) (Finset.sdiff_ssubset hOT ⟨x, by simp [hO]⟩) hT'
    fun y hy ↦ hfix y (Finset.mem_sdiff.1 hy).1
  rw [← Finset.sum_sdiff hOT, hsum]
  exact dvd_add hrest (dvd_mul_right 3 _)

/-- Orbit counting for a fixed-point-free involution: the sum of an invariant integer-valued
function over a stable finite set is even. -/
theorem two_dvd_sum_of_involution {α : Type*} (c : α → α) (hc : ∀ x, c (c x) = x) (f : α → ℤ)
    (hf : ∀ x, f (c x) = f x) (T : Finset α) (hT : ∀ x ∈ T, c x ∈ T)
    (hfix : ∀ x ∈ T, c x ≠ x) : (2 : ℤ) ∣ ∑ x ∈ T, f x := by
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (∑ x ∈ T, f x) 2).1 ?_
  · exact_mod_cast h
  push_cast
  refine Finset.sum_involution (fun x _ ↦ c x) (fun x _ ↦ ?_) (fun x hx _ ↦ hfix x hx)
    (fun x hx ↦ hT x hx) (fun x _ ↦ hc x)
  rw [hf]
  exact CharTwo.add_self_eq_zero _

/-- The coefficient of `G` at a permuted exponent, for a permutation-invariant `G`. -/
theorem coeff_mapDomain_eq_of_rename_eq {σ R : Type*} [CommSemiring R] (G : MvPowerSeries σ R)
    (τ : Equiv.Perm σ) (hG : MvPowerSeries.rename τ G = G) (M : σ →₀ ℕ) :
    MvPowerSeries.coeff (Finsupp.mapDomain τ M) G = MvPowerSeries.coeff M G := by
  conv_lhs => rw [← hG]
  have h := MvPowerSeries.coeff_embDomain_rename τ.toEmbedding G M
  rw [Finsupp.embDomain_eq_mapDomain] at h
  exact h

/-- `exp` commutes with the diagonal: `exp (g(t, …, t)) = (exp g)(t, …, t)`. -/
theorem exp_subst_rename_eq {σ : Type*} [Finite σ] {g : MvPowerSeries σ ℚ}
    (hg₀ : MvPowerSeries.constantCoeff g = 0) {G : MvPowerSeries σ ℤ}
    (hG : MvPowerSeries.map (Int.castRingHom ℚ) G = formalExp g) :
    (PowerSeries.exp ℚ).subst (MvPowerSeries.rename (fun _ : σ ↦ ()) g) =
      PowerSeries.map (Int.castRingHom ℚ) (MvPowerSeries.rename (fun _ : σ ↦ ()) G) := by
  rw [← rename_subst_powerSeries _ (PowerSeries.HasSubst.of_constantCoeff_zero hg₀)]
  change MvPowerSeries.rename _ (formalExp g) = _
  rw [← hG, MvPowerSeries.rename_map]
  rfl

/-- An integral exponential of a permutation-invariant series is permutation-invariant. -/
theorem rename_perm_eq_of_formalExp {σ : Type*} {g : MvPowerSeries σ ℚ}
    (hg₀ : MvPowerSeries.constantCoeff g = 0) {G : MvPowerSeries σ ℤ}
    (hG : MvPowerSeries.map (Int.castRingHom ℚ) G = formalExp g) (τ : Equiv.Perm σ)
    (hτ : MvPowerSeries.rename τ g = g) : MvPowerSeries.rename τ G = G := by
  have h : MvPowerSeries.map (Int.castRingHom ℚ) (MvPowerSeries.rename τ G) =
      MvPowerSeries.map (Int.castRingHom ℚ) G := by
    rw [← MvPowerSeries.rename_map, hG, formalExp,
      rename_subst_powerSeries _ (PowerSeries.HasSubst.of_constantCoeff_zero hg₀), hτ]
  ext M
  have hM := congrArg (MvPowerSeries.coeff M) h
  simpa using hM

/-- For an `S₃`-invariant `G ∈ ℤ⟦x₀, x₁, x₂⟧`, the diagonal coefficients `[tⁿ] G(t, t, t)` with
`3 ∤ n` are divisible by `3`: the cyclic rotation permutes the exponents of total degree `n`
without fixed points. -/
theorem coeff_rename_mem_span_three (G : MvPowerSeries (Fin 3) ℤ)
    (hG : ∀ τ : Equiv.Perm (Fin 3), MvPowerSeries.rename τ G = G) (n : ℕ) (hn : ¬ 3 ∣ n) :
    PowerSeries.coeff n (MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) G) ∈
      Ideal.span {((3 : ℕ) : ℤ)} := by
  rw [Ideal.mem_span_singleton, PowerSeries.coeff_def (s := Finsupp.single () n) (by simp),
    MvPowerSeries.coeff_rename, Nat.cast_ofNat]
  set τ : Equiv.Perm (Fin 3) := finRotate 3 with hτ
  have hτ3 : ∀ i, τ (τ (τ i)) = i := by decide
  refine three_dvd_sum_of_cycle (fun M ↦ Finsupp.mapDomain τ M) (fun M ↦ ?_)
    (fun M ↦ MvPowerSeries.coeff M G) (fun M ↦ coeff_mapDomain_eq_of_rename_eq G τ (hG τ) M) _
    (fun M hM ↦ ?_) (fun M hM ↦ ?_)
  · rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    have hid : (⇑τ ∘ ⇑τ) ∘ ⇑τ = id := funext hτ3
    rw [hid, Finsupp.mapDomain_id]
  · rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hM ⊢
    rw [← Finsupp.mapDomain_comp]
    exact hM
  · intro h
    rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hM
    have hdeg : M.degree = n := by
      rw [← Finsupp.degree_mapDomain (fun _ : Fin 3 ↦ ()), hM, Finsupp.degree_single]
    have h0 : ∀ i, M (τ i) = M i := fun i ↦ by
      conv_lhs => rw [← h]
      exact Finsupp.mapDomain_apply_of_injective τ.injective M i
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hdeg
    have h01 := h0 0
    have h12 := h0 1
    have e0 : τ 0 = 1 := by decide
    have e1 : τ 1 = 2 := by decide
    rw [e0] at h01
    rw [e1] at h12
    omega

/-- For an `S₂`-invariant `G ∈ ℤ⟦x₀, x₁⟧`, the diagonal coefficients `[tⁿ] G(t, t)` with `n` odd
are even: the swap permutes the exponents of total degree `n` without fixed points. -/
theorem coeff_rename_mem_span_two (G : MvPowerSeries (Fin 2) ℤ)
    (hG : ∀ τ : Equiv.Perm (Fin 2), MvPowerSeries.rename τ G = G) (n : ℕ) (hn : ¬ 2 ∣ n) :
    PowerSeries.coeff n (MvPowerSeries.rename (fun _ : Fin 2 ↦ ()) G) ∈
      Ideal.span {((2 : ℕ) : ℤ)} := by
  rw [Ideal.mem_span_singleton, PowerSeries.coeff_def (s := Finsupp.single () n) (by simp),
    MvPowerSeries.coeff_rename, Nat.cast_ofNat]
  set τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1 with hτ
  have hτ2 : ∀ i, τ (τ i) = i := by decide
  refine two_dvd_sum_of_involution (fun M ↦ Finsupp.mapDomain τ M) (fun M ↦ ?_)
    (fun M ↦ MvPowerSeries.coeff M G) (fun M ↦ coeff_mapDomain_eq_of_rename_eq G τ (hG τ) M) _
    (fun M hM ↦ ?_) (fun M hM ↦ ?_)
  · rw [← Finsupp.mapDomain_comp]
    have hid : ⇑τ ∘ ⇑τ = id := funext hτ2
    rw [hid, Finsupp.mapDomain_id]
  · rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hM ⊢
    rw [← Finsupp.mapDomain_comp]
    exact hM
  · intro h
    rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hM
    have hdeg : M.degree = n := by
      rw [← Finsupp.degree_mapDomain (fun _ : Fin 2 ↦ ()), hM, Finsupp.degree_single]
    have h01 : M (τ 0) = M 0 := by
      conv_lhs => rw [← h]
      exact Finsupp.mapDomain_apply_of_injective τ.injective M 0
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hdeg
    simp [hτ] at h01
    omega

/-- **C18** (Proposition D11, mod-3 rule): for an `S₃`-symmetric germ with integral exponential
the diagonal Euler exponents satisfy `e_N ≡ 0 (mod 3)` whenever `3 ∤ N`. -/
theorem eulerExponent_diagonal_mod_three (g : MvPowerSeries (Fin 3) ℚ)
    (hg₀ : MvPowerSeries.constantCoeff g = 0) (hsymm : IsSymm₃ g)
    (hint : HasIntegerCoeffs (formalExp g)) (N : ℕ) (hN : ¬ 3 ∣ N) :
    ∃ z : ℤ, eulerExponent (MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) g) N = 3 * z := by
  obtain ⟨G, hG⟩ := hint
  obtain ⟨z, hz⟩ := exists_eulerExponent_eq_mul Nat.prime_three _
    ((MvPowerSeries.constantCoeff_rename _ _).trans hg₀) _ (exp_subst_rename_eq hg₀ hG)
    (coeff_rename_mem_span_three G fun τ ↦ rename_perm_eq_of_formalExp hg₀ hG τ (hsymm τ)) N hN
  exact ⟨z, by rw [hz, Nat.cast_ofNat]⟩

/-- **C19** (Proposition D11, 2D analogue): for an `S₂`-symmetric germ in two variables with
integral exponential the diagonal Euler exponent `e_N` is even for odd `N`. -/
theorem eulerExponent_diagonal_even (g : MvPowerSeries (Fin 2) ℚ)
    (hg₀ : MvPowerSeries.constantCoeff g = 0)
    (hsymm : ∀ σ : Equiv.Perm (Fin 2), MvPowerSeries.rename σ g = g)
    (hint : HasIntegerCoeffs (formalExp g)) (N : ℕ) (hN : Odd N) :
    ∃ z : ℤ, eulerExponent (MvPowerSeries.rename (fun _ : Fin 2 ↦ ()) g) N = 2 * z := by
  obtain ⟨G, hG⟩ := hint
  obtain ⟨z, hz⟩ := exists_eulerExponent_eq_mul Nat.prime_two _
    ((MvPowerSeries.constantCoeff_rename _ _).trans hg₀) _ (exp_subst_rename_eq hg₀ hG)
    (coeff_rename_mem_span_two G fun τ ↦ rename_perm_eq_of_formalExp hg₀ hG τ (hsymm τ)) N
    (by have := Nat.odd_iff.1 hN; omega)
  exact ⟨z, by rw [hz, Nat.cast_ofNat]⟩

end Ising3D
