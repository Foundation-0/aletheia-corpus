import Ising.Shared.LowTemperature.Extensions.Thermo

/-!
# The low-temperature obstruction, supplements: convergent series in one variable

`lowTX_DS1 ψ g r` says that `g` is the absolutely convergent sum of `ψ ∈ ℂ⟦u⟧` on the disc
`|u| < r`. Embedding `ℂ⟦u⟧ → ℂ⟦q, u⟧` (`u ↦ u`, `lowTX_embed`) and `g ↦ ((q, u) ↦ g(u))`
reduces the one-variable statements to the two-variable machinery of `LowTAnSeries`:

* termwise Euler and ordinary derivatives (`lowTX_DS1_theta`, `lowTX_DS1_deriv`), holomorphy;
* the analytic-to-formal transfer: a polynomial relation `P(u; g₀(u), g₁(u), …) = 0` on the disc,
  `P` with coefficients in `ℂ[u]`, between sums of series `J_a` holds formally,
  `P(J₀, J₁, …) = 0` in `ℂ⟦u⟧` (`lowTX_aeval_eq_zero_of_onDisc`);
* slices: if `G` is the sum of the double series `Φ` on the polydisc of radius `R` and
  `|q₀| < R`, then `u ↦ G(q₀, u)` is the sum of the coefficientwise slice
  `lowTC_evalSlice Φ q₀` on `|u| < R` (`lowTX_DS1_slice`).
-/

open scoped Polynomial PowerSeries
open Filter Topology

namespace Ising3D

/-- `g` is the absolutely convergent sum of the one-variable series `ψ` on the disc `|u| < r`. -/
def lowTX_DS1 (ψ : ℂ⟦X⟧) (g : ℂ → ℂ) (r : ℝ) : Prop :=
  ∀ v : ℂ, ‖v‖ < r → Summable (fun m : ℕ ↦ ‖PowerSeries.coeff m ψ * v ^ m‖) ∧
    HasSum (fun m : ℕ ↦ PowerSeries.coeff m ψ * v ^ m) (g v)

/-- The embedding `ℂ⟦u⟧ → ℂ⟦q, u⟧`, `u ↦ u`. -/
noncomputable def lowTX_embed : ℂ⟦X⟧ →ₐ[ℂ] MvPowerSeries (Fin 2) ℂ :=
  PowerSeries.substAlgHom (PowerSeries.HasSubst.X (1 : Fin 2))

/-- The coefficients of the embedding: `[q^a u^m] ψ(u) = [a = 0] [u^m] ψ`. -/
theorem lowTX_coeff_embed (ψ : ℂ⟦X⟧) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (lowTX_embed ψ) =
      if e 0 = 0 then PowerSeries.coeff (e 1) ψ else 0 := by
  classical
  rw [lowTX_embed, PowerSeries.coe_substAlgHom,
    PowerSeries.coeff_subst (PowerSeries.HasSubst.X (1 : Fin 2))]
  simp only [MvPowerSeries.coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [finsum_eq_single _ (e 1)]
    · have he : e = Finsupp.single 1 (e 1) := by
        ext i
        fin_cases i
        · simpa using h
        · simp
      simp only [← he, ↓reduceIte]
    · intro d hd
      have he : e ≠ Finsupp.single 1 d := by
        intro he
        apply hd
        rw [he]
        simp
      simp only [he, ↓reduceIte]
  · refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
    have he : e ≠ Finsupp.single 1 d := by
      intro he
      apply h
      rw [he]
      simp
    simp only [he, ↓reduceIte]

/-- The coefficient of `u^m` survives the embedding. -/
theorem lowTX_coeff_embed_single (ψ : ℂ⟦X⟧) (m : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 1 m) (lowTX_embed ψ) = PowerSeries.coeff m ψ := by
  rw [lowTX_coeff_embed]
  simp

/-- The embedding is injective. -/
theorem lowTX_embed_injective : Function.Injective lowTX_embed := by
  intro ψ ψ' h
  ext m
  rw [← lowTX_coeff_embed_single, ← lowTX_coeff_embed_single, h]

/-- The embedding intertwines the Euler derivatives `θ = u d/du` and `δ = u ∂_u`. -/
theorem lowTX_embed_theta (ψ : ℂ⟦X⟧) :
    lowTX_embed (PowerSeries.X * PowerSeries.derivative ψ) =
      MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 (lowTX_embed ψ) := by
  ext e
  rw [lowTA_coeff_X_mul_pderiv, lowTX_coeff_embed, lowTX_coeff_embed]
  split_ifs
  · rw [spread_coeff_X_mul_derivative]
  · rw [mul_zero]

/-- The embedding intertwines `d/du` and `∂_u`. -/
theorem lowTX_embed_deriv (ψ : ℂ⟦X⟧) :
    lowTX_embed (PowerSeries.derivative ψ) = MvPowerSeries.pderiv 1 (lowTX_embed ψ) := by
  ext e
  rw [lowTA_coeff_pderiv_one, lowTX_coeff_embed, lowTX_coeff_embed]
  simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue,
    show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, add_zero]
  split_ifs
  · rw [PowerSeries.coeff_derivative]
  · rw [zero_mul]

/-- The embedding maps polynomial coefficients to polynomial coefficients. -/
theorem lowTX_embed_algebraMap_comp :
    lowTX_embed.toRingHom.comp (algebraMap ℂ[X] ℂ⟦X⟧) =
      (algebraMap (MvPolynomial (Fin 2) ℂ) (MvPowerSeries (Fin 2) ℂ)).comp
        (Polynomial.toMvPolynomial (R := ℂ) (1 : Fin 2)).toRingHom := by
  refine Polynomial.ringHom_ext (fun c ↦ ?_) ?_
  · show lowTX_embed (algebraMap ℂ[X] ℂ⟦X⟧ (Polynomial.C c)) =
      algebraMap (MvPolynomial (Fin 2) ℂ) (MvPowerSeries (Fin 2) ℂ)
        (Polynomial.toMvPolynomial (1 : Fin 2) (Polynomial.C c))
    rw [spread_algebraMap_coe, Polynomial.coe_C, Polynomial.toMvPolynomial_C,
      lowTX_algebraMap_coe, MvPolynomial.coe_C, lowTX_embed, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_C]
  · show lowTX_embed (algebraMap ℂ[X] ℂ⟦X⟧ Polynomial.X) =
      algebraMap (MvPolynomial (Fin 2) ℂ) (MvPowerSeries (Fin 2) ℂ)
        (Polynomial.toMvPolynomial (1 : Fin 2) Polynomial.X)
    rw [spread_algebraMap_coe, Polynomial.coe_X, Polynomial.toMvPolynomial_X,
      lowTD_algebraMap_X_one, lowTX_embed, PowerSeries.substAlgHom_X]

/-- A function of `u` alone, as a function of `(q, u)`: Euler jets. -/
theorem lowTX_deltaU_iterate_snd (g : ℂ → ℂ) (a : ℕ) :
    lowTA_deltaU^[a] (fun x : ℂ × ℂ ↦ g x.2) = fun x ↦ (lowTX_theta^[a] g) x.2 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    rfl

/-- A function of `u` alone, as a function of `(q, u)`: ordinary jets. -/
theorem lowTX_derivU_iterate_snd (g : ℂ → ℂ) (a : ℕ) :
    lowTA_derivU^[a] (fun x : ℂ × ℂ ↦ g x.2) = fun x ↦ (deriv^[a] g) x.2 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    rfl

/-- The terms of the embedded series vanish off the monomials `u^m`. -/
theorem lowTX_embed_term_zero (ψ : ℂ⟦X⟧) (x : ℂ × ℂ) (e : Fin 2 →₀ ℕ)
    (he : e ∉ Set.range fun m : ℕ ↦ (Finsupp.single (1 : Fin 2) m)) :
    MvPowerSeries.coeff e (lowTX_embed ψ) * x.1 ^ e 0 * x.2 ^ e 1 = 0 := by
  rw [lowTX_coeff_embed]
  split_ifs with h
  · exfalso
    apply he
    refine ⟨e 1, ?_⟩
    ext i
    fin_cases i
    · simpa using h.symm
    · simp
  · simp

/-- The terms of the embedded series on the monomials `u^m`. -/
theorem lowTX_embed_term_single (ψ : ℂ⟦X⟧) (x : ℂ × ℂ) (m : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) m) (lowTX_embed ψ) *
        x.1 ^ (Finsupp.single (1 : Fin 2) m) 0 * x.2 ^ (Finsupp.single (1 : Fin 2) m) 1 =
      PowerSeries.coeff m ψ * x.2 ^ m := by
  rw [lowTX_coeff_embed_single]
  simp

/-- One-variable sums are two-variable sums of the embedded series. -/
theorem lowTX_DSOn_embed {ψ : ℂ⟦X⟧} {g : ℂ → ℂ} {r : ℝ} (h : lowTX_DS1 ψ g r) :
    lowTA_DSOn (lowTX_embed ψ) (fun x ↦ g x.2) r := by
  intro x hx
  have hinj : Function.Injective fun m : ℕ ↦ (Finsupp.single (1 : Fin 2) m) :=
    Finsupp.single_injective 1
  obtain ⟨h1, h2⟩ := h x.2 hx.2
  refine ⟨?_, ?_⟩
  · refine (hinj.summable_iff fun e he ↦ ?_).1 ?_
    · rw [lowTX_embed_term_zero ψ x e he, norm_zero]
    · refine h1.congr fun m ↦ ?_
      simp only [Function.comp_apply]
      rw [lowTX_embed_term_single]
  · refine (hinj.hasSum_iff fun e he ↦ lowTX_embed_term_zero ψ x e he).1 ?_
    refine h2.congr_fun fun m ↦ ?_
    simp only [Function.comp_apply]
    rw [lowTX_embed_term_single]

/-- Conversely, two-variable sums of embedded series are one-variable sums. -/
theorem lowTX_DS1_of_DSOn {ψ : ℂ⟦X⟧} {g : ℂ → ℂ} {r : ℝ}
    (h : lowTA_DSOn (lowTX_embed ψ) (fun x ↦ g x.2) r) (hr : 0 < r) : lowTX_DS1 ψ g r := by
  intro v hv
  have hx : ((0 : ℂ), v) ∈ lowTA_polydisc r := ⟨by simpa using hr, hv⟩
  have hinj : Function.Injective fun m : ℕ ↦ (Finsupp.single (1 : Fin 2) m) :=
    Finsupp.single_injective 1
  obtain ⟨h1, h2⟩ := h _ hx
  refine ⟨?_, ?_⟩
  · have := h1.comp_injective hinj
    refine this.congr fun m ↦ ?_
    exact congrArg norm (lowTX_embed_term_single ψ ((0 : ℂ), v) m)
  · have := (hinj.hasSum_iff fun e he ↦ lowTX_embed_term_zero ψ ((0 : ℂ), v) e he).2 h2
    refine this.congr_fun fun m ↦ ?_
    exact (lowTX_embed_term_single ψ ((0 : ℂ), v) m).symm

/-- **Termwise Euler derivative**, one variable. -/
theorem lowTX_DS1_theta {ψ : ℂ⟦X⟧} {g : ℂ → ℂ} {r : ℝ} (h : lowTX_DS1 ψ g r) (hr : 0 < r) :
    lowTX_DS1 (PowerSeries.X * PowerSeries.derivative ψ) (lowTX_theta g) r := by
  refine lowTX_DS1_of_DSOn ?_ hr
  rw [lowTX_embed_theta]
  have h2 := lowTA_DSOn_deltaU (lowTX_DSOn_embed h)
  have h3 := lowTX_deltaU_iterate_snd g 1
  simp only [Function.iterate_one] at h3
  rwa [h3] at h2

/-- **Termwise derivative**, one variable. -/
theorem lowTX_DS1_deriv {ψ : ℂ⟦X⟧} {g : ℂ → ℂ} {r : ℝ} (h : lowTX_DS1 ψ g r) (hr : 0 < r) :
    lowTX_DS1 (PowerSeries.derivative ψ) (deriv g) r := by
  refine lowTX_DS1_of_DSOn ?_ hr
  rw [lowTX_embed_deriv]
  have h2 := lowTA_DSOn_derivU (lowTX_DSOn_embed h)
  have h3 := lowTX_derivU_iterate_snd g 1
  simp only [Function.iterate_one] at h3
  rwa [h3] at h2

/-- Iterated Euler derivatives. -/
theorem lowTX_DS1_iterTheta {ψ : ℂ⟦X⟧} {g : ℂ → ℂ} {r : ℝ} (h : lowTX_DS1 ψ g r) (hr : 0 < r)
    (a : ℕ) : lowTX_DS1 (spread_iterTheta a ψ) (lowTX_theta^[a] g) r := by
  induction a with
  | zero => simpa [spread_iterTheta] using h
  | succ a ih =>
    rw [spread_iterTheta_succ, Function.iterate_succ_apply']
    exact lowTX_DS1_theta ih hr

/-- Iterated derivatives. -/
theorem lowTX_DS1_iterDeriv {ψ : ℂ⟦X⟧} {g : ℂ → ℂ} {r : ℝ} (h : lowTX_DS1 ψ g r) (hr : 0 < r)
    (a : ℕ) : lowTX_DS1 (iterDeriv a ψ) (deriv^[a] g) r := by
  induction a with
  | zero => simpa [iterDeriv] using h
  | succ a ih =>
    rw [iterDeriv, Function.iterate_succ_apply', ← iterDeriv, Function.iterate_succ_apply']
    exact lowTX_DS1_deriv ih hr

/-- **Holomorphy**, one variable. -/
theorem lowTX_DS1_analytic {ψ : ℂ⟦X⟧} {g : ℂ → ℂ} {r : ℝ} (h : lowTX_DS1 ψ g r) (hr : 0 < r) :
    AnalyticOnNhd ℂ g (Metric.ball 0 r) := by
  intro v hv
  have hx : ((0 : ℂ), v) ∈ lowTA_polydisc r := ⟨by simpa using hr, mem_ball_zero_iff.1 hv⟩
  exact AnalyticAt.comp (f := fun u : ℂ ↦ ((0 : ℂ), u))
    (lowTA_DSOn_analyticOnNhd (lowTX_DSOn_embed h) _ hx) (analyticAt_const.prod analyticAt_id)

/-- Restriction to a smaller disc. -/
theorem lowTX_DS1_mono {ψ : ℂ⟦X⟧} {g : ℂ → ℂ} {r r' : ℝ} (h : lowTX_DS1 ψ g r) (hr : r' ≤ r) :
    lowTX_DS1 ψ g r' :=
  fun v hv ↦ h v (hv.trans_le hr)

/-- Linear combinations `a g + b h`. -/
theorem lowTX_DS1_lin {ψ φ : ℂ⟦X⟧} {g h : ℂ → ℂ} {r : ℝ} (hg : lowTX_DS1 ψ g r)
    (hh : lowTX_DS1 φ h r) (a b : ℂ) :
    lowTX_DS1 (a • ψ + b • φ) (fun v ↦ a * g v + b * h v) r := by
  intro v hv
  obtain ⟨s1, h1⟩ := hg v hv
  obtain ⟨s2, h2⟩ := hh v hv
  have hterm : ∀ m : ℕ, PowerSeries.coeff m (a • ψ + b • φ) * v ^ m =
      a * (PowerSeries.coeff m ψ * v ^ m) + b * (PowerSeries.coeff m φ * v ^ m) := by
    intro m
    simp only [map_add, PowerSeries.coeff_smul, smul_eq_mul]
    ring
  simp only [hterm]
  refine ⟨((s1.mul_left ‖a‖).add (s2.mul_left ‖b‖)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun m ↦ ?_, (h1.mul_left a).add (h2.mul_left b)⟩
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  simp only [norm_mul]

/-- Polynomial coefficients, evaluated: `eval_{(q,u)} ∘ toMvPolynomial = eval_u`. -/
theorem lowTX_eval_toMvPolynomial (x : ℂ × ℂ) :
    (MvPolynomial.eval ![x.1, x.2]).comp
        (Polynomial.toMvPolynomial (R := ℂ) (1 : Fin 2)).toRingHom =
      Polynomial.evalRingHom x.2 := by
  ext p
  · simp
  · simp

/-- **Analytic-to-formal transfer, one variable.** If the sums `g_a` of the series `J_a` satisfy
a polynomial relation with coefficients in `ℂ[u]` throughout the disc, the series satisfy it
formally. -/
theorem lowTX_aeval_eq_zero_of_onDisc {J : ℕ → ℂ⟦X⟧} {g : ℕ → ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hJ : ∀ a, lowTX_DS1 (J a) (g a) r) (P : MvPolynomial ℕ ℂ[X])
    (h : ∀ v : ℂ, ‖v‖ < r →
      MvPolynomial.eval₂ (Polynomial.evalRingHom v) (fun a ↦ g a v) P = 0) :
    MvPolynomial.aeval J P = 0 := by
  set χ : ℂ[X] →+* MvPolynomial (Fin 2) ℂ :=
    (Polynomial.toMvPolynomial (R := ℂ) (1 : Fin 2)).toRingHom with hχ
  set P₂ := MvPolynomial.map χ P with hP₂
  have h1 := lowTA_DSOn_aeval (fun a ↦ lowTX_DSOn_embed (hJ a)) P₂
  have h2 : lowTA_DSOn 0 (fun x ↦ MvPolynomial.eval₂ (MvPolynomial.eval ![x.1, x.2])
      (fun a ↦ g a x.2) P₂) r := by
    refine lowTA_DSOn_zero fun x hx ↦ ?_
    rw [hP₂, MvPolynomial.eval₂_map, lowTX_eval_toMvPolynomial]
    exact h x.2 hx.2
  have h3 := lowTA_DSOn_unique hr h1 h2
  have h4 : MvPolynomial.aeval (fun a ↦ lowTX_embed (J a)) P₂ =
      lowTX_embed (MvPolynomial.aeval J P) := by
    rw [hP₂, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, ← lowTX_embed_algebraMap_comp,
      MvPolynomial.aeval_def]
    exact (MvPolynomial.eval₂_comp_left lowTX_embed.toRingHom (algebraMap ℂ[X] ℂ⟦X⟧) J P).symm
  rw [h4] at h3
  exact lowTX_embed_injective (h3.trans (map_zero _).symm)

/-! ## Slices -/

/-- **Slices of convergent double series.** If `G` is the sum of (the image of) `Φ` on the
polydisc of radius `R` and `|q₀| < R`, then `u ↦ G(q₀, u)` is the sum of the slice
`lowTC_evalSlice Φ q₀` on `|u| < R`. -/
theorem lowTX_DS1_slice {Φ : MvPowerSeries (Fin 2) ℚ} {G : ℂ × ℂ → ℂ} {R : ℝ}
    (h : lowTA_DSOn (MvPowerSeries.map (algebraMap ℚ ℂ) Φ) G R) {q₀ : ℂ} (hq : ‖q₀‖ < R) :
    lowTX_DS1 (lowTC_evalSlice Φ q₀) (fun v ↦ G (q₀, v)) R := by
  intro v hv
  obtain ⟨hs, hG⟩ := h (q₀, v) ⟨hq, hv⟩
  set t : (Fin 2 →₀ ℕ) → ℂ := fun e ↦
    MvPowerSeries.coeff e (MvPowerSeries.map (algebraMap ℚ ℂ) Φ) * (q₀, v).1 ^ e 0 *
      (q₀, v).2 ^ e 1 with ht
  set E : ℕ × ℕ ≃ (Fin 2 →₀ ℕ) := (Equiv.prodComm ℕ ℕ).trans
    ((finTwoArrowEquiv ℕ).symm.trans Finsupp.equivFunOnFinite.symm) with hE
  have hEapp : ∀ m a, E (m, a) = lowT_mono a m := by
    intro m a
    rw [lowTD_mono_eq]
    rfl
  have hterm : ∀ m a, t (E (m, a)) =
      ((MvPowerSeries.coeff (lowT_mono a m) Φ : ℚ) : ℂ) * q₀ ^ a * v ^ m := by
    intro m a
    rw [hEapp, ht]
    simp only [lowTX_coeff_map, lowTC_mono_zero, lowTC_mono_one]
  have hsE : Summable fun p ↦ ‖t (E p)‖ := (E.summable_iff (f := fun e ↦ ‖t e‖)).2 hs
  have hGE : HasSum (fun p ↦ t (E p)) (G (q₀, v)) := (E.hasSum_iff (f := t)).2 hG
  have hS := (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).1 hsE
  have hrow : ∀ m : ℕ, HasSum (fun a ↦ t (E (m, a)))
      (PowerSeries.coeff m (lowTC_evalSlice Φ q₀) * v ^ m) := by
    intro m
    have hsum : Summable fun a ↦ t (E (m, a)) := (hS.1 m).of_norm
    convert hsum.hasSum using 1
    rw [lowTC_evalSlice, PowerSeries.coeff_mk, ← tsum_mul_right]
    exact tsum_congr fun a ↦ (hterm m a).symm
  refine ⟨hS.2.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_, hGE.prod_fiberwise hrow⟩
  rw [← (hrow m).tsum_eq]
  exact norm_tsum_le_tsum_norm (hS.1 m)

end Ising3D
