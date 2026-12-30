import ZilberPink.Modular.Tower.Statement
import ZilberPink.ModularCurves.LocalCount.Determinant

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.F.L2Det

open Filter Topology

noncomputable section

def vc {N : ℕ} (s : ℕ) (u : Fin N → ℂ) : Fin (N - s) → ℂ :=
  fun i => u ⟨s + i, by have := i.isLt; omega⟩

def pad {N : ℕ} (s : ℕ) (v : Fin (N - s) → ℂ) : Fin N → ℂ :=
  fun i => if h : s ≤ (i : ℕ) then v ⟨i - s, by have := i.isLt; omega⟩ else 0

theorem pad_vc {N : ℕ} (s : ℕ) (u : Fin N → ℂ) : pad s (vc s u) = zeroInitialCoords s u := by
  funext i
  simp only [pad, vc, zeroInitialCoords]
  by_cases h : s ≤ (i : ℕ)
  · rw [dif_pos h, if_neg (by omega)]
    congr 1
    apply Fin.ext
    show s + ((i : ℕ) - s) = (i : ℕ)
    omega
  · rw [dif_neg h, if_pos (by omega)]

def padLinearMap {N : ℕ} (s : ℕ) : (Fin (N - s) → ℂ) →ₗ[ℂ] (Fin N → ℂ) where
  toFun := pad s
  map_add' a b := by
    funext i
    simp only [pad, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c a := by
    funext i
    simp only [pad, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

def phT {r p N : ℕ} (s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (φ : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ) :
    (Fin r → ℂ) × (Fin p → ℂ) × (Fin (N - s) → ℂ) → ℂ :=
  fun w => φ (w.1, w.2.1, A.symm (pad s w.2.2))

theorem analyticAt_phT {r p N : ℕ} (s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    {φ : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hφ : AnalyticAt ℂ φ 0) :
    AnalyticAt ℂ (phT s A φ) 0 := by
  let L : ((Fin r → ℂ) × (Fin p → ℂ) × (Fin (N - s) → ℂ)) →ₗ[ℂ]
      ((Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :=
    LinearMap.prodMap LinearMap.id (LinearMap.prodMap LinearMap.id (A.symm.toLinearMap ∘ₗ padLinearMap s))
  have h1 : AnalyticAt ℂ (⇑(LinearMap.toContinuousLinearMap L)) 0 :=
    ContinuousLinearMap.analyticAt _ _
  rw [LinearMap.coe_toContinuousLinearMap'] at h1
  have h2 : AnalyticAt ℂ φ (L 0) := by rw [map_zero]; exact hφ
  have h3 : phT s A φ = φ ∘ ⇑L := by
    funext w
    simp [phT, L, padLinearMap]
  rw [h3]
  exact h2.comp h1

def baseCoordinateMap {r p N : ℕ} (s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    (Fin r → ℂ) × (Fin p → ℂ) × (Fin (N - s) → ℂ) :=
  (w.1, w.2.1, vc s (A w.2.2))

theorem continuous_gmap {r p N : ℕ} (s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) :
    Continuous (baseCoordinateMap (r := r) (p := p) s A) := by
  have hA : Continuous (fun t : Fin N → ℂ => A t) := A.toLinearMap.continuous_of_finiteDimensional
  have hv : Continuous (fun u : Fin N → ℂ => vc s u) := continuous_pi fun i => continuous_apply _
  exact continuous_fst.prodMk (continuous_snd.fst.prodMk (hv.comp (hA.comp continuous_snd.snd)))

theorem gmap_apply_zero {r p N : ℕ} (s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) :
    baseCoordinateMap (r := r) (p := p) s A 0 = 0 := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i
  simp [baseCoordinateMap, vc]

def Phi {r p N k : ℕ} (J : Fin k → Fin N) (β : Fin k → ℕ)
    (w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) : ℂ :=
  ∏ i, w.2.2 (J i) ^ β i

theorem analyticAt_Phi {r p N k : ℕ} (J : Fin k → Fin N) (β : Fin k → ℕ) :
    AnalyticAt ℂ (Phi (r := r) (p := p) J β) 0 := by
  unfold Phi
  refine Finset.analyticAt_fun_prod _ fun i _ => ?_
  have h : AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => w.2.2 (J i)) 0 :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) (J i)).comp
      ((ContinuousLinearMap.snd ℂ (Fin p → ℂ) (Fin N → ℂ)).comp
        (ContinuousLinearMap.snd ℂ (Fin r → ℂ) ((Fin p → ℂ) × (Fin N → ℂ))))).analyticAt 0
  exact h.pow _

theorem norm_triple_lt {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] (a : E) (b : F) (c : G) (r : ℝ) (ha : ‖a‖ < r) (hb : ‖b‖ < r)
    (hc : ‖c‖ < r) : ‖(a, b, c)‖ < r := by
  have h1 : ‖(b, c)‖ < r := by rw [Prod.norm_def]; exact max_lt hb hc
  rw [Prod.norm_def]; exact max_lt ha h1

def ExponentBox₄ (k D : ℕ) : Finset (Fin k → ℕ) := Fintype.piFinset fun _ => Finset.range (D + 1)

theorem card_Bx_eq_succ_pow (k D : ℕ) : (ExponentBox₄ k D).card = (D + 1) ^ k := by
  simp [ExponentBox₄, Fintype.card_piFinset]

theorem mem_exponentBox₃ {k D : ℕ} {β : Fin k → ℕ} : β ∈ ExponentBox₄ k D ↔ ∀ i, β i ≤ D := by
  simp [ExponentBox₄, Fintype.mem_piFinset]

def gPoly (k D : ℕ) (T : ℝ) (ω : (Fin k → ℕ) → ℤ) : MvPolynomial (Fin k) ℂ :=
  ∑ β ∈ ExponentBox₄ k D, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β)
    ((ω β : ℂ) * ((T : ℝ) : ℂ) ^ (∑ i, β i))

theorem gPoly_eval (k D : ℕ) (T : ℝ) (ω : (Fin k → ℕ) → ℤ) (y : Fin k → ℂ) :
    MvPolynomial.eval y (gPoly k D T ω) =
      ∑ β ∈ ExponentBox₄ k D, (ω β : ℂ) * ((T : ℝ) : ℂ) ^ (∑ i, β i) * ∏ i, y i ^ β i := by
  simp only [gPoly, map_sum, MvPolynomial.eval_monomial]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp

theorem gPoly_ne (k D : ℕ) (T : ℝ) (ω : (Fin k → ℕ) → ℤ) (hT : T ≠ 0)
    (h : ∃ β ∈ ExponentBox₄ k D, ω β ≠ 0) : gPoly k D T ω ≠ 0 := by
  classical
  obtain ⟨β0, hβ0, hne⟩ := h
  intro h0
  have hc := congrArg (fun q => q.coeff (Finsupp.equivFunOnFinite.symm β0)) h0
  rw [MvPolynomial.coeff_zero, gPoly, MvPolynomial.coeff_sum, Finset.sum_eq_single β0] at hc
  · rw [MvPolynomial.coeff_monomial, if_pos rfl] at hc
    have : (ω β0 : ℂ) * ((T : ℝ) : ℂ) ^ (∑ i, β0 i) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hne) (pow_ne_zero _ (by exact_mod_cast hT))
    exact this hc
  · intro β _ hβ
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro he
    exact hβ (Finsupp.equivFunOnFinite.symm.injective he)
  · intro h; exact absurd hβ0 h

theorem gPoly_deg (k D : ℕ) (T : ℝ) (ω : (Fin k → ℕ) → ℤ) :
    (gPoly k D T ω).totalDegree ≤ k * D := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun β hβ => ?_)
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  have hb := mem_exponentBox₃.1 hβ
  calc ∑ i, id ((Finsupp.equivFunOnFinite.symm β) i) = ∑ i, β i := by simp
    _ ≤ ∑ _i : Fin k, D := Finset.sum_le_sum fun i _ => hb i
    _ = k * D := by simp

theorem gPoly_int (k D : ℕ) (T : ℝ) (ω : (Fin k → ℕ) → ℤ) (y : Fin k → ℂ) (z : Fin k → ℤ)
    (hz : ∀ i, ((T : ℝ) : ℂ) * y i = z i) :
    MvPolynomial.eval y (gPoly k D T ω) = ((∑ β ∈ ExponentBox₄ k D, ω β * ∏ i, z i ^ β i : ℤ) : ℂ) := by
  rw [gPoly_eval]
  push_cast
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [mul_assoc]
  congr 1
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [← mul_pow, hz i]

theorem int_eq_zero_of_norm_lt (z : ℤ) (h : ‖(z : ℂ)‖ < 1) : z = 0 := by
  rw [Complex.norm_intCast] at h
  have : |z| < 1 := by exact_mod_cast h
  exact Int.abs_lt_one_iff.mp this

theorem exists_D (k n b : ℕ) (η : ℝ) (hη : 0 < η) (hk : 1 ≤ k) (hb : b ≤ k - 1) :
    ∃ D : ℕ, 8 * n * ⌈(2 * k * D + 3 : ℝ) / η⌉₊ ^ b ≤ (D + 1) ^ k := by
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = (2 * k + 3) / η + 1 := ⟨_, rfl⟩
  have hq : 0 ≤ (2 * (k : ℝ) + 3) / η := by positivity
  have hc0pos : 1 ≤ c0 := by rw [hc0]; linarith
  refine ⟨⌈8 * n * c0 ^ (k - 1)⌉₊, ?_⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = ⌈8 * n * c0 ^ (k - 1)⌉₊ := ⟨_, rfl⟩
  rw [← hD]
  have hD1 : (8 * n * c0 ^ (k - 1) : ℝ) ≤ D := by rw [hD]; exact Nat.le_ceil _
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hn' : (⌈(2 * k * D + 3 : ℝ) / η⌉₊ : ℝ) ≤ c0 * (D + 1) := by
    have h1 := Nat.ceil_lt_add_one (show (0:ℝ) ≤ (2 * k * D + 3) / η by positivity)
    have h2 : (2 * k * D + 3 : ℝ) / η ≤ (2 * k + 3) / η * (D + 1) := by
      rw [div_mul_eq_mul_div]
      gcongr
      nlinarith
    have h3 : c0 * (D + 1) = (2 * k + 3) / η * (D + 1) + (D + 1) := by rw [hc0]; ring
    linarith
  have hbase : (1:ℝ) ≤ c0 * (D + 1) := by nlinarith
  have key : ((8 * n * ⌈(2 * k * D + 3 : ℝ) / η⌉₊ ^ b : ℕ) : ℝ) ≤ (((D + 1) ^ k : ℕ) : ℝ) := by
    push_cast
    have hn0 : (0 : ℝ) ≤ 8 * n := by positivity
    calc 8 * (n:ℝ) * (⌈(2 * k * D + 3 : ℝ) / η⌉₊ : ℝ) ^ b ≤ 8 * n * (c0 * (D + 1)) ^ b :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hn' b) hn0
      _ ≤ 8 * n * (c0 * (D + 1)) ^ (k - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase hb) hn0
      _ = 8 * n * c0 ^ (k - 1) * ((D:ℝ) + 1) ^ (k - 1) := by rw [mul_pow]; ring
      _ ≤ ((D:ℝ) + 1) * ((D:ℝ) + 1) ^ (k - 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ((D:ℝ) + 1) ^ k := by
          rw [← pow_succ']
          congr 1
          omega
  exact_mod_cast key

theorem core2 {ι Γ K : Type} [Fintype Γ] [Fintype K] (B : Finset ι) (ω : ι → ℤ) (τ : ι → ℝ)
    (TD X CM e ε0 : ℝ) (Mv : Γ → ℂ) (pv : K → ℂ) (ch : ι → Γ → K → ℂ) (φv : ι → Γ → ℂ)
    (hTD : 0 < TD) (hX : 0 ≤ X) (hCM : 0 ≤ CM) (he : 0 ≤ e)
    (hτ0 : ∀ β ∈ B, 0 ≤ τ β) (hτ : ∀ β ∈ B, τ β ≤ TD) (hω : ∀ β ∈ B, |(ω β : ℝ)| ≤ X)
    (hM : ∀ γ, ‖Mv γ‖ ≤ CM) (hpv : ∀ α, ‖pv α‖ ≤ 1)
    (hφ : ∀ β ∈ B, ∀ γ, ‖φv β γ - ∑ α, ch β γ α * pv α‖ ≤ e)
    (hL : ∀ γ α, ‖∑ β ∈ B, (ω β : ℂ) * (((τ β / TD : ℝ) : ℂ) * ch β γ α)‖ ≤ ε0) :
    ‖∑ β ∈ B, (ω β : ℂ) * (τ β : ℂ) * ∑ γ, φv β γ * Mv γ‖ ≤
      TD * (Fintype.card Γ * Fintype.card K * (CM * ε0)) +
        B.card * (X * TD * (Fintype.card Γ * (e * CM))) := by
  obtain ⟨Q, hQ⟩ : ∃ Q : ℂ, Q = ∑ γ, ∑ α, Mv γ * pv α *
      ((TD : ℂ) * ∑ β ∈ B, (ω β : ℂ) * (((τ β / TD : ℝ) : ℂ) * ch β γ α)) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℂ, R = ∑ β ∈ B, (ω β : ℂ) * (τ β : ℂ) *
      ∑ γ, (φv β γ - ∑ α, ch β γ α * pv α) * Mv γ := ⟨_, rfl⟩
  have hTD' : (TD : ℂ) ≠ 0 := by exact_mod_cast hTD.ne'
  have hQ' : Q = ∑ β ∈ B, ∑ γ, ∑ α, (ω β : ℂ) * (τ β : ℂ) * (ch β γ α * pv α * Mv γ) := by
    rw [hQ]
    calc _ = ∑ γ, ∑ α, ∑ β ∈ B, (ω β : ℂ) * (τ β : ℂ) * (ch β γ α * pv α * Mv γ) := by
          refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => ?_
          push_cast
          field_simp
      _ = ∑ γ, ∑ β ∈ B, ∑ α, (ω β : ℂ) * (τ β : ℂ) * (ch β γ α * pv α * Mv γ) :=
          Finset.sum_congr rfl fun γ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hsplit : ∑ β ∈ B, (ω β : ℂ) * (τ β : ℂ) * ∑ γ, φv β γ * Mv γ = Q + R := by
    rw [hQ', hR, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    have h1 : ∀ γ, ∑ α, (ω β : ℂ) * (τ β : ℂ) * (ch β γ α * pv α * Mv γ) =
        (ω β : ℂ) * (τ β : ℂ) * ((∑ α, ch β γ α * pv α) * Mv γ) := by
      intro γ
      rw [Finset.sum_mul, Finset.mul_sum]
    simp only [h1]
    rw [← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun γ _ => by ring
  have hQb : ‖Q‖ ≤ TD * (Fintype.card Γ * Fintype.card K * (CM * ε0)) := by
    rw [hQ]
    calc ‖∑ γ, ∑ α, Mv γ * pv α *
          ((TD : ℂ) * ∑ β ∈ B, (ω β : ℂ) * (((τ β / TD : ℝ) : ℂ) * ch β γ α))‖
        ≤ ∑ _γ : Γ, ∑ _α : K, CM * (TD * ε0) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hTD]
          have h1 : ‖Mv γ‖ * ‖pv α‖ ≤ CM := by
            calc ‖Mv γ‖ * ‖pv α‖ ≤ CM * 1 := mul_le_mul (hM γ) (hpv α) (norm_nonneg _) hCM
              _ = CM := mul_one _
          have h2 : TD * ‖∑ β ∈ B, (ω β : ℂ) * (((τ β / TD : ℝ) : ℂ) * ch β γ α)‖ ≤ TD * ε0 :=
            mul_le_mul_of_nonneg_left (hL γ α) hTD.le
          exact mul_le_mul h1 h2 (by positivity) hCM
      _ = TD * (Fintype.card Γ * Fintype.card K * (CM * ε0)) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have hRb : ‖R‖ ≤ B.card * (X * TD * (Fintype.card Γ * (e * CM))) := by
    rw [hR]
    have hterm : ∀ β ∈ B, ‖(ω β : ℂ) * (τ β : ℂ) *
        ∑ γ, (φv β γ - ∑ α, ch β γ α * pv α) * Mv γ‖ ≤ X * TD * (Fintype.card Γ * (e * CM)) := by
      intro β hβ
      rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hτ0 β hβ)]
      have hs : ‖∑ γ, (φv β γ - ∑ α, ch β γ α * pv α) * Mv γ‖ ≤ Fintype.card Γ * (e * CM) := by
        calc _ ≤ ∑ _γ : Γ, e * CM := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
              rw [norm_mul]
              exact mul_le_mul (hφ β hβ γ) (hM γ) (norm_nonneg _) he
          _ = Fintype.card Γ * (e * CM) := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have h1 : |(ω β : ℝ)| * τ β ≤ X * TD := mul_le_mul (hω β hβ) (hτ β hβ) (hτ0 β hβ) hX
      exact mul_le_mul h1 hs (norm_nonneg _) (mul_nonneg hX hTD.le)
    calc _ ≤ ∑ β ∈ B, ‖(ω β : ℂ) * (τ β : ℂ) *
          ∑ γ, (φv β γ - ∑ α, ch β γ α * pv α) * Mv γ‖ := norm_sum_le _ _
      _ ≤ ∑ _β ∈ B, X * TD * (Fintype.card Γ * (e * CM)) := Finset.sum_le_sum hterm
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hQb hRb)

theorem L2_of (hF : F4span) : L2 := by
  intro hSe N ℓ s k T hT S π A P hBase hTow hk hsk J _hJ hInt
  obtain ⟨-, -, hTAY, -⟩ := hSe
  obtain ⟨η, hη, hBη⟩ := hBase
  obtain ⟨hsN, hAdm, hTj⟩ := hTow
  have hGerm : TowGerm A P := ⟨hsN, fun j => ⟨(hTj j).1, (hTj j).2.1, (hTj j).2.2.1⟩⟩
  obtain ⟨n, M, hM, hspan⟩ := hF π.r π.p N s A P hGerm
  have hb : N - s ≤ k - 1 := by omega
  obtain ⟨D, hD⟩ := exists_D k n (N - s) η hη hk hb
  obtain ⟨n', hn'⟩ : ∃ n' : ℕ, n' = ⌈(2 * k * D + 3 : ℝ) / η⌉₊ := ⟨_, rfl⟩
  rw [← hn'] at hD
  have hn'pos : 0 < n' := by rw [hn']; exact Nat.ceil_pos.2 (by positivity)
  have hn'η : (2 * k * D + 3 : ℝ) ≤ η * n' := by
    have := Nat.le_ceil ((2 * k * D + 3 : ℝ) / η)
    rw [← hn', div_le_iff₀ hη] at this
    linarith
  refine ⟨k * D, ?_⟩
  choose φ H hφ hH hEq using fun β : Fin k → ℕ =>
    hspan (Phi (r := π.r) (p := π.p) J β) (analyticAt_Phi J β)
  choose C c hcA hCe using fun (β : Fin k → ℕ) (γ : Fin n) =>
    hTAY (Fin π.r) (Fin π.p) (Fin (N - s)) (phT s A (φ β γ)) (analyticAt_phT s A (hφ β γ).1) n'
  have e1 : ∀ᶠ w in 𝓝 (0 : π.W N), ∀ γ, ‖M γ w‖ ≤ ‖M γ 0‖ + 1 := by
    rw [Filter.eventually_all]
    intro γ
    exact ((hM γ).continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))).mono
      fun w hw => hw.le
  have e2 : ∀ᶠ w in 𝓝 (0 : π.W N), ∀ β ∈ ExponentBox₄ k D,
      Phi J β w = ∑ γ, φ β γ w * M γ w + ∑ j, H β j w * P j w :=
    (Filter.eventually_all_finset _).2 fun β _ => hEq β
  have e3 : ∀ᶠ w in 𝓝 (0 : π.W N), ∀ β ∈ ExponentBox₄ k D, ∀ γ,
      φ β γ w = phT s A (φ β γ) (baseCoordinateMap s A w) := by
    refine (Filter.eventually_all_finset _).2 fun β _ => Filter.eventually_all.2 fun γ => ?_
    refine (hφ β γ).2.mono fun w hw => ?_
    rw [hw]
    simp only [phT, baseCoordinateMap, pad_vc]
  have e4 := (Filter.eventually_all_finset (ExponentBox₄ k D)).2 fun β _ =>
    Filter.eventually_all.2 fun γ =>
      ((continuous_gmap (r := π.r) (p := π.p) s A).tendsto' 0 0 (gmap_apply_zero s A)).eventually (hCe β γ)
  obtain ⟨ε, hε, hεg⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and (e3.and e4)))
  obtain ⟨Λd, hΛd⟩ : ∃ Λd : ℝ, Λd = ∑ β ∈ ExponentBox₄ k D, ∑ γ, |C β γ| := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λd := by rw [hΛd]; positivity
  have hCle : ∀ β ∈ ExponentBox₄ k D, ∀ γ, |C β γ| ≤ Λd := by
    intro β hβ γ
    rw [hΛd]
    calc |C β γ| ≤ ∑ γ', |C β γ'| :=
          Finset.single_le_sum (f := fun γ' => |C β γ'|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ γ)
      _ ≤ ∑ β' ∈ ExponentBox₄ k D, ∑ γ', |C β' γ'| :=
          Finset.single_le_sum (f := fun β' => ∑ γ', |C β' γ'|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hβ
  obtain ⟨CMx, hCMx⟩ : ∃ CMx : ℝ, CMx = ∑ γ, (‖M γ 0‖ + 1) := ⟨_, rfl⟩
  have hCM0 : 0 ≤ CMx := by rw [hCMx]; positivity
  have hCMle : ∀ γ, ‖M γ 0‖ + 1 ≤ CMx := fun γ => by
    rw [hCMx]
    exact Finset.single_le_sum (f := fun γ' => ‖M γ' 0‖ + 1) (fun _ _ => by positivity)
      (Finset.mem_univ γ)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ‖LinearMap.toContinuousLinearMap A.toLinearMap‖ := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; exact norm_nonneg _
  have hAt : ∀ t : Fin N → ℂ, ‖A t‖ ≤ a * ‖t‖ := fun t => by
    rw [ha]
    have := (LinearMap.toContinuousLinearMap A.toLinearMap).le_opNorm t
    simpa using this
  obtain ⟨bB, hbB⟩ : ∃ bB : ℕ, bB = (D + 1) ^ k := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = n * n' ^ (N - s) := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℝ, c1 = 4 * Q * CMx + 2 * bB * Λd + 7 := ⟨_, rfl⟩
  have hc10 : 0 ≤ c1 := by rw [hc1]; positivity
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = bB * (c1 * (n * (CMx * (Λd * (a ^ n' + 1))))) := ⟨_, rfl⟩
  have hK00 : 0 ≤ K0 := by rw [hK0]; positivity
  have hTpow : ∀ c' : ℝ, 0 < c' → Tendsto (fun m => T m ^ (-c')) Hy (𝓝 0) :=
    fun c' hc' => (tendsto_rpow_neg_atTop hc').comp hT
  have hηn : 0 < η * n' := mul_pos hη (by exact_mod_cast hn'pos)
  have ev1 : ∀ᶠ m in Hy, max 1 (2 * K0 + 1) ≤ T m := hT.eventually_ge_atTop _
  have ev2 : ∀ᶠ m in Hy, ‖π.lam m‖ < ε := by
    have := π.lam_tendsto.eventually (Metric.ball_mem_nhds (0 : Fin π.r → ℂ) hε)
    exact this.mono fun m hm => by simpa [Metric.mem_ball, dist_zero_right] using hm
  have ev3 : ∀ᶠ m in Hy, T m ^ (-η) < min ε (1 / (a + 1)) :=
    (tendsto_order.1 (hTpow η hη)).2 _ (lt_min hε (by positivity))
  have ev4 : ∀ᶠ m in Hy, T m ^ (-(η * n')) < ε := (tendsto_order.1 (hTpow _ hηn)).2 ε hε
  have ev5 : ∀ᶠ m in Hy, ∀ x ∈ S m, ‖x.1‖ ≤ T m ^ (-η) := hBη
  have ev6 : ∀ᶠ m in Hy, ∀ x ∈ S m, ‖π.nu m x.2‖ ≤ T m ^ (-(η * n')) := hAdm (η * n')
  have ev7 : ∀ᶠ m in Hy, ∀ x ∈ S m, ScaledCoordinatesIntegral T J m x := hInt
  have ev8 : ∀ᶠ m in Hy, ∀ x ∈ S m, ∀ j, P j (π.arg m x) = 0 := by
    have := Filter.eventually_all.2 fun j => (hTj j).2.2.2
    exact this.mono fun m hm x hx j => (hm j x hx).1
  filter_upwards [ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8] with m h1 h2 h3 h4 h5 h6 h7 h8
  have hT1 : 1 ≤ T m := le_trans (le_max_left _ _) h1
  have hTK : 2 * K0 + 1 ≤ T m := le_trans (le_max_right _ _) h1
  have hT0 : 0 < T m := by linarith
  obtain ⟨TD, hTD⟩ : ∃ TD : ℝ, TD = T m ^ (k * D) := ⟨_, rfl⟩
  have hTD1 : 1 ≤ TD := by rw [hTD]; exact one_le_pow₀ hT1
  have hτ : ∀ β ∈ ExponentBox₄ k D, T m ^ (∑ i, β i) ≤ TD := by
    intro β hβ
    rw [hTD]
    apply pow_le_pow_right₀ hT1
    calc ∑ i, β i ≤ ∑ _i : Fin k, D := Finset.sum_le_sum fun i _ => mem_exponentBox₃.1 hβ i
      _ = k * D := by simp
  have hw0 : dist ((π.lam m, 0, 0) : π.W N) 0 < ε := by
    rw [dist_zero_right]
    exact norm_triple_lt _ _ _ _ h2 (by simpa using hε) (by simpa using hε)
  have hcb : ∀ β ∈ ExponentBox₄ k D, ∀ γ α, ‖c β γ α (π.lam m)‖ ≤ Λd := fun β hβ γ α =>
    (((hεg hw0).2.2.2 β hβ γ).1 α).trans ((le_abs_self _).trans (hCle β hβ γ))
  obtain ⟨ch, hch⟩ : ∃ ch : (Fin k → ℕ) → Fin n → (Fin (N - s) → Fin n') → ℂ,
      ch = fun β γ α => if ∑ i, (α i : ℕ) < n' then c β γ α (π.lam m) else 0 := ⟨_, rfl⟩
  obtain ⟨τ, hτd⟩ : ∃ τ : (Fin k → ℕ) → ℝ, τ = fun β => T m ^ (∑ i, β i) := ⟨_, rfl⟩
  obtain ⟨cf, hcfd⟩ : ∃ cf : Fin n × (Fin (N - s) → Fin n') → (Fin k → ℕ) → ℂ,
      cf = fun q β => (((τ β / TD : ℝ)) : ℂ) * ch β q.1 q.2 := ⟨_, rfl⟩
  have hchb : ∀ β ∈ ExponentBox₄ k D, ∀ γ α, ‖ch β γ α‖ ≤ Λd := by
    intro β hβ γ α
    rw [hch]
    beta_reduce
    split_ifs
    · exact hcb β hβ γ α
    · simpa using hΛ0
  have hτ0' : ∀ β ∈ ExponentBox₄ k D, 0 ≤ τ β := fun β _ => by rw [hτd]; exact pow_nonneg hT0.le _
  have hτ' : ∀ β ∈ ExponentBox₄ k D, τ β ≤ TD := fun β hβ => by rw [hτd]; exact hτ β hβ
  have hcf : ∀ q, ∀ β ∈ ExponentBox₄ k D, ‖cf q β‖ ≤ Λd := by
    intro q β hβ
    rw [hcfd]
    beta_reduce
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h01 : |τ β / TD| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (hτ0' β hβ) (by linarith))]
      exact (div_le_one (by linarith)).2 (hτ' β hβ)
    exact (mul_le_mul h01 (hchb β hβ q.1 q.2) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h4TQ : 0 ≤ 4 * TD * Q * CMx :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Nat.cast_nonneg Q)) hCM0
  have h2BL : 0 ≤ 2 * (bB : ℝ) * Λd := mul_nonneg (by positivity) hΛ0
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = ⌈4 * TD * Q * CMx + 2 * bB * Λd + 6⌉₊ := ⟨_, rfl⟩
  have hXge : 4 * TD * Q * CMx + 2 * bB * Λd + 6 ≤ X := by rw [hX]; exact Nat.le_ceil _
  have hXlt : (X : ℝ) < 4 * TD * Q * CMx + 2 * bB * Λd + 6 + 1 := by
    rw [hX]; exact Nat.ceil_lt_add_one (by linarith)
  have hXr : (6 : ℝ) ≤ X := by linarith
  have hX1 : 1 ≤ X := by
    have : (1 : ℝ) ≤ X := by linarith
    exact_mod_cast this
  have hcardK : Fintype.card (Fin n × (Fin (N - s) → Fin n')) = Q := by
    rw [hQ]; simp [Fintype.card_prod]
  have hBc : (ExponentBox₄ k D).card = bB := by rw [hbB]; exact card_Bx_eq_succ_pow k D
  have hcard := ZilberPinkModularCurves.H.DeterminantStep₂.box_count_lt_vector_count X (ExponentBox₄ k D).card
    (2 * Fintype.card (Fin n × (Fin (N - s) → Fin n'))) Λd hΛ0 hX1
    (by rw [hBc]; linarith)
    (by
      rw [hBc, hcardK, hbB, hQ]
      calc 4 * (2 * (n * n' ^ (N - s))) = 8 * n * n' ^ (N - s) := by ring
        _ ≤ _ := hD)
    (by rw [hBc, hbB]; exact Nat.one_le_pow _ _ (Nat.succ_pos _))
  obtain ⟨ω, hωne, hωX, hωL⟩ := ZilberPinkModularCurves.H.DeterminantStep₂.pigeon (ExponentBox₄ k D) cf Λd hcf X hX1 hcard
  refine ⟨gPoly k D (T m) ω, gPoly_ne k D (T m) ω hT0.ne' hωne, gPoly_deg k D (T m) ω, ?_⟩
  intro x hx
  choose z hz using h7 x hx
  have hint := gPoly_int k D (T m) ω (fun i => x.1 (J i)) z hz
  have hwε : dist (π.arg m x) 0 < ε := by
    rw [dist_zero_right]
    exact norm_triple_lt _ _ _ _ h2 ((h6 x hx).trans_lt h4)
      ((h5 x hx).trans_lt (h3.trans_le (min_le_left _ _)))
  obtain ⟨hMb, hsp, hdp, hty⟩ := hεg hwε
  have hv : ‖vc s (A x.1)‖ ≤ a * T m ^ (-η) := by
    have h1' : ‖vc s (A x.1)‖ ≤ ‖A x.1‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm (A x.1) _
    exact h1'.trans ((hAt x.1).trans (mul_le_mul_of_nonneg_left (h5 x hx) ha0))
  have hv1 : ‖vc s (A x.1)‖ ≤ 1 := by
    have h3' : T m ^ (-η) < 1 / (a + 1) := h3.trans_le (min_le_right _ _)
    have hpos : 0 ≤ T m ^ (-η) := Real.rpow_nonneg hT0.le _
    rw [lt_div_iff₀ (by linarith)] at h3'
    have h9 : T m ^ (-η) * (a + 1) = a * T m ^ (-η) + T m ^ (-η) := by ring
    have : a * T m ^ (-η) ≤ 1 := by linarith
    exact hv.trans this
  have hval : MvPolynomial.eval (fun i => x.1 (J i)) (gPoly k D (T m) ω) =
      ∑ β ∈ ExponentBox₄ k D, (ω β : ℂ) * ((T m ^ (∑ i, β i) : ℝ) : ℂ) *
        ∑ γ, φ β γ (π.arg m x) * M γ (π.arg m x) := by
    rw [gPoly_eval]
    refine Finset.sum_congr rfl fun β hβ => ?_
    have hs := hsp β hβ
    have hz0 : ∑ j, H β j (π.arg m x) * P j (π.arg m x) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [h8 x hx j, mul_zero]
    rw [hz0, add_zero] at hs
    rw [← hs]
    simp only [Phi, Par.arg]
    push_cast
    ring
  obtain ⟨pv, hpvd⟩ : ∃ pv : (Fin (N - s) → Fin n') → ℂ,
      pv = fun α => ∏ i, vc s (A x.1) i ^ (α i : ℕ) := ⟨_, rfl⟩
  obtain ⟨Mv, hMvd⟩ : ∃ Mv : Fin n → ℂ, Mv = fun γ => M γ (π.arg m x) := ⟨_, rfl⟩
  obtain ⟨φv, hφvd⟩ : ∃ φv : (Fin k → ℕ) → Fin n → ℂ, φv = fun β γ => φ β γ (π.arg m x) :=
    ⟨_, rfl⟩
  have hpv : ∀ α, ‖pv α‖ ≤ 1 := by
    intro α
    rw [hpvd]
    beta_reduce
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ((norm_le_pi_norm _ i).trans hv1)
  have hMv : ∀ γ, ‖Mv γ‖ ≤ CMx := fun γ => by
    rw [hMvd]; exact (hMb γ).trans (hCMle γ)
  have he0 : 0 ≤ Λd * ((a * T m ^ (-η)) ^ n' + T m ^ (-(η * n'))) :=
    mul_nonneg hΛ0 (add_nonneg (pow_nonneg (mul_nonneg ha0 (Real.rpow_nonneg hT0.le _)) _)
      (Real.rpow_nonneg hT0.le _))
  have hφb : ∀ β ∈ ExponentBox₄ k D, ∀ γ, ‖φv β γ - ∑ α, ch β γ α * pv α‖ ≤
      Λd * ((a * T m ^ (-η)) ^ n' + T m ^ (-(η * n'))) := by
    intro β hβ γ
    have hT' := (hty β hβ γ).2
    beta_reduce at hT'
    rw [← hdp β hβ γ] at hT'
    have hsum : ∑ α, ch β γ α * pv α = ∑ α : Fin (N - s) → Fin n',
        (if ∑ i, (α i : ℕ) < n' then c β γ α (baseCoordinateMap s A (π.arg m x)).1 *
          ∏ i, (baseCoordinateMap s A (π.arg m x)).2.2 i ^ (α i : ℕ) else 0) := by
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [hch, hpvd]
      beta_reduce
      split_ifs <;> simp [baseCoordinateMap, Par.arg]
    rw [hsum, hφvd]
    beta_reduce
    refine hT'.trans ?_
    have hnu : ‖(baseCoordinateMap s A (π.arg m x)).2.1‖ ≤ T m ^ (-(η * n')) := h6 x hx
    have hvv : ‖(baseCoordinateMap s A (π.arg m x)).2.2‖ ^ n' ≤ (a * T m ^ (-η)) ^ n' :=
      pow_le_pow_left₀ (norm_nonneg _) hv n'
    have hpos : 0 ≤ ‖(baseCoordinateMap s A (π.arg m x)).2.2‖ ^ n' + ‖(baseCoordinateMap s A (π.arg m x)).2.1‖ := by
      positivity
    calc C β γ * (‖(baseCoordinateMap s A (π.arg m x)).2.2‖ ^ n' + ‖(baseCoordinateMap s A (π.arg m x)).2.1‖)
        ≤ Λd * (‖(baseCoordinateMap s A (π.arg m x)).2.2‖ ^ n' + ‖(baseCoordinateMap s A (π.arg m x)).2.1‖) :=
          mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hCle β hβ γ)) hpos
      _ ≤ Λd * ((a * T m ^ (-η)) ^ n' + T m ^ (-(η * n'))) :=
          mul_le_mul_of_nonneg_left (add_le_add hvv hnu) hΛ0
  have hωR : ∀ β ∈ ExponentBox₄ k D, |(ω β : ℝ)| ≤ (X : ℝ) := fun β _ => by exact_mod_cast hωX β
  have hL : ∀ γ α, ‖∑ β ∈ ExponentBox₄ k D, (ω β : ℂ) * (((τ β / TD : ℝ) : ℂ) * ch β γ α)‖ ≤ 2 / X := by
    intro γ α
    have h := hωL (γ, α)
    rw [hcfd] at h
    exact h
  have hcore := core2 (ExponentBox₄ k D) ω τ TD X CMx
    (Λd * ((a * T m ^ (-η)) ^ n' + T m ^ (-(η * n')))) (2 / X) Mv pv ch φv
    (by linarith) (Nat.cast_nonneg _) hCM0 he0 hτ0' hτ' hωR hMv hpv hφb hL
  have hval' : MvPolynomial.eval (fun i => x.1 (J i)) (gPoly k D (T m) ω) =
      ∑ β ∈ ExponentBox₄ k D, (ω β : ℂ) * (τ β : ℂ) * ∑ γ, φv β γ * Mv γ := by
    rw [hval, hτd, hφvd, hMvd]
  rw [← hval'] at hcore
  have hcK : Fintype.card (Fin (N - s) → Fin n') = n' ^ (N - s) := by simp
  rw [Fintype.card_fin, hcK, hBc] at hcore
  have hXpos : (0 : ℝ) < X := by linarith
  have hQr : (Q : ℝ) = n * n' ^ (N - s) := by rw [hQ]; push_cast; ring
  have part1 : TD * ((n : ℝ) * (n' : ℝ) ^ (N - s) * (CMx * (2 / X))) ≤ 1 / 2 := by
    rw [show TD * ((n : ℝ) * (n' : ℝ) ^ (N - s) * (CMx * (2 / X))) = 2 * (TD * Q * CMx) / X by
      rw [hQr]; field_simp]
    rw [div_le_iff₀ hXpos]
    linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = T m ^ (-(η * n')) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; exact Real.rpow_nonneg hT0.le _
  have hpowu : (a * T m ^ (-η)) ^ n' = a ^ n' * u := by
    rw [mul_pow, hu, ← Real.rpow_natCast (T m ^ (-η)), ← Real.rpow_mul hT0.le]
    congr 2
    ring
  have huT : u * T m ^ (2 * (k * D) + 3) ≤ 1 := by
    have hle : u ≤ T m ^ (-((2 * (k * D) + 3 : ℕ) : ℝ)) := by
      rw [hu]
      apply Real.rpow_le_rpow_of_exponent_le hT1
      push_cast
      linarith
    rw [Real.rpow_neg hT0.le, Real.rpow_natCast] at hle
    have hp : 0 < T m ^ (2 * (k * D) + 3) := pow_pos hT0 _
    calc u * T m ^ (2 * (k * D) + 3) ≤ (T m ^ (2 * (k * D) + 3))⁻¹ * T m ^ (2 * (k * D) + 3) :=
          mul_le_mul_of_nonneg_right hle hp.le
      _ = 1 := inv_mul_cancel₀ hp.ne'
  have hXc : (X : ℝ) ≤ c1 * TD := by
    have h7 : 2 * (bB : ℝ) * Λd + 7 ≤ (2 * bB * Λd + 7) * TD :=
      le_mul_of_one_le_right (by linarith) hTD1
    have h8 : c1 * TD = 4 * TD * Q * CMx + (2 * bB * Λd + 7) * TD := by rw [hc1]; ring
    linarith
  have part2 : (bB : ℝ) * (X * TD * (n * (Λd * ((a * T m ^ (-η)) ^ n' + T m ^ (-(η * n'))) * CMx)))
      < 1 / 2 := by
    rw [hpowu, ← hu]
    have hy0 : 0 ≤ TD ^ 2 * u := by positivity
    have hyT : TD ^ 2 * u * T m ≤ 1 := by
      have h3T : T m ≤ T m ^ 3 := le_self_pow₀ hT1 (by norm_num)
      calc TD ^ 2 * u * T m ≤ TD ^ 2 * u * T m ^ 3 := mul_le_mul_of_nonneg_left h3T hy0
        _ = u * T m ^ (2 * (k * D) + 3) := by rw [hTD]; ring
        _ ≤ 1 := huT
    have hbnd : (bB : ℝ) * (X * TD * (n * (Λd * (a ^ n' * u + u) * CMx))) ≤ K0 * (TD ^ 2 * u) := by
      rw [hK0]
      have hrest : 0 ≤ (bB : ℝ) * (TD * (n * (Λd * (a ^ n' * u + u) * CMx))) := by positivity
      calc (bB : ℝ) * (X * TD * (n * (Λd * (a ^ n' * u + u) * CMx)))
          = (X : ℝ) * ((bB : ℝ) * (TD * (n * (Λd * (a ^ n' * u + u) * CMx)))) := by ring
        _ ≤ (c1 * TD) * ((bB : ℝ) * (TD * (n * (Λd * (a ^ n' * u + u) * CMx)))) :=
          mul_le_mul_of_nonneg_right hXc hrest
        _ = _ := by ring
    refine hbnd.trans_lt ?_
    by_contra hcon
    push Not at hcon
    have hA1 := mul_le_mul_of_nonneg_right hcon (show (0 : ℝ) ≤ T m by linarith)
    have hA2 : K0 * (TD ^ 2 * u) * T m ≤ K0 := by
      rw [mul_assoc]; exact mul_le_of_le_one_right hK00 hyT
    linarith
  have hlt : ‖MvPolynomial.eval (fun i => x.1 (J i)) (gPoly k D (T m) ω)‖ < 1 := by
    push_cast at hcore
    refine hcore.trans_lt ?_
    linarith
  rw [hint] at hlt ⊢
  rw [int_eq_zero_of_norm_lt _ hlt, Int.cast_zero]

end

end ZilberPinkModular.F.L2Det
