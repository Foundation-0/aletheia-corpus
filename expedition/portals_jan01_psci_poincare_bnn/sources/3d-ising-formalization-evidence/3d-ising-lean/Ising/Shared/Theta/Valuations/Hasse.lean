import Ising.Shared.Theta.Valuations.Valuations

/-!
# Stage C3, part 3: Hasse derivatives at the place `y = ∞`

The Hasse derivatives `D^{[j]} x = [t^j] x(y + t)` of Laurent series (`artTowerC3_D`, the
coefficients of the library's Taylor shift `modTwoLaurentTaylor`, a ring homomorphism, so the
Leibniz rule holds). For an intermediate field `K` with norm valuation `V = V_K`, a slope `κ` and
an offset `η ≥ 0`, the **local Hasse bound** `artTowerC3_HB K κ η f` is

  `V(D^{[j]} f) ≥ V(f) - κ j + η` for all `j ≥ 1`.

With `κ = 2η - [K : F₂(y)]` and `V(y) = -[K : F₂(y)]` this is Lemma 6.1 of the article,
`V(y^j D^{[j]} f / f) ≥ -(2j - 1) η`, with `η = δ + 1 - e` (different exponent `δ`, ramification
index `e`). Here it is proved by induction along the Artin–Schreier tower instead of in the
completion:

* the bound is stable under products and inverses (`artTowerC3_HB_mul`, `artTowerC3_HB_inv`);
* over `F₂(y)` it holds with `κ = -1`, `η = 0` (`artTowerC3_HB_base`: `D^{[j]}` lowers the degree of
  a polynomial by `j`);
* through a step `K' = K ⊕ K W`, `W² + W = a`, `V_K(a) = -m` odd, it propagates with
  `κ' = 2κ + 2m`, `η' = 2η + m` (`artTowerC3_HB_step`), because the Hasse derivatives of `W`
  satisfy `D^{[j]} W = D^{[j]} a + (D^{[j/2]} W)²` and `α + βW` has no cancellation between the
  two coordinates; this is the transitivity `δ' = 2δ + m + 1` of the different.
-/

open PowerSeries

namespace Ising3D

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)

/-! ## Hasse derivatives of Laurent series -/

/-- The Hasse derivative `D^{[j]} x = [t^j] x(y + t)` of a Laurent series. -/
noncomputable def artTowerC3_D (j : ℕ) (x : Ω) : Ω := coeff j (modTwoLaurentTaylor x)

/-- `D^{[0]} x = x`. -/
theorem artTowerC3_D_zero (x : Ω) : artTowerC3_D 0 x = x := by
  rw [artTowerC3_D, coeff_zero_eq_constantCoeff_apply, modTwoLaurentTaylor_constantCoeff]

/-- `D^{[j]}` is additive. -/
theorem artTowerC3_D_add (j : ℕ) (x y : Ω) :
    artTowerC3_D j (x + y) = artTowerC3_D j x + artTowerC3_D j y := by
  rw [artTowerC3_D, artTowerC3_D, artTowerC3_D, map_add, map_add]

/-- `D^{[j]}` of a finite sum. -/
theorem artTowerC3_D_sum (j : ℕ) {ι : Type*} (s : Finset ι) (f : ι → Ω) :
    artTowerC3_D j (∑ i ∈ s, f i) = ∑ i ∈ s, artTowerC3_D j (f i) := by
  rw [artTowerC3_D, map_sum, map_sum]
  rfl

/-- **Leibniz rule** `D^{[j]}(xy) = Σ_{i ≤ j} D^{[i]} x D^{[j-i]} y`. -/
theorem artTowerC3_D_mul (j : ℕ) (x y : Ω) :
    artTowerC3_D j (x * y) =
      ∑ i ∈ Finset.range (j + 1), artTowerC3_D i x * artTowerC3_D (j - i) y := by
  rw [artTowerC3_D, map_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ coeff a (modTwoLaurentTaylor x) *
      coeff b (modTwoLaurentTaylor y))]
  rfl

/-- `D^{[j]} 1 = 0` for `j ≥ 1`. -/
theorem artTowerC3_D_one {j : ℕ} (hj : 1 ≤ j) : artTowerC3_D j 1 = 0 := by
  rw [artTowerC3_D, map_one, coeff_one]
  simp [show j ≠ 0 by omega]

/-- `D^{[j]}` of a power series is its Hasse derivative. -/
theorem artTowerC3_D_coe (j : ℕ) (f : (ZMod 2)⟦X⟧) :
    artTowerC3_D j (HahnSeries.ofPowerSeries ℤ (ZMod 2) f) =
      HahnSeries.ofPowerSeries ℤ (ZMod 2) (hasseObsDeriv j f) :=
  modTwoLaurentTaylor_coeff_coe f j

/-- The Hasse derivatives of the coordinate: `D^{[1]} y = 1`, `D^{[j]} y = 0` for `j ≥ 2`. -/
theorem artTowerC3_D_X (j : ℕ) (hj : 1 ≤ j) :
    artTowerC3_D j (HahnSeries.single (1 : ℤ) (1 : ZMod 2)) = if j = 1 then 1 else 0 := by
  rw [artTowerC3_D, ← HahnSeries.ofPowerSeries_X, modTwoLaurentTaylor_coe, hasseObsTaylor_X,
    map_add, PowerSeries.map_C, PowerSeries.map_X, map_add, coeff_C, coeff_X]
  simp [show j ≠ 0 by omega]

/-- In characteristic two, `[t^j] F² = ([t^{j/2}] F)²` for even `j` and `0` for odd `j`. -/
theorem artTowerC3_coeff_sq (F : PowerSeries Ω) (j : ℕ) :
    coeff j (F ^ 2) = if 2 ∣ j then coeff (j / 2) F ^ 2 else 0 := by
  have := modTwo_laurent_charP
  have h := artTower_coeff_pow_two_pow F 1 j
  simpa using h

/-! ## The local Hasse bound -/

/-- **Local Hasse bound** with slope `κ` and offset `η`: `V(D^{[j]} f) ≥ V(f) - κ j + η` for
`j ≥ 1`. -/
def artTowerC3_HB (K : IntermediateField 𝔽 Ω) (κ η : ℤ) (f : Ω) : Prop :=
  ∀ j : ℕ, 1 ≤ j → artTowerC3_Ge K (artTowerC3_D j f) (artTowerC3_V K f - κ * j + η)

/-- `K` is closed under Hasse derivatives. -/
def artTowerC3_HC (K : IntermediateField 𝔽 Ω) : Prop :=
  ∀ x ∈ K, ∀ j : ℕ, artTowerC3_D j x ∈ K

variable {K K' : IntermediateField 𝔽 Ω}

/-- The local Hasse bound is stable under products. -/
theorem artTowerC3_HB_mul [FiniteDimensional 𝔽 K] (hU : artTowerC3_Ultra K) (hC : artTowerC3_HC K)
    {κ η : ℤ} (hη : 0 ≤ η) {f g : Ω} (hf : f ∈ K) (hg : g ∈ K) (hf0 : f ≠ 0) (hg0 : g ≠ 0)
    (h1 : artTowerC3_HB K κ η f) (h2 : artTowerC3_HB K κ η g) : artTowerC3_HB K κ η (f * g) := by
  intro j hj
  rw [artTowerC3_D_mul, artTowerC3_V_mul hf hg hf0 hg0]
  refine artTowerC3_Ge_sum hU _ _ (fun i _ ↦ mul_mem (hC f hf i) (hC g hg _)) fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [artTowerC3_D_zero, Nat.sub_zero]
    refine artTowerC3_Ge_mono (artTowerC3_Ge_mul hf (hC g hg j) (artTowerC3_Ge_self f)
      (h2 j hj)) (by omega)
  rcases Nat.lt_or_ge i j with hij | hij
  · refine artTowerC3_Ge_mono (artTowerC3_Ge_mul (hC f hf i) (hC g hg _) (h1 i hi0)
      (h2 (j - i) (by omega))) ?_
    push_cast [hij.le]
    nlinarith
  · have hij' : i = j := by omega
    subst hij'
    rw [Nat.sub_self, artTowerC3_D_zero]
    refine artTowerC3_Ge_mono (artTowerC3_Ge_mul (hC f hf i) hg (h1 i hj)
      (artTowerC3_Ge_self g)) (by omega)

/-- In characteristic two `-x = x`. -/
theorem artTowerC3_neg (x : Ω) : -x = x := by
  linear_combination (-x) * artTowerC3_two

/-- The local Hasse bound is stable under inverses. -/
theorem artTowerC3_HB_inv [FiniteDimensional 𝔽 K] (hU : artTowerC3_Ultra K) (hC : artTowerC3_HC K)
    {κ η : ℤ} (hη : 0 ≤ η) {f : Ω} (hf : f ∈ K) (hf0 : f ≠ 0) (h1 : artTowerC3_HB K κ η f) :
    artTowerC3_HB K κ η f⁻¹ := by
  have hfi := inv_mem hf
  have hfi0 := inv_ne_zero hf0
  rw [artTowerC3_HB, artTowerC3_V_inv hf hf0]
  intro j hj
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  -- `f D^{[j]} f⁻¹ = Σ_{1 ≤ i ≤ j} D^{[i]} f D^{[j-i]} f⁻¹`
  have hsum : artTowerC3_D 0 f * artTowerC3_D j f⁻¹ = ∑ i ∈ Finset.range j,
      artTowerC3_D (i + 1) f * artTowerC3_D (j - (i + 1)) f⁻¹ := by
    have h := artTowerC3_D_mul j f f⁻¹
    rw [mul_inv_cancel₀ hf0, artTowerC3_D_one hj, Finset.sum_range_succ'] at h
    rw [← artTowerC3_neg (∑ i ∈ Finset.range j, _)]
    linear_combination -h
  rw [artTowerC3_D_zero] at hsum
  have hGe : artTowerC3_Ge K (f * artTowerC3_D j f⁻¹) (-κ * j + η) := by
    rw [hsum]
    refine artTowerC3_Ge_sum hU _ _ (fun i _ ↦ mul_mem (hC f hf _) (hC _ hfi _)) fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    rcases Nat.lt_or_ge (i + 1) j with hij | hij
    · refine artTowerC3_Ge_mono (artTowerC3_Ge_mul (hC f hf _) (hC _ hfi _) (h1 (i + 1) (by omega))
        (ih (j - (i + 1)) (by omega) (by omega))) ?_
      push_cast [hij.le]
      nlinarith
    · have hij' : i + 1 = j := by omega
      rw [hij', Nat.sub_self, artTowerC3_D_zero]
      refine artTowerC3_Ge_mono (artTowerC3_Ge_mul (hC f hf _) hfi (h1 j hj)
        (artTowerC3_Ge_self f⁻¹)) ?_
      rw [artTowerC3_V_inv hf hf0]
      linarith
  have e : artTowerC3_D j f⁻¹ = f⁻¹ * (f * artTowerC3_D j f⁻¹) := by
    rw [← mul_assoc, inv_mul_cancel₀ hf0, one_mul]
  rw [e]
  refine artTowerC3_Ge_mono (artTowerC3_Ge_mul hfi (mul_mem hf (hC _ hfi j))
    (artTowerC3_Ge_self f⁻¹) hGe) ?_
  rw [artTowerC3_V_inv hf hf0]
  linarith

/-! ## The Artin–Schreier step for the local Hasse bound -/

section Step

variable [FiniteDimensional 𝔽 K] [FiniteDimensional 𝔽 K'] (hKK' : K ≤ K') {W a : Ω}
  (hW : W ∈ K') (hWK : W ∉ K) (hrep : ∀ x ∈ K', ∃ α ∈ K, ∃ β ∈ K, x = α + β * W) (ha : a ∈ K)
  (hWa : W ^ 2 + W = a) (hU : artTowerC3_Ultra K) (hodd : Odd (artTowerC3_V K a))
  (hneg : artTowerC3_V K a < 0)
include hKK' hW hWK hrep ha hWa hU hodd hneg

omit [FiniteDimensional 𝔽 K'] in
/-- Lower bounds on `K` double in `K'`. -/
theorem artTowerC3_Ge_lift {x : Ω} (hx : x ∈ K) {e : ℤ} (h : artTowerC3_Ge K x e) :
    artTowerC3_Ge K' x (2 * e) := by
  rcases h with h | h
  · exact Or.inl h
  by_cases hx0 : x = 0
  · exact Or.inl hx0
  refine Or.inr ?_
  rw [artTowerC3_step_V_base hKK' hW hWK hrep ha hWa hU hodd hneg hx hx0]
  omega

omit [FiniteDimensional 𝔽 K'] in
/-- `V_{K'}(W) = V_K(a)`. -/
theorem artTowerC3_V_W : artTowerC3_V K' W = artTowerC3_V K a := by
  have h := artTowerC3_step_V_W hKK' hW hWK hrep ha hWa hU hodd hneg (one_mem K) one_ne_zero
  rw [one_mul, artTowerC3_V_one] at h
  rw [h]
  ring

omit hKK' hW hWK hrep ha hU hodd hneg [FiniteDimensional 𝔽 K] [FiniteDimensional 𝔽 K'] in
/-- The Hasse derivatives of the Artin–Schreier generator:
`D^{[j]} W = D^{[j]} a + (D^{[j/2]} W)²` (the square only for even `j`). -/
theorem artTowerC3_D_W (j : ℕ) :
    artTowerC3_D j W = artTowerC3_D j a + if 2 ∣ j then artTowerC3_D (j / 2) W ^ 2 else 0 := by
  have h := congrArg (fun x ↦ coeff j (modTwoLaurentTaylor x)) hWa
  simp only [map_add, map_pow] at h
  rw [artTowerC3_coeff_sq] at h
  rw [artTowerC3_D, artTowerC3_D, artTowerC3_D, ← h]
  split_ifs
  · linear_combination (-(coeff (j / 2) (modTwoLaurentTaylor W) ^ 2)) * artTowerC3_two
  · ring

omit [FiniteDimensional 𝔽 K] [FiniteDimensional 𝔽 K'] hWK hU hodd hneg in
/-- Hasse closure propagates through the step. -/
theorem artTowerC3_HC_step (hC : artTowerC3_HC K) : artTowerC3_HC K' := by
  have hDW : ∀ j, artTowerC3_D j W ∈ K' := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [artTowerC3_D_zero]; exact hW
    rw [artTowerC3_D_W hWa j]
    refine add_mem (hKK' (hC a ha j)) ?_
    split_ifs
    · exact pow_mem (ih _ (by omega)) 2
    · exact zero_mem _
  intro x hx j
  obtain ⟨α, hα, β, hβ, rfl⟩ := hrep x hx
  rw [artTowerC3_D_add, artTowerC3_D_mul]
  exact add_mem (hKK' (hC α hα j))
    (sum_mem fun i _ ↦ mul_mem (hKK' (hC β hβ i)) (hDW _))

/-- The local Hasse bound for the generator: `V_{K'}(D^{[j]} W) ≥ V_K(a) - κ' j + η'`. -/
theorem artTowerC3_HB_W (hC : artTowerC3_HC K) {κ η : ℤ} (hη : 0 ≤ η)
    (hHB : ∀ f ∈ K, f ≠ 0 → artTowerC3_HB K κ η f) :
    ∀ j : ℕ, 1 ≤ j → artTowerC3_Ge K' (artTowerC3_D j W)
      (artTowerC3_V K a - (2 * κ - 2 * artTowerC3_V K a) * j + (2 * η - artTowerC3_V K a)) := by
  have hU' := artTowerC3_step_ultra hKK' hW hWK hrep ha hWa hU hodd hneg
  have ha0 : a ≠ 0 := by rintro rfl; rw [artTowerC3_V_zero] at hneg; exact lt_irrefl _ hneg
  have hC' := artTowerC3_HC_step hKK' hW hrep ha hWa hC
  intro j hj
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  rw [artTowerC3_D_W hWa j]
  refine artTowerC3_Ge_add hU' (hKK' (hC a ha j)) ?_ ?_ ?_
  · split_ifs
    · exact pow_mem (hC' W hW _) 2
    · exact zero_mem _
  · refine artTowerC3_Ge_mono (artTowerC3_Ge_lift hKK' hW hWK hrep ha hWa hU hodd hneg
      (hC a ha j) (hHB a ha ha0 j hj)) ?_
    have : artTowerC3_V K a * (1 - (j : ℤ)) ≥ 0 :=
      mul_nonneg_of_nonpos_of_nonpos hneg.le (by omega)
    nlinarith
  · split_ifs with h2
    · obtain ⟨k, rfl⟩ := h2
      have hk : 1 ≤ k := by omega
      rw [show 2 * k / 2 = k by omega, pow_two]
      refine artTowerC3_Ge_mono (artTowerC3_Ge_mul (hC' W hW k) (hC' W hW k)
        (ih k (by omega) hk) (ih k (by omega) hk)) ?_
      push_cast
      nlinarith
    · exact artTowerC3_Ge_zero _

/-- **The local Hasse bound propagates through the step**, with `κ' = 2κ + 2m`, `η' = 2η + m`,
`m = -V_K(a)`. -/
theorem artTowerC3_HB_step (hC : artTowerC3_HC K) {κ η : ℤ} (hη : 0 ≤ η)
    (hHB : ∀ f ∈ K, f ≠ 0 → artTowerC3_HB K κ η f) :
    ∀ f ∈ K', f ≠ 0 → artTowerC3_HB K' (2 * κ - 2 * artTowerC3_V K a)
      (2 * η - artTowerC3_V K a) f := by
  have hU' := artTowerC3_step_ultra hKK' hW hWK hrep ha hWa hU hodd hneg
  have hC' := artTowerC3_HC_step hKK' hW hrep ha hWa hC
  have hWV := artTowerC3_V_W hKK' hW hWK hrep ha hWa hU hodd hneg
  have hHW := artTowerC3_HB_W hKK' hW hWK hrep ha hWa hU hodd hneg hC hη hHB
  have lift := fun {x : Ω} (hx : x ∈ K) {e : ℤ} (h : artTowerC3_Ge K x e) ↦
    artTowerC3_Ge_lift hKK' hW hWK hrep ha hWa hU hodd hneg hx h
  set Va := artTowerC3_V K a with hVa
  intro f hf hf0 j hj
  obtain ⟨α, hα, β, hβ, rfl⟩ := hrep f hf
  have hle := artTowerC3_step_le hKK' hW hWK hrep ha hWa hU hodd hneg hα hβ hf0
  set Vf := artTowerC3_V K' (α + β * W)
  rw [artTowerC3_D_add, artTowerC3_D_mul]
  refine artTowerC3_Ge_add hU' (hC' _ (hKK' hα) j)
    (sum_mem fun i _ ↦ mul_mem (hC' _ (hKK' hβ) i) (hC' W hW _)) ?_ ?_
  · by_cases hα0 : α = 0
    · subst hα0
      rw [show artTowerC3_D j 0 = 0 by rw [artTowerC3_D, map_zero, map_zero]]
      exact artTowerC3_Ge_zero _
    refine artTowerC3_Ge_mono (lift (hC α hα j) (hHB α hα hα0 j hj)) ?_
    have h1 := hle.1 hα0
    nlinarith
  · refine artTowerC3_Ge_sum hU' _ _ (fun i _ ↦ mul_mem (hC' _ (hKK' hβ) i) (hC' W hW _))
      fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    by_cases hβ0 : β = 0
    · subst hβ0
      rw [show artTowerC3_D i 0 = 0 by rw [artTowerC3_D, map_zero, map_zero], zero_mul]
      exact artTowerC3_Ge_zero _
    have h2 := hle.2 hβ0
    have hβV := lift hβ (artTowerC3_Ge_self β)
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [artTowerC3_D_zero, Nat.sub_zero]
      refine artTowerC3_Ge_mono (artTowerC3_Ge_mul (hKK' hβ) (hC' W hW j) hβV (hHW j hj)) ?_
      nlinarith
    rcases Nat.lt_or_ge i j with hij | hij
    · refine artTowerC3_Ge_mono (artTowerC3_Ge_mul (hC' _ (hKK' hβ) i) (hC' W hW _)
        (lift (hC β hβ i) (hHB β hβ hβ0 i hi0)) (hHW (j - i) (by omega))) ?_
      push_cast [hij.le]
      have : (0 : ℤ) ≤ -Va * i := by
        have : (0 : ℤ) ≤ i := by positivity
        nlinarith
      nlinarith
    · have hij' : i = j := by omega
      subst hij'
      rw [Nat.sub_self, artTowerC3_D_zero]
      refine artTowerC3_Ge_mono (artTowerC3_Ge_mul (hC' _ (hKK' hβ) i) hW
        (lift (hC β hβ i) (hHB β hβ hβ0 i hj))
        (show artTowerC3_Ge K' W Va from hWV ▸ artTowerC3_Ge_self W)) ?_
      have : (0 : ℤ) ≤ -Va * (2 * i - 1) := by
        have : (1 : ℤ) ≤ i := by exact_mod_cast hj
        nlinarith
      nlinarith

end Step

/-! ## The base field `F₂(y)` -/

section Base

variable (hK : Module.finrank 𝔽 K = 1)
include hK

/-- Elements of a field of degree one are rational functions. -/
theorem artTowerC3_base_mem {x : Ω} (hx : x ∈ K) : ∃ r : 𝔽, algebraMap 𝔽 Ω r = x := by
  rw [IntermediateField.finrank_eq_one_iff.mp hK] at hx
  exact IntermediateField.mem_bot.mp hx

/-- On a field of degree one, `V(r) = -deg r`. -/
theorem artTowerC3_base_V (r : 𝔽) : artTowerC3_V K (algebraMap 𝔽 Ω r) = -r.intDegree := by
  rw [artTowerC3_V_algebraMap, hK]
  ring

/-- `V_∞ = -deg` is ultrametric on `F₂(y)`. -/
theorem artTowerC3_base_ultra : artTowerC3_Ultra K := by
  intro x hx y hy _ _ hxy
  obtain ⟨r, rfl⟩ := artTowerC3_base_mem hK hx
  obtain ⟨s, rfl⟩ := artTowerC3_base_mem hK hy
  rw [← map_add] at hxy ⊢
  rw [artTowerC3_base_V hK, artTowerC3_base_V hK, artTowerC3_base_V hK]
  have hrs : r + s ≠ 0 := fun h ↦ hxy (by rw [h, map_zero])
  have := RatFunc.intDegree_add_le hrs
  omega

/-- `V_∞` takes every integer value on `F₂(y)`. -/
theorem artTowerC3_base_values : ∀ k : ℤ, ∃ c ∈ K, c ≠ 0 ∧ artTowerC3_V K c = k := by
  have hX : (RatFunc.X : 𝔽) ≠ 0 := RatFunc.X_ne_zero
  have hdeg : ∀ m : ℕ, ((RatFunc.X : 𝔽) ^ m).intDegree = m := by
    intro m
    rw [artTowerC3_intDegree_pow, RatFunc.intDegree_X, mul_one]
  intro k
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · refine ⟨algebraMap 𝔽 Ω ((RatFunc.X ^ m)⁻¹), IntermediateField.algebraMap_mem K _, ?_, ?_⟩
    · rw [map_ne_zero]; exact inv_ne_zero (pow_ne_zero m hX)
    · rw [artTowerC3_base_V hK, RatFunc.intDegree_inv, hdeg, neg_neg]
  · refine ⟨algebraMap 𝔽 Ω (RatFunc.X ^ m), IntermediateField.algebraMap_mem K _, ?_, ?_⟩
    · rw [map_ne_zero]; exact pow_ne_zero m hX
    · rw [artTowerC3_base_V hK, hdeg]

omit hK in
/-- `1 + 1 = 0` in `F₂(y)`. -/
theorem artTowerC3_ratFunc_two : (1 + 1 : 𝔽) = 0 := by
  apply (algebraMap 𝔽 Ω).injective
  rw [map_add, map_one, map_zero]
  linear_combination artTowerC3_two

omit hK in
/-- The residue field of `F₂(y)` at infinity is `F₂`: a rational function of degree zero is `1`
plus a function of negative degree. -/
theorem artTowerC3_ratFunc_residue {r : 𝔽} (hr : r ≠ 0) (h0 : r.intDegree = 0) :
    r + 1 = 0 ∨ (r + 1).intDegree < 0 := by
  by_cases h1 : r + 1 = 0
  · exact Or.inl h1
  refine Or.inr ?_
  have hN : r.num.natDegree = r.denom.natDegree := by
    have := h0
    rw [RatFunc.intDegree] at this
    omega
  have hz : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
  have hnum0 : r.num ≠ 0 := RatFunc.num_ne_zero hr
  have hnum1 : r.num.leadingCoeff = 1 := hz _ (Polynomial.leadingCoeff_ne_zero.mpr hnum0)
  have hden1 : r.denom.leadingCoeff = 1 := RatFunc.monic_denom r
  have hadd := RatFunc.intDegree_add h1
  simp only [RatFunc.num_one, RatFunc.denom_one, mul_one] at hadd
  rw [hadd]
  have hsub : r.num - r.denom = r.num + r.denom := by
    rw [sub_eq_add_neg, CharTwo.neg_eq]
  by_cases hs : r.num + r.denom = 0
  · exfalso
    apply h1
    have heq : r.num = r.denom := by
      have := congrArg (· + r.denom) hs
      simp only [zero_add] at this
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero] at this
      exact this
    have hr1 : r = 1 := by
      rw [← RatFunc.num_div_denom r, heq, div_self]
      rw [map_ne_zero_iff _ (IsFractionRing.injective (Polynomial (ZMod 2)) 𝔽)]
      exact r.denom_ne_zero
    rw [hr1]
    exact artTowerC3_ratFunc_two
  rcases Nat.eq_zero_or_pos r.denom.natDegree with hd | hd
  · exfalso
    have hd' : r.num.natDegree = 0 := hN.trans hd
    have hc : r.num.coeff 0 = 1 := by rw [← hd', Polynomial.coeff_natDegree]; exact hnum1
    have e1 : r.num = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd', hc, map_one]
    have e2 : r.denom = 1 := Polynomial.eq_one_of_monic_natDegree_zero (RatFunc.monic_denom r) hd
    apply hs
    rw [e1, e2, one_add_one_eq_two]
    exact CharTwo.two_eq_zero
  · have hlt : (r.num - r.denom).degree < r.num.degree :=
      Polynomial.degree_sub_lt_left (by
        rw [Polynomial.degree_eq_natDegree hnum0, Polynomial.degree_eq_natDegree r.denom_ne_zero,
          hN]) hnum0 (by rw [hnum1, hden1])
    rw [hsub] at hlt
    have := Polynomial.natDegree_lt_natDegree hs hlt
    omega

/-- The residue field of `V_∞` on `F₂(y)` is `F₂`. -/
theorem artTowerC3_base_residue :
    ∀ u ∈ K, u ≠ 0 → artTowerC3_V K u = 0 → u + 1 = 0 ∨ 0 < artTowerC3_V K (u + 1) := by
  intro u hu hu0 hV
  obtain ⟨r, rfl⟩ := artTowerC3_base_mem hK hu
  have hr : r ≠ 0 := fun h ↦ hu0 (by rw [h, map_zero])
  rw [artTowerC3_base_V hK] at hV
  rcases artTowerC3_ratFunc_residue hr (by omega) with h | h
  · exact Or.inl (by rw [← map_one (algebraMap 𝔽 Ω), ← map_add, h, map_zero])
  · refine Or.inr ?_
    rw [← map_one (algebraMap 𝔽 Ω), ← map_add, artTowerC3_base_V hK]
    omega

/-- `F₂(y)` is closed under Hasse derivatives. -/
theorem artTowerC3_base_HC : artTowerC3_HC K := by
  intro x hx j
  obtain ⟨r, rfl⟩ := artTowerC3_base_mem hK hx
  exact (modTwo_mem_hasseSubfield K _).mp (modTwo_algebraMap_mem_hasseSubfield K r) j

/-- The local Hasse bound on `F₂(y)` with `κ = -1`, `η = 0`: `V_∞(D^{[j]} f) ≥ V_∞(f) + j`. -/
theorem artTowerC3_HB_base [FiniteDimensional 𝔽 K] :
    ∀ f ∈ K, f ≠ 0 → artTowerC3_HB K (-1) 0 f := by
  have hU := artTowerC3_base_ultra hK
  have hC := artTowerC3_base_HC hK
  set y : Ω := HahnSeries.single (1 : ℤ) (1 : ZMod 2) with hy
  have hyX : algebraMap 𝔽 Ω RatFunc.X = y := modTwo_algebraMap_X
  have hyK : y ∈ K := hyX ▸ IntermediateField.algebraMap_mem K _
  have hy0 : y ≠ 0 := by rw [← hyX, map_ne_zero]; exact RatFunc.X_ne_zero
  have hyV : artTowerC3_V K y = -1 := by rw [← hyX, artTowerC3_base_V hK, RatFunc.intDegree_X]
  -- the coordinate
  have hHy : artTowerC3_HB K (-1) 0 y := by
    intro j hj
    rw [artTowerC3_D_X j hj]
    split_ifs with h1
    · refine Or.inr ?_
      rw [artTowerC3_V_one, hyV, h1]
      norm_num
    · exact artTowerC3_Ge_zero _
  -- its powers
  have hHyk : ∀ k : ℕ, artTowerC3_HB K (-1) 0 (y ^ k) := by
    intro k
    induction k with
    | zero =>
      intro j hj
      rw [pow_zero, artTowerC3_D_one hj]
      exact artTowerC3_Ge_zero _
    | succ k ih =>
      rw [pow_succ]
      exact artTowerC3_HB_mul hU hC le_rfl (pow_mem hyK k) hyK (pow_ne_zero k hy0) hy0 ih hHy
  -- polynomials
  set ψ : Polynomial (ZMod 2) →+* Ω :=
    (algebraMap 𝔽 Ω).comp (algebraMap (Polynomial (ZMod 2)) 𝔽) with hψ
  have hψX : ψ Polynomial.X = y := by rw [hψ, RingHom.comp_apply, RatFunc.algebraMap_X, hyX]
  have hψK : ∀ p, ψ p ∈ K := fun p ↦ IntermediateField.algebraMap_mem K _
  have hψV : ∀ p, artTowerC3_V K (ψ p) = -(p.natDegree : ℤ) := by
    intro p
    rw [hψ, RingHom.comp_apply, artTowerC3_base_V hK, RatFunc.intDegree_polynomial]
  have hz : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have hHp : ∀ p : Polynomial (ZMod 2), p ≠ 0 → artTowerC3_HB K (-1) 0 (ψ p) := by
    intro p _ j hj
    have hp : ψ p = ∑ k ∈ Finset.range (p.natDegree + 1),
        ψ (Polynomial.C (p.coeff k)) * y ^ k := by
      conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
      rw [map_sum]
      simp only [map_mul, map_pow, hψX]
    rw [hψV, hp, artTowerC3_D_sum]
    refine artTowerC3_Ge_sum hU _ _
      (fun k _ ↦ hC _ (mul_mem (hψK _) (pow_mem hyK k)) j) fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    rcases hz (p.coeff k) with h | h
    · rw [h, map_zero, map_zero, zero_mul, show artTowerC3_D j 0 = 0 by
        rw [artTowerC3_D, map_zero, map_zero]]
      exact artTowerC3_Ge_zero _
    · rw [h, map_one, map_one, one_mul]
      refine artTowerC3_Ge_mono (hHyk k j hj) ?_
      rw [artTowerC3_V_pow hyK hy0, hyV]
      omega
  -- rational functions
  intro f hf hf0
  obtain ⟨r, rfl⟩ := artTowerC3_base_mem hK hf
  have hr : r ≠ 0 := fun h ↦ hf0 (by rw [h, map_zero])
  have e : algebraMap 𝔽 Ω r = ψ r.num * (ψ r.denom)⁻¹ := by
    rw [hψ, RingHom.comp_apply, RingHom.comp_apply, ← map_inv₀, ← map_mul, ← div_eq_mul_inv,
      RatFunc.num_div_denom]
  have hden0 : ψ r.denom ≠ 0 := by
    rw [hψ, RingHom.comp_apply, map_ne_zero,
      map_ne_zero_iff _ (IsFractionRing.injective (Polynomial (ZMod 2)) 𝔽)]
    exact r.denom_ne_zero
  have hnum0 : ψ r.num ≠ 0 := by
    rw [hψ, RingHom.comp_apply, map_ne_zero,
      map_ne_zero_iff _ (IsFractionRing.injective (Polynomial (ZMod 2)) 𝔽)]
    exact RatFunc.num_ne_zero hr
  rw [e]
  exact artTowerC3_HB_mul hU hC le_rfl (hψK _) (inv_mem (hψK _)) hnum0 (inv_ne_zero hden0)
    (hHp _ (RatFunc.num_ne_zero hr))
    (artTowerC3_HB_inv hU hC le_rfl (hψK _) hden0 (hHp _ r.denom_ne_zero))

end Base

end Ising3D
