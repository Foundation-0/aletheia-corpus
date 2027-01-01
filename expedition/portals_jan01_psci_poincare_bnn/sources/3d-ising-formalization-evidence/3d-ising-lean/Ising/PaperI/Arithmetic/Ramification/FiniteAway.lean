import Ising.PaperI.Arithmetic.Ramification.FiniteUnram

/-!
# Unramified places away from the branch points (helper for `CombRDFinite.lean`)

A tower `𝔽₂(x) = K_0 ⊂ K_1 ⊂ ⋯` inside `Ω = 𝔽₂((x))` of quadratic Artin–Schreier steps
`K_{n+1} = K_n ⊕ K_n w_n`, `w_n² + w_n = A_n`, with `A_n` integral away from the zeros of a
polynomial `π`, and with the integral-basis property `O_{n+1} = O_n ⊕ O_n w_n` for the ring
`R = {f : π^k f integral over 𝔽₂[x]}` (the integral closure of `𝔽₂[x, 1/π]`), is unramified at
every finite place not above a zero of `π` (Appendix D.2, l.3099-3103, and l.1926).

Elementary proof (no differents): for a prime polynomial `t ∤ π`, induction on `n` shows that
`tc ∈ R` and `tc² ∈ R` force `c ∈ R` (`c = a + b w`: the integral basis gives `tb, tb² ∈ R` and
`t a, t a² ∈ R`; at level `0`, `t ∣ p²` gives `t ∣ p`), so `tB` is radical in the integral
closure `B` of `𝔽₂[x]` and `combRD_finite_unram_of_radical` applies.

* `combRD_finite_tower_unram`: the general statement;
* `combRD_finite_Kx_away`, `combRD_finite_Ly_away`: the towers `K_d` (`π = x`) and `L_d`
  (`π = y(1+y)`); for `L_d` the integral basis comes from the involution `w ↦ w + 1`
  (`combRD_finite_Ly_basis`).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)
local notation "𝔸" => Polynomial (ZMod 2)

open IsDedekindDomain

/-- A rational function is integral over `𝔽₂[x]` (inside `Ω`) iff it is a polynomial. -/
theorem combRD_finite_isIntegral_rat {r : 𝔽} :
    IsIntegral 𝔸 (algebraMap 𝔽 Ω r) ↔ ∃ p : 𝔸, algebraMap 𝔸 𝔽 p = r := by
  rw [show algebraMap 𝔽 Ω r = IsScalarTower.toAlgHom 𝔸 𝔽 Ω r from rfl,
    isIntegral_algHom_iff _ (algebraMap 𝔽 Ω).injective]
  exact IsIntegrallyClosed.isIntegral_iff

/-- **Level zero.** For `R = {f : π^k f integral}` and a prime polynomial `t`: if `t r` and
`t r²` lie in `R` for a rational function `r`, then so does `r` (`t ∣ p²` gives `t ∣ p`). -/
theorem combRD_finite_base {R : Subring Ω} {π : 𝔸}
    (hR : ∀ f : Ω, f ∈ R ↔ ∃ k : ℕ, IsIntegral 𝔸 (algebraMap 𝔸 Ω π ^ k * f)) {t : 𝔸}
    (ht : Prime t) (r : 𝔽) (h1 : algebraMap 𝔸 Ω t * algebraMap 𝔽 Ω r ∈ R)
    (h2 : algebraMap 𝔸 Ω t * algebraMap 𝔽 Ω r ^ 2 ∈ R) : algebraMap 𝔽 Ω r ∈ R := by
  obtain ⟨k, hk⟩ := (hR _).mp h1
  obtain ⟨l, hl⟩ := (hR _).mp h2
  have hA : ∀ p : 𝔸, algebraMap 𝔸 Ω p = algebraMap 𝔽 Ω (algebraMap 𝔸 𝔽 p) :=
    IsScalarTower.algebraMap_apply 𝔸 𝔽 Ω
  have e1 : algebraMap 𝔸 Ω π ^ k * (algebraMap 𝔸 Ω t * algebraMap 𝔽 Ω r) =
      algebraMap 𝔽 Ω (algebraMap 𝔸 𝔽 π ^ k * (algebraMap 𝔸 𝔽 t * r)) := by
    simp only [hA, map_mul, map_pow]
  have e2 : algebraMap 𝔸 Ω π ^ l * (algebraMap 𝔸 Ω t * algebraMap 𝔽 Ω r ^ 2) =
      algebraMap 𝔽 Ω (algebraMap 𝔸 𝔽 π ^ l * (algebraMap 𝔸 𝔽 t * r ^ 2)) := by
    simp only [hA, map_mul, map_pow]
  rw [e1] at hk
  rw [e2] at hl
  obtain ⟨p₁, hp₁⟩ := combRD_finite_isIntegral_rat.mp hk
  obtain ⟨p₂, hp₂⟩ := combRD_finite_isIntegral_rat.mp hl
  have key : (π ^ l * p₁) ^ 2 = t * (π ^ (k + l) * (π ^ k * p₂)) := by
    apply IsFractionRing.injective 𝔸 𝔽
    simp only [map_mul, map_pow]
    rw [hp₁, hp₂]
    ring
  obtain ⟨Q, hQ⟩ := ht.dvd_of_dvd_pow (n := 2) ⟨_, key⟩
  have htF : algebraMap 𝔸 𝔽 t ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective 𝔸 𝔽)).mpr ht.ne_zero
  have hQr : algebraMap 𝔸 𝔽 (π ^ (k + l)) * r = algebraMap 𝔸 𝔽 Q := by
    apply mul_left_cancel₀ htF
    rw [← map_mul, ← hQ, map_mul, map_pow, hp₁, map_pow]
    ring
  refine (hR _).mpr ⟨k + l, ?_⟩
  have e3 : algebraMap 𝔸 Ω π ^ (k + l) * algebraMap 𝔽 Ω r =
      algebraMap 𝔽 Ω (algebraMap 𝔸 𝔽 (π ^ (k + l)) * r) := by
    simp only [hA, map_mul, map_pow]
  rw [e3, hQr]
  exact combRD_finite_isIntegral_rat.mpr ⟨Q, rfl⟩

/-- **One Artin–Schreier step.** If `K' = K ⊕ K w`, `w² + w = A ∈ K ∩ R`, `w ∈ R`, the integral
basis property holds, and `τ c, τ c² ∈ R ⇒ c ∈ R` on `K` (`τ ∈ K`), then the same holds on `K'`. -/
theorem combRD_finite_step {K K' : IntermediateField 𝔽 Ω} {R : Subring Ω} {w A τ : Ω}
    (hA : A ∈ K) (hAR : A ∈ R) (hwR : w ∈ R) (hw : w ^ 2 + w = A)
    (hrepr : ∀ c ∈ K', ∃ a ∈ K, ∃ b ∈ K, c = a + b * w)
    (hbasis : ∀ a ∈ K, ∀ b ∈ K, a + b * w ∈ R → a ∈ R ∧ b ∈ R) (hτ : τ ∈ K)
    (hK : ∀ c ∈ K, τ * c ∈ R → τ * c ^ 2 ∈ R → c ∈ R) :
    ∀ c ∈ K', τ * c ∈ R → τ * c ^ 2 ∈ R → c ∈ R := by
  intro c hc h1 h2
  obtain ⟨a, ha, b, hb, rfl⟩ := hrepr c hc
  have h2Ω : (2 : Ω) = 0 := artTowerC4I_two
  have e1 : τ * (a + b * w) = τ * a + τ * b * w := by ring
  have e2 : τ * (a + b * w) ^ 2 = τ * (a ^ 2 + b ^ 2 * A) + -(τ * b ^ 2) * w := by
    linear_combination (τ * b ^ 2) * hw + (τ * a * b * w) * h2Ω
  obtain ⟨hta, htb⟩ := hbasis (τ * a) (mul_mem hτ ha) (τ * b) (mul_mem hτ hb) (e1 ▸ h1)
  obtain ⟨hq1, hq2⟩ := hbasis _ (mul_mem hτ (add_mem (pow_mem ha 2) (mul_mem (pow_mem hb 2) hA)))
    _ (neg_mem (mul_mem hτ (pow_mem hb 2))) (e2 ▸ h2)
  have htb2 : τ * b ^ 2 ∈ R := by
    have := neg_mem hq2
    rwa [neg_neg] at this
  have hbR : b ∈ R := hK b hb htb htb2
  have hta2 : τ * a ^ 2 ∈ R := by
    have e3 : τ * a ^ 2 = τ * (a ^ 2 + b ^ 2 * A) - τ * b ^ 2 * A := by ring
    rw [e3]
    exact sub_mem hq1 (mul_mem htb2 hAR)
  exact add_mem (hK a ha hta hta2) (mul_mem hbR hwR)

section Tower

variable (K : ℕ → IntermediateField 𝔽 Ω) (R : Subring Ω) (π : 𝔸) (w A : ℕ → Ω)

/-- **The radical property along the tower**: for a prime polynomial `t`, `t c, t c² ∈ R`
implies `c ∈ R` for every `c ∈ K_n`. -/
theorem combRD_finite_tower_rad (h0 : K 0 = ⊥)
    (hR : ∀ f : Ω, f ∈ R ↔ ∃ k : ℕ, IsIntegral 𝔸 (algebraMap 𝔸 Ω π ^ k * f))
    (hA : ∀ n, A n ∈ K n) (hAR : ∀ n, A n ∈ R) (hwR : ∀ n, w n ∈ R)
    (hw : ∀ n, w n ^ 2 + w n = A n)
    (hrepr : ∀ n, ∀ c ∈ K (n + 1), ∃ a ∈ K n, ∃ b ∈ K n, c = a + b * w n)
    (hbasis : ∀ n, ∀ a ∈ K n, ∀ b ∈ K n, a + b * w n ∈ R → a ∈ R ∧ b ∈ R) {t : 𝔸}
    (ht : Prime t) (n : ℕ) :
    ∀ c ∈ K n, algebraMap 𝔸 Ω t * c ∈ R → algebraMap 𝔸 Ω t * c ^ 2 ∈ R → c ∈ R := by
  induction n with
  | zero =>
    intro c hc h1 h2
    rw [h0] at hc
    obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.mp hc
    exact combRD_finite_base hR ht r h1 h2
  | succ n ih =>
    have hτ : algebraMap 𝔸 Ω t ∈ K n := by
      rw [IsScalarTower.algebraMap_apply 𝔸 𝔽 Ω]
      exact IntermediateField.algebraMap_mem _ _
    exact combRD_finite_step (hA n) (hAR n) (hwR n) (hw n) (hrepr n) (hbasis n) hτ ih

/-- **Unramified away from the zeros of `π`**, for a tower as in the module docstring. -/
theorem combRD_finite_tower_unram [∀ n, FiniteDimensional 𝔽 ↥(K n)]
    [∀ n, Algebra.IsSeparable 𝔽 ↥(K n)] (h0 : K 0 = ⊥)
    (hR : ∀ f : Ω, f ∈ R ↔ ∃ k : ℕ, IsIntegral 𝔸 (algebraMap 𝔸 Ω π ^ k * f))
    (hA : ∀ n, A n ∈ K n) (hAR : ∀ n, A n ∈ R) (hwR : ∀ n, w n ∈ R)
    (hw : ∀ n, w n ^ 2 + w n = A n)
    (hrepr : ∀ n, ∀ c ∈ K (n + 1), ∃ a ∈ K n, ∃ b ∈ K n, c = a + b * w n)
    (hbasis : ∀ n, ∀ a ∈ K n, ∀ b ∈ K n, a + b * w n ∈ R → a ∈ R ∧ b ∈ R) (n : ℕ)
    (P : HeightOneSpectrum ↥(combRD_Bfin ↥(K n)))
    (hP : algebraMap 𝔸 ↥(combRD_Bfin ↥(K n)) π ∉ P.asIdeal) :
    Algebra.IsUnramifiedAt 𝔸 P.asIdeal := by
  have hp0 : P.asIdeal.under 𝔸 ≠ ⊥ := Ideal.under_ne_bot 𝔸 P.ne_bot
  have hpprime : (P.asIdeal.under 𝔸).IsPrime := Ideal.IsPrime.under 𝔸 P.asIdeal
  set t : 𝔸 := Submodule.IsPrincipal.generator (P.asIdeal.under 𝔸) with htdef
  have hspan : Ideal.span {t} = P.asIdeal.under 𝔸 := Ideal.span_singleton_generator _
  have ht0 : t ≠ 0 := by
    intro h
    apply hp0
    rw [← hspan, h, Ideal.span_singleton_eq_bot.mpr rfl]
  have htprime : Prime t := (Ideal.span_singleton_prime ht0).mp (hspan ▸ hpprime)
  have htP : algebraMap 𝔸 ↥(combRD_Bfin ↥(K n)) t ∈ P.asIdeal := by
    have : t ∈ P.asIdeal.under 𝔸 := hspan ▸ Ideal.mem_span_singleton_self t
    exact this
  have hcop : IsCoprime t π := by
    rw [Irreducible.coprime_iff_not_dvd htprime.irreducible]
    intro hdvd
    apply hP
    have : π ∈ P.asIdeal.under 𝔸 := hspan ▸ Ideal.mem_span_singleton.mpr hdvd
    exact this
  refine combRD_finite_unram_of_radical P htprime htP fun b hb ↦
    combRD_finite_radical htprime.ne_zero (fun c hc1 hc2 ↦ ?_) b hb
  let ι : ↥(K n) →ₐ[𝔸] Ω := (IsScalarTower.toAlgHom 𝔽 ↥(K n) Ω).restrictScalars 𝔸
  have hι : ∀ y, ι y = (y : Ω) := fun _ ↦ rfl
  have hinj : Function.Injective ι := fun _ _ h ↦ Subtype.ext h
  have hc1' : IsIntegral 𝔸 (algebraMap 𝔸 Ω t * (c : Ω)) := by
    have := hc1.map ι
    rwa [map_mul, AlgHom.commutes, hι] at this
  have hc2' : IsIntegral 𝔸 (algebraMap 𝔸 Ω t * (c : Ω) ^ 2) := by
    have := hc2.map ι
    rwa [map_mul, AlgHom.commutes, map_pow, hι] at this
  have hR0 : ∀ f : Ω, IsIntegral 𝔸 f → f ∈ R := fun f hf ↦
    (hR f).mpr ⟨0, by rwa [pow_zero, one_mul]⟩
  have hcR := combRD_finite_tower_rad K R π w A h0 hR hA hAR hwR hw hrepr hbasis htprime n c
    c.2 (hR0 _ hc1') (hR0 _ hc2')
  obtain ⟨k, hk⟩ := (hR _).mp hcR
  obtain ⟨u, v, huv⟩ := hcop.pow_right (n := k)
  rw [← isIntegral_algHom_iff ι hinj, hι]
  have e : (c : Ω) = algebraMap 𝔸 Ω u * (algebraMap 𝔸 Ω t * c) +
      algebraMap 𝔸 Ω v * (algebraMap 𝔸 Ω π ^ k * c) := by
    have := congrArg (algebraMap 𝔸 Ω) huv
    rw [map_add, map_mul, map_mul, map_pow, map_one] at this
    linear_combination (-(c : Ω)) * this
  rw [e]
  exact (isIntegral_algebraMap.mul hc1').add (isIntegral_algebraMap.mul hk)

end Tower

/-! ## The tower `K_d/𝔽₂(x)` (`π = x`) -/

/-- `K_1 = 𝔽₂(x)`: the theta field of level `0` is the base field. -/
theorem combRD_finite_Kx_zero : thetaTowerField combI2_q0 0 = ⊥ :=
  IntermediateField.finrank_eq_one_iff.mp (by rw [combR_Kx_finrank, pow_zero])

/-- The Artin–Schreier generator `w_n` of `K_{2d}/K_d` lies in `R_x`. -/
theorem combRD_finite_Kx_wR (n : ℕ) : combR_thetaX_w n ∈ combI2_Rx :=
  (combR_Kx_int_basis n).1

/-- The Artin–Schreier parameter `A_n = w_n² + w_n` of `K_{2d}/K_d` lies in `R_x`. -/
theorem combRD_finite_Kx_AR (n : ℕ) : combR_thetaX_A n ∈ combI2_Rx :=
  combR_thetaX_w_sq n ▸ add_mem (pow_mem (combRD_finite_Kx_wR n) 2) (combRD_finite_Kx_wR n)

/-- **Integral basis of `K_{2d}` away from `x = 0`**: if `a + b w_n ∈ R_x` with `a, b ∈ K_d`, then
`a, b ∈ R_x` (`combR_Kx_int_basis` and uniqueness of the representation). -/
theorem combRD_finite_Kx_basis (n : ℕ) {a b : Ω} (ha : a ∈ thetaTowerField combI2_q0 n)
    (hb : b ∈ thetaTowerField combI2_q0 n) (h : a + b * combR_thetaX_w n ∈ combI2_Rx) :
    a ∈ combI2_Rx ∧ b ∈ combI2_Rx := by
  have hle := thetaTower_mono combI2_q0 (Nat.le_succ n)
  obtain ⟨α, hα, hαR, β, hβ, hβR, e⟩ := ((combR_Kx_int_basis n).2 _
    (add_mem (hle ha) (mul_mem (hle hb) (combR_thetaX_w_mem n)))).mp h
  have e' : a + b * combR_thetaX_w n = α + β * combR_thetaX_w n := e
  obtain ⟨h1, h2⟩ := combR_thetaX_repr_unique n (sub_mem ha hα) (sub_mem hb hβ)
    (by linear_combination e')
  exact ⟨(sub_eq_zero.mp h1) ▸ hαR, (sub_eq_zero.mp h2) ▸ hβR⟩

/-- **The places of `K_d` away from `x = 0` are unramified** (the content of the locked
`combRD_Kx_unram_away`). -/
theorem combRD_finite_Kx_away (n : ℕ)
    (P : HeightOneSpectrum ↥(combRD_Bfin ↥(thetaTowerField combI2_q0 n)))
    (hP : algebraMap 𝔸 _ Polynomial.X ∉ P.asIdeal) : Algebra.IsUnramifiedAt 𝔸 P.asIdeal :=
  combRD_finite_tower_unram (thetaTowerField combI2_q0) combI2_Rx Polynomial.X combR_thetaX_w
    combR_thetaX_A combRD_finite_Kx_zero (fun _ ↦ Iff.rfl) combR_thetaX_A_mem
    combRD_finite_Kx_AR combRD_finite_Kx_wR combR_thetaX_w_sq
    (fun n _ hc ↦ combR_thetaX_repr n hc) (fun n _ ha _ hb h ↦ combRD_finite_Kx_basis n ha hb h)
    n P hP

/-! ## The tower `L_d/𝔽₂(y)` (`π = y(1 + y)`) -/

/-- The Artin–Schreier generator `w_n` of `L_{2d}/L_d` lies in `R` (`w_n² + w_n = A_n ∈ R`). -/
theorem combRD_finite_Ly_wR (n : ℕ) : artTowerC4I_w n ∈ artTowerC4I_R :=
  artTowerC4I_R_root (one_mem _) (neg_mem (combI2_diff_AS_y_aux n).2.2.2.2)
    (by linear_combination artTowerC4I_w_sq n)

/-- **Integral basis of `L_{2d}` away from `y = 0, 1`**: if `a + b w_n ∈ R` with `a, b ∈ L_d`,
then `a, b ∈ R`. The involution `a + b w_n ↦ a + b (w_n + 1)` of `L_{2d}/L_d` preserves `R`,
so `b ∈ R`, and then `a ∈ R`. -/
theorem combRD_finite_Ly_basis (n : ℕ) {a b : Ω} (ha : a ∈ artTower_Ly n)
    (hb : b ∈ artTower_Ly n) (h : a + b * artTowerC4I_w n ∈ artTowerC4I_R) :
    a ∈ artTowerC4I_R ∧ b ∈ artTowerC4I_R := by
  have hid : artTowerC4I_HomOn (artTower_Ly n) id := ⟨rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
  have h2 := artTowerC4I_two
  have hω : (artTowerC4I_w n + 1) ^ 2 + (artTowerC4I_w n + 1) = id (artTowerC4I_A n) := by
    rw [id, ← artTowerC4I_w_sq n]
    linear_combination (artTowerC4I_w n + 1) * h2
  have hσ := artTowerC4I_ext_homOn n hid hω
  have hfix : ∀ x ∈ artTower_Ly n, artTowerC4I_ext n id (artTowerC4I_w n + 1) x = x :=
    fun x hx ↦ artTowerC4I_ext_of_mem n hid _ hx
  let σR : ↥(artTower_Ly (n + 1)) →+* Ω :=
    { toFun := fun x ↦ artTowerC4I_ext n id (artTowerC4I_w n + 1) x
      map_one' := hσ.1
      map_mul' := fun x y ↦ hσ.2.2 x x.2 y y.2
      map_zero' := artTowerC4I_HomOn_zero hσ
      map_add' := fun x y ↦ hσ.2.1 x x.2 y y.2 }
  have hpoly : ∀ p : 𝔸, algebraMap 𝔸 Ω p ∈ artTower_Ly n := fun p ↦ by
    rw [IsScalarTower.algebraMap_apply 𝔸 𝔽 Ω]
    exact IntermediateField.algebraMap_mem _ _
  let σA : ↥(artTower_Ly (n + 1)) →ₐ[𝔸] Ω :=
    { σR with commutes' := fun p ↦ hfix _ (hpoly p) }
  have hle := artTowerC4I_mono (Nat.le_succ n)
  have hz : a + b * artTowerC4I_w n ∈ artTower_Ly (n + 1) :=
    add_mem (hle ha) (mul_mem (hle hb) (artTowerC4I_w_mem n))
  obtain ⟨k, hk⟩ := artTowerC4I_mem_R.mp h
  have hπ : artTowerC4I_pi ^ k ∈ artTower_Ly n := pow_mem (hpoly _) k
  let ι : ↥(artTower_Ly (n + 1)) →ₐ[𝔸] Ω :=
    (IsScalarTower.toAlgHom 𝔽 ↥(artTower_Ly (n + 1)) Ω).restrictScalars 𝔸
  have hinj : Function.Injective ι := fun _ _ h ↦ Subtype.ext h
  let Z : ↥(artTower_Ly (n + 1)) :=
    ⟨artTowerC4I_pi ^ k * (a + b * artTowerC4I_w n), mul_mem (hle hπ) hz⟩
  have hZ : IsIntegral 𝔸 Z := (isIntegral_algHom_iff ι hinj).mp hk
  have hσZ := hZ.map σA
  have e : σA Z = artTowerC4I_pi ^ k * (a + b * (artTowerC4I_w n + 1)) := by
    change artTowerC4I_ext n id (artTowerC4I_w n + 1)
      (artTowerC4I_pi ^ k * (a + b * artTowerC4I_w n)) = _
    rw [hσ.2.2 _ (hle hπ) _ hz, hfix _ hπ, artTowerC4I_ext_apply n id _ ha hb]
    rfl
  rw [e] at hσZ
  have h1 : a + b * (artTowerC4I_w n + 1) ∈ artTowerC4I_R := artTowerC4I_mem_R.mpr ⟨k, hσZ⟩
  have hbR : b ∈ artTowerC4I_R := by
    have := sub_mem h1 h
    rwa [show a + b * (artTowerC4I_w n + 1) - (a + b * artTowerC4I_w n) = b by ring] at this
  refine ⟨?_, hbR⟩
  have := sub_mem h (mul_mem hbR (combRD_finite_Ly_wR n))
  rwa [add_sub_cancel_right] at this

/-- **The places of `L_d` away from `y = 0, 1` are unramified** (the content of the locked
`combRD_Ly_unram_away`). -/
theorem combRD_finite_Ly_away (n : ℕ) (P : HeightOneSpectrum ↥(combRD_Bfin ↥(artTower_Ly n)))
    (hP0 : algebraMap 𝔸 _ Polynomial.X ∉ P.asIdeal)
    (hP1 : algebraMap 𝔸 _ (Polynomial.X + 1) ∉ P.asIdeal) :
    Algebra.IsUnramifiedAt 𝔸 P.asIdeal := by
  refine combRD_finite_tower_unram artTower_Ly artTowerC4I_R artTowerC4I_piP artTowerC4I_w
    artTowerC4I_A artTowerC4I_L_zero (fun _ ↦ artTowerC4I_mem_R) artTowerC4I_A_mem
    (fun n ↦ (combI2_diff_AS_y_aux n).2.2.2.2) combRD_finite_Ly_wR artTowerC4I_w_sq
    (fun n _ hc ↦ artTowerC4I_repr n hc) (fun n _ ha _ hb h ↦ combRD_finite_Ly_basis n ha hb h)
    n P ?_
  rw [artTowerC4I_piP, map_mul, add_comm (1 : 𝔸)]
  exact fun h ↦ (P.isPrime.mem_or_mem h).elim hP0 hP1

end

end Ising3D
