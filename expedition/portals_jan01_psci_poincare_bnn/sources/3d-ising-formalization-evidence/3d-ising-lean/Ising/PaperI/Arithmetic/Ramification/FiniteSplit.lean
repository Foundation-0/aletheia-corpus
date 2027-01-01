import Ising.PaperI.Arithmetic.Ramification.FiniteUnram

/-!
# Complete splitting implies unramified (helper for `CombRDFinite.lean`)

Let `F/𝔽₂(x)` be finite separable of degree `n`, `B = combRD_Bfin F`, and suppose there are `n`
distinct ring homomorphisms `g_i : F → E` into a field `E`, all restricting to the same
`β : 𝔽₂(x) → E`, and a subring `S ⊆ E` playing the role of the valuation ring of a place of
`𝔽₂(x)` with uniformiser `t` (for `E = 𝔽₂((x))`, `S = 𝔽₂[[x]]`, `t = x`; for the twist
`β = α`, `t = 1 + x`). Then `tB` is radical, so every place of `F` above `t` is unramified.

Proof (no completions needed). `β(Tr_{F/𝔽₂(x)} y) = Σ_i g_i(y)` (the `g_i` exhaust the
`n` embeddings into an algebraic closure of `E`, `combRD_finite_trace_sum`). If `tc` and `tc²`
are integral, then `g_i(c) ∈ S` (`β(t) g_i(c)² ∈ S`), so `Tr(c^k b) ∈ S ∩ t^{-k} 𝔽₂[x] = 𝔽₂[x]`
for every integral `b`; with a basis of integral elements and its trace-dual basis this puts
`𝔽₂[x][c]` inside a finitely generated `𝔽₂[x]`-module, so `c` is integral
(`combRD_finite_core`). The hypotheses on `S = 𝔽₂[[x]]` are `combRD_finite_PS_int`,
`combRD_finite_PS_sq`, `combRD_finite_PS_desc`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)
local notation "𝔸" => Polynomial (ZMod 2)

open IsDedekindDomain

/-- **Trace as a sum over the embeddings**: if `[F : 𝔽₂(x)]` distinct ring homomorphisms
`g_i : F → E` all restrict to `β`, then `β(Tr_{F/𝔽₂(x)} y) = Σ_i g_i(y)`. -/
theorem combRD_finite_trace_sum {F E : Type*} [Field F] [Field E] [Algebra 𝔽 F]
    [FiniteDimensional 𝔽 F] [Algebra.IsSeparable 𝔽 F] (β : 𝔽 →+* E) {ι : Type*} [Fintype ι]
    (g : ι → (F →+* E)) (hg : Function.Injective g)
    (hcard : Nat.card ι = Module.finrank 𝔽 F)
    (hcomm : ∀ i (r : 𝔽), g i (algebraMap 𝔽 F r) = β r) (y : F) :
    β (Algebra.trace 𝔽 F y) = ∑ i, g i y := by
  let : Algebra 𝔽 E := β.toAlgebra
  let G : ι → (F →ₐ[𝔽] AlgebraicClosure E) := fun i ↦
    (IsScalarTower.toAlgHom 𝔽 E (AlgebraicClosure E)).comp
      { toRingHom := g i, commutes' := hcomm i }
  have hG : ∀ i z, G i z = algebraMap E (AlgebraicClosure E) (g i z) := fun _ _ ↦ rfl
  have hGinj : Function.Injective G := by
    intro i j hij
    apply hg
    ext z
    apply (algebraMap E (AlgebraicClosure E)).injective
    rw [← hG i z, ← hG j z, hij]
  classical
  have hbij : Function.Bijective G := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hGinj, ?_⟩
    rw [AlgHom.card, ← Nat.card_eq_fintype_card, hcard]
  have h1 := trace_eq_sum_embeddings (AlgebraicClosure E) (K := 𝔽) (L := F) (x := y)
  rw [← Fintype.sum_bijective G hbij (fun i ↦ G i y) (fun σ ↦ σ y) (fun i ↦ rfl)] at h1
  apply (algebraMap E (AlgebraicClosure E)).injective
  rw [map_sum]
  simp only [← hG _ y]
  rw [← h1, IsScalarTower.algebraMap_apply 𝔽 E (AlgebraicClosure E)]
  rfl

/-- **Integrality from integrality of `tc`, `tc²` and the embeddings** (the core of the
complete-splitting argument): under the hypotheses on `S` described in the module docstring,
`c ∈ F` is integral over `𝔽₂[x]` as soon as `tc` and `tc²` are. -/
theorem combRD_finite_core {F E : Type*} [Field F] [Field E] [Algebra 𝔽 F] [Algebra 𝔸 F]
    [IsScalarTower 𝔸 𝔽 F] [FiniteDimensional 𝔽 F] [Algebra.IsSeparable 𝔽 F] (β : 𝔽 →+* E)
    {ι : Type*} (g : ι → (F →+* E)) (hg : Function.Injective g)
    (hcard : Nat.card ι = Module.finrank 𝔽 F)
    (hcomm : ∀ i (r : 𝔽), g i (algebraMap 𝔽 F r) = β r) (S : Subring E)
    (hS1 : ∀ z : E, (β.comp (algebraMap 𝔸 𝔽)).IsIntegralElem z → z ∈ S) (t : 𝔸)
    (hS2 : ∀ s : E, β (algebraMap 𝔸 𝔽 t) * s ^ 2 ∈ S → s ∈ S)
    (hS3 : ∀ q : 𝔽, β q ∈ S → ∀ k : ℕ, algebraMap 𝔸 𝔽 t ^ k * q ∈ (algebraMap 𝔸 𝔽).range →
      q ∈ (algebraMap 𝔸 𝔽).range)
    (c : F) (hc1 : IsIntegral 𝔸 (algebraMap 𝔸 F t * c))
    (hc2 : IsIntegral 𝔸 (algebraMap 𝔸 F t * c ^ 2)) : IsIntegral 𝔸 c := by
  have hpos : 0 < Nat.card ι := by
    rw [hcard]
    exact Module.finrank_pos
  have : Finite ι := Nat.finite_of_card_ne_zero hpos.ne'
  have := Fintype.ofFinite ι
  have hgA : ∀ i (p : 𝔸), g i (algebraMap 𝔸 F p) = β (algebraMap 𝔸 𝔽 p) := fun i p ↦ by
    rw [IsScalarTower.algebraMap_apply 𝔸 𝔽 F, hcomm]
  have hgS : ∀ i (z : F), IsIntegral 𝔸 z → g i z ∈ S := by
    intro i z ⟨p, hpm, hp⟩
    refine hS1 _ ⟨p, hpm, ?_⟩
    have : (g i).comp (algebraMap 𝔸 F) = β.comp (algebraMap 𝔸 𝔽) := RingHom.ext (hgA i)
    rw [← this, ← Polynomial.hom_eval₂, hp, map_zero]
  have hgc : ∀ i, g i c ∈ S := by
    intro i
    apply hS2
    have := hgS i _ hc2
    rwa [map_mul, map_pow, hgA] at this
  have htr : ∀ (k : ℕ) (b : F), IsIntegral 𝔸 b →
      Algebra.trace 𝔽 F (c ^ k * b) ∈ (algebraMap 𝔸 𝔽).range := by
    intro k b hb
    refine hS3 _ ?_ k ?_
    · rw [combRD_finite_trace_sum β g hg hcard hcomm]
      refine sum_mem fun i _ ↦ ?_
      rw [map_mul, map_pow]
      exact mul_mem (pow_mem (hgc i) k) (hgS i b hb)
    · have hint : IsIntegral 𝔸 ((algebraMap 𝔸 F t * c) ^ k * b) := (hc1.pow k).mul hb
      have h2 := Algebra.isIntegral_trace (L := 𝔽) hint
      obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp h2
      refine ⟨p, ?_⟩
      have e : (algebraMap 𝔸 F t * c) ^ k * b = (algebraMap 𝔸 𝔽 t ^ k) • (c ^ k * b) := by
        rw [Algebra.smul_def, map_pow, ← IsScalarTower.algebraMap_apply]
        ring
      rw [hp, e, map_smul, smul_eq_mul]
  classical
  obtain ⟨s, bb, hbb⟩ := FiniteDimensional.exists_is_basis_integral 𝔸 𝔽 F
  set D := (Algebra.traceForm 𝔽 F).dualBasis (traceForm_nondegenerate 𝔽 F) bb
  set M : Submodule 𝔸 F := Submodule.span 𝔸 (Set.range D)
  have hM : ∀ y : F, (∀ j, Algebra.trace 𝔽 F (y * bb j) ∈ (algebraMap 𝔸 𝔽).range) →
      y ∈ M := by
    intro y hy
    rw [← D.sum_repr y]
    refine sum_mem fun j _ ↦ ?_
    obtain ⟨a, ha⟩ := hy j
    have : D.repr y j = algebraMap 𝔸 𝔽 a := by
      rw [LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply, ha]
    rw [this, algebraMap_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hpow : ∀ k : ℕ, c ^ k ∈ M := fun k ↦ hM _ fun j ↦ htr k _ (hbb j)
  have hadj : Subalgebra.toSubmodule (Algebra.adjoin 𝔸 {c}) ≤ M := by
    intro z hz
    rw [Subalgebra.mem_toSubmodule, Algebra.adjoin_singleton_eq_range_aeval] at hz
    obtain ⟨p, rfl⟩ := hz
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_eq_sum_range]
    exact sum_mem fun k _ ↦ Submodule.smul_mem _ _ (hpow k)
  have hMn : IsNoetherian 𝔸 M :=
    isNoetherian_of_fg_of_noetherian M (Submodule.fg_span (Set.finite_range D))
  have := isNoetherian_of_le hadj
  exact isIntegral_of_submodule_noetherian _ this c (Algebra.self_mem_adjoin_singleton 𝔸 c)

/-! ## The valuation ring `𝔽₂[[x]]` of the place `x = 0` -/

/-- The coordinate `x ∈ 𝔽₂((x))` is the power series `X`. -/
theorem combRD_finite_x_eq :
    algebraMap 𝔸 Ω Polynomial.X = HahnSeries.ofPowerSeries ℤ (ZMod 2) PowerSeries.X := by
  rw [Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_X]

/-- An element of `𝔽₂((x))` integral over `𝔽₂[x]` is a power series (`𝔽₂[[x]]` is integrally
closed in its fraction field `𝔽₂((x))`). -/
theorem combRD_finite_PS_int {z : Ω} (hz : IsIntegral 𝔸 z) : z ∈ artTowerC4I_PS := by
  obtain ⟨p, hpm, hp⟩ := hz
  have hφ : (algebraMap (PowerSeries (ZMod 2)) Ω).comp Polynomial.coeToPowerSeries.ringHom =
      algebraMap 𝔸 Ω := RingHom.ext fun q ↦ (Polynomial.algebraMap_hahnSeries_apply ℤ q).symm
  have hint : IsIntegral (PowerSeries (ZMod 2)) z := by
    refine ⟨p.map Polynomial.coeToPowerSeries.ringHom, hpm.map _, ?_⟩
    rw [Polynomial.eval₂_map, hφ]
    exact hp
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact ⟨y, hy⟩

/-- If `x s² ∈ 𝔽₂[[x]]` then `s ∈ 𝔽₂[[x]]` (`1 + 2 ord(s) ≥ 0` forces `ord(s) ≥ 0`). -/
theorem combRD_finite_PS_sq {s : Ω}
    (hs : algebraMap 𝔸 Ω Polynomial.X * s ^ 2 ∈ artTowerC4I_PS) : s ∈ artTowerC4I_PS := by
  obtain ⟨τ, hτ⟩ := hs
  have hx := combRD_finite_x_eq
  have hsq : (algebraMap 𝔸 Ω Polynomial.X * s) ^ 2 =
      algebraMap (PowerSeries (ZMod 2)) Ω (PowerSeries.X * τ) := by
    rw [map_mul]
    change _ = HahnSeries.ofPowerSeries ℤ (ZMod 2) PowerSeries.X *
      HahnSeries.ofPowerSeries ℤ (ZMod 2) τ
    rw [← hx, hτ]
    ring
  have hint : IsIntegral (PowerSeries (ZMod 2)) (algebraMap 𝔸 Ω Polynomial.X * s) :=
    IsIntegral.of_pow two_pos (hsq ▸ isIntegral_algebraMap)
  obtain ⟨σ, hσ⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hσ2 : σ ^ 2 = PowerSeries.X * τ := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    change algebraMap _ Ω (σ ^ 2) = algebraMap _ Ω (PowerSeries.X * τ)
    rw [map_pow, hσ, hsq]
  have hc : PowerSeries.constantCoeff σ = 0 := by
    have := congrArg PowerSeries.constantCoeff hσ2
    rw [map_pow, map_mul, PowerSeries.constantCoeff_X, zero_mul] at this
    exact (pow_eq_zero_iff two_ne_zero).mp this
  obtain ⟨σ', hσ'⟩ := PowerSeries.X_dvd_iff.mpr hc
  refine ⟨σ', ?_⟩
  have hx0 : algebraMap 𝔸 Ω Polynomial.X ≠ 0 := by
    rw [hx]
    exact (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).mpr PowerSeries.X_ne_zero
  apply mul_left_cancel₀ hx0
  rw [← hσ, hσ', map_mul, hx]
  rfl

/-- A rational function whose expansion at `x = 0` is a power series and with `x^k q ∈ 𝔽₂[x]`
is a polynomial. -/
theorem combRD_finite_PS_desc {q : 𝔽} (hq : algebraMap 𝔽 Ω q ∈ artTowerC4I_PS) {k : ℕ}
    (hk : algebraMap 𝔸 𝔽 Polynomial.X ^ k * q ∈ (algebraMap 𝔸 𝔽).range) :
    q ∈ (algebraMap 𝔸 𝔽).range := by
  obtain ⟨p, hp⟩ := hk
  obtain ⟨s, hs⟩ := hq
  have h1 : HahnSeries.ofPowerSeries ℤ (ZMod 2) (p : PowerSeries (ZMod 2)) =
      HahnSeries.ofPowerSeries ℤ (ZMod 2) (PowerSeries.X ^ k * s) := by
    rw [← Polynomial.algebraMap_hahnSeries_apply, IsScalarTower.algebraMap_apply 𝔸 𝔽 Ω, hp,
      map_mul, map_pow, ← IsScalarTower.algebraMap_apply 𝔸 𝔽 Ω, combRD_finite_x_eq, ← hs,
      ← map_pow, ← map_mul]
  have h2 := HahnSeries.ofPowerSeries_injective h1
  have hdvd : Polynomial.X ^ k ∣ p := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [← Polynomial.coeff_coe, h2, PowerSeries.coeff_X_pow_mul']
    simp only [show ¬ k ≤ d by omega, ↓reduceIte]
  obtain ⟨r, rfl⟩ := hdvd
  refine ⟨r, ?_⟩
  have hX0 : algebraMap 𝔸 𝔽 Polynomial.X ^ k ≠ 0 :=
    pow_ne_zero _ ((map_ne_zero_iff _ (IsFractionRing.injective 𝔸 𝔽)).mpr Polynomial.X_ne_zero)
  apply mul_left_cancel₀ hX0
  rw [← hp, map_mul, map_pow]

/-! ## Complete splitting at a place with completion `𝔽₂((x))` -/

/-- **Complete splitting implies unramified**, general form: `n = [F : 𝔽₂(x)]` distinct ring
homomorphisms `g_i : F → 𝔽₂((x))` over `β`, with `β(t) = x`, `β`-integral elements power series,
and `t`-adic descent of rational functions from `𝔽₂[[x]]`. Then every place above `t` is
unramified. -/
theorem combRD_finite_unram_of_split_gen (F : Type*) [Field F] [Algebra 𝔽 F]
    [FiniteDimensional 𝔽 F] [Algebra.IsSeparable 𝔽 F] [Algebra 𝔸 F] [IsScalarTower 𝔸 𝔽 F]
    (β : 𝔽 →+* Ω) {ι : Type*} (g : ι → (F →+* Ω)) (hg : Function.Injective g)
    (hcard : Nat.card ι = Module.finrank 𝔽 F)
    (hcomm : ∀ i (r : 𝔽), g i (algebraMap 𝔽 F r) = β r) (t : 𝔸) (ht : Prime t)
    (hβt : β (algebraMap 𝔸 𝔽 t) = algebraMap 𝔸 Ω Polynomial.X)
    (hβA : ∀ z : Ω, (β.comp (algebraMap 𝔸 𝔽)).IsIntegralElem z → IsIntegral 𝔸 z)
    (hdesc : ∀ q : 𝔽, β q ∈ artTowerC4I_PS → ∀ k : ℕ,
      algebraMap 𝔸 𝔽 t ^ k * q ∈ (algebraMap 𝔸 𝔽).range → q ∈ (algebraMap 𝔸 𝔽).range)
    (P : HeightOneSpectrum ↥(combRD_Bfin F))
    (hP : algebraMap 𝔸 ↥(combRD_Bfin F) t ∈ P.asIdeal) :
    Algebra.IsUnramifiedAt 𝔸 P.asIdeal :=
  combRD_finite_unram_of_radical P ht hP fun b hb ↦ combRD_finite_radical ht.ne_zero
    (fun c hc1 hc2 ↦ combRD_finite_core β g hg hcard hcomm artTowerC4I_PS
      (fun z hz ↦ combRD_finite_PS_int (hβA z hz)) t
      (fun s hs ↦ combRD_finite_PS_sq (by rwa [hβt] at hs)) hdesc c hc1 hc2) b hb

/-- **Complete splitting of `x = 0` implies unramified above `x = 0`** (the content of the locked
`combRD_unram_of_split_zero`). -/
theorem combRD_finite_split_zero (F : IntermediateField 𝔽 Ω) [FiniteDimensional 𝔽 ↥F]
    [Algebra.IsSeparable 𝔽 ↥F] (hsplit : Nat.card (↥F →ₐ[𝔽] Ω) = Module.finrank 𝔽 ↥F)
    (P : HeightOneSpectrum ↥(combRD_Bfin ↥F))
    (hP : algebraMap 𝔸 ↥(combRD_Bfin ↥F) Polynomial.X ∈ P.asIdeal) :
    Algebra.IsUnramifiedAt 𝔸 P.asIdeal :=
  combRD_finite_unram_of_split_gen ↥F (algebraMap 𝔽 Ω)
    (fun σ : ↥F →ₐ[𝔽] Ω ↦ (σ : ↥F →+* Ω)) (fun _ _ h ↦ AlgHom.toRingHom_injective h) hsplit
    (fun σ r ↦ σ.commutes r)
    Polynomial.X Polynomial.prime_X (IsScalarTower.algebraMap_apply 𝔸 𝔽 Ω _).symm
    (fun z hz ↦ by rwa [← IsScalarTower.algebraMap_eq] at hz)
    (fun _ hq _ hk ↦ combRD_finite_PS_desc hq hk) P hP

/-- A ring endomorphism `α` of `𝔽₂(x)` with `α(x) = 1 + x` acts on polynomials by
`p ↦ p(x + 1)`. -/
theorem combRD_finite_alpha_poly (α : 𝔽 →+* 𝔽) (hα : α RatFunc.X = 1 + RatFunc.X) (p : 𝔸) :
    α (algebraMap 𝔸 𝔽 p) = algebraMap 𝔸 𝔽 (p.comp (Polynomial.X + 1)) := by
  have h : α.comp (algebraMap 𝔸 𝔽) =
      (algebraMap 𝔸 𝔽).comp (Polynomial.compRingHom (Polynomial.X + 1)) := by
    refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · have h01 : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
      rcases h01 a with rfl | rfl
      · simp only [map_zero]
      · simp only [map_one]
    · simp only [RingHom.comp_apply, RatFunc.algebraMap_X, hα, Polynomial.coe_compRingHom_apply,
        Polynomial.X_comp, map_add, map_one]
      ring
  exact RingHom.congr_fun h p

/-- `(x + 1) ∘ (x + 1) = x` over `𝔽₂`. -/
theorem combRD_finite_comp_X_add_one :
    (Polynomial.X + 1 : 𝔸).comp (Polynomial.X + 1) = Polynomial.X := by
  have h := artTowerC4I_comp_comp (Polynomial.X : 𝔸)
  rwa [Polynomial.X_comp] at h

/-- **Complete splitting of `y = 1` implies unramified above `y = 1`** (the content of the locked
`combRD_unram_of_split_twist`). -/
theorem combRD_finite_split_twist (F : IntermediateField 𝔽 Ω) [FiniteDimensional 𝔽 ↥F]
    [Algebra.IsSeparable 𝔽 ↥F] (α : 𝔽 →+* 𝔽) (hα : α RatFunc.X = 1 + RatFunc.X) {ι : Type*}
    (g : ι → (↥F →+* Ω)) (hg : Function.Injective g) (hcard : Nat.card ι = Module.finrank 𝔽 ↥F)
    (hcomm : ∀ i (r : 𝔽), g i (algebraMap 𝔽 ↥F r) = algebraMap 𝔽 Ω (α r))
    (P : HeightOneSpectrum ↥(combRD_Bfin ↥F))
    (hP : algebraMap 𝔸 ↥(combRD_Bfin ↥F) (Polynomial.X + 1) ∈ P.asIdeal) :
    Algebra.IsUnramifiedAt 𝔸 P.asIdeal := by
  have hαA := combRD_finite_alpha_poly α hα
  have hprime : Prime (Polynomial.X + 1 : 𝔸) := by
    have h := Polynomial.prime_X_sub_C (-1 : ZMod 2)
    rwa [map_neg, Polynomial.C_1, sub_neg_eq_add] at h
  have hαt : α (algebraMap 𝔸 𝔽 (Polynomial.X + 1)) = algebraMap 𝔸 𝔽 Polynomial.X := by
    rw [hαA, combRD_finite_comp_X_add_one]
  have heq : (((algebraMap 𝔽 Ω).comp α).comp (algebraMap 𝔸 𝔽)) =
      (algebraMap 𝔸 Ω).comp (Polynomial.compRingHom (Polynomial.X + 1)) := by
    refine RingHom.ext fun p ↦ ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, hαA, RingHom.comp_apply,
      ← IsScalarTower.algebraMap_apply]
    rfl
  refine combRD_finite_unram_of_split_gen ↥F ((algebraMap 𝔽 Ω).comp α) g hg hcard hcomm
    (Polynomial.X + 1) hprime ?_ ?_ ?_ P hP
  · rw [RingHom.comp_apply, hαt, ← IsScalarTower.algebraMap_apply]
  · rintro z ⟨p, hpm, hp⟩
    refine ⟨p.map (Polynomial.compRingHom (Polynomial.X + 1)), hpm.map _, ?_⟩
    rw [Polynomial.eval₂_map, ← heq]
    exact hp
  · intro q hq k ⟨p, hp⟩
    have hk : algebraMap 𝔸 𝔽 Polynomial.X ^ k * α q ∈ (algebraMap 𝔸 𝔽).range := by
      refine ⟨p.comp (Polynomial.X + 1), ?_⟩
      rw [← hαA, hp, map_mul, map_pow, hαt]
    obtain ⟨r, hr⟩ := combRD_finite_PS_desc hq hk
    refine ⟨r.comp (Polynomial.X + 1), α.injective ?_⟩
    rw [hαA, artTowerC4I_comp_comp, hr]

end

end Ising3D
