/- Reading edition
Shows that theta coordinate ratios along symmetric deformations lie in the ring of
functions whose germ derivatives match pointwise derivatives, and computes derivations of
chart coordinates through logarithmic derivative formulas.
-/

import P.MixedShimura.T.ThetaFactorizationAndQuadraticDeformations
import P.MixedShimura.G.GaussianFiltrationDerivationData
import P.MixedShimura.P.ProjectiveLociAndLieDomainTools
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.ResidueBox
open Matrix Complex Siegel2 Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
variable {g r M : ℕ} {X : Type}

abbrev frameCoordinateAndSubspaceBounds (g M : ℕ) := MvPolynomial (Option (Fin 4 × LayeredIndex g M)) ℚ
def ThetaDerivativePolynomialIdentities (τ : CoordinateFamily g) (c₀ : LayeredIndex g M) (𝒟 : LayeredIndex g M → LayeredIndex g M → LayeredIndex g M → frameCoordinateAndSubspaceBounds g M) (W : LayeredIndex g M → frameCoordinateAndSubspaceBounds g M) : Prop :=
  ∀ c₁ z v, thetaCharAtLevel M τ c₁ z ≠ 0 → (∀ c, thetaRatioDirectionalDeriv M τ c₁ z v c =
    ∑ b, aeval (thetaPolynomialInputs (seq2 M) (valueRatio M c₀ τ) 0 fun e => thetaCharAtLevel M τ e z / thetaCharAtLevel M τ c₁ z) (𝒟 c₁ c b) * thetaRatioDirectionalDeriv M τ c₀ 0 v b) ∧
    thetaDirectionalDerivLogDeriv M τ c₁ z v - thetaDirectionalDerivLogDeriv M τ c₀ 0 v = aeval (thetaPolynomialInputs (seq2 M) (valueRatio M c₀ τ) (thetaRatioDirectionalDeriv M τ c₀ 0 v) fun e => thetaCharAtLevel M τ e z / thetaCharAtLevel M τ c₁ z) (W c₁)
theorem prod_div_zpow_of_sum_eq_zero {ι : Type} [Fintype ι] (a : ι → ℂ) (e : ι → ℤ) (h : ∑ o, e o = 0) {n : ℂ} (hn : n ≠ 0) :
    ∏ o, (a o / n) ^ e o = ∏ o, a o ^ e o := by
  classical
  have : ∀ t : Finset ι, ∏ o ∈ t, n ^ e o = n ^ ∑ o ∈ t, e o := fun t => by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hn, ih]
  simp only [div_zpow, Finset.prod_div_distrib, this, h, zpow_zero, div_one]
theorem sum_mul_sub_const_of_sum_eq_zero {ι A : Type} [Fintype ι] [CommRing A] (e : ι → ℤ) (h : ∑ o, e o = 0) (a : ι → A) (b : A) :
    ∑ o, (e o : A) * (a o - b) = ∑ o, (e o : A) * a o := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Int.cast_sum, h, Int.cast_zero, zero_mul, sub_zero]
theorem germ_map_inv {𝒰 : Ultrafilter ℕ} (a : ℕ → ℂ) : germRingHom2 𝒰 a⁻¹ = (germRingHom2 𝒰 a)⁻¹ := rfl
theorem germ_map_zpow {𝒰 : Ultrafilter ℕ} (x : ℕ → ℂ) (n : ℤ) : germRingHom2 𝒰 (x ^ n) = germRingHom2 𝒰 x ^ n := by
  cases n with
  | ofNat n => simp
  | negSucc n => rw [zpow_negSucc, zpow_negSucc, germ_map_inv, map_pow]
theorem germ_ne_zero_of_forall_ne_zero {𝒰 : Ultrafilter ℕ} {a : ℕ → ℂ} (h : ∀ m, a m ≠ 0) : germRingHom2 𝒰 a ≠ 0 := fun e =>
  let ⟨m, hm⟩ := (Germ.coe_eq.1 e).exists
  h m hm
theorem germ_map_sum_mul {𝒰 : Ultrafilter ℕ} {ι : Type} [Fintype ι] (a b : ι → ℕ → ℂ) :
    germRingHom2 𝒰 (fun m => ∑ i, a i m * b i m) = ∑ i, germRingHom2 𝒰 (a i) * germRingHom2 𝒰 (b i) := by
  simp only [← map_mul, ← map_sum]
  exact congrArg _ (funext fun m => (Finset.sum_apply m _ fun i => a i * b i).symm)
theorem germ_map_intCast_sum_mul {𝒰 : Ultrafilter ℕ} {ι : Type} [Fintype ι] (e : ι → ℤ) (b : ι → ℕ → ℂ) :
    germRingHom2 𝒰 (fun m => ∑ i, e i * b i m) = ∑ i, e i * germRingHom2 𝒰 (b i) :=
  (germ_map_sum_mul (fun i => (e i : ℕ → ℂ)) b).trans (by simp only [map_intCast])
theorem germ_map_aeval_coords {𝒰 : Ultrafilter ℕ} {C : Type} (ζ : ℕ → ℂ) (u p q : ℕ → C → ℂ) (P : MvPolynomial (Option (Fin 4 × C)) ℚ) :
    germRingHom2 𝒰 (fun m => aeval (thetaPolynomialInputs (ζ m) (u m) (p m) (q m)) P) =
      aeval (thetaPolynomialInputs (germRingHom2 𝒰 ζ) (fun c => germRingHom2 𝒰 (u · c)) (fun c => germRingHom2 𝒰 (p · c)) fun c => germRingHom2 𝒰 (q · c)) P := by
  rw [← map_embedding_eq (germRingHom2 𝒰) germ_map_inv, ← germ_map_aeval]
  exact congrArg _ (funext fun m => congrArg (aeval · P) (map_embedding_eq (fun a : ℕ → ℂ => a m) (fun _ => rfl) ζ
    (fun c m => u m c) (fun c m => p m c) fun c m => q m c).symm)
theorem coord_tuple_mem_liftRing {𝒰 : Ultrafilter ℕ} {F : Subfield (Germ (𝒰 : Filter ℕ) ℂ)}
    {δ : Derivation F (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)} {C : Type} {ζ : ℂ} {u p : ℕ → C → ℂ}
    {q : ℂ → ℕ → C → ℂ} (a : δ (germRingHom2 𝒰 fun _ => ζ) = 0) (b : ∀ c, δ (germRingHom2 𝒰 (u · c)) = 0 ∧ δ (germRingHom2 𝒰 (u · c))⁻¹ = 0)
    (c : ∀ c, δ (germRingHom2 𝒰 (p · c)) = 0) (d : ∀ c, (fun s m => q s m c) ∈ derivationLiftSubring δ) (i) :
    (fun s m => thetaPolynomialInputs ζ (u m) (p m) (q s m) i) ∈ derivationLiftSubring δ := by
  rcases i with _ | ⟨i, e⟩
  · exact (const_mem_liftRing a :)
  · fin_cases i
    exacts [(const_mem_liftRing (b e).1 :), (const_mem_liftRing (a := (u · e)⁻¹) (b e).2 :), (const_mem_liftRing (c e) :), d e]

variable {S : UltraHeightData} [Fintype X]
structure shareChannel (D : GaussianFiltrationData S (UpperIndex r) (LayeredIndex g M) X) (T : ℕ → CoordinateFamily (g + r)) (𝒟 : LayeredIndex g M → LayeredIndex g M → LayeredIndex g M → frameCoordinateAndSubspaceBounds g M) : Prop where
  mem : ∀ m, T m ∈ siegelBlockMatrices g r
  ne : ∀ m o, MixedShimura2.co M (T m) (o, D.c₀ o) ≠ 0
  x : ∀ o c m, (D.x o c m : ℂ) = hNormSmul D.c₀ D.e (T m) (.inl (o, c))
  l : ∀ χ m, (D.l χ m : ℂ) = hNormSmul D.c₀ D.e (T m) (.inr χ)
  sum : ∀ χ, ∑ o, D.e χ o = 0
  ζ : ∀ m, (D.ζ m : ℂ) = seq2 M
  u : ∀ c m, (D.u c m : ℂ) = valueRatio M (D.c₀ none) (tau2 (T m)) c
  A : ∀ m o w b, thetaRatioDirectionalDeriv M (tau2 (T m)) (D.c₀ none) 0 w b = ∑ c, D.A o b c m * thetaRatioDirectionalDeriv M (tau2 (T m)) (D.c₀ o) (localLift (T m) o) w c
  aevalTower_aeval_scaled : ∀ m, ThetaDerivativePolynomialIdentities (tau2 (T m)) (D.c₀ none) 𝒟 D.W
  constantLift : weightGapBound S D.ζ ∈ D.k₀ ∧ ∀ c, weightGapBound S (D.u c) ∈ D.k₀
def RepresentsRatioDerivation {D : GaussianFiltrationData S (UpperIndex r) (LayeredIndex g M) X} (T : ℕ → CoordinateFamily (g + r)) (δ : D.BaseDerivation) (Δ : ℕ → CoordinateFamily (g + r)) : Prop :=
  (∀ m, (Δ m).IsSymm ∧ tau2 (Δ m) = 0) ∧ ∀ j j' : PreservesUpper g r M, (∀ m, MixedShimura2.co M (T m) j' ≠ 0) →
    (fun s m => MixedShimura2.co M (arithmetic_action_preserves_curve (T m) (Δ m) 0 s) j / MixedShimura2.co M (arithmetic_action_preserves_curve (T m) (Δ m) 0 s) j') ∈ derivationLiftSubring δ
def TangentDerivationLiftStatement (g M : ℕ) : Prop := ∀ r (𝒰 : Ultrafilter ℕ) (T : ℕ → CoordinateFamily (g + r)) (hXi3 : ℕ → PreservesUpper g r M × PreservesUpper g r M → ℂ)
  (δ : Derivation ℤ (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)), (∀ m, T m ∈ siegelBlockMatrices g r) →
  (∀ j, δ (fun m => coordinateRatio (MixedShimura2.co M (T m)) j : ℕ → ℂ) = (fun m => hXi3 m j : ℕ → ℂ)) →
  (∀ c c' m, hXi3 m ((none, c), (none, c')) = 0) → ∀ᶠ m in (𝒰 : Filter ℕ), ∃ Δ : CoordinateFamily (g + r), Δ.IsSymm ∧ tau2 Δ = 0 ∧
    ∀ j, MixedShimura2.co M (T m) j.2 ≠ 0 → HasDerivAt (fun s : ℂ => coordinateRatio (MixedShimura2.co M (T m + s • Δ)) j) (hXi3 m j) 0
theorem germ_eq_of_coe_eq {z : IsRealValued S} {f : ℕ → ℂ} (h : ∀ m, (z m : ℂ) = f m) : weightGapBound S z = germRingHom2 S.𝒰 f := congrArg (germRingHom2 S.𝒰) (funext h)
def correctedThetaLogDeriv (M : ℕ) (T Δ : CoordinateFamily (g + r)) (c : LayeredIndex g M) (o : UpperIndex r) (a s : ℂ) : ℂ :=
  thetaLineLogDeriv M (tau2 T) c (localLift T o) (localLift Δ o) s + 2 * Real.pi * I * (lowerBlockMinor Δ o + 2 * s * a)
theorem hasDerivAt_theta_coord_deform {T Δ : CoordinateFamily (g + r)} {S : CoordinateFamily r} (hT : T ∈ siegelBlockMatrices g r) (hΔ : Δ.IsSymm ∧ tau2 Δ = 0) (hS : S.IsSymm) {s : ℂ}
    {o : UpperIndex r} {c : LayeredIndex g M} (h : thetaCharAtLevel M (tau2 T) c (localLift T o + s • localLift Δ o) ≠ 0) :
    HasDerivAt (fun s => MixedShimura2.co M (arithmetic_action_preserves_curve T Δ S s) (o, c)) (MixedShimura2.co M (arithmetic_action_preserves_curve T Δ S s) (o, c) * correctedThetaLogDeriv M T Δ c o (halfQuadraticForm S o) s) s := by
  simp only [fun s => (deform_mem_and_coord_eq (M := M) hT hΔ.1 hΔ.2 hS s).2]
  exact hasDerivAt_theta_mul_exp hT.2 _ _ h _ _ _
theorem theta_coord_ratio_deform_eq {T Δ : CoordinateFamily (g + r)} {S : CoordinateFamily r} (hT : T ∈ siegelBlockMatrices g r) (hΔ : Δ.IsSymm ∧ tau2 Δ = 0) (hS : S.IsSymm) (s : ℂ)
    (o : UpperIndex r) (c c' : LayeredIndex g M) : MixedShimura2.co M (arithmetic_action_preserves_curve T Δ S s) (o, c) / MixedShimura2.co M (arithmetic_action_preserves_curve T Δ S s) (o, c') =
      thetaCharAtLevel M (tau2 T) c (localLift T o + s • localLift Δ o) / thetaCharAtLevel M (tau2 T) c' (localLift T o + s • localLift Δ o) := by
  rw [(deform_mem_and_coord_eq hT hΔ.1 hΔ.2 hS s).2, (deform_mem_and_coord_eq hT hΔ.1 hΔ.2 hS s).2, mul_div_mul_right _ _ (GaloisActionOnDomainPoints.ex_ne_zero _)]

namespace shareChannel
variable {D : GaussianFiltrationData S (UpperIndex r) (LayeredIndex g M) X} {T : ℕ → CoordinateFamily (g + r)} {𝒟 : LayeredIndex g M → LayeredIndex g M → LayeredIndex g M → frameCoordinateAndSubspaceBounds g M} (L : shareChannel D T 𝒟)
include L
theorem thetaValue_ne_zero {m o} {c : LayeredIndex g M} : thetaCharAtLevel M (tau2 (T m)) c (localLift (T m) o) ≠ 0 ↔ MixedShimura2.co M (T m) (o, c) ≠ 0 := by
  rw [co_eq_theta_mul_exp (L.mem m).1, mul_ne_zero_iff_right (GaloisActionOnDomainPoints.ex_ne_zero _)]
theorem coe_x_inr_ne_zero {m o} {c : LayeredIndex g M} : D.x o c m ≠ 0 ↔ MixedShimura2.co M (T m) (o, c) ≠ 0 := by
  rw [← div_ne_zero_iff.trans (and_iff_left (L.ne m o)), ← show _ = _ / _ from L.x o c m]
  exact ZeroMemClass.coe_eq_zero.not.symm
theorem coe_div_eq_co_ratio (o c c' m) : ((D.x o c' m / D.x o c m : S.k m) : ℂ) = MixedShimura2.co M (T m) (o, c') / MixedShimura2.co M (T m) (o, c) :=
  (map_div₀ (algebraMap (S.k m) ℂ) _ _).trans
    ((congrArg₂ (· / ·) (L.x o c' m) (L.x o c m)).trans (div_div_div_cancel_right₀ (L.ne m o) _ _))
theorem coord_ratio_cast_eq_theta_ratio (o c c' m) : ((D.x o c' m / D.x o c m : S.k m) : ℂ) =
    thetaCharAtLevel M (tau2 (T m)) c' (localLift (T m) o) / thetaCharAtLevel M (tau2 (T m)) c (localLift (T m) o) := by
  rw [L.coe_div_eq_co_ratio, co_eq_theta_mul_exp (L.mem m).1, co_eq_theta_mul_exp (L.mem m).1, mul_div_mul_right _ _ (GaloisActionOnDomainPoints.ex_ne_zero _)]
theorem one2 (o) : D.x o (D.c₀ o) = 1 := funext fun m => Subtype.ext ((L.x o _ m).trans (div_self (L.ne m o)))
theorem div_base_coordinate (o c) : D.x o c / D.x o (D.c₀ o) = D.x o c := by rw [L.one2, div_one]
theorem exists_ratio_derivation_lift (tan : TangentDerivationLiftStatement g M) (δ : D.BaseDerivation) : ∃ Δ, RepresentsRatioDerivation T δ Δ := by
  have h1 : ∀ j : PreservesUpper g r M × PreservesUpper g r M, ∃ d : ℕ → ℂ, δ (germRingHom2 S.𝒰 fun m => coordinateRatio (MixedShimura2.co M (T m)) j) = germRingHom2 S.𝒰 d ∧
      (j.1.1 = none → j.2.1 = none → d = 0) := fun j => by
    by_cases h : j.1.1 = none ∧ j.2.1 = none
    · obtain ⟨⟨o, c⟩, o', c'⟩ := j
      obtain ⟨rfl, rfl⟩ : o = none ∧ o' = none := h
      refine ⟨0, (GaussianFiltrationData.derivation_eq_zero_of_mem_base_field δ ?_).trans (map_zero _).symm, fun _ _ => rfl⟩
      rw [← germ_eq_of_coe_eq (z := D.u c / D.u c') fun m => ?_, toGerm_div]
      · exact div_mem (L.constantLift.2 c) (L.constantLift.2 c')
      · have := L.ne m none
        rw [coordinateRatio, co_none_eq_theta_constant2 (L.mem m).1, co_none_eq_theta_constant2 (L.mem m).1]
        rw [co_none_eq_theta_constant2 (L.mem m).1] at this
        exact (map_div₀ (algebraMap (S.k m) ℂ) _ _).trans
          ((congrArg₂ (· / ·) (L.u c m) (L.u c' m)).trans (div_div_div_cancel_right₀ this _ _))
    · obtain ⟨d, hd⟩ := Quot.exists_rep (δ (germRingHom2 S.𝒰 fun m => coordinateRatio (MixedShimura2.co M (T m)) j))
      exact ⟨d, hd.symm, fun a b => absurd ⟨a, b⟩ h⟩
  choose d h1 h2 using h1
  obtain ⟨Δ, a, b⟩ := exists_choice_of_eventually_exists (P := fun Δ : CoordinateFamily (g + r) => Δ.IsSymm ∧ tau2 Δ = 0)
    ((tan r S.𝒰 T (fun m j => d j m) (δ.restrictScalars ℤ) L.mem h1 fun c c' m => congrFun (h2 _ rfl rfl) m).mono
      fun m ⟨Δ, p, q, t⟩ => ⟨Δ, ⟨p, q⟩, t⟩)
  refine ⟨Δ, a, fun j j' hj => ⟨d (j, j'), ?_, b.mono fun m hm => ?_⟩⟩
  · simp only [deform_at_zero]
    exact h1 (j, j')
  · simp only [deform_zero_quadratic]
    exact hm (j, j') (hj m)
variable {δ : D.BaseDerivation} {Δ : ℕ → CoordinateFamily (g + r)} (G : RepresentsRatioDerivation T δ Δ)
include G
theorem theta_ratio_mem_liftRing (o) {c₁ : LayeredIndex g M} (h : ∀ m, MixedShimura2.co M (T m) (o, c₁) ≠ 0) (c) : (fun s m =>
    thetaCharAtLevel M (tau2 (T m)) c (localLift (T m) o + s • localLift (Δ m) o) / thetaCharAtLevel M (tau2 (T m)) c₁ (localLift (T m) o + s • localLift (Δ m) o)) ∈ derivationLiftSubring δ := by
  simpa only [fun m => theta_coord_ratio_deform_eq (M := M) (L.mem m) (G.1 m) isSymm_zero] using G.2 (o, c) (o, c₁) h
theorem derivation_ratio_eq_germ (o) {c₁ : LayeredIndex g M} (h : ∀ m, MixedShimura2.co M (T m) (o, c₁) ≠ 0) (c) : δ (weightGapBound S (D.x o c / D.x o c₁)) =
    germRingHom2 S.𝒰 fun m => thetaRatioDirectionalDeriv M (tau2 (T m)) c₁ (localLift (T m) o) (localLift (Δ m) o) c := by
  have := derivation_eq_of_mem_liftRing (L.theta_ratio_mem_liftRing G o h c) (.of_forall fun m => hasDerivAt_theta_ratio (L.mem m).2 _ _ (s := 0)
    (by rw [zero_smul, add_zero]; exact L.thetaValue_ne_zero.2 (h m)) c)
  simp only [zero_smul, add_zero] at this
  exact (congrArg δ (germ_eq_of_coe_eq (L.coord_ratio_cast_eq_theta_ratio o c₁ c))).trans this
theorem derivation_coord_eq_germ_logDeriv (o c) : δ (weightGapBound S (D.x o c)) = germRingHom2 S.𝒰 fun m => thetaRatioDirectionalDeriv M (tau2 (T m)) (D.c₀ o) (localLift (T m) o) (localLift (Δ m) o) c := by
  rw [← L.derivation_ratio_eq_germ G o (L.ne · o), L.div_base_coordinate]
theorem logDeriv2 (o b) : D.SampleDomain δ o b = germRingHom2 S.𝒰 fun m => thetaRatioDirectionalDeriv M (tau2 (T m)) (D.c₀ none) 0 (localLift (Δ m) o) b := by
  simp only [GaussianFiltrationData.SampleDomain, L.derivation_coord_eq_germ_logDeriv G, fun m => L.A m o]
  exact (germ_map_sum_mul (fun c m => (D.A o b c m : ℂ)) _).symm
theorem product_theta_system (o) {c : LayeredIndex g M} (h : ∀ m, MixedShimura2.co M (T m) (o, c) ≠ 0) : D.evalCorrectionPolynomial δ o c = germRingHom2 S.𝒰 fun m =>
    thetaDirectionalDerivLogDeriv M (tau2 (T m)) c (localLift (T m) o) (localLift (Δ m) o) - thetaDirectionalDerivLogDeriv M (tau2 (T m)) (D.c₀ none) 0 (localLift (Δ m) o) := by
  rw [funext fun m => (L.aevalTower_aeval_scaled m c _ (localLift (Δ m) o) (L.thetaValue_ne_zero.2 (h m))).2, germ_map_aeval_coords, GaussianFiltrationData.evalCorrectionPolynomial, germ_eq_of_coe_eq L.ζ, funext (L.logDeriv2 G o),
    funext fun e => germ_eq_of_coe_eq (L.u e), funext fun e => germ_eq_of_coe_eq (z := D.x o e / D.x o c) (L.coord_ratio_cast_eq_theta_ratio o c e)]
theorem hFirstCond (o c) : δ (weightGapBound S (D.x o c)) = ∑ b, aeval (thetaPolynomialInputs (weightGapBound S D.ζ) (fun e => weightGapBound S (D.u e)) (fun _ => 0)
    fun e => weightGapBound S (D.x o e)) (𝒟 (D.c₀ o) c b) * D.SampleDomain δ o b := by
  rw [L.derivation_coord_eq_germ_logDeriv G, funext fun m => (L.aevalTower_aeval_scaled m _ _ (localLift (Δ m) o) (L.thetaValue_ne_zero.2 (L.ne m o))).1 c, germ_map_sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [germ_map_aeval_coords, L.logDeriv2 G, germ_eq_of_coe_eq L.ζ, funext fun e => germ_eq_of_coe_eq (L.u e),
    funext fun e => (congrArg (weightGapBound S) (L.div_base_coordinate o e)).symm.trans (germ_eq_of_coe_eq (L.coord_ratio_cast_eq_theta_ratio o _ e))]
  rfl
theorem chart_coords_mem_liftRing (o) (p : ℕ → LayeredIndex g M → ℂ) (hp : ∀ c, δ (germRingHom2 S.𝒰 (p · c)) = 0) (i) : (fun s m =>
    thetaPolynomialInputs (seq2 M) (valueRatio M (D.c₀ none) (tau2 (T m))) (p m) (fun e => thetaCharAtLevel M (tau2 (T m)) e (localLift (T m) o + s • localLift (Δ m) o) /
      thetaCharAtLevel M (tau2 (T m)) (D.c₀ o) (localLift (T m) o + s • localLift (Δ m) o)) i) ∈ derivationLiftSubring δ := by
  have a : germRingHom2 S.𝒰 (fun _ => seq2 M) ∈ D.k₀ := by rw [← germ_eq_of_coe_eq L.ζ]; exact L.constantLift.1
  have b : ∀ e, germRingHom2 S.𝒰 (fun m => valueRatio M (D.c₀ none) (tau2 (T m)) e) ∈ D.k₀ := fun e => by
    rw [← germ_eq_of_coe_eq (L.u e)]; exact L.constantLift.2 e
  exact coord_tuple_mem_liftRing (GaussianFiltrationData.derivation_eq_zero_of_mem_base_field δ a) (fun e => ⟨GaussianFiltrationData.derivation_eq_zero_of_mem_base_field δ (b e), GaussianFiltrationData.derivation_eq_zero_of_mem_base_field δ (inv_mem (b e))⟩) hp (L.theta_ratio_mem_liftRing G o (L.ne · o)) i
theorem hSum8 (h0 : ∀ o b, δ (D.SampleDomain δ o b) = 0) (o) {c : LayeredIndex g M} (h : ∀ m, MixedShimura2.co M (T m) (o, c) ≠ 0) :
    δ (D.germ_log_derivative δ (D.x o c)) = D.evalCorrectionPolynomial δ o c - D.evalCorrectionPolynomial δ o (D.c₀ o) := by
  have t := mul_mem (L.theta_ratio_mem_liftRing G o h (D.c₀ o)) (sum_mem (t := Finset.univ) fun b _ => mul_mem
    (aeval_mem_liftRing (L.chart_coords_mem_liftRing G o 0 fun _ => map_zero δ) (𝒟 (D.c₀ o) c b)) (const_mem_liftRing (L.logDeriv2 G o b ▸ h0 o b)))
  have z : ∀ m {c : LayeredIndex g M}, MixedShimura2.co M (T m) (o, c) ≠ 0 → thetaCharAtLevel M (tau2 (T m)) c (localLift (T m) o + (0 : ℂ) • localLift (Δ m) o) ≠ 0 :=
    fun m c h => by rw [zero_smul, add_zero]; exact L.thetaValue_ne_zero.2 h
  have := derivation_eq_of_mem_liftRing t (.of_forall fun m => ((hasDerivAt_logDeriv_theta (L.mem m).2 _ _ (z m (h m))).sub
    (hasDerivAt_logDeriv_theta (L.mem m).2 _ _ (z m (L.ne m o)))).congr_of_eventuallyEq (by
      filter_upwards [eventually_ne_zero_along_line (L.mem m).2 _ (localLift (Δ m) o) (L.thetaValue_ne_zero.2 (h m)),
        eventually_ne_zero_along_line (L.mem m).2 _ (localLift (Δ m) o) (L.thetaValue_ne_zero.2 (L.ne m o))] with s a b
      refine Eq.trans ?_ (ratio_inv_mul_deriv_eq_sub (L.mem m).2 _ _ b a)
      simp only [Pi.mul_apply, Finset.sum_apply, inv_div]
      exact congrArg (_ * ·) ((L.aevalTower_aeval_scaled m _ _ _ b).1 c).symm))
  rw [L.product_theta_system G o h, L.product_theta_system G o (L.ne · o), ← map_sub, GaussianFiltrationData.germ_log_derivative, L.derivation_coord_eq_germ_logDeriv G, ← L.div_base_coordinate o c,
    germ_eq_of_coe_eq (z := D.x o c / D.x o (D.c₀ o)) (L.coord_ratio_cast_eq_theta_ratio o _ c), ← germ_map_inv, ← map_mul]
  refine (congrArg δ (congrArg _ (funext fun m => ?_))).trans (this.trans (congrArg _ (funext fun m => ?_)))
  · simp only [Pi.mul_apply, Finset.sum_apply, Pi.inv_apply, inv_div, zero_smul, add_zero]
    exact congrArg (_ * ·) ((L.aevalTower_aeval_scaled m _ _ _ (L.thetaValue_ne_zero.2 (L.ne m o))).1 c)
  · simp only [Pi.sub_apply, zero_smul, add_zero]
    exact (sub_sub_sub_cancel_right _ _ _).symm
theorem germ_log_derivative (χ) : D.germ_log_derivative δ (D.l χ) = ∑ o, D.e χ o * germRingHom2 S.𝒰 fun m =>
    correctedThetaLogDeriv M (T m) (Δ m) (D.c₀ o) o 0 0 - correctedThetaLogDeriv M (T m) (Δ m) (D.c₀ none) none 0 0 := by
  have e : weightGapBound S (D.l χ) = 1 * ∏ o, germRingHom2 S.𝒰
      (fun m => MixedShimura2.co M (T m) (o, D.c₀ o) / MixedShimura2.co M (T m) (none, D.c₀ none)) ^ D.e χ o := by
    simp only [one_mul, ← germ_map_zpow, ← map_prod]
    exact germ_eq_of_coe_eq fun m => (L.l χ m).trans ((prod_div_zpow_of_sum_eq_zero _ _ (L.sum χ) (L.ne m none)).symm.trans (by rw [Finset.prod_apply]; rfl))
  have n : ∀ o, germRingHom2 S.𝒰 (fun m => MixedShimura2.co M (T m) (o, D.c₀ o) / MixedShimura2.co M (T m) (none, D.c₀ none)) ≠ 0 := fun o =>
    germ_ne_zero_of_forall_ne_zero fun m => div_ne_zero (L.ne m o) (L.ne m none)
  rw [GaussianFiltrationData.germ_log_derivative, e, log_deriv_mul_prod_zpow δ _ _ _ n one_ne_zero, δ.map_one_eq_zero, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun o _ => congrArg (_ * ·) ?_
  have a : ∀ m o, HasDerivAt (fun s => MixedShimura2.co M (arithmetic_action_preserves_curve (T m) (Δ m) 0 s) (o, D.c₀ o)) _ 0 := fun m o =>
    hasDerivAt_theta_coord_deform (L.mem m) (G.1 m) isSymm_zero (by rw [zero_smul, add_zero]; exact L.thetaValue_ne_zero.2 (L.ne m o))
  have := derivation_eq_of_mem_liftRing (G.2 (o, D.c₀ o) (none, D.c₀ none) (L.ne · none))
    (.of_forall fun m => (a m o).div (a m none) (by rw [deform_at_zero]; exact L.ne m none))
  simp only [deform_at_zero] at this
  rw [this, inv_mul_eq_iff_eq_mul₀ (n o), ← map_mul]
  refine congrArg _ (funext fun m => ?_)
  have := L.ne m none
  simp only [Pi.mul_apply, correctedThetaLogDeriv, mul_zero, zero_mul]
  field_simp
end shareChannel

end MixedShimura2.Special2.ResidueBox
