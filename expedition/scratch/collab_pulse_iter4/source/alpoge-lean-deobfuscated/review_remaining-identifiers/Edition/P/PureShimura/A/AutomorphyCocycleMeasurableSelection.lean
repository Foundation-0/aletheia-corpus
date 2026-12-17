/- Reading edition
Proves cocycle normalization identities and builds bounded measurable functions from
automorphy-factor quotients, then combines Bergman kernel and projection hypotheses to
establish an analytic approximation theorem.
-/

import P.PureShimura.S.SymmetricDomainChartConstruction

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HolomorphicDomainCharts
open Matrix Complex Metric Filter Topology
open W (FrameworkConditions norm2 approxClosure IsTrivialOn FormAlgebra IsCoveringData UniformApproximationBound2)
open SubdataAndModularForms (hPolar domainSeparation realScaledPeriod HasPairedFlagTransfer ModelDimensionFormula QuadraticFieldExtensionBound NumericalBounds RankStatement LocalIntegrality2 FiberDegreeConstancy hasGraphSizeBound)
open EntrywiseAnalyticAt (hasFamilySizeWithAdvice blockMinGram ProjectiveThetaImageInvariance)
variable {D : Datum2}

theorem average_bound {S : Set ℂ} {m w : ℂ} {δ : ℝ} (hn : S.Nonempty) (hm : m ≠ 0) (h : ∀ b ∈ S, ‖b‖ ≤ 2⁻¹ ∧ ‖b * m - w‖ ≤ δ) :
    ‖selectionMatrix S * m - w‖ ≤ 2 * δ := by
  have e : ∀ b, ‖b - w / m‖ * ‖m‖ = ‖b * m - w‖ := fun b => by rw [← norm_mul, sub_mul, div_mul_cancel₀ _ hm]
  have := norm_complexClampedSup_sub_le (w := w / m) (δ := δ / ‖m‖) hn fun b hb =>
    ⟨(h b hb).1, (le_div_iff₀ (norm_pos_iff.2 hm)).2 (e b ▸ (h b hb).2)⟩
  rwa [← mul_div_assoc, le_div_iff₀ (norm_pos_iff.2 hm), e] at this

section
variable {G X : Type} [Group G] [TopologicalSpace G] [MulAction G X] {e : ℕ} {d : Fin 2 → ℕ} {S : SubFamily G X e d}
  {j : G → X → ℂ} {w : X → ℝ} (J : S.FiniteCoords j w)
include J
theorem SubFamily.FiniteCoords.one2 (x : X) : j 1 x = 1 := mul_left_cancel₀ (J.discriminant_ne_zero_of_adjoint 1 x) (by simpa using (J.mul 1 1 x).symm)
theorem SubFamily.FiniteCoords.inv2 (g : G) (x : X) : j g⁻¹ (g • x) = (j g x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← J.mul, inv_mul_cancel, J.one2])
theorem SubFamily.FiniteCoords.norm2 (g : G) (v : ℂ) (k : ℕ) : ‖v‖ * √(w (g • S.y) ^ k) = ‖v / j g S.y ^ k‖ := by
  have a : w S.y = 1 := le_antisymm (J.w0 _).2.1 (by simpa [S.q_self] using (J.w0 S.y).2.2)
  rw [eq_inv_of_mul_eq_one_left ((J.hProd5 g S.y).trans a), inv_pow, ← pow_mul, mul_comm 2, pow_mul, Real.sqrt_inv,
    Real.sqrt_sq (by positivity), norm_div, norm_pow, div_eq_mul_inv]
end

theorem squareInterp {gp : QuadraticFieldExtensionBound} {e : ℕ} {d : Fin 2 → ℕ} {S : SubFamily (integralSubmonoid gp D) D.X e d} (hy : S.y = hyPos D) (hq : ∀ x z, S.q x z = √(domainSeparation D x z))
    (J : S.FiniteCoords (fun g x => realScaledPeriod D g x) fun x => blockMinGram D x) {ι : Type} (l : ι → SquareMatrix D.n ℝ) (f : ι → Vec2 D.n ℝ → ℂ) (k : ℕ) (r : ℝ)
    (B : ℂ) : ∃ Φ : hasGraphSizeBound D.n → ℂ, Measurable Φ ∧ (∀ g, ‖Φ g‖ ≤ 1) ∧ ∀ g : integralSubmonoid gp D, Φ g.1 = selectionMatrix {b | ∃ (a : ι) (x : D.X),
      (g • x).1 ∈ IsTrivialOn D (l a) ∧ S.q S.y x < r ∧ f a (g • x).1 / realScaledPeriod D g x ^ k / B = b} := by
  let orbitSet : hasGraphSizeBound D.n → Set ℂ := fun g => {b | ∃ p : {p : ι × D.X // p.2.1 ∈ IsTrivialOn D (l p.1)},
    g ∈ {g : hasGraphSizeBound D.n | √(domainSeparation D D.y₀ (of g *ᵥ p.1.2.1)) < r} ∧ f p.1.1 p.1.2 * realScaledPeriod D (of g) p.1.2 ^ k / B = b}
  have co : Continuous (of : hasGraphSizeBound D.n → SquareMatrix D.n ℝ) := continuous_id
  refine ⟨fun g => selectionMatrix (orbitSet fun i j => (of g)⁻¹ i j), (measurable_complexClampedSup (fun p => by
      have := (co.matrix_mulVec (continuous_const (y := p.1.2.1))).sub (continuous_const (y := D.y₀))
      exact isOpen_lt (this.dotProduct (continuous_const.matrix_mulVec this)).sqrt continuous_const) fun p =>
      (continuous_const.mul (((((continuous_const.matrix_mul (co.matrix_map continuous_ofReal)).matrix_mul
        continuous_const).matrix_mul continuous_const).add continuous_const).matrix_det.pow k)).div_const B).comp measurable_inv2,
    fun _ => norm_complexClampedSup_le_one _, fun g => ?_⟩
  have hInvEntries : (fun i j => (of g.1)⁻¹ i j : hasGraphSizeBound D.n) = (g⁻¹).1 := rfl
  refine (congrArg (fun m => selectionMatrix (orbitSet m)) hInvEntries).trans (congrArg selectionMatrix (Set.ext fun b => ?_))
  have e1 : ∀ x : D.X, √(domainSeparation D D.y₀ (of (g⁻¹).1 *ᵥ (g • x).1)) = S.q S.y x := fun x => by
    rw [hq, hy]; exact congrArg (fun z : D.X => √(domainSeparation D D.y₀ z)) (inv_smul_smul g x)
  have e2 : ∀ a (x : D.X), f a (g • x).1 * realScaledPeriod D (of (g⁻¹).1) (g • x).1 ^ k = f a (g • x).1 / realScaledPeriod D g x ^ k := fun a x => by
    rw [div_eq_mul_inv, ← inv_pow]; exact congrArg (_ * · ^ k) (J.inv2 g x)
  refine ⟨fun ⟨⟨⟨a, x⟩, hx⟩, p, q⟩ => ?_, fun ⟨a, x, hx, p, q⟩ =>
    ⟨⟨(a, g • x), hx⟩, (e1 x).trans_lt p, (congrArg (· / B) (e2 a x)).trans q⟩⟩
  obtain ⟨x, rfl⟩ : ∃ z, x = g • z := ⟨g⁻¹ • x, by simp⟩
  exact ⟨a, x, hx, (e1 x).symm.trans_lt p, (congrArg (· / B) (e2 a x)).symm.trans q⟩

theorem uniform_approximation_bound (cn : ProjectiveThetaImageInvariance) (tr : HasPairedFlagTransfer) (hkLe3 : ModelDimensionFormula) (gp : QuadraticFieldExtensionBound) (nu : NumericalBounds) (cl : RankStatement) (ap : LocalIntegrality2) (pr : FiberDegreeConstancy) : UniformApproximationBound2 :=
    fun D t η h1 h2 hη => by
  obtain ⟨e, d, S, μ, hy, hq, hN, hΛ, hA, hl, J, -⟩ :=
    toFamily2 tr hkLe3 gp nu cl (t := t) ⟨fun i => ⟨(h1 i).1, (h1 i).2.1, (h1 i).2.2, (hyPos D).2⟩, h2⟩
  replace J := J cn
  obtain ⟨C, hC⟩ := pr D
  obtain ⟨B, hB⟩ : ∃ B : ℂ, ‖B‖ = 2 * Real.exp S.c := ⟨(2 * Real.exp S.c : ℝ), Complex.norm_of_nonneg (by positivity)⟩
  have hTwoLeNormB : 2 ≤ ‖B‖ := by linarith [Real.one_le_exp S.coe_coeff_ne_zero.le]
  have hNormBPos : 0 < ‖B‖ := by linarith
  have hBNeZero := norm_pos_iff.1 hNormBPos
  obtain ⟨R, c₁, hR⟩ := hC (1 / 8 / ‖B‖) (by positivity)
  obtain ⟨δ, δ0, hδ⟩ := J.fin ap hη (R := |R| + 1) (by positivity) (ε := 1 / 12) (by norm_num)
  obtain ⟨c₂, h₂⟩ := exists_inv_sq_seq hδ
  refine ⟨max (max c₁ c₂) ⌈C * ‖B‖⌉₊, fun k hk Γ Ω ι _ s l K f W hΓ _ hγ hf hK => ?_⟩
  rw [max_le_iff, max_le_iff] at hk
  obtain ⟨τ, t0, hτ, hTauProp, hKEq⟩ := h₂ k hk.1.2
  rw [hKEq] at W
  have hSmulY : ∀ g : integralSubmonoid gp D, (g • S.y).1 = g.1 *ᵥ D.y₀ := fun g => by rw [hy]; rfl
  have H := hτ k hTauProp {x | x.1 ∈ Ω} ι s (fun a => {x | x.1 ∈ IsTrivialOn D (l a)}) (fun a g => l a * g.1 = g.1 * t (s a)) (fun a x => f a x)
    ⟨fun a g hg x => (smul_up_eq_self g hg x).trans (hΛ _ _).symm,
      fun a x hx => let ⟨h, m, e, c⟩ := W.cls a x hx; ⟨⟨h, m⟩, Subtype.ext ((hSmulY _).trans e), c⟩,
      fun h hh i => by
        obtain ⟨a, rfl, u, m, n, c⟩ := W.den h.1 h.2 (hSmulY h ▸ hh) i
        exact ⟨a, rfl, ⟨u, m⟩, (hN _ _).2 n, c⟩,
      fun h hh a b hAEq hBEq u hu v hVMem fa fb x hx q => by
        rw [hq, hSmulY] at q
        obtain ⟨z, hZTrace, hZGram, hZRatio⟩ := W.rational_point_approximation_holds h.1 h.2 (hSmulY h ▸ hh) a b hAEq hBEq ⟨u, u.2, (hN _ _).1 hu, by rw [← hAEq]; exact fa⟩
          ⟨v, v.2, (hN _ _).1 hVMem, by rw [← hBEq]; exact fb⟩ x.1 hx ⟨x.2, (Real.sqrt_le_iff.1 q).2⟩
        exact ⟨⟨z, hZGram⟩, W.sub a b hZTrace, by rw [hq]; exact Real.sqrt_le_iff.2 ⟨sq_nonneg τ, hZRatio⟩, hK a b z hZTrace⟩,
      fun a => hl _ (hf a).1⟩ fun a x hx => by
      have := pow_le_one₀ (n := 2) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) ((hf a).2 x hx)
      rwa [mul_pow, Real.sq_sqrt (pow_nonneg (J.w0 x).1.le k)] at this
  obtain ⟨Φ, m1, hPhiBound, hPhiProperty⟩ := squareInterp hy hq J l f k (δ * τ) B
  obtain ⟨u, ⟨u0, u1, hUBound⟩, hLeMul⟩ := hR k hk.1.1 Φ m1 hPhiBound
  refine ⟨fun y => u y * B, ⟨_, u1.mul_const B, fun y m => congrArg (· * B) (hUBound y m)⟩, fun y m => ⟨?_, fun γ n => ?_⟩,
    fun a y m hYCondition => ?_⟩
  · obtain ⟨g, e⟩ := S.tr ⟨y, m⟩
    have := mul_le_mul_of_nonneg_right (hLeMul g.1 g.2).1 hNormBPos.le
    rw [← hSmulY, e] at this
    refine le_trans (le_of_eq ?_) (this.trans ((Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))))
    simp only [norm2, norm_mul]; ring
  · let γ' : integralSubmonoid gp D := ⟨γ.1, (hΓ γ n).1⟩
    have key : ∀ a (g : integralSubmonoid gp D) (x : D.X), (((γ' * g) • x).1 ∈ IsTrivialOn D (l ((⟨γ, n⟩ : Γ) • a)) ↔ (g • x).1 ∈ IsTrivialOn D (l a)) ∧
        ((g • x).1 ∈ IsTrivialOn D (l a) → f ((⟨γ, n⟩ : Γ) • a) ((γ' * g) • x).1 / realScaledPeriod D (γ' * g).1 x ^ k =
          f a (g • x).1 / realScaledPeriod D g x ^ k) := fun a g x => by
      obtain ⟨-, p, q⟩ := hγ ⟨γ, n⟩ a
      rw [mul_smul, show realScaledPeriod D (γ' * g).1 x = _ from J.mul γ' g x, mul_pow]
      exact ⟨smul_up_eq_self γ' p _, fun h => (congrArg (· / _) (q _ h)).trans (mul_div_mul_left _ _ (pow_ne_zero k (J.discriminant_ne_zero_of_adjoint γ' (g • x))))⟩
    have := (hLeMul γ.1 γ'.2).2.1 (fun g hgMem => (hPhiProperty (γ' * ⟨g, hgMem⟩)).trans ((hPhiProperty ⟨g, hgMem⟩).trans (congrArg selectionMatrix ?_)).symm) y m
    · exact (congrArg (· * B) this).trans (mul_assoc _ _ _)
    · refine Set.ext fun b => ⟨fun ⟨a, x, p, q, r⟩ => ⟨_, x, (key a _ x).1.2 p, q, by rw [(key a _ x).2 p, r]⟩,
        fun ⟨a, x, p, q, r⟩ => ?_⟩
      obtain ⟨a, rfl⟩ : ∃ a', a = (⟨γ, n⟩ : Γ) • a' := ⟨(⟨γ, n⟩ : Γ)⁻¹ • a, by simp⟩
      have p' := (key a _ x).1.1 p
      exact ⟨a, x, p', q, by rw [← (key a _ x).2 p', r]⟩
  · obtain ⟨g, e⟩ := S.tr ⟨y, m.1⟩
    obtain rfl : (g • S.y).1 = y := congrArg Subtype.val e
    obtain ⟨φ, p1, p2⟩ := H g fun x hx => hYCondition x ⟨x.2, (Real.sqrt_le_iff.1 (hq _ _ ▸ hx)).2⟩
    have lt : ∀ x : D.X, k * domainSeparation D D.y₀ x < R → S.q S.y x < (|R| + 1) * τ := fun x h => by
      rw [hq, hy]
      refine (Real.sqrt_lt' (by positivity)).2 (show domainSeparation D D.y₀ x < _ from ?_)
      have a1 := mul_lt_mul_of_pos_right h (pow_pos t0 2)
      rw [mul_right_comm, hTauProp, one_mul] at a1
      rw [mul_pow]
      exact a1.trans_le (mul_le_mul_of_nonneg_right (by nlinarith [le_abs_self R, abs_nonneg R]) (sq_nonneg τ))
    have hPhiBound2 := (hLeMul g.1 g.2).2.2 (fun x => φ (μ (D.co D.y₀ x)) / B) (2 * (1 / 12 / ‖B‖)) ⟨fun ξ => φ (μ ξ) * B⁻¹,
      (p1.comp μ.differentiableOn (by
        rintro _ ⟨x, ⟨a1, a2⟩, rfl⟩; exact ⟨⟨x, a1⟩, lt _ a2, hA _⟩)).mul_const _, fun _ _ => div_eq_mul_inv _ _⟩ fun g' m' h' => by
      obtain ⟨⟨a, x, cartanForm_map_one, complement_mul_add⟩, hGMem⟩ := p2 ⟨g', m'⟩ (lt _ (by rwa [hSmulY]))
      rw [show Φ (g.1 * g' : SquareMatrix D.n ℝ) = _ from hPhiProperty (g * ⟨g', m'⟩)]
      refine average_bound ⟨_, a, x, cartanForm_map_one, complement_mul_add, rfl⟩ (pow_ne_zero k (J.discriminant_ne_zero_of_adjoint ⟨g', m'⟩ (hyPos D))) ?_
      rintro _ ⟨a, x, cartanForm_map_one, complement_mul_add, rfl⟩
      obtain ⟨hDefFirst, hYEq⟩ := hGMem a x cartanForm_map_one complement_mul_add
      rw [hA, hSmulY, hy] at hYEq
      refine ⟨by rw [norm_div, div_le_iff₀ hNormBPos]; linarith, ?_⟩
      rw [div_mul_eq_mul_div, ← sub_div, norm_div]
      exact div_le_div_of_nonneg_right hYEq hNormBPos.le
    have hBasePointEstimate := ((p2 1 (by rw [one_smul, S.q_self]; positivity)).2 a S.y (by rwa [mul_one]) (by rw [S.q_self]; positivity)).2
    have hTransLe := (J.norm2 g (f a (g • S.y).1) k).symm.trans_le ((hf a).2 _ m)
    refine (J.norm2 g _ k).trans_le ?_
    rw [show realScaledPeriod D (1 : integralSubmonoid gp D).1 S.y = 1 from J.one2 _, one_pow, mul_one, mul_one, one_smul, hA] at hBasePointEstimate
    rw [← hSmulY, show D.y₀ = S.y.1 from (congrArg Subtype.val hy).symm] at hPhiBound2
    rw [show D.y₀ = S.y.1 from (congrArg Subtype.val hy).symm] at hBasePointEstimate
    simp only [Pi.sub_apply]
    generalize φ _ = P, realScaledPeriod D g.1 S.y.1 ^ k = m, f a _ = F, u _ = U at *
    have hNormPDivBLeOne : ‖P / B‖ ≤ 1 := by
      rw [norm_div, div_le_one hNormBPos]
      linarith [norm_sub_norm_le P (F / m), norm_sub_rev P (F / m)]
    have hApproxBound : ‖U / m - P / B‖ ≤ 5 / 12 / ‖B‖ := hPhiBound2.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl hNormPDivBLeOne) (by positivity))).trans (le_of_eq (by ring)))
    rw [le_div_iff₀ hNormBPos, ← norm_mul, sub_mul, div_mul_cancel₀ _ hBNeZero, div_mul_eq_mul_div] at hApproxBound
    rw [sub_div]
    linarith [norm_sub_le_norm_sub_add_norm_sub (U * B / m) P (F / m), norm_sub_rev P (F / m)]
end PureShimura2.HolomorphicDomainCharts
