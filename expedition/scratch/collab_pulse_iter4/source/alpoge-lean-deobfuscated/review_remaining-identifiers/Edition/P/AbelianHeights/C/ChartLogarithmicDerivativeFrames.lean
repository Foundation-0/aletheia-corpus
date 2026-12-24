/- Reading edition
Relate finite places of the algebraic closure of ℚ to primes of a
number field. Extend a smooth frame to the compositum and bound the
Kähler differentials of every element of the resulting valuation ring.
-/

module
public import P.AbelianHeights.V.ValuationFromSmoothValuationSubalgebra
public import P.AbelianHeights.D.DiscreteValuationViaFormalSmoothness
public import P.AbelianHeights.P.PlaceValuationSubringCharacterization
public import P.AbelianHeights.P.PlaceOrderArithmetic

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Dual

open NumberField IsDedekindDomain Neron2
open scoped NNReal

namespace ExistsAbovePlace

section Auxiliary46

variable {F : Type} [Field F] [Algebra AlgebraicNumbers3 F] {g : ℕ}

def HasBoundedDifferential (v : Valuation F ℝ≥0) (T : Fin g → F) (f : F) : Prop :=
  ∃ a : Fin g → F, (∀ i, v (a i) ≤ 1) ∧
    KaehlerDifferential.D AlgebraicNumbers3 F f = ∑ i, a i • KaehlerDifferential.D AlgebraicNumbers3 F (T i)

theorem hasBoundedDifferential_const (v : Valuation F ℝ≥0) (T : Fin g → F) (c : AlgebraicNumbers3) :
    HasBoundedDifferential v T (algebraMap AlgebraicNumbers3 F c) :=
  ⟨0, fun _ => by simp, by simp⟩

variable {v : Valuation F ℝ≥0} {T : Fin g → F} {x y : F}

theorem HasBoundedDifferential.add (hx : HasBoundedDifferential v T x) (hy : HasBoundedDifferential v T y) : HasBoundedDifferential v T (x + y) := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  refine ⟨a + b, fun i => (Valuation.map_add _ _ _).trans (max_le (ha i) (hb i)), ?_⟩
  rw [map_add, hxa, hyb, ← Finset.sum_add_distrib]
  simp only [Pi.add_apply, add_smul]

theorem HasBoundedDifferential.mul (hx : HasBoundedDifferential v T x) (hy : HasBoundedDifferential v T y) (hx1 : v x ≤ 1) (hy1 : v y ≤ 1) :
    HasBoundedDifferential v T (x * y) := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  refine ⟨fun i => x * b i + y * a i, fun i => (Valuation.map_add _ _ _).trans (max_le ?_ ?_), ?_⟩
  · rw [map_mul]; exact mul_le_one' hx1 (hb i)
  · rw [map_mul]; exact mul_le_one' hy1 (ha i)
  · rw [Derivation.leibniz, hxa, hyb, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    simp only [smul_smul, add_smul]

theorem HasBoundedDifferential.inv2 (hx : HasBoundedDifferential v T x) (h1 : v x = 1) : HasBoundedDifferential v T x⁻¹ := by
  obtain ⟨a, ha, hxa⟩ := hx
  refine ⟨fun i => -x⁻¹ ^ 2 * a i, fun i => ?_, ?_⟩
  · rw [map_mul, Valuation.map_neg, map_pow, map_inv₀, h1, inv_one, one_pow, one_mul]
    exact ha i
  · rw [Derivation.leibniz_inv, hxa, Finset.smul_sum]
    simp only [smul_smul]

theorem hasBoundedDifferential_of_chart {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {a : L →+* AlgebraicNumbers3}
    {ψ : K →+* F} (hCompat54 : IsScalarExtensionCompositum a ψ) {w : HeightOneSpectrum (𝓞 L)} {O : Subalgebra (𝓞 L) K}
    {T : Fin g → K} (hch : IsSmoothFrameAbove w O T) (hWitness : ∀ z ∈ O, v (ψ z) ≤ 1) {z : K} (hz : z ∈ O) :
    HasBoundedDifferential v (ψ ∘ T) (ψ z) := by
  obtain ⟨c, hc, hD⟩ := hch.span z hz
  letI : Algebra L AlgebraicNumbers3 := a.toAlgebra
  letI : Algebra K F := ψ.toAlgebra
  letI : Algebra L F := (ψ.comp (algebraMap L K)).toAlgebra
  haveI : IsScalarTower L K F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L AlgebraicNumbers3 F := IsScalarTower.of_algebraMap_eq fun y => RingHom.congr_fun hCompat54.1 y
  exact ⟨fun i => ψ (c i), fun i => hWitness _ (hc i),
    faltingsComparisonAssembly.D_relation_base_change (L₄ := AlgebraicNumbers3) (Omega2 := F) T z c hD⟩

end Auxiliary46

section Constants

theorem valuation_algebraic_int_le_one (s : FinitePlace5) {L : Type} [Field L] [NumberField L] (a : L →+* AlgebraicNumbers3) (r : 𝓞 L) :
    s.v (a r) ≤ 1 := by
  have hint : IsIntegral ℤ (a r) := (RingOfIntegers.isIntegral_coe r).map a.toIntAlgHom
  exact (Valuation.integer.integers s.v).mem_of_integral (hint.tower_top (A := s.v.integer))

theorem lt_one_iff_not_inv_le_one2 {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (u : Valuation K Γ)
    {x : K} (hx : x ≠ 0) : u x < 1 ↔ ¬ u x⁻¹ ≤ 1 := by
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff u).2 hx)), not_le]

theorem lt_one_iff_place_lt_one {s : FinitePlace5} {L : Type} [Field L] [NumberField L] {a : L →+* AlgebraicNumbers3}
    {w : HeightOneSpectrum (𝓞 L)} (hw : s.RationalPairAbove a w) (c : L) : s.v (a c) < 1 ↔ w.valuation L c < 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [lt_one_iff_not_inv_le_one2 _ ((map_ne_zero a).2 hc), lt_one_iff_not_inv_le_one2 _ hc, ← map_inv₀, hw]

theorem exists_rational_pair_above_le (s : FinitePlace5) {L : Type} [Field L] [NumberField L] (a : L →+* AlgebraicNumbers3) :
    ∃ w : HeightOneSpectrum (𝓞 L), s.RationalPairAbove a w := by
  classical
  let f : 𝓞 L →+* AlgebraicNumbers3 := a.comp (algebraMap (𝓞 L) L)
  have hle : ∀ r, s.v (f r) ≤ 1 := valuation_algebraic_int_le_one s a
  let P : Ideal (𝓞 L) :=
    { carrier := {r | s.v (f r) < 1}
      add_mem' := fun {x y} (hx : s.v (f x) < 1) (hy : s.v (f y) < 1) => show s.v (f (x + y)) < 1 by
        rw [map_add]; exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)
      zero_mem' := show s.v (f 0) < 1 by simp
      smul_mem' := fun c x (hx : s.v (f x) < 1) => show s.v (f (c * x)) < 1 by
        rw [map_mul, map_mul]; exact (mul_le_of_le_one_left' (hle c)).trans_lt hx }
  have hmem : ∀ r, r ∈ P ↔ s.v (f r) < 1 := fun _ => Iff.rfl
  have hP : P.IsPrime := by
    refine ⟨fun h => ?_, fun {x y} hxy => ?_⟩
    · have h1 := (hmem 1).1 (h ▸ Submodule.mem_top)
      simp at h1
    · by_contra hNonzero
      simp only [not_or, hmem, not_lt] at hNonzero
      have h2 := (hmem _).1 hxy
      rw [map_mul, map_mul, le_antisymm (hle x) hNonzero.1, le_antisymm (hle y) hNonzero.2, one_mul] at h2
      exact lt_irrefl _ h2
  have hp : (s.p : AlgebraicNumbers3) ≠ 0 := Nat.cast_ne_zero.2 s.prime.ne_zero
  have hNonzero : P ≠ ⊥ := by
    intro h
    have hpP : (s.p : 𝓞 L) ∈ P := (hmem _).2 (by rw [map_natCast]; exact s.lt)
    rw [h, Ideal.mem_bot] at hpP
    have := congrArg f hpP
    rw [map_natCast, map_zero] at this
    exact hp this
  let w : HeightOneSpectrum (𝓞 L) := ⟨P, hP, hNonzero⟩
  refine ⟨w, fun c => ?_⟩
  have key := chartBaseChangeStable.valuation_subring_eq_place_ring L w (s.v.comap a).valuationSubring (fun r => hle r)
    (fun r hr x hx h1 => by
      have h2 : s.v (a ((r : L) * x)) < 1 := by
        rw [map_mul, map_mul]
        exact mul_lt_one_of_lt_of_le ((hmem r).1 hr) hx
      rw [h1, map_one, map_one] at h2
      exact lt_irrefl _ h2) c
  exact key

theorem isAbovePlace_of_rational_pairs {s : FinitePlace5} {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L'] {a : L →+* AlgebraicNumbers3} {a' : L' →+* AlgebraicNumbers3} (hb : a'.comp (algebraMap L L') = a)
    {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')} (hw : s.RationalPairAbove a w) (hw' : s.RationalPairAbove a' w') :
    IsAbovePlace2 w w' := fun c => by
  rw [← lt_one_iff_place_lt_one hw', ← lt_one_iff_place_lt_one hw, ← RingHom.comp_apply, hb]

theorem qbar_isAlgebraic_over {L : Type} [Field L] [NumberField L] (a : L →+* AlgebraicNumbers3) :
    (letI := a.toAlgebra; Algebra.IsAlgebraic L AlgebraicNumbers3) := by
  letI := a.toAlgebra
  haveI : IsScalarTower ℚ L AlgebraicNumbers3 := IsScalarTower.of_algebraMap_eq fun q =>
    RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ AlgebraicNumbers3) (a.comp (algebraMap ℚ L))) q
  exact Algebra.IsAlgebraic.tower_top (K := ℚ) L

end Constants

end ExistsAbovePlace

open ExistsAbovePlace in
theorem chart_frame_of_hypotheses (hA : SmoothValuationExtension) (hB : CompositumValuationDiscrete) : idealDescentStep := by
  intro _ hValExt _ hNormAux hFiber L K F _ _ _ _ _ _ a ψ hCompat54 g s w O T hSwap hch hTransBasis
  classical
  obtain ⟨wK, hwK, hwKSpec⟩ := hA L K w O (s.v.comap a) hch.smooth hch.above fun c => hSwap c
  obtain ⟨v, hvc, hvSpec⟩ := hValExt L AlgebraicNumbers3 K F a (algebraMap L K) (algebraMap AlgebraicNumbers3 F) ψ s.v wK hCompat54
    (qbar_isAlgebraic_over a) fun x => (hwKSpec x).symm
  have hvIff : ∀ x, v (ψ x) ≤ 1 ↔ x ∈ O := fun x => by rw [hvSpec]; exact hwK x
  obtain ⟨hfin, hFiberSpec⟩ := hFiber L K F a ψ hCompat54
  have hLevelAux : ∀ S : Finset F, ∃ (K₁ : Subfield F) (π : AlgebraicNumbers3), (S : Set F) ⊆ K₁ ∧
      algebraMap AlgebraicNumbers3 F π ∈ K₁ ∧ π ≠ 0 ∧ s.v π < 1 ∧ (∀ x ∈ K₁, x ≠ 0 → ∃ n : ℤ, v x = s.v π ^ n) ∧
      ∀ x ∈ K₁, v x ≤ 1 → HasBoundedDifferential v (ψ ∘ T) x := by
    intro S
    obtain ⟨L₁, hL₁, -, hra, hS⟩ := hfin S ∅
    haveI : FiniteDimensional ℚ L₁ := hL₁
    haveI : NumberField L₁ := ⟨⟩
    let b : L →+* L₁ := a.codRestrict L₁ fun x => hra ⟨x, rfl⟩
    let a' : L₁ →+* AlgebraicNumbers3 := algebraMap L₁ AlgebraicNumbers3
    have hab : a'.comp b = a := RingHom.ext fun _ => rfl
    obtain ⟨⟨K', _, _, _, hK'⟩, hAdj⟩ := hFiberSpec L₁ b a' hab
    obtain ⟨ψ', hPsiComp, hPsiAlg, hrange⟩ := hAdj K' hK'
    obtain ⟨w', hw'⟩ := exists_rational_pair_above_le s a'
    letI : Algebra L L₁ := b.toAlgebra
    have hRel : IsAbovePlace2 w w' := isAbovePlace_of_rational_pairs hab hSwap hw'
    have hvComp : ∀ x : K, v (ψ' (algebraMap K K' x)) = v (ψ x) := fun x => by
      rw [← RingHom.comp_apply, hPsiAlg]
    have hvL1 : ∀ c : L₁, v (ψ' (algebraMap L₁ K' c)) = s.v (a' c) := fun c => by
      rw [← RingHom.comp_apply, hPsiComp.1, RingHom.comp_apply, hvc]
    obtain ⟨r, hr1, hExists25, hValRingFrac⟩ := hB L K L₁ K' w w' O (v.comap ψ') hch.smooth hch.above hK' hRel
      (fun x => by rw [Valuation.comap_apply, hvComp]; exact hvIff x)
      (fun c => by rw [Valuation.comap_apply, hvL1]; exact hw' c)
    rw [Valuation.comap_apply, hvL1] at hr1
    simp only [Valuation.comap_apply, hvL1] at hExists25
    have hr0 : a' (r : L₁) ≠ 0 := by
      intro h0
      have hp : (s.p : L₁) ≠ 0 := Nat.cast_ne_zero.2 s.prime.ne_zero
      obtain ⟨n, hn⟩ := hExists25 (algebraMap L₁ K' s.p) ((map_ne_zero _).2 hp)
      rw [hvL1, h0, map_zero, map_natCast] at hn
      rcases eq_or_ne n 0 with rfl | hnNonneg
      · rw [zpow_zero] at hn
        exact (ne_of_lt s.lt) hn
      · rw [zero_zpow n hnNonneg] at hn
        exact (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 s.prime.ne_zero) hn
    have hA : ∀ z ∈ Algebra.adjoin (𝓞 L₁) (algebraMap K K' '' O),
        v (ψ' z) ≤ 1 ∧ HasBoundedDifferential v (ψ ∘ T) (ψ' z) := by
      intro z hz
      induction hz using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨o, ho, rfl⟩ := hx
        rw [← RingHom.comp_apply, hPsiAlg]
        exact ⟨(hvIff o).2 ho, hasBoundedDifferential_of_chart hCompat54 hch (fun z hz => (hvIff z).2 hz) ho⟩
      | algebraMap c =>
        rw [IsScalarTower.algebraMap_apply (𝓞 L₁) L₁ K', ← RingHom.comp_apply, hPsiComp.1,
          RingHom.comp_apply]
        exact ⟨by rw [hvc]; exact (hw' _).2 (w'.valuation_le_one c), hasBoundedDifferential_const v _ _⟩
      | add x y _ _ hx hy =>
        rw [map_add]
        exact ⟨(Valuation.map_add _ _ _).trans (max_le hx.1 hy.1), hx.2.add hy.2⟩
      | mul x y _ _ hx hy =>
        rw [map_mul]
        exact ⟨by rw [map_mul]; exact mul_le_one' hx.1 hy.1, hx.2.mul hy.2 hx.1 hy.1⟩
    have hRange : Set.range a' = (L₁ : Set AlgebraicNumbers3) := by
      ext x
      exact ⟨by rintro ⟨y, rfl⟩; exact y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    refine ⟨ψ'.fieldRange, a' r, ?_, RingHom.mem_fieldRange.2 ⟨algebraMap L₁ K' r, ?_⟩, hr0, hr1, ?_, ?_⟩
    · rw [hrange, hRange]
      exact hS
    · rw [← RingHom.comp_apply, hPsiComp.1]
      rfl
    · intro x hx hx0
      obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hx
      exact hExists25 y fun h => hx0 (by rw [h, map_zero])
    · intro x hx hx1
      obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hx
      obtain ⟨z, hz, t, ht, hvt, hRatio⟩ := hValRingFrac y hx1
      simp only [Valuation.comap_apply] at hvt
      have hPsiTNe : ψ' t ≠ 0 := fun h => by
        rw [h, map_zero] at hvt
        exact zero_ne_one hvt
      have hPsiY : ψ' y = ψ' z * (ψ' t)⁻¹ := by
        rw [← hRatio, map_mul, mul_inv_cancel_right₀ hPsiTNe]
      rw [hPsiY]
      exact (hA z hz).2.mul ((hA t ht).2.inv2 hvt) (hA z hz).1 (by rw [map_inv₀, hvt, inv_one])
  refine ⟨v, ⟨hvc, fun S => ?_⟩, ⟨((hNormAux L K F a ψ hCompat54 g 1 T).1).1 hTransBasis, fun i => (hvIff _).2 (hch.mem i),
    fun f hf => ?_⟩, fun x => (hvIff x).symm⟩
  · obtain ⟨K₁, π, hS, hπ, hK1Prop, hK1Spec, hExists25, -⟩ := hLevelAux S
    exact ⟨K₁, π, hS, hπ, hK1Prop, hK1Spec, hExists25⟩
  · obtain ⟨K₁, -, hS, -, -, -, -, hfr⟩ := hLevelAux {f}
    exact hfr f (hS (by simp)) hf

public theorem chart_frame_proof : idealDescentStep := chart_frame_of_hypotheses ExistsAbovePlace.smooth_valuation_extension_exists ExistsAbovePlace.CompositumValuationDiscrete.compositum_valuation_discrete_holds

end ArithmeticCore.AbelianHeights2.Dual
