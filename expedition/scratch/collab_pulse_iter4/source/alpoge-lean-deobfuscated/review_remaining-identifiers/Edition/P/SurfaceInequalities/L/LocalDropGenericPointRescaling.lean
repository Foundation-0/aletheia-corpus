/- Reading edition
Rescales vectors by a pole-dependent factor equal to t or 1, proving valuation identities,
general-position facts and seminorm bounds that assemble the generic-point local drop
step.
-/

import P.SurfaceInequalities.L.LocalDropStatementGraph
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields
open scoped NNReal Classical Matrix

namespace GeneratorTransferWithFiberShift

variable {K W W' : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']

theorem valSubring_smul_eq_coe_smul {V : ValuationSubring K} (c : V) (w : W) : c • w = (c : K) • w := rfl

theorem map_mem_span_of_forall_mem {V : ValuationSubring K} (f : W →ₗ[K] W') {S : Set W} {T : Set W'}
    (h : ∀ y ∈ S, f y ∈ Submodule.span V T) {y : W} (hy : y ∈ Submodule.span V S) :
    f y ∈ Submodule.span V T := by
  induction hy using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul c y _ hy => rw [valSubring_smul_eq_coe_smul, map_smul]; exact smul_mem_of_mem_integer c.2 hy

theorem span_scaled_image_le_of_div_mem {V : ValuationSubring K} {α : Type} (d : α → W) {S S' : Set α} (hS : S ⊆ S')
    {a a' : K} (ha' : a' ≠ 0) (h : a / a' ∈ V) :
    Submodule.span V ((fun f => a • d f) '' S) ≤ Submodule.span V ((fun f => a' • d f) '' S') := by
  rw [Submodule.span_le]
  rintro _ ⟨f, hf, rfl⟩
  have e : a • d f = (a / a') • (a' • d f) := by rw [smul_smul, div_mul_cancel₀ _ ha']
  show a • d f ∈ _
  rw [e]
  exact smul_mem_of_mem_integer h (Submodule.subset_span ⟨f, hS hf, rfl⟩)


section Maps

variable {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K] {r n : ℕ}

theorem up_smul (c : Ω) (a : Fin r → Ω) : up K (c • a) = algebraMap Ω K c • up K a := by
  ext <;> simp [up, Algebra.smul_def]

theorem up_sum_smul2 {α : Type} (A : Finset α) (c : α → Ω) (q : α → Fin r → Ω) :
    up K (∑ i ∈ A, c i • q i) = ∑ i ∈ A, algebraMap Ω K (c i) • up K (q i) := by
  ext j
  · simp [up, Finset.sum_apply, Prod.fst_sum, map_sum, Algebra.smul_def]
  · simp [up, Prod.snd_sum]

def matrixLift (π : Matrix (Fin n) (Fin r) Ω) : SubFamily K r →ₗ[K] SubFamily K n where
  toFun g := (π.map (algebraMap Ω K) *ᵥ g.1, g.2)
  map_add' g g' := by ext <;> simp [Matrix.mulVec_add]
  map_smul' c g := by ext <;> simp [Matrix.mulVec_smul]

theorem matrixMap_apply (π : Matrix (Fin n) (Fin r) Ω) (g : SubFamily K r) :
    matrixLift π g = (π.map (algebraMap Ω K) *ᵥ g.1, g.2) := rfl

theorem matrixMap_up_eq_up_mulVec (π : Matrix (Fin n) (Fin r) Ω) (e : Fin r → Ω) : matrixLift π (up K e) = up K (π *ᵥ e) := by
  ext j
  · simp only [matrixMap_apply, up]
    exact (RingHom.map_mulVec (algebraMap Ω K) π e j).symm
  · rfl

theorem rho_fst_eq_dotProduct (κ : Fin r → Ω) (g : SubFamily K r) : (contractPair κ g).1 = (algebraMap Ω K ∘ κ) ⬝ᵥ g.1 := by
  simp [contractPair, dotProduct, Algebra.smul_def]

theorem rho_matrixMap_of_vecMul_eq (π : Matrix (Fin n) (Fin r) Ω) {κ : Fin r → Ω} {κ' : Fin n → Ω} (h : κ' ᵥ* π = κ)
    (g : SubFamily K r) : contractPair κ' (matrixLift π g) = contractPair κ g := by
  ext
  · rw [rho_fst_eq_dotProduct, rho_fst_eq_dotProduct, matrixMap_apply, Matrix.dotProduct_mulVec, ← h]
    congr 1
    ext l
    exact (RingHom.map_vecMul (algebraMap Ω K) π κ' l).symm
  · rfl

end Maps
section NormalizedPlace

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω}

def poleChoice (b : NormalizedPlace L t) : Ω := if 1 < b.1 t then t else 1

theorem valuation_poleChoice_eq_max (b : NormalizedPlace L t) : b.1 (poleChoice b) = max 1 (b.1 t) := by
  unfold poleChoice
  split_ifs with h
  · exact (max_eq_right h.le).symm
  · simp [max_eq_left (not_lt.1 h)]

theorem poleChoice_ne_zero (ht : t ≠ 0) (b : NormalizedPlace L t) : poleChoice b ≠ 0 := by
  unfold poleChoice
  split_ifs <;> simp [ht]

theorem valuation_map_poleChoice_eq_max (ht : t ≠ 0) (b : NormalizedPlace L t) (V : ValuationSubring K)
    (h : (∀ a, algebraMap Ω K a ∈ V) ∨ ∀ a, algebraMap Ω K a ∈ V ↔ b.1 a ≤ 1) :
    V.valuation (algebraMap Ω K (poleChoice b)) = max 1 (V.valuation (algebraMap Ω K t)) := by
  rcases h with h | h
  · have h1 : V.valuation (algebraMap Ω K t) = 1 := by
      have hle := (V.valuation_le_one_iff _).2 (h t)
      have hinv := (V.valuation_le_one_iff _).2 (h t⁻¹)
      rw [map_inv₀, map_inv₀] at hinv
      have hValNe : V.valuation (algebraMap Ω K t) ≠ 0 := by simp [ht]
      exact le_antisymm hle ((inv_le_one₀ (zero_lt_iff.2 hValNe)).1 hinv)
    unfold poleChoice
    split_ifs <;> simp [h1]
  · unfold poleChoice
    split_ifs with hb
    · have hn : algebraMap Ω K t ∉ V := fun m => (not_le.2 hb) ((h t).1 m)
      rw [← V.valuation_le_one_iff, not_le] at hn
      exact (max_eq_right hn.le).symm
    · have hm := (V.valuation_le_one_iff _).2 ((h t).2 (not_lt.1 hb))
      simp [max_eq_left hm]

theorem generalPosition_fiber_of_val_eq_max (hG : LocalDivisorGeneratorLaws) [IsAlgClosed K] (V : ValuationSubring K) {τ : K}
    (hτ : V.valuation τ = max 1 (V.valuation (algebraMap Ω K t))) : RepresentsDivisorValuation (eval2 K t) V τ := by
  refine ((hG K V).2.2.2 (Fin 2) ![1, algebraMap Ω K t] τ ?_).2 ?_
  · intro h
    simpa using congrFun h 0
  · rw [hτ]
    simp [Fin.univ_succ]

theorem generalPosition_add_nsmul_fiber (hG : LocalDivisorGeneratorLaws) [IsAlgClosed K] (V : ValuationSubring K) {D : RationalDivisor K} {u τ : K}
    (hu : RepresentsDivisorValuation D V u) (hτ : RepresentsDivisorValuation (eval2 K t) V τ) (k : ℕ) : RepresentsDivisorValuation (D + (k : ℚ) • eval2 K t) V (u * τ ^ k) :=
  (((hG K V).2.1 D u hu).2.2.2 _ _ (((hG K V).2.2.1 _ τ k).1 hτ)).1

theorem ne_zero_of_generalPosition (hG : LocalDivisorGeneratorLaws) [IsAlgClosed K] (V : ValuationSubring K) {D : RationalDivisor K} {u : K}
    (hu : RepresentsDivisorValuation D V u) : u ≠ 0 := ((hG K V).2.1 D u hu).1

theorem div_mem_of_generalPosition_levelSet (hG : LocalDivisorGeneratorLaws) [IsAlgClosed K] (V : ValuationSubring K) {ι : Type} [Fintype ι]
    {s : ι → K} (hs : s ≠ 0) {u : K} (hu : RepresentsDivisorValuation (localSelection s) V u) (i : ι) : s i / u ∈ V := by
  rw [← valuation_le_iff_div_mem5 V (ne_zero_of_generalPosition hG V hu), ((hG K V).2.2.2 ι s u hs).1 hu]
  exact Finset.le_sup (f := fun i => V.valuation (s i)) (Finset.mem_univ i)

theorem exists_ne_zero_inv_div_mem (hG : LocalDivisorGeneratorLaws) [IsAlgClosed K] (V : ValuationSubring K) {ι : Type} [Fintype ι]
    {s : ι → K} (hs : s ≠ 0) {u : K} (hu : RepresentsDivisorValuation (localSelection s) V u) : ∃ i, s i ≠ 0 ∧ u / s i ∈ V := by
  obtain ⟨j, -⟩ := Function.ne_iff.1 hs
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨j, Finset.mem_univ j⟩
    (fun i => V.valuation (s i))
  have hWitness := ((hG K V).2.2.2 ι s u hs).1 hu
  rw [hi] at hWitness
  have hsi : s i ≠ 0 := by
    intro h0
    rw [h0, map_zero, Valuation.zero_iff] at hWitness
    exact ne_zero_of_generalPosition hG V hu hWitness
  exact ⟨i, hsi, (valuation_le_iff_div_mem5 V hsi).1 hWitness.le⟩

theorem family_norm_smul {ρ : ℕ} {ν : NormalizedPlace L t → (Fin ρ → Ω) → ℝ≥0} (h : HasGaloisOrthonormalBasis ν (⊤ : Submodule Ω (Fin ρ → Ω)))
    (b : NormalizedPlace L t) (c : Ω) (v : Fin ρ → Ω) : ν b (c • v) = b.1 c * ν b v := by
  obtain ⟨r, e, he, hrSpec⟩ := h.1 b
  exact hrSpec.smul c (he ▸ Submodule.mem_top)

end NormalizedPlace
section Auxiliary63

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω}

theorem poleChoice_generalPosition_props (hG : LocalDivisorGeneratorLaws) [IsAlgClosed K] (ht : t ≠ 0) (b : NormalizedPlace L t) (V : ValuationSubring K)
    (h : (∀ a, algebraMap Ω K a ∈ V) ∨ ∀ a, algebraMap Ω K a ∈ V ↔ b.1 a ≤ 1) (k : ℕ) :
    RepresentsDivisorValuation (eval2 K t) V (algebraMap Ω K (poleChoice b)) ∧ (algebraMap Ω K (poleChoice b) ^ k)⁻¹ ∈ V ∧
      algebraMap Ω K t ^ k / algebraMap Ω K (poleChoice b) ^ k ∈ V ∧ algebraMap Ω K (poleChoice b) ≠ 0 := by
  have hWitness := valuation_map_poleChoice_eq_max ht b V h
  have h0 : algebraMap Ω K (poleChoice b) ≠ 0 := by simp [poleChoice_ne_zero ht b]
  refine ⟨generalPosition_fiber_of_val_eq_max hG V hWitness, ?_, ?_, h0⟩
  · rw [← V.valuation_le_one_iff, map_inv₀, map_pow, hWitness]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_max_left _ _))
  · rw [← div_pow]
    exact pow_mem ((valuation_le_iff_div_mem5 V h0).1 (hWitness ▸ le_max_right _ _)) k

variable {ρ : ℕ} {ν : NormalizedPlace L t → (Fin ρ → Ω) → ℝ≥0}

theorem inv_pow_smul_le_one (h : HasGaloisOrthonormalBasis ν (⊤ : Submodule Ω (Fin ρ → Ω))) (b : NormalizedPlace L t) {k : ℕ} {q : Fin ρ → Ω}
    (hq : ν b q ≤ max 1 (b.1 t) ^ k) : ν b ((poleChoice b ^ k)⁻¹ • q) ≤ 1 := by
  have hpos : 0 < max 1 (b.1 t) ^ k := pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) k
  rw [family_norm_smul h, map_inv₀, map_pow, valuation_poleChoice_eq_max]
  exact (inv_mul_le_iff₀ hpos).2 (by simpa using hq)

theorem pow_smul_le_max_pow (h : HasGaloisOrthonormalBasis ν (⊤ : Submodule Ω (Fin ρ → Ω))) (b : NormalizedPlace L t) (k : ℕ) {e : Fin ρ → Ω}
    (he : ν b e ≤ 1) : ν b (poleChoice b ^ k • e) ≤ max 1 (b.1 t) ^ k := by
  rw [family_norm_smul h, map_pow, valuation_poleChoice_eq_max]
  exact mul_le_of_le_one_right (by positivity) he

theorem mul_pow_smul_up_inv_pow_smul (ht : t ≠ 0) (b : NormalizedPlace L t) (k : ℕ) (u : K) (q : Fin ρ → Ω) :
    (u * algebraMap Ω K (poleChoice b) ^ k) • up K ((poleChoice b ^ k)⁻¹ • q) = u • up K q := by
  have h0 : algebraMap Ω K (poleChoice b) ^ k ≠ 0 := pow_ne_zero _ (by simp [poleChoice_ne_zero ht b])
  rw [up_smul, smul_smul, map_inv₀, map_pow, mul_assoc, mul_inv_cancel₀ h0, mul_one]

end Auxiliary63
section Approximation3

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω} {n : ℕ}

theorem generatorPencil_sub_const {x : K} {A A' : Derivation ℤ K K} (hD : DerivationPair L t x A A') (c : L) :
    logDerivativePair A A' (algebraMap Ω K (t - algebraMap L Ω c)) = ((algebraMap Ω K (t - algebraMap L Ω c))⁻¹, 0) := by
  have hA : A (algebraMap Ω K (t - algebraMap L Ω c)) = 1 := by
    rw [map_sub, A.map_sub, hD.scaledDerivation, show algebraMap Ω K (algebraMap L Ω c) = mapConstant Ω c from rfl, hD.const,
      sub_zero]
  have hA' : A' (algebraMap Ω K (t - algebraMap L Ω c)) = 0 := hD.vert _
  ext
  · show A _ / _ = _
    rw [hA, one_div]
  · show A' _ / _ = 0
    rw [hA', zero_div]

theorem rho_smul_up (κ' : Fin n → Ω) (a : K) (q : Fin n → Ω) :
    contractPair κ' (a • up K q) = (a * algebraMap Ω K (κ' ⬝ᵥ q), 0) := by
  ext
  · rw [rho_fst_eq_dotProduct, Prod.smul_fst]
    show (algebraMap Ω K ∘ κ') ⬝ᵥ (a • (algebraMap Ω K ∘ q)) = _
    rw [dotProduct_smul, RingHom.map_dotProduct, smul_eq_mul]
  · simp [contractPair, up]

theorem rho_smul_up_rescaled {x : K} {A A' : Derivation ℤ K K} (hD : DerivationPair L t x A A') (c : L)
    (h : t - algebraMap L Ω c ≠ 0) {p : Ω} (hp : p ≠ 0) (k : ℕ) (κ' : Fin n → Ω) {u : K} (hu : u ≠ 0)
    (a : K) (q : Fin n → Ω) : contractPair κ' (a • up K q) = ((a / u) * algebraMap Ω K
      (κ' ⬝ᵥ ((p ^ k)⁻¹ • q) * (t - algebraMap L Ω c))) •
        ((u * algebraMap Ω K p ^ k) • logDerivativePair A A' (algebraMap Ω K (t - algebraMap L Ω c))) := by
  have hp' : algebraMap Ω K p ≠ 0 := by simpa using hp
  have h' : algebraMap Ω K (t - algebraMap L Ω c) ≠ 0 := (map_ne_zero _).2 h
  rw [rho_smul_up, generatorPencil_sub_const hD c]
  ext
  · simp only [Prod.smul_fst, smul_eq_mul, dotProduct_smul, map_mul, map_inv₀, map_pow]
    field_simp
  · simp

end Approximation3
end GeneratorTransferWithFiberShift

open GeneratorTransferWithFiberShift in
theorem generic_drop_step_holds : ShiftedDivisorStep := by
  intro boundedSlopeInput hIgnore hG L Ω K _ _ _ _ _ t x hL hx A A' hD r n κ ν P G ι _ s paddedTensor hIsFormula hs hSSpec π κ' ν' hRowBound hle hκ hHolLog
  have := hx.closed
  have ht : t ≠ 0 := fun h => hL.trans (h ▸ isAlgebraic_zero)
  have htc : ∀ c : L, t - algebraMap L Ω c ≠ 0 := fun c h =>
    hL.trans (sub_eq_zero.1 h ▸ isAlgebraic_algebraMap c)
  obtain ⟨k₀, hk⟩ := hIgnore.indexWitness L Ω t hL (Fin n → Ω) ν' ⊤ hRowBound
  obtain ⟨B, hB⟩ := hk k₀ le_rfl
  obtain ⟨Z, hZSpec⟩ := hHolLog
  obtain ⟨Ψ, hΨ⟩ := hSSpec.log
  have hU := fun V : ValuationSubring K => hIgnore.under L Ω t hL K V
  refine ⟨P.image (π *ᵥ ·), G.image (matrixLift π) ∪ G.image (fun g => algebraMap Ω K t ^ k₀ • matrixLift π g) ∪
    (B ×ˢ Finset.univ).image (fun q => s q.2 • up K q.1), k₀, hRowBound, ?_, hSSpec.flat, ?_⟩
  · intro b V hV
    obtain ⟨u, θ, y, hu, hθ, hy, hyV, p, hpSpec, ⟨c, p₀, hp₀, rfl⟩, w, hSpan⟩ := hSSpec.shape b V hV
    obtain ⟨hPoleNe, hinv, hPoleGen, hPolePos⟩ := poleChoice_generalPosition_props hG ht b V ((hU V).2 b hV) k₀
    have hu0 := ne_zero_of_generalPosition hG V hu
    set τ := algebraMap Ω K (poleChoice b) with hτ
    let ψ : SubFamily K r →ₗ[K] SubFamily K n := τ ^ k₀ • matrixLift π
    have hψ : ∀ g, ψ g = τ ^ k₀ • matrixLift π g := fun g => rfl
    set G' := G.image (matrixLift π) ∪ G.image (fun g => algebraMap Ω K t ^ k₀ • matrixLift π g) ∪
      (B ×ˢ Finset.univ).image (fun q => s q.2 • up K q.1) with hG'
    have hgen : ∀ g ∈ G, ψ g ∈ (G' : Set (SubFamily K n)) := by
      intro g hg
      rw [hψ, hτ]
      unfold poleChoice
      split_ifs
      · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)))
      · rw [map_one, one_pow, one_smul]
        exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg)))
    have hPsiSpan : ∀ g ∈ Submodule.span V (G : Set (SubFamily K r)), ψ g ∈ Submodule.span V (G' : Set (SubFamily K n)) :=
      fun g hg => map_mem_span_of_forall_mem ψ (fun g hg => Submodule.subset_span (hgen g hg)) hg
    refine ⟨u * τ ^ k₀, θ, y, generalPosition_add_nsmul_fiber hG V hu hPoleNe k₀, hθ, hy, hyV, π *ᵥ (c • p₀), (hle b _).trans hpSpec,
      ⟨c, π *ᵥ p₀, Finset.mem_image_of_mem _ hp₀, Matrix.mulVec_smul π c p₀⟩,
      τ ^ k₀ • (π.map (algebraMap Ω K) *ᵥ w), ?_⟩
    have e1 : ∀ e, ψ (u • up K e) = (u * τ ^ k₀) • up K (π *ᵥ e) := fun e => by
      rw [hψ, map_smul, matrixMap_up_eq_up_mulVec, smul_smul, mul_comm]
    have e2 : ψ ((u / y) • up K (c • p₀)) = (u * τ ^ k₀ / y) • up K (π *ᵥ (c • p₀)) := by
      rw [hψ, map_smul, matrixMap_up_eq_up_mulVec, smul_smul]
      congr 1
      ring
    have hPsiEq : ψ (w, u * θ * y) = (τ ^ k₀ • (π.map (algebraMap Ω K) *ᵥ w), u * τ ^ k₀ * θ * y) := by
      rw [hψ, matrixMap_apply]
      ext
      · rfl
      · simp only [Prod.smul_snd, smul_eq_mul]
        ring
    apply le_antisymm
    · rw [Submodule.span_le]
      have hT : ∀ g ∈ Submodule.span V (G : Set (SubFamily K r)), ψ g ∈ Submodule.span V
          ((fun e => (u * τ ^ k₀) • up K e) '' {v | ν' b v ≤ 1} ∪
            {(u * τ ^ k₀ / y) • up K (π *ᵥ (c • p₀)),
              (τ ^ k₀ • (π.map (algebraMap Ω K) *ᵥ w), u * τ ^ k₀ * θ * y)}) := by
        intro g hg
        rw [hSpan] at hg
        refine map_mem_span_of_forall_mem ψ ?_ hg
        rintro g (⟨e, he, rfl⟩ | hg)
        · rw [e1]
          exact Submodule.subset_span (Or.inl ⟨π *ᵥ e, (hle b e).trans he, rfl⟩)
        · rcases hg with rfl | rfl
          · rw [e2]
            exact Submodule.subset_span (Or.inr (Or.inl rfl))
          · rw [hPsiEq]
            exact Submodule.subset_span (Or.inr (Or.inr rfl))
      intro g hg
      rw [hG', Finset.coe_union, Finset.coe_union] at hg
      rcases hg with (hg | hg) | hg
      · obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg)
        have e : matrixLift π g₀ = (τ ^ k₀)⁻¹ • ψ g₀ := by
          rw [hψ, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hPolePos), one_smul]
        rw [SetLike.mem_coe, e]
        exact smul_mem_of_mem_integer hinv (hT g₀ (Submodule.subset_span hg₀))
      · obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg)
        have e : algebraMap Ω K t ^ k₀ • matrixLift π g₀ = (algebraMap Ω K t ^ k₀ / τ ^ k₀) • ψ g₀ := by
          rw [hψ, smul_smul, div_mul_cancel₀ _ (pow_ne_zero _ hPolePos)]
        rw [SetLike.mem_coe, e]
        exact smul_mem_of_mem_integer hPoleGen (hT g₀ (Submodule.subset_span hg₀))
      · obtain ⟨⟨q, i⟩, hq, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg)
        have hqMem33 := (Finset.mem_product.1 hq).1
        have e : s i • up K q = (s i / u) • ((u * τ ^ k₀) • up K ((poleChoice b ^ k₀)⁻¹ • q)) := by
          rw [mul_pow_smul_up_inv_pow_smul ht b k₀ u q, smul_smul, div_mul_cancel₀ _ hu0]
        rw [SetLike.mem_coe, e]
        exact smul_mem_of_mem_integer (div_mem_of_generalPosition_levelSet hG V hs hu i) (Submodule.subset_span (Or.inl
          ⟨_, inv_pow_smul_le_one hRowBound b ((hB b).1 q hqMem33).2, rfl⟩))
    · rw [Submodule.span_le]
      rintro g (⟨e, he, rfl⟩ | hg)
      · obtain ⟨i₀, hi₀, hi0Spec⟩ := exists_ne_zero_inv_div_mem hG V hs hu
        obtain ⟨a, ha, hae⟩ := (hB b).2 (poleChoice b ^ k₀ • e) Submodule.mem_top (pow_smul_le_max_pow hRowBound b k₀ he)
        have hsum : (u * τ ^ k₀) • up K e =
            ∑ q ∈ B, algebraMap Ω K (a q) • ((u / s i₀) • (s i₀ • up K q)) := by
          simp_rw [smul_smul (u / s i₀), div_mul_cancel₀ _ hi₀, smul_comm _ u, ← Finset.smul_sum,
            ← up_sum_smul2, ← hae, up_smul, smul_smul, map_pow]
          rfl
        show (u * τ ^ k₀) • up K e ∈ _
        rw [hsum]
        refine Submodule.sum_mem _ fun q hq => smul_mem_of_mem_integer (hV _ (ha q)) (smul_mem_of_mem_integer hi0Spec ?_)
        exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_union_right _
          (Finset.mem_image.2 ⟨(q, i₀), Finset.mem_product.2 ⟨hq, Finset.mem_univ _⟩, rfl⟩)))
      · rcases hg with rfl | rfl
        · rw [SetLike.mem_coe, ← e2]
          exact hPsiSpan _ (hSpan ▸ Submodule.subset_span (Or.inr (Or.inl rfl)))
        · rw [SetLike.mem_coe, ← hPsiEq]
          exact hPsiSpan _ (hSpan ▸ Submodule.subset_span (Or.inr (Or.inr rfl)))
  · refine ⟨Ψ ∪ Z.image (fun c => algebraMap Ω K (t - algebraMap L Ω c)), ?_⟩
    intro V hV u' hu' g hg
    obtain ⟨b, hb⟩ := (hU V).1.1 hV
    obtain ⟨u, hu⟩ := (hG K V).1 (localSelection s)
    obtain ⟨hPoleNe, hinv, hPoleGen, hPolePos⟩ := poleChoice_generalPosition_props hG ht b V ((hU V).2 b hb) k₀
    have hu0 := ne_zero_of_generalPosition hG V hu
    have hUAux := ne_zero_of_generalPosition hG V hu'
    set τ := algebraMap Ω K (poleChoice b) with hτ
    have hgen := generalPosition_add_nsmul_fiber hG V hu hPoleNe k₀
    have hWitness : V.valuation u' = V.valuation (u * τ ^ k₀) := (((hG K V).2.1 _ _ hgen).2.2.1 u').1 hu'
    have hSubsetCover : ∀ (a : K) (S : Set K), S ⊆ ↑(Ψ ∪ Z.image (fun c => algebraMap Ω K (t - algebraMap L Ω c))) →
        a / (u * τ ^ k₀) ∈ V → Submodule.span V ((fun f => a • logDerivativePair A A' f) '' S) ≤
          Submodule.span V ((fun f => u' • logDerivativePair A A' f) ''
            ↑(Ψ ∪ Z.image (fun c => algebraMap Ω K (t - algebraMap L Ω c)))) := by
      intro a S hS ha
      refine span_scaled_image_le_of_div_mem _ hS hUAux ?_
      have hm : u * τ ^ k₀ / u' ∈ V := (valuation_le_iff_div_mem5 V hUAux).1 hWitness.ge
      have e : a / u' = a / (u * τ ^ k₀) * (u * τ ^ k₀ / u') := by
        field_simp
      rw [e]
      exact mul_mem ha hm
    have hPsiSub : (Ψ : Set K) ⊆ ↑(Ψ ∪ Z.image (fun c => algebraMap Ω K (t - algebraMap L Ω c))) := by
      rw [Finset.coe_union]
      exact Set.subset_union_left
    simp only [Finset.mem_union] at hg
    rcases hg with (hg | hg) | hg
    · obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.1 hg
      rw [rho_matrixMap_of_vecMul_eq π hκ]
      refine hSubsetCover u _ hPsiSub ?_ (hΨ V hV u hu g₀ hg₀)
      rw [div_mul_cancel_left₀ hu0]
      exact hinv
    · obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.1 hg
      rw [← rhoLinear_apply, map_smul, rhoLinear_apply, rho_matrixMap_of_vecMul_eq π hκ]
      refine hSubsetCover (algebraMap Ω K t ^ k₀ * u) _ hPsiSub ?_ ?_
      · rw [mul_comm (algebraMap Ω K t ^ k₀) u, mul_div_mul_left _ _ hu0]
        exact hPoleGen
      · refine map_mem_span_of_forall_mem (algebraMap Ω K t ^ k₀ • (LinearMap.id : (K × K) →ₗ[K] K × K)) ?_
          (hΨ V hV u hu g₀ hg₀)
        rintro _ ⟨f, hf, rfl⟩
        rw [LinearMap.smul_apply, LinearMap.id_apply, smul_smul]
        exact Submodule.subset_span ⟨f, hf, rfl⟩
    · obtain ⟨⟨q, i⟩, hq, rfl⟩ := Finset.mem_image.1 hg
      have hqMem33 := (Finset.mem_product.1 hq).1
      obtain ⟨c, hcMem, hc⟩ := hZSpec b
      have hm := hc _ (inv_pow_smul_le_one hRowBound b ((hB b).1 q hqMem33).2)
      rw [rho_smul_up_rescaled hD c (htc c) (poleChoice_ne_zero ht b) k₀ κ' hu0 (s i) q]
      refine smul_mem_of_mem_integer (mul_mem (div_mem_of_generalPosition_levelSet hG V hs hu i) (hb _ hm)) ?_
      refine hSubsetCover (u * τ ^ k₀) {algebraMap Ω K (t - algebraMap L Ω c)} ?_ ?_ (Submodule.subset_span ⟨_, rfl, rfl⟩)
      · rw [Set.singleton_subset_iff, Finset.mem_coe]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hcMem)
      · rw [div_self (mul_ne_zero hu0 (pow_ne_zero _ hPolePos))]
        exact one_mem V

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
