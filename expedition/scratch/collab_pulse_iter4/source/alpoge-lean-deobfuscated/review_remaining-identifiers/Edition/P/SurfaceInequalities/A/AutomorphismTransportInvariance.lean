/- Reading edition
Proves that valuations, place orders, the frame derivation, canonical degrees and weighted
divisor sums are preserved under field automorphisms fixing the frame coordinate.
-/

import P.SurfaceInequalities.L.LocalDropAssemblyStatements
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields
open scoped NNReal Classical

namespace countSymmetryTransport

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem symm_algebraMap_comm (j : SemilinearFieldIso Ω F F) (a : Ω) : j.σ.symm (algebraMap Ω F a) = algebraMap Ω F (j.τ.symm a) :=
  j.symm.comm a

theorem comap_symm_comap (σ : F ≃+* F) (V : ValuationSubring F) :
    (V.comap σ.symm.toRingHom).comap σ.toRingHom = V := by
  ext a
  simp [ValuationSubring.mem_comap]

theorem exists_max_one_comap (V : ValuationSubring F) (f : F →+* F) (x : F) :
    ∃ w, max 1 ((V.comap f).valuation x) = (V.comap f).valuation w ∧
      max 1 (V.valuation (f x)) = V.valuation (f w) := by
  by_cases h : V.valuation (f x) ≤ V.valuation (f 1)
  · have h' := (comap_valuation_le_iff11 V f x 1).2 h
    simp only [map_one] at h h'
    exact ⟨1, by rw [max_eq_left h', map_one], by rw [max_eq_left h, map_one, map_one]⟩
  · have h' : ¬ (V.comap f).valuation x ≤ (V.comap f).valuation 1 := fun h' => h ((comap_valuation_le_iff11 V f x 1).1 h')
    simp only [map_one] at h h'
    exact ⟨x, max_eq_right (not_le.1 h').le, max_eq_right (not_le.1 h).le⟩

theorem comap_valuation_sup (W : ValuationSubring F) (f : F →+* F) {ι : Type} (s : Finset ι) (g : ι → F) (q : F)
    (h : W.valuation (f q) = s.sup fun i => W.valuation (f (g i))) :
    (W.comap f).valuation q = s.sup fun i => (W.comap f).valuation (g i) := by
  obtain ⟨a, -, h0, h1⟩ := exists_sup_witness_comap W f s g
  rw [h0, comap_valuation_eq_iff3, ← h1, h]

variable [IsCurveFunctionField Ω F] (hC : FunctionFieldInputs) (j : SemilinearFieldIso Ω F F)

include hC in
theorem order_ge_transport_iff (P : Place5 Ω F) (m : ℤ) (f : F) : (P.mapPlace j).OrderAtLeast3 m (j.σ f) ↔ P.OrderAtLeast3 m f := by
  have h := (hC.inertiaBase Ω F F j P f).1
  rw [Place5.OrderAtLeast3, Place5.OrderAtLeast3, h, EmbeddingLike.map_eq_zero_iff]

include hC in
theorem derivation_commutes_auto (X : Frame Ω F) (hx : j.σ X.x = X.x) (f : F) : X.D (j.σ f) = j.σ (X.D f) := by
  let D' : Derivation Ω F F :=
    { toFun := fun g => j.σ (X.D (j.σ.symm g))
      map_add' := fun g g' => by simp
      map_smul' := fun c g => by
        simp only [Algebra.smul_def, map_mul, symm_algebraMap_comm, Derivation.leibniz, X.D.map_algebraMap, RingHom.id_apply]
        simp [j.comm]
      map_one_eq_zero' := by simp
      leibniz' := fun g g' => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Derivation.leibniz, smul_eq_mul, map_add,
          RingEquiv.apply_symm_apply] }
  have hx' : j.σ.symm X.x = X.x := j.σ.symm_apply_eq.2 hx.symm
  have h1 : D' X.x = 1 := by
    change j.σ (X.D (j.σ.symm X.x)) = 1
    rw [hx', X.hD, map_one]
  have h := hC.valInv Ω F X.D D' X.x X.hD
  rw [h1, one_smul] at h
  have := congrArg (fun δ : Derivation Ω F F => δ (j.σ f)) h
  change j.σ (X.D (j.σ.symm (j.σ f))) = X.D (j.σ f) at this
  rw [RingEquiv.symm_apply_apply] at this
  exact this.symm

include hC in
theorem canonical_degree_transport (X : Frame Ω F) (hx : j.σ X.x = X.x) (P : Place5 Ω F) : X.K (P.mapPlace j) = X.K P := by
  have hz := P.order_uniformizer hC.valNeZero
  have hz' : (P.mapPlace j).order3 (j.σ P.uniformizer5) = 1 := by rw [(hC.inertiaBase Ω F F j P _).1, hz]
  rw [hC.valSub2 Ω F X P _ hz, hC.valSub2 Ω F X _ _ hz', derivation_commutes_auto hC j X hx, (hC.inertiaBase Ω F F j P _).1]

include hC in
theorem conj_mem_riemannRoch_iff (X : Frame Ω F) (hx : j.σ X.x = X.x) (m : ℤ) (q : F) : j.σ q ∈ X.R m 0 ↔ q ∈ X.R m 0 := by
  simp only [Frame.R, add_zero]
  rw [hC.spaceMono Ω F, hC.spaceMono Ω F]
  constructor
  · intro h P
    have := h (P.mapPlace j)
    rwa [Finsupp.smul_apply, canonical_degree_transport hC j X hx, ← Finsupp.smul_apply, order_ge_transport_iff hC j] at this
  · intro h P'
    obtain ⟨P, rfl⟩ := (Place5.transport_bijective j).2 P'
    rw [Finsupp.smul_apply, canonical_degree_transport hC j X hx, ← Finsupp.smul_apply, order_ge_transport_iff hC j]
    exact h P

include hC in
theorem weightedDivisor_transport (X : Frame Ω F) (hx : j.σ X.x = X.x) (μ : Place5 Ω F → ℝ) (m : ℤ) {q : F} (hq : q ≠ 0) :
    weightedDivisorSum X (fun y => μ (y.mapPlace j.symm)) m (j.σ q) = weightedDivisorSum X μ m q := by
  have hinj := (Place5.transport_bijective j).1
  have hq' : j.σ q ≠ 0 := by simpa using hq
  have key : principalDivisor Ω (j.σ q) + m • X.K = Finsupp.mapDomain (Place5.mapPlace j) (principalDivisor Ω q + m • X.K) := by
    ext P'
    obtain ⟨P, rfl⟩ := (Place5.transport_bijective j).2 P'
    rw [Finsupp.mapDomain_apply_of_injective hinj, Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.smul_apply, canonical_degree_transport hC j X hx, principal_divisor_apply2 hC.finiteSupport2 hq', principal_divisor_apply2 hC.finiteSupport2 hq,
      (hC.inertiaBase Ω F F j P q).1]
  unfold weightedDivisorSum
  rw [key, Finsupp.sum_mapDomain_index_inj hinj]
  simp only [Place5.transport_symm_transport2]

end countSymmetryTransport

open countSymmetryTransport in
theorem automorphism_invariance_holds : countSymmetryReduction := by
  intro kt L Ω F _ _ _ _ _ _ t _ _ ρ r E η ξ _ j hj b b' n d μ 𝒱 z hzSpec hc
  have hC := kt.saturated_of_lift_base
  have hx : j.σ E.X.x = E.X.x := hj.x
  have hl : ∀ W : ValuationSubring F, E.l.sup W.valuation = E.l.sup fun q => W.valuation (j.σ q) :=
    fun W => Finset.sup_congr rfl fun q hq => by rw [hj.l q hq]
  have back : ∀ {ι : Type} (s : Finset ι) (g : ι → F) (q : F) (V : ValuationSubring F),
      (V.comap j.σ.symm.toRingHom).valuation (j.σ q) =
        (s.sup fun i => (V.comap j.σ.symm.toRingHom).valuation (j.σ (g i))) →
      V.valuation q = s.sup fun i => V.valuation (g i) := by
    intro ι s g q V h
    have := comap_valuation_sup (V.comap j.σ.symm.toRingHom) j.σ.toRingHom s g q h
    rwa [comap_symm_comap] at this
  refine ⟨fun y => μ (y.mapPlace j.symm), 𝒱.image fun V => V.comap j.σ.symm.toRingHom,
    ⟨?_, ?_, ?_, ?_, ?_⟩, fun m q hq => weightedDivisor_transport hC j E.X hx μ m hq⟩
  ·
    intro V hV a ha
    obtain ⟨V₀, hMemIff36, rfl⟩ := Finset.mem_image.1 hV
    rw [ValuationSubring.mem_comap]
    change j.σ.symm (algebraMap Ω F a) ∈ V₀
    rw [symm_algebraMap_comm]
    apply hc.published_result V₀ hMemIff36
    rw [hzSpec, RingEquiv.apply_symm_apply]
    exact ha
  ·
    intro y V hV
    have hy : (y.mapPlace j.symm).mapPlace j = y := Place5.transport_transport_symm j y
    have hMemIff36 : ∀ f, f ∈ V.comap j.σ.toRingHom ↔ (y.mapPlace j.symm).OrderAtLeast3 0 f ∧
        b'.1 ((y.mapPlace j.symm).val f) ≤ 1 := by
      intro f
      have h1 := order_ge_transport_iff hC j (y.mapPlace j.symm) 0 f
      have h2 := (hC.inertiaBase Ω F F j (y.mapPlace j.symm) f).2
      rw [hy] at h1 h2
      rw [ValuationSubring.mem_comap]
      change j.σ f ∈ V ↔ _
      rw [hV, h1, h2, hzSpec]
    obtain ⟨c, hc0, hlg, hle⟩ := hc.depth _ _ hMemIff36
    refine ⟨j.τ c, (map_ne_zero j.τ).2 hc0, ?_, ?_⟩
    · rw [← hzSpec]
      exact hlg
    · obtain ⟨as, -, hs0, hs1⟩ := exists_sup_witness_comap V j.σ.toRingHom d fun i => i.s
      obtain ⟨supWitness, -, hg0, hg1⟩ := exists_sup_witness_comap V j.σ.toRingHom d fun i => i.g.2
      obtain ⟨al, -, hAlSpec, hAlEq⟩ := exists_sup_witness_comap V j.σ.toRingHom E.l id
      obtain ⟨w, hw0, hw1⟩ := exists_max_one_comap V j.σ.toRingHom (algebraMap Ω F t)
      have ht : algebraMap Ω F t = j.σ (algebraMap Ω F t) := by rw [j.comm, hj.base]
      have key : (V.comap j.σ.toRingHom).valuation ((algebraMap Ω F c * as) ^ 3 * al) ≤
          (V.comap j.σ.toRingHom).valuation (supWitness ^ 3 * w ^ E.k) := by
        simp only [map_mul, map_pow]
        rw [← hs0, ← hg0, ← hw0, ← hAlSpec]
        exact hle
      have hComap := (comap_valuation_le_iff11 V j.σ.toRingHom _ _).1 key
      simp only [map_mul, map_pow] at hComap
      change (V.valuation (algebraMap Ω F (j.τ c)) * supScalarValuation (d.image (GeneratorDatum.mapEmbedding2 j)) V) ^ 3 * E.l.sup V.valuation ≤
        supSecondValuation (d.image (GeneratorDatum.mapEmbedding2 j)) V ^ 3 * (max 1 (V.valuation (algebraMap Ω F t))) ^ E.k
      rw [supScalarValuation, supSecondValuation, Finset.sup_image, Finset.sup_image, hl V, ← j.comm]
      conv_rhs => rw [ht]
      exact (le_of_eq_of_le (by rw [← hs1, ← hAlEq]; rfl) hComap).trans (le_of_eq (by rw [← hg1, ← hw1]; rfl))
  ·
    intro q hq hqNe24 hV
    have hq' : j.σ (j.σ.symm q) = q := RingEquiv.apply_symm_apply _ _
    have hNonzero : j.σ.symm q ≠ 0 := by simpa using hqNe24
    rw [← hq', weightedDivisor_transport hC j E.X hx μ _ hNonzero]
    refine hc.top _ ((conj_mem_riemannRoch_iff hC j E.X hx _ _).1 (by rw [hq']; exact hq)) hNonzero fun V hMemIff36 => back d _ _ V ?_
    rw [hq', hV _ (Finset.mem_image_of_mem _ hMemIff36), supSecondValuation, Finset.sup_image]
    rfl
  ·
    intro q hq hqNe24 hV
    have hq' : j.σ (j.σ.symm q) = q := RingEquiv.apply_symm_apply _ _
    have hNonzero : j.σ.symm q ≠ 0 := by simpa using hqNe24
    rw [← hq', weightedDivisor_transport hC j E.X hx μ _ hNonzero]
    refine hc.twist _ ((conj_mem_riemannRoch_iff hC j E.X hx _ _).1 (by rw [hq']; exact hq)) hNonzero fun V hMemIff36 => back d _ _ V ?_
    rw [hq', hV _ (Finset.mem_image_of_mem _ hMemIff36), supScalarValuation, Finset.sup_image]
    rfl
  ·
    intro q hq hqNe24 hV
    have hq' : j.σ (j.σ.symm q) = q := RingEquiv.apply_symm_apply _ _
    have hNonzero : j.σ.symm q ≠ 0 := by simpa using hqNe24
    rw [← hq', weightedDivisor_transport hC j E.X hx μ _ hNonzero]
    refine hc.can _ ((conj_mem_riemannRoch_iff hC j E.X hx _ _).1 (by rw [hq']; exact hq)) hNonzero fun V hMemIff36 => ?_
    have := back E.l id (j.σ.symm q) V (by rw [hq', hV _ (Finset.mem_image_of_mem _ hMemIff36), hl]; rfl)
    exact this

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
