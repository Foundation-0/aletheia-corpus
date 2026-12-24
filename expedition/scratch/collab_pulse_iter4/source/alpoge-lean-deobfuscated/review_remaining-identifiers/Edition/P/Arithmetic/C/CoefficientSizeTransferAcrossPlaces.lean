/- Reading edition
Compares smallness of valuations at places lying above a base valuation, characterises
when the marked value is small, and proves that coefficient size bounds transfer to
residue fields.
-/

import P.Arithmetic.C.ChartRingsAndIntegralResidueLifts

noncomputable section
namespace ArithmeticCore.Pipeline
namespace Local4
open coordinateData.V IsLocalRing Polynomial IntermediateField Module TensorProduct
open scoped Classical Polynomial.Bivariate

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [hasGraphSizeBound K L] {m : ℕ}
  {Q : Fin m → Place2 K L} {R : Subring K} {c : GaussianRayAgreement K L m} {W : ValuationSubring K}

omit [IsAlgClosed K] [CharZero K] [hasGraphSizeBound K L] in
theorem valuation_algebraMap_lt_one_iff2 {U : ValuationSubring L} (h : LiesOver3 W U) (a : K) :
    U.valuation (algebraMap K L a) < 1 ↔ W.valuation a < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_nonunits_iff_or, ← map_inv₀, h, map_eq_zero]

theorem valuation_lt_one_iff_of_close {F : Type} [Field F] (U : ValuationSubring F) {a b : F} (h : U.valuation (a - b) < 1) :
    U.valuation a < 1 ↔ U.valuation b < 1 :=
  ⟨fun e => by simpa using U.valuation.map_sub_lt e h, fun e => by simpa using U.valuation.map_add_lt h e⟩

theorem valuation_lt_one_iff_marked_local_ring (h : HypUniformModelBounds) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L} (tr : Transcendental K f)
    (hφ : c.φ ∈ ({f, f⁻¹} : Set L)) (g : c.Good W.toSubring Q) (hzMem35 : c.z ∈ hScaleBound10 W.toSubring c.φ)
    (lc : hScaleBound10 W.toSubring c.φ ≤ c.ring W.toSubring) {U : ValuationSubring L} (hCompat86 : LiesOver3 W U) (hRingHyp : c.φ ∈ U)
    (hh : U.valuation (c.val c.h) = 1) :
    U.valuation (c.residualTerm Q) < 1 ↔ ∃ j, localizedCoordinateSubring W f U = localizedCoordinateSubring W f (compositeValuationSubring W (Q j)) := by
  have lw := h.valuationBounds K L W hW f tr
  have hs := (h.basic K L W hW).2.2.2.2
  have hClosureLe5 : hScaleBound10 W.toSubring c.φ ≤ U.toSubring := integral_closure_le_valuation_subring (fun a m => (hCompat86 a).2 m) hRingHyp
  have hSubringMem : ∀ a ∈ W.toSubring, algebraMap K L a ∈ hScaleBound10 W.toSubring c.φ := fun a m => gen_le_integral_closure (algebraMap_mem_gen m)
  have hPhiMem : c.φ ∈ hScaleBound10 W.toSubring c.φ := gen_le_integral_closure (mem_gen_of_mem rfl)
  have hB : c.val c.h ∈ hScaleBound10 W.toSubring c.φ := aeval_aeval_mem_of_coeff_mem2 hSubringMem hPhiMem hzMem35 fun i j => (g.coeff i j).2
  have on : ∀ j, (Q j).1 c.φ ≤ 1 → (Q j).1 (c.val c.h)⁻¹ ≤ 1 → c.points9 = some j := fun j a b => by
    by_contra n
    rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 g.ne)] at b
    exact (g.off j n).elim a.not_gt b.not_gt
  have hValLtOne : ∀ j y, (Q j).1 y ≤ 1 → (compositeValuationSubring W (Q j)).valuation (y - algebraMap K L ((Q j).ev y)) < 1 := fun j y l => by
    have := (Q j).valuation_sub_ev_lt_one l
    exact ((hs (Q j)).2 _).2.2.2 ⟨this.le, by simp [((Q j).ev_eq_zero_iff_lt_one this.le).2 this]⟩
  constructor
  · intro l
    obtain ⟨j, e⟩ : ∃ j, c.points9 = some j := Option.ne_none_iff_exists'.1 fun e => by simp [GaussianRayAgreement.residualTerm, e] at l
    obtain ⟨hLocal68, hs⟩ := hs (Q j)
    have pt := (g.point j e).2.1
    have hRingLeU : c.ring W.toSubring ≤ U.toSubring := ring_le_of_generators (fun a m => (hCompat86 a).2 m) hRingHyp (hClosureLe5 hzMem35) (inv_mem_of_valuation_eq_one3 U hh)
    have hRingLeQ : c.ring W.toSubring ≤ (compositeValuationSubring W (Q j)).toSubring := gen_le_iff.2 ⟨fun a m => (hLocal68 a).2 m,
      fun y m => (hs y).2.1.2 (pt y m)⟩
    obtain ⟨-, a, hVal15, -, -, ha⟩ := h.localData20 K L m Q _ c g
    have key : ∀ y ∈ c.ring W.toSubring, U.valuation y = 1 ↔ (compositeValuationSubring W (Q j)).valuation y = 1 := fun y m => by
      obtain ⟨l', w⟩ := (hs y).2.1.1 (hRingLeQ m)
      obtain ⟨b, hRegularB⟩ := Ideal.mem_span_singleton'.1 ((ha ⟨_, sub_mem m (algebraMap_mem_gen w)⟩).2 fun j' r => by
        obtain rfl : j = j' := Option.some.inj (e.symm.trans (on j' (r _ chart_generators_mem_ring.1) (r _ chart_generators_mem_ring.2.2)))
        exact (Q j).valuation_sub_ev_lt_one l')
      have hRegularB : b.1 * a.1 = y - algebraMap K L ((Q j).ev y) := congrArg Subtype.val hRegularB
      have : U.valuation (y - algebraMap K L ((Q j).ev y)) < 1 := by
        rw [← hRegularB, map_mul, hVal15]
        exact (mul_le_of_le_one_left' ((U.valuation_le_one_iff _).2 (hRingLeU b.2))).trans_lt l
      rw [valuation_eq_one_iff3 U (hRingLeU m), valuation_eq_one_iff3 _ (hRingLeQ m), valuation_lt_one_iff_of_close U this, valuation_lt_one_iff_of_close _ (hValLtOne j y l'), valuation_algebraMap_lt_one_iff2 hCompat86,
        valuation_algebraMap_lt_one_iff2 hLocal68]
    refine ⟨j, Subring.ext fun x => ?_⟩
    rw [(lw U hCompat86).1 _ hφ hRingHyp, (lw _ hLocal68).1 _ hφ (hRingLeQ chart_generators_mem_ring.1)]
    exact exists_congr fun s => and_congr_right fun m => and_congr_left fun _ => key s (lc m)
  · rintro ⟨j, e⟩
    obtain ⟨hLocal68, hs⟩ := hs (Q j)
    have lo : ∀ y ∈ hScaleBound10 W.toSubring c.φ, y ∈ localizedCoordinateSubring W f U := fun y m =>
      ((lw U hCompat86).1 _ hφ hRingHyp y).2 ⟨1, one_mem _, map_one _, by rwa [one_mul]⟩
    have le : ∀ y ∈ localizedCoordinateSubring W f U, (Q j).1 y ≤ 1 ∧ (Q j).ev y ∈ W := fun y m =>
      (hs y).2.1.1 ((lw _ hLocal68).2.2.1 (e ▸ m))
    have φQ := le _ (lo _ hPhiMem)
    have em := on j φQ.1 (le _ ((lw U hCompat86).2.2.2.1 _ (lo _ hB) hh)).1
    rw [show c.residualTerm Q = c.φ - algebraMap K L ((Q j).ev c.φ) by simp [GaussianRayAgreement.residualTerm, em]]
    exact (((lw _ hLocal68).2.2.2.2.2.2.2.1 U hCompat86).1 e.symm _ (e ▸ lo _ (sub_mem hPhiMem (hSubringMem _ φQ.2)))).2 (hValLtOne j _ φQ.1)

theorem inj (h : HypUniformModelBounds) (hW : ∀ q : ℚ, (q : K) ∈ W) {φ : L} {V : ResidualTranscendentalValuation L W} (hV : residualTranscendenceLocus W φ = {V})
    {s : Set L} (hs : gen W.toSubring s = hScaleBound10 W.toSubring φ) [Algebra R W.toSubring] {E : Type} [Field E]
    [Algebra R E] (r : W.toSubring →ₐ[R] E) (hr : Function.Surjective r) (i : E →+* V.residueField4)
    (hi : ∀ a, i (r a) = V.reduce2 (algebraMap K L a))
    (e : W.toSubring ⊗[R] gen R s ≃+* gen W.toSubring s) (he : ∀ a y, (e (a ⊗ₜ y) : L) = algebraMap K L a * y)
    (le : gen R s ≤ V.V.toSubring) (Λ : E ⊗[R] gen R s →+* V.residueField4)
    (hΛ : ∀ a y, Λ (a ⊗ₜ y) = i a * V.reduce2 y) : Function.Injective Λ := by
  have hVMem12 : V ∈ residualTranscendenceLocus W φ := hV ▸ rfl
  obtain ⟨-, val, -, tr⟩ := (h.basic K L W hW).2.2.1 V
  have cl := (h.closure K L W hW φ (tr φ hVMem12).1).2.2.2.2.1
  have le' : gen W.toSubring s ≤ V.V.toSubring := fun y m => ((cl y).1 (hs ▸ m)).2 V hVMem12
  let π := Algebra.TensorProduct.map r (AlgHom.id R (gen R s))
  have hPiSurj : Function.Surjective π := Algebra.TensorProduct.map_surjective _ _ hr Function.surjective_id
  have eq : ∀ t, Λ (π t) = V.reduce2 (e t) := fun t => by
    induction t with
    | tmul a y => rw [he, V.residue_mul2 ((V.above _).2 a.2) (le y.2), ← hi]; exact hΛ _ _
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, ← V.residue_add2 (le' (e a).2) (le' (e b).2)]; rfl
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  obtain ⟨t, rfl⟩ := hPiSurj t
  rw [eq, V.reduce_eq_zero_iff2 (le' (e t).2)] at ht
  obtain ⟨a, ha⟩ := val (e t)
  rcases eq_or_ne a 0 with rfl | a0
  · have : e t = 0 := Subtype.ext (by simpa using ha)
    rw [e.map_eq_zero_iff.1 this, map_zero]
  have haNeZero := (map_ne_zero (algebraMap K L)).2 a0
  have lt := (valuation_algebraMap_lt_one_iff2 V.above a).1 (ha ▸ ht)
  have hValLeOne := (W.valuation_le_one_iff a).1 lt.le
  have : algebraMap K L a⁻¹ * e t ∈ gen W.toSubring s := hs.ge <| (cl _).2
    ⟨mul_mem (gen_le_integral_closure (algebraMap_mem_gen trivial)) ((cl _).1 (hs.le (e t).2)).1, fun V' m => by
      rw [show V' = V by simpa [hV] using m]
      exact (V.V.valuation_le_one_iff _).1 (by rw [map_mul, ha, ← map_mul, map_inv₀, inv_mul_cancel₀ haNeZero, map_one])⟩
  obtain ⟨t', ht'⟩ := e.surjective ⟨_, this⟩
  have : t = (⟨a, hValLeOne⟩ : W.toSubring) ⊗ₜ 1 * t' := e.injective (Subtype.ext (by
    rw [map_mul, Subring.coe_mul, he, ht']; simp [haNeZero]))
  have hrZero : r ⟨a, hValLeOne⟩ = 0 := i.injective (by rw [hi, map_zero, V.reduce_eq_zero_iff2 ((V.above a).2 hValLeOne), ← ha]; exact ht)
  rw [this, map_mul, Algebra.TensorProduct.map_tmul, hrZero, zero_tmul, zero_mul]

end Local4
open Local4 coordinateData.V IsLocalRing

theorem coefficient_transfer_of_model_bounds (h : HypUniformModelBounds) : ValuationSpecializationProperties := by
  intro K L _ _ _ _ _ _ W hW m Q d k Δ R d0 g
  obtain ⟨fin, hUpper⟩ := (h.restrictedDiagonal K L).2 m Q d k Δ
  obtain ⟨s, hs, up⟩ := fin R g
  have lc : ∀ {R b c}, Δ.Good R Q d k → c ∈ Δ.toImportedCharts b → Δ.ring R b ≤ c.ring R := fun g m =>
    gen_le_iff.2 ⟨fun _ => algebraMap_mem_gen, Set.range_subset_iff.2 (g.chart2 _ _ m).2.2.2.1⟩
  refine ⟨fun b c m => ?_, fun hasShiftGadget hShiftArg V hV => ?_⟩
  · have g' := up ⊤ fun _ _ => trivial
    exact chart_smooth_of_integral_closure_le h (g'.chart2 b c m).2.1 ((g'.chart2 b c m).1 ▸ (g'.normal b).trans (lc g' m))
  have g' := up W.toSubring fun _ m => hasShiftGadget (hs m)
  have can := (h.canonical K L W hW m Q d k Δ d0 g').1
  obtain ⟨_, _, hb, hb', -⟩ := h.basic K L W hW
  obtain ⟨_, -, mv, -⟩ := hb V
  have hV' : ∀ b, residualTranscendenceLocus W (Δ.φ b) = {V} := fun b => by
    cases b
    exacts [hV, (h.closure K L W hW _ g.tr).2.2.1.trans hV]
  have hVMem12 : ∀ b, V ∈ residualTranscendenceLocus W (Δ.φ b) := fun b => hV' b ▸ rfl
  have hRingLeClosure : ∀ b, Δ.ring R b ≤ hScaleBound10 W.toSubring (Δ.φ b) := fun b => can b ▸ gen_mono hasShiftGadget subset_rfl
  have le' : ∀ b, hScaleBound10 W.toSubring (Δ.φ b) ≤ V.V.toSubring := fun b => integral_closure_le_valuation_subring (fun a m => (V.above a).2 m) (hVMem12 b).1
  have le : ∀ b, Δ.ring R b ≤ V.V.toSubring := fun b => (hRingLeClosure b).trans (le' b)
  have hfMemV : Δ.f ∈ V.V := (hVMem12 false).1
  have tr := fun b => (mv _).1 (hVMem12 b)
  have ex : ∀ b, (if b = true then (V.reduce2 Δ.f)⁻¹ else V.reduce2 Δ.f) = V.reduce2 (Δ.φ b) := fun b => by
    cases b
    exacts [rfl, (V.reduce_inv3 (V.reduce_ne_zero_iff.1 (transcendental_ne_zero (tr false)))).symm]
  have ch : ∀ b, ∀ c ∈ Δ.toImportedCharts b, c.φ = Δ.φ b ∧ c.Good W.toSubring Q ∧ c.z ∈ hScaleBound10 W.toSubring (Δ.φ b) ∧
      hScaleBound10 W.toSubring (Δ.φ b) ≤ c.ring W.toSubring ∧ c.PartialDerivativesGenerateUnitIdeal W.toSubring := fun b c m => by
    obtain ⟨a, ha, a', ha', e⟩ := hShiftArg b c m
    exact ⟨(g'.chart2 b c m).1, (g'.chart2 b c m).2.1, can b ▸ (g'.chart2 b c m).2.2.1, can b ▸ lc g' m,
      a, gen_mono hasShiftGadget subset_rfl ha, a', gen_mono hasShiftGadget subset_rfl ha', e⟩
  have hClosureLe5 : ∀ b P, P.1 (V.reduce2 (Δ.φ b)) ≤ 1 → hScaleBound10 W.toSubring (Δ.φ b) ≤ (GoodReductionData.ring ⟨V, P⟩).toSubring :=
    fun b P l => integral_closure_le_valuation_subring (fun a m => ((hb' ⟨V, P⟩).1 a).2 m) (((hb' ⟨V, P⟩).2 _).2.1.2 ⟨(hVMem12 b).1, l⟩)
  refine ⟨⟨(residue W).comp (Subring.inclusion hasShiftGadget), fun b => residueOnSubring V (le b), V.reduce2 Δ.f, tr false, fun b a => ?_,
    fun y y' n e => ?_, fun b => ?_, fun b Λ hΛ => ?_, fun b c m hh a O hBracketRootCoroot hVal15 hValuationIff hxInO h1 => ?_⟩⟩
  · rw [residue_on_subring_apply]; exact V.reduce_algebraMap3 ⟨a, hasShiftGadget a.2⟩
  · rw [residue_on_subring_apply, residue_on_subring_apply, e, V.residue_mul2 (le _ y'.2) (pow_mem hfMemV n), V.reduce_pow5 hfMemV]
  · rw [ex]
    refine le_antisymm (gen_le_iff.2 ⟨fun a m => gen_le_integral_closure (algebraMap_mem_gen m), ?_⟩) fun y₀ m₀ => ?_
    · rintro _ ⟨y, rfl⟩
      refine ((h.closure _ _ ⊤ (fun _ => trivial) _ (tr b)).2.2.2.1 _).2 fun P l => ?_
      rw [residue_on_subring_apply]
      exact (((hb' ⟨V, P⟩).2 _).2.1.1 (hClosureLe5 b P l (hRingLeClosure b y.2))).2
    · obtain ⟨β, hβ, e⟩ := g'.cover b
      obtain ⟨y, m, rfl⟩ := exists_integral_lift_of_residue V h hW (hVMem12 b) _ (ch b) β (fun c => can b ▸ hβ c) e m₀
      have : Δ.ring W.toSubring b ≤ ((gen (⊤ : Subring (ResidueField W)) (Set.range (residueOnSubring V (le b)))).comap
          (residue V.V)).map V.V.subtype := gen_le_iff.2 ⟨fun a m => ⟨V.genericFiberProjection ⟨a, m⟩,
            algebraMap_mem_gen (a := residue W ⟨a, m⟩) trivial, rfl⟩, fun y m =>
              ⟨⟨y, le b (mem_gen_of_mem m)⟩, mem_gen_of_mem ⟨⟨y, mem_gen_of_mem m⟩, rfl⟩, rfl⟩⟩
      obtain ⟨y', m', rfl⟩ := this (can b ▸ m)
      exact V.reduce_coe4 y' ▸ m'
  · let _ := (Subring.inclusion hasShiftGadget).toAlgebra
    let _ := ((residue W).comp (Subring.inclusion hasShiftGadget)).toAlgebra
    obtain ⟨e, he⟩ := hUpper R W.toSubring g hasShiftGadget (fun _ => rfl) (Set.range fun i => Δ.e i / Δ.u b) (by cases b <;> simp)
    exact inj (R := R) h hW (hV' b) (can b) ⟨residue W, fun _ => rfl⟩ (residue_surjective (R := W))
      (algebraMap _ _) (fun a => (V.reduce_algebraMap3 ⟨a, a.2⟩).symm) e he (le b) Λ fun a y => by rw [hΛ, residue_on_subring_apply]
  · obtain ⟨hGenRing, gc, hzMem35, l, -⟩ := ch b c m
    rw [ex] at hxInO
    rw [residue_on_subring_apply] at h1 ⊢
    rcases eq_or_ne O ⊤ with rfl | top
    · refine iff_of_false (fun l => ?_) ?_
      · rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, hVal15] at l
        have l := l.resolve_right (not_not.2 trivial)
        rw [V.reduce_eq_zero_iff2 (hVal15 ▸ le b a.2), GaussianRayAgreement.residualTerm] at l
        cases e : c.points9 with
        | none => simp [e] at l
        | some j => rw [e, hGenRing] at l; exact l.not_ge ((hVMem12 b).2 _)
      · rintro ⟨j, P, e, -⟩
        have : P.1 P.u⁻¹ ≤ 1 := show P.u⁻¹ ∈ P.1.valuationSubring from e ▸ trivial
        rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 (uniformizer_ne_zero P))] at this
        exact this.not_gt (valuation_uniformizer_lt_one P)
    obtain ⟨P, hP⟩ := exists_place_of_valuation_subring O top hValuationIff
    obtain rfl : O = P.1.valuationSubring := ValuationSubring.ext _ _ hP
    have eqv := P.1.isEquiv_valuation_valuationSubring
    obtain ⟨hCompat86, hU⟩ := hb' ⟨V, P⟩
    have := valuation_lt_one_iff_marked_local_ring h hW g.tr (by rw [hGenRing]; cases b <;> simp [ChartFamily.φ]) gc (hGenRing ▸ hzMem35) (hGenRing ▸ l) hCompat86
      (hGenRing ▸ (hU _).2.1.2 ⟨(hVMem12 b).1, hxInO⟩) (hBracketRootCoroot ▸ (valuation_eq_one_iff3 _ (hClosureLe5 b P hxInO (hRingLeClosure b hh.2))).2 fun l =>
        (eqv.lt_one_iff_lt_one.1 ((hU _).2.2.1 l).2).ne h1)
    rw [← hVal15, (hU _).2.2, and_iff_right (show a.1 ∈ V.V from le b a.2)] at this
    refine (eqv.lt_one_iff_lt_one.symm.trans this).trans (exists_congr fun j => ⟨fun e => ⟨P, rfl, e⟩, ?_⟩)
    rintro ⟨P', e, e'⟩
    obtain rfl : P = P' := Place2.eq_of_valuation_subring_le fun f l => show f ∈ P'.1.valuationSubring from e ▸ l
    exact e'

end ArithmeticCore.Pipeline
