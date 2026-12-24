/- Reading edition
Shows that for a monic plane equation with marked points over a subring, a nonzero element
and a finite set of models control every surjective specialization avoiding that element.
-/

import P.Arithmetic.P.PlaneCurveRelationsAndPlaces
import P.Arithmetic.F.FullFiltersOfValuationSubrings
import P.Arithmetic.T.TransportOfPlacesAndIntegralClosures

noncomputable section
namespace ArithmeticCore.Pipeline.GenericSequence
open coordinateData.V IsLocalRing Polynomial IntermediateField Module Filter
open scoped Classical Polynomial.Bivariate

variable {k K : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field K] [IsAlgClosed K] [CharZero K] {g m N : ℕ}

variable (g N) in
def ShiftModelCovering (T : Set (PointedAtlas m)) (G : k[X][Y]) (a b : Fin m → k) : Prop := ∀ (M : Type) [Field M] [Algebra k M] [hasGraphSizeBound k M]
  (P : Fin m → Place2 k M) (x y : M), genus2 k M = g → Function.Injective P → BoundedMarkedPlanePresentation N P x y G a b →
    ∃ σ ∈ T, σ.HasRelativeHeightBounds k (Set.range fun j => (P j).1.valuationSubring)

variable (h : HypSpecialization)
include h

omit [IsAlgClosed K] [CharZero K] in
theorem extend2 (A : Subring K) (ψ : A →+* k) : ∃ (W : ValuationSubring K) (e : A ≤ W.toSubring) (ψ' : W →+* k),
    (∀ a : A, ψ' ⟨a, e a.2⟩ = ψ a) ∧ (∀ q : ℚ, (q : K) ∈ W) ∧ ∀ σ : A, ψ σ ≠ 0 → (σ : K)⁻¹ ∈ W := by
  obtain ⟨W, e, ψ', h1, h2⟩ := (h.structureValue K).1 A k ψ
  have u : ∀ σ : A, ψ σ ≠ 0 → (σ : K)⁻¹ ∈ W := fun σ s => by
    rw [← h1, Ne, h2, not_lt] at s
    rw [← W.valuation_le_one_iff, map_inv₀]
    exact inv_le_one_of_one_le₀ s
  refine ⟨W, e, ψ', h1, fun q => ?_, u⟩
  rw [Rat.cast_def, div_eq_mul_inv]
  exact mul_mem (intCast_mem W _) (by simpa using u q.den (by simp))

variable {L M : Type} [Field L] [Algebra K L] [hasGraphSizeBound K L] [Field M] [Algebra k M] [hasGraphSizeBound k M] {x y : L} {x' y' : M}
  {P : Fin m → Place2 k M}

theorem reduce {A : Subring K} {ψ : A →+* k} (hψ : Function.Surjective ψ) {G : A[X][Y]} (hMonic89 : G.Monic)
    (tr : Transcendental K x) (top : K⟮x, y⟯ = ⊤) (root : aevalAeval x y (G.map (mapRingHom A.subtype)) = 0)
    {a b : Fin m → k} (μ : BoundedMarkedPlanePresentation N P x' y' (G.map (mapRingHom ψ)) a b) : genus2 k M ≤ genus2 K L ∧
    G.natDegree = finrank K⟮x⟯ L ∧ ∃ (W : ValuationSubring K) (V : ResidualTranscendentalValuation L W) (e : ResidueField W ≃+* k)
    (e' : V.residueField4 ≃+* M),
    A ≤ W.toSubring ∧ (∀ q : ℚ, (q : K) ∈ W) ∧ (∀ σ : A, ψ σ ≠ 0 → (σ : K)⁻¹ ∈ W) ∧ residualTranscendenceLocus W x = {V} ∧
    (∀ a, e' (algebraMap _ _ a) = algebraMap k M (e a)) ∧ ∀ c : A,
      e' (V.reduce2 (x - algebraMap K L c)) = x' - algebraMap k M (ψ c) ∧
      e' (V.reduce2 (y - algebraMap K L c)) = y' - algebraMap k M (ψ c) := by
  obtain ⟨W, le, ψ', h1, hq, u⟩ := extend2 h A ψ
  let i : A →+* W := A.subtype.codRestrict W fun a => le a.2
  have c : ψ'.comp i = ψ := RingHom.ext h1
  have dg : (G.map (mapRingHom i)).natDegree = G.natDegree := hMonic89.natDegree_map _
  obtain ⟨r, V, e, e', hV, hy, ex, hReductionAux, he, hReductionEq, hd⟩ := h.reduce K L W hq k M ψ' x y (G.map (mapRingHom i)) x' y'
    (.of_comp (g := i) (by rw [← c] at hψ; exact hψ)) tr (hMonic89.map _) top
    (by rw [aevalAeval_map, bivariateEval_map]; rw [aevalAeval_map] at root; exact root) μ.tr μ.top
    (by rw [dg, ← μ.degree, hMonic89.natDegree_map])
    (by rw [aevalAeval_map, bivariateEval_map, RingHom.comp_assoc, c, ← aevalAeval_map]; exact μ.root)
  have hx : x ∈ V.V := (show V ∈ residualTranscendenceLocus W x by simp [hV]).1
  refine ⟨r, dg ▸ hd, W, V, e, e', le, hq, u, hV, hReductionEq, fun t => ?_⟩
  have m : algebraMap K L t ∈ V.V := (V.above _).2 (le t.2)
  have : e' (V.reduce2 (algebraMap K L t)) = algebraMap k M (ψ t) := by
    rw [← h1, ← he, ← hReductionEq, ← V.reduce_algebraMap3]
  rw [V.reduce_sub5 hx m, V.reduce_sub5 hy m, map_sub, map_sub, ex, hReductionAux, this]
  exact ⟨rfl, rfl⟩

omit [IsAlgClosed k] [CharZero k] [hasGraphSizeBound k M] in
theorem comap_mem_iff_places {W : ValuationSubring K} (hq : ∀ q : ℚ, (q : K) ∈ W) {f : L} (tr : Transcendental K f) {V : ResidualTranscendentalValuation L W}
    (hV : residualTranscendenceLocus W f = {V}) (e : ResidueField W ≃+* k) (e' : V.residueField4 ≃+* M)
    (he : ∀ a, e' (algebraMap _ _ a) = algebraMap k M (e a)) (Q : Fin m → Place2 K L) (u v : Fin m → L)
    (hu : ∀ j, u j ∈ localizedCoordinateSubring W f (compositeValuationSubring W (Q j)) ∧ (Q j).1 (u j) < 1)
    (hWitness : ∀ j, v j ∈ localizedCoordinateSubring W f (compositeValuationSubring W (Q j)) ∧ (Q j).1 (v j) < 1)
    (hP : ∀ j (P' : Place2 k M), P'.1 (e' (V.reduce2 (u j))) < 1 → P'.1 (e' (V.reduce2 (v j))) < 1 → P' = P j)
    (O : ValuationSubring M) : O ∈ Set.range (fun j => (P j).1.valuationSubring) ↔ O.comap e'.toRingHom ∈
      {O | ∃ j P, O = P.1.valuationSubring ∧ GoodReductionData.localizedCoordinateSubring ⟨V, P⟩ f = localizedCoordinateSubring W f (compositeValuationSubring W (Q j))} := by
  obtain ⟨-, -, -, b, s⟩ := h.basic K L W hq
  have small : ∀ j p z, GoodReductionData.localizedCoordinateSubring ⟨V, p⟩ f = localizedCoordinateSubring W f (compositeValuationSubring W (Q j)) → z ∈ localizedCoordinateSubring W f (compositeValuationSubring W (Q j)) ∧ (Q j).1 z < 1 →
      (transportPlace e e' he p).1 (e' (V.reduce2 z)) < 1 := fun j p z l hz => by
    rw [transport_place_apply]
    refine (((b ⟨V, p⟩).2 z).2.2.1 ((((h.valuationBounds K L W hq f tr _ (s (Q j)).1).2.2.2.2.2.2.2.1 _ (b _).1).1 l.symm z
      hz.1).2 (((s (Q j)).2 z).2.2.2 ⟨hz.2.le, ?_⟩))).2
    rw [((Q j).ev_eq_zero_iff_lt_one hz.2.le).2 hz.2]; simp
  have key : ∀ j p, GoodReductionData.localizedCoordinateSubring ⟨V, p⟩ f = localizedCoordinateSubring W f (compositeValuationSubring W (Q j)) → ∀ z, (P j).1 (e' z) = p.1 z := fun j p l z => by
    rw [← hP j _ (small j p _ l (hu j)) (small j p _ l (hWitness j)), transport_place_apply]
  constructor
  · rintro ⟨j, rfl⟩
    obtain ⟨⟨V', p⟩, m, l⟩ := (h.basisBounds K L W hq f tr _ (s (Q j)).1 ((s (Q j)).2 f).1).1
    obtain rfl : V' = V := by simpa [hV] using m
    exact ⟨j, p, SetLike.ext fun z => by rw [Valuation.mem_valuationSubring_iff, ← key j p l]; rfl, l⟩
  · rintro ⟨j, p, eq, l⟩
    refine ⟨j, SetLike.ext fun z => ?_⟩
    obtain ⟨z, rfl⟩ := e'.surjective z
    rw [Valuation.mem_valuationSubring_iff, key j p l, ← Valuation.mem_valuationSubring_iff, ← eq]; rfl

theorem contDiff_mollify (Δ : ChartFamily K L m) (hΔ : ∀ b, ∀ c ∈ Δ.toImportedCharts b, c.PartialDerivativesGenerateUnitIdeal ⊤) :
    ∃ s : Finset K, ∀ R : Subring K, ↑s ⊆ (R : Set K) → ∀ b, ∀ c ∈ Δ.toImportedCharts b, c.PartialDerivativesGenerateUnitIdeal R := by
  have : ∀ c : GaussianRayAgreement K L m, ∃ s : Finset K, c.PartialDerivativesGenerateUnitIdeal ⊤ → ∀ R : Subring K, ↑s ⊆ (R : Set K) → c.PartialDerivativesGenerateUnitIdeal R := by
    intro c
    by_cases hc : c.PartialDerivativesGenerateUnitIdeal ⊤
    · obtain ⟨α, hα, β, hβ, e⟩ := hc
      obtain ⟨s, -, hs⟩ := (h.restrictedDiagonal K L).1 _ α ⊤ hα
      obtain ⟨t, -, ht⟩ := (h.restrictedDiagonal K L).1 _ β ⊤ hβ
      exact ⟨s ∪ t, fun _ R hR => ⟨α, hs R (.trans (by simp) hR), β, ht R (.trans (by simp) hR), e⟩⟩
    · exact ⟨∅, fun a => (hc a).elim⟩
  choose s hs using this
  refine ⟨Finset.univ.biUnion fun b => (Δ.toImportedCharts b).biUnion s, fun R hR b c hc =>
    hs c (hΔ b c hc) R fun t ht => hR ?_⟩
  simpa only [Finset.mem_coe, Finset.mem_biUnion] using ⟨b, Finset.mem_univ _, c, hc, ht⟩

theorem exists_uniform_reduction_set (hg : 2 < 2 * g + m) (A : Subring K) [Algebra.IsAlgebraic A K] {G : A[X][Y]} (hMonic89 : G.Monic)
    {a b : Fin m → A} (hab : ∀ j, G.evalEval (a j) (b j) = 0) : ∃ (σ : A) (T : Set (PointedAtlas m)), σ ≠ 0 ∧ T.Finite ∧
    ∀ ψ : A →+* k, Function.Surjective ψ → ψ σ ≠ 0 → ShiftModelCovering g N T (G.map (mapRingHom ψ)) (ψ ∘ a) (ψ ∘ b) := by
  by_cases z : ∀ ψ : A →+* k, Function.Surjective ψ → ShiftModelCovering g N ∅ (G.map (mapRingHom ψ)) (ψ ∘ a) (ψ ∘ b)
  · exact ⟨1, ∅, one_ne_zero, Set.finite_empty, fun ψ s _ => z ψ s⟩
  simp only [ShiftModelCovering, not_forall] at z
  obtain ⟨psiBase, s₀, M₀, _, _, _, P₀, x₀, y₀, rfl, i₀, μ₀, -⟩ := z
  have := finite_dimensional_over_parameter μ₀.tr
  obtain ⟨L, _, _, _, x, y, tr, top, root⟩ := exists_curve_of_polynomial (G.map (mapRingHom A.subtype))
    (by rw [hMonic89.natDegree_map, ← hMonic89.natDegree_map (mapRingHom psiBase), μ₀.degree]; exact finrank_pos)
  obtain ⟨le, hd, -⟩ := reduce h s₀ hMonic89 tr top root μ₀
  choose Q hx hy using fun j => exists_point_of_evalEval_eq_zero (a := (a j : K)) (b := (b j : K)) top tr (hMonic89.map _)
    (by rw [hMonic89.natDegree_map, hd]) root
    ((map_mapRingHom_evalEval A.subtype G _ _).trans (by rw [hab j, map_zero]))
  have inj : Function.Injective Q := fun j j' e => i₀ <| (μ₀.point j' _).2 <| by
    have e1 : a j' = a j := Subtype.ext (residue_representative_unique (Q j') (hx j') (e ▸ hx j))
    have e2 : b j' = b j := Subtype.ext (residue_representative_unique (Q j') (hy j') (e ▸ hy j))
    simpa only [Function.comp, e1, e2] using (μ₀.point j _).1 rfl
  have := finite_dimensional_over_parameter tr
  obtain ⟨d, d1⟩ := exists_derivation_apply_eq_one2 tr
  have d0 : d ≠ 0 := fun e => by simp [e] at d1
  obtain ⟨Δ, good⟩ := h.divisorExists K L ⊤ (fun _ => trivial) m Q d inj (by omega) d0
  obtain ⟨s, hs⟩ := contDiff_mollify h Δ (h.exists_local_bound2 K L ⊤ (fun _ => trivial) m Q d 16 Δ _ d0 good).1
  obtain ⟨B, j, hj, rfl, sub⟩ := h.sublatticeCover K L m Q d Δ s inj (by omega) d0 good
  have F := full_of_is_algebraic A
  obtain ⟨σ, hWittForm, hExtensionSubset, H⟩ := (F.wittForm B.ρ j).and <| (F.eventually_extension_set_subset h good.tr tr).and <|
    (eventually_all.2 fun i => F.compare_of_coordinate_dependence h good.tr (Q i) (hx i).le).and
      (eventually_all.2 fun i => F.compare_of_coordinate_dependence h good.tr (Q i) (hy i).le)
  refine ⟨⟨σ, hWittForm⟩, {⟨K, L, Q, d, d0, B, j, hj⟩}, fun e => hExtensionSubset (congrArg Subtype.val e), Set.finite_singleton _,
    fun ψ radius scale M _ _ _ P x' y' _ _ μ => ⟨_, rfl, ?_⟩⟩
  obtain ⟨-, -, W, V, e, e', le, hq, u, hV, he, r⟩ := reduce h radius hMonic89 tr top root μ
  obtain ⟨h1, h2, h3, h4⟩ := H W le hq (u _ scale)
  have hf : residualTranscendenceLocus W (B.Δ j).f = {V} :=
    (Set.Nonempty.subset_singleton_iff (h.closure K L W hq _ good.tr).2.1).1 (hV ▸ h2)
  obtain ⟨Φ⟩ := (h.exists_local_bound2 K L W hq m Q d 16 _ _ d0 (B.good j hj)).2 h1 (hs _ sub) V hf
  refine exists_transfer_of_equiv e e' he Φ (comap_mem_iff_places h hq good.tr hf e e' he Q _ _ (fun i => ⟨h3 i, hx i⟩) (fun i => ⟨h4 i, hy i⟩)
    fun i P' p q => (μ.point i P').2 ?_)
  rw [(r _).1] at p
  rw [(r _).2] at q
  exact ⟨p, q⟩

end ArithmeticCore.Pipeline.GenericSequence
